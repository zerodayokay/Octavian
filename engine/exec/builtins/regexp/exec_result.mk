import oct_front.prism.regexp
import oct_heap.cage
import oct_heap.cx
import oct_heap.halo
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_object.tuning
import oct_object.value
import oct_platform.vm
import regex
import runtime
import std.build

// Fast match-result Array construction (ECMA-262 22.2.7.2 steps 15-29 & 22.2.7.8):
// uses a cached 3-inline-slot `InstanceArray` shape (`index`, `input`, `groups`) and a pre-sized `KindPackedAny`
// elements store to avoid overflow allocation, shape transitions, `InternBytes`, and element widening on hot `.exec`.

/// Maximum capture array length using direct `NewLatticeStore(KindPackedAny)` pre-allocation.
const FastMatchMaxElements: u32 = 1024

/// Maximum match-array elements (`capture_count + 1`) using pre-allocated capture temp slots + packed nursery writes.
const FastInlineMatchElems: u32 = 8

/// Stack staging capacity (bytes) for batching short pure-ASCII capture substrings before allocation .
const FastAsciiStageCap: int = 128

/// Writes little-endian `u32` into `dst[off..off+4]`.
PackLeU32(dst: mut []u8, off: int, v: u32) {
    dst[off] = Trunc[u8](v)
    dst[off + 1] = Trunc[u8](v >> 8)
    dst[off + 2] = Trunc[u8](v >> 16)
    dst[off + 3] = Trunc[u8](v >> 24)
}

/// Writes little-endian `u64` into `dst[off..off+8]`.
PackLeU64(dst: mut []u8, off: int, v: u64) {
    dst[off] = Trunc[u8](v)
    dst[off + 1] = Trunc[u8](v >> 8)
    dst[off + 2] = Trunc[u8](v >> 16)
    dst[off + 3] = Trunc[u8](v >> 24)
    dst[off + 4] = Trunc[u8](v >> 32)
    dst[off + 5] = Trunc[u8](v >> 40)
    dst[off + 6] = Trunc[u8](v >> 48)
    dst[off + 7] = Trunc[u8](v >> 56)
}

/// Empty `NamedGroup` slice for patterns without named capture groups.
const NoNamedGroups: [0]regexp.NamedGroup = []

/// Creates `OrdinaryObjectCreate(null)` for match `groups` objects.
NewNullProtoObject(env: mut runtime.Env): word.Value {
    return NewNullProtoIn(env) else {
        runtime.InternalIn(env)
    }
}

NewNullProtoIn(env: mut runtime.Env): vm.Error!word.Value {
    root := try env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, realm.ProtoNull, 4, 0, env.realm.Subspace(), 0))
    rec := env.ss.GetShape(root)
    var h := runtime.HeapOf(mut *env.s)
    o := try closure.NewObjectCell(mut h, root, &rec, elements.KindPackedInt32, closure.NoSlots[..])
    return word.EncodeObject(o.idx) else {
        fail vm.RangeError
    }
}

/// Allocates a 3-inline-slot `MatchArray` cell (`index`, `input`, `groups`) of shape `match_sid` with length 0.
/// Boxes `match_start` and reads `s_slot`/`groups_slot` after `NewObjectCell` so no raw word crosses allocation (CS38).
AllocMatchArrayCell(
    env: mut runtime.Env,
    et: &runtime.Temps,
    s_slot: u64,
    groups_slot: ?u64,
    match_sid: u32,
    match_start: u64,
): vm.Error!word.Value {
    rec := env.ss.GetShape(match_sid)
    var h := runtime.HeapOf(mut *env.s)
    o := try closure.NewObjectCell(mut h, match_sid, &rec, elements.KindPackedAny, closure.NoSlots[..])
    if !h.InitValue(o.idx, o.size, elements.OffArrayLength, word.BoxInt32(0)) {
        fail vm.RangeError
    }
    index_val := if match_start <= 0x7FFF_FFFF {
        word.BoxInt32(Trunc[i32](match_start))
    } else {
        value.FromNumber(Cast[f64](match_start))
    }
    if !h.InitValue(o.idx, o.size, cell.InlineSlotOffset(1, 0), index_val) {
        fail vm.RangeError
    }
    subj_v := et.Load(&*env.vs, s_slot)
    if !h.InitValue(o.idx, o.size, cell.InlineSlotOffset(1, 1), subj_v) {
        fail vm.RangeError
    }
    groups_v := if gs := groups_slot { et.Load(&*env.vs, gs) } else { word.Undefined }
    if !h.InitValue(o.idx, o.size, cell.InlineSlotOffset(1, 2), groups_v) {
        fail vm.RangeError
    }
    return word.EncodeObjectUnchecked(o.idx)
}

/// Allocates a `KindPackedAny` lattice store of `num_elems` slots filled with `undefined` and installs it onto the
/// rooted Array at `et[arr_slot]`, setting its `length` to `num_elems` (AL7: all slots initialized before next safepoint).
InitPackedMatchStore(env: mut runtime.Env, et: &runtime.Temps, arr_slot: u64, num_elems: u32): bool {
    InitPackedMatchStoreIn(env, et, arr_slot, num_elems) else {
        return false
    }
    return true
}

InitPackedMatchStoreIn(env: mut runtime.Env, et: &runtime.Temps, arr_slot: u64, num_elems: u32): vm.Error!void {
    var h := runtime.HeapOf(mut *env.s)
    sv := try elements.NewLatticeStore(mut h, elements.KindPackedAny, num_elems, num_elems, 0)
    var j: u32 = 0
    for j < num_elems {
        if !elements.WriteSlot(mut h, &sv, j, word.Undefined, true) {
            fail vm.RangeError
        }
        j = j +% 1
    }
    if !elements.InstallStore(mut h, word.RefIndex(et.Load(&*env.vs, arr_slot)), &sv) {
        fail vm.RangeError
    }
    if !elements.SetArrayLengthField(mut h, word.RefIndex(et.Load(&*env.vs, arr_slot)), num_elems) {
        fail vm.RangeError
    }
}

/// Writes string `str_idx` directly into slot `i` of the pre-allocated `KindPackedAny` store (byte size `store_size`)
/// on rooted Array `et[arr_slot]`, avoiding full `ReadStore` header decoding per capture.
WritePackedMatchStringSlot(
    s: mut string.StrHeap,
    vs: &stack.VmStack,
    et: &runtime.Temps,
    arr_slot: u64,
    i: u32,
    store_size: u64,
    str_idx: u32,
): bool {
    var h := runtime.HeapOf(s)
    arr_idx := word.RefIndex(et.Load(vs, arr_slot))
    store_idx := h.LoadU32(arr_idx, cage.ObjectHeaderBytes, cage.OffElements)
    if store_idx == 0 {
        return false
    }
    return h.StoreValue(store_idx, store_size, elements.StoreHeaderBytes +% 8 *% u64(i), word.EncodeStringUnchecked(str_idx))
}

/// Populates capture substrings `0..num_elems` into the rooted match Array at `et[arr_slot]`.
PopulateMatchCaptures(
    env: mut runtime.Env,
    et: &runtime.Temps,
    s_slot: u64,
    arr_slot: u64,
    num_elems: u32,
    packed: bool,
    caps: []u32,
    last_index: u64,
    snap_override: bool,
): bool {
    store_size := elements.StoreHeaderBytes +% 8 *% u64(num_elems)
    for i in 0..Cast[int](num_elems) {
        cs := caps[2 * i]
        ce := caps[2 * i + 1]
        if cs == regex.NoPos {
            if !packed {
                if !runtime.SetItemIn(env, et, arr_slot, Trunc[u32](Cast[u64](i)), word.Undefined) {
                    return false
                }
            }
            continue
        }
        var s_u := u64(cs)
        var e_u := u64(ce)
        if i == 0 && snap_override {
            s_u = last_index
        }
        if e_u < s_u {
            e_u = s_u
        }
        str_idx := if e_u == s_u {
            env.names.empty
        } else {
            env.s.Substring(word.RefIndex(et.Load(&*env.vs, s_slot)), s_u, e_u) else {
                _ = runtime.InternalIn(env)
                return false
            }
        }
        if packed {
            if !WritePackedMatchStringSlot(mut *env.s, &*env.vs, et, arr_slot, Trunc[u32](Cast[u64](i)), store_size, str_idx) {
                _ = runtime.InternalIn(env)
                return false
            }
        } else {
            if !runtime.SetItemIn(env, et, arr_slot, Trunc[u32](Cast[u64](i)), word.EncodeStringUnchecked(str_idx)) {
                return false
            }
        }
    }
    return true
}

/// Allocates a 3-inline-slot `MatchArray` cell (`index`, `input`, `groups = undefined`) and its `KindPackedAny`
/// store of `num_elems <= FastInlineMatchElems` captures from `et[cap_base .. cap_base + num_elems]`.
/// On the common nursery path (`halo.IndexInNursery`), packs each cell's body into ONE `CellWriteBytes` HV4 check
/// and links `OffElements` directly (BR4: young cell, zero write barriers); falls back cleanly to barriered writes
/// whenever either cell spills to old space.
AllocMatchArrayAndStoreInline(
    env: mut runtime.Env,
    et: &runtime.Temps,
    s_slot: u64,
    arr_slot: u64,
    cap_base: u64,
    num_elems: u32,
    match_sid: u32,
    match_start: u64,
): vm.Error!word.Value {
    rec := env.ss.GetShape(match_sid)
    arr_size := cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))
    var h := runtime.HeapOf(mut *env.s)
    arr_idx := try h.Alloc(arr_size, match_sid, elements.KindPackedAny)
    index_val := if match_start <= 0x7FFF_FFFF {
        word.BoxInt32(Trunc[i32](match_start))
    } else {
        value.FromNumber(Cast[f64](match_start))
    }
    len_v := word.BoxInt32(Trunc[i32](num_elems))
    if rec.internal_words == 1 && rec.inline_cap == 3 && arr_size == 48 && halo.IndexInNursery(h.Blocks(), arr_idx) {
        var arr_pack: [40]u8 = [0; 40]
        PackLeU64(mut arr_pack[..], 8, len_v)
        PackLeU64(mut arr_pack[..], 16, index_val)
        PackLeU64(mut arr_pack[..], 24, et.Load(&*env.vs, s_slot))
        PackLeU64(mut arr_pack[..], 32, word.Undefined)
        if !h.Blocks().CellWriteBytes(h.Cage(), arr_idx, 48, cage.OffElements, arr_pack[0..40]) {
            fail vm.RangeError
        }
    } else {
        if !h.Blocks().CellInitWord1(h.Cage(), arr_idx, arr_size, 0, 0) {
            fail vm.RangeError
        }
        if !h.InitValue(arr_idx, arr_size, elements.OffArrayLength, len_v) {
            fail vm.RangeError
        }
        if !h.InitValue(arr_idx, arr_size, cell.InlineSlotOffset(1, 0), index_val) {
            fail vm.RangeError
        }
        if !h.InitValue(arr_idx, arr_size, cell.InlineSlotOffset(1, 1), et.Load(&*env.vs, s_slot)) {
            fail vm.RangeError
        }
        if !h.InitValue(arr_idx, arr_size, cell.InlineSlotOffset(1, 2), word.Undefined) {
            fail vm.RangeError
        }
    }
    arr_word := word.EncodeObjectUnchecked(arr_idx)
    et.Store(mut *env.vs, arr_slot, arr_word)

    store_size := elements.LatticeStoreBytes(elements.KindPackedAny, num_elems)
    sv_idx := try h.Alloc(store_size, elements.LayoutOfKind(elements.KindPackedAny), 0)
    if halo.IndexInNursery(h.Blocks(), sv_idx) {
        var sv_pack: [80]u8 = [0; 80]
        PackLeU32(mut sv_pack[..], 0, num_elems)
        PackLeU32(mut sv_pack[..], 4, num_elems)
        var j: u32 = 0
        for j < num_elems {
            v := et.Load(&*env.vs, cap_base +% u64(j))
            PackLeU64(mut sv_pack[..], 16 + Cast[int](j) * 8, v)
            j = j +% 1
        }
        body_len := 16 + Cast[int](num_elems) * 8
        if !h.Blocks().CellWriteBytes(h.Cage(), sv_idx, store_size, elements.OffStoreLength, sv_pack[0..body_len]) {
            fail vm.RangeError
        }
    } else {
        if !h.StoreRaw32(sv_idx, store_size, elements.OffStoreLength, num_elems) ||
            !h.StoreRaw32(sv_idx, store_size, elements.OffStoreCapacity, num_elems) ||
            !h.StoreRaw32(sv_idx, store_size, elements.OffStoreStart, 0) ||
            !h.StoreRaw32(sv_idx, store_size, elements.OffStoreStart +% 4, 0) {
            fail vm.RangeError
        }
        var j: u32 = 0
        for j < num_elems {
            v := et.Load(&*env.vs, cap_base +% u64(j))
            if !h.InitValue(sv_idx, store_size, elements.StoreHeaderBytes +% (u64(j) << 3), v) {
                fail vm.RangeError
            }
            j = j +% 1
        }
    }
    arr_idx2 := word.RefIndex(et.Load(&*env.vs, arr_slot))
    if halo.IndexInNursery(h.Blocks(), arr_idx2) {
        if !h.Blocks().CellStoreRef32(h.Cage(), arr_idx2, arr_size, cage.OffElements, sv_idx) {
            fail vm.RangeError
        }
    } else {
        sv := elements.StoreView(
            idx: sv_idx,
            kind: elements.KindPackedAny,
            len: num_elems,
            cap: num_elems,
            start: 0,
            size: store_size,
        )
        if !elements.InstallStore(mut h, arr_idx2, &sv) {
            fail vm.RangeError
        }
    }
    return et.Load(&*env.vs, arr_slot)
}

/// Packs up to 8 bytes from `src[off..]` (clamped at `end`) into a zero-padded little-endian `u64`.
/// Straight-line fast path for full 8-byte words AND in-bounds partial words (`off + 8 <= src.Len`) lowers
/// to a single 64-bit load (+ mask) under LLVM without an 8-iteration byte loop .
PackLeBytes64(src: []u8, off: int, end: int): u64 {
    if off + 8 <= end {
        return u64(src[off]) |
            (u64(src[off + 1]) << 8) |
            (u64(src[off + 2]) << 16) |
            (u64(src[off + 3]) << 24) |
            (u64(src[off + 4]) << 32) |
            (u64(src[off + 5]) << 40) |
            (u64(src[off + 6]) << 48) |
            (u64(src[off + 7]) << 56)
    }
    rem := end - off
    if rem <= 0 {
        return 0
    }
    if off + 8 <= src.Len() {
        full := u64(src[off]) |
            (u64(src[off + 1]) << 8) |
            (u64(src[off + 2]) << 16) |
            (u64(src[off + 3]) << 24) |
            (u64(src[off + 4]) << 32) |
            (u64(src[off + 5]) << 40) |
            (u64(src[off + 6]) << 48) |
            (u64(src[off + 7]) << 56)
        mask := (u64(1) << Cast[u64](rem * 8)) -% 1
        return full & mask
    }
    var w: u64 = 0
    var shift: u64 = 0
    var p := off
    for shift < 64 && p < end {
        w = w | (u64(src[p]) << shift)
        shift += 8
        p += 1
    }
    return w
}

/// Pre-computed per-capture stamp layout for `TryBuildFastMatchArraySingleBump` / `TryBuildFastMatchArrayRefill`.
struct FastMatchPlan {
    tag: [FastInlineMatchElems]u8
    cap_start: [FastInlineMatchElems]u32
    cap_len: [FastInlineMatchElems]u32
    num_elems: u32
    store_size: u64
    total_bytes: u64
}

/// Validates cached `MatchArray` shape `cached_sid` and computes compact per-capture bump layout.
PrepareFastMatchPlan(
    ss: &shape.ShapeSpace,
    realm_subspace: u16,
    capture_count: u32,
    cached_sid: u32,
    caps: []u32,
    last_index: u64,
    snap_override: bool,
    subj_ascii: bool,
    subj_span: string.Span,
): ?FastMatchPlan {
    num_elems := capture_count +% 1
    if !subj_ascii || num_elems == 0 || num_elems > FastInlineMatchElems || subj_span.off < string.OffData || cached_sid == 0 {
        return none
    }
    rec := ss.GetShape(cached_sid)
    if rec.instance_type != cell.InstanceArray ||
        rec.realm_subspace != realm_subspace ||
        rec.inline_cap != 3 ||
        rec.prop_count != 3 {
        return none
    }
    if build.Profile != build.ProfileKind.Release {
        if rec.internal_words != 1 ||
            rec.prototype != realm.EncodeIntrinsicProto(realm.IntrinsicId.ArrayProto) ||
            rec.transition_kind != shape.EdgeAddData ||
            rec.transition_attrs != shape.AttrDefaultData ||
            (rec.flags & (shape.ShapeFlagDictionary | shape.ShapeFlagFrozen | shape.ShapeFlagLengthReadOnly)) != 0 {
            return none
        }
    }
    subj_len := subj_span.len
    n_i := Cast[int](num_elems)

    // Tag per capture: 1 = Undefined, 2 = empty, 3 = flat ASCII inline, 4 = whole subject, 5 = FormSlice (`>= SliceMinBytes`).
    var tag: [FastInlineMatchElems]u8 = [0; FastInlineMatchElems]
    var cap_start: [FastInlineMatchElems]u32 = [0; FastInlineMatchElems]
    var cap_len: [FastInlineMatchElems]u32 = [0; FastInlineMatchElems]

    arr_size: u64 = 48
    store_size := elements.LatticeStoreBytes(elements.KindPackedAny, num_elems)
    var total_bytes: u64 = arr_size +% store_size
    for i in 0..n_i {
        cs := caps[2 * i]
        ce := caps[2 * i + 1]
        if cs == regex.NoPos {
            tag[i] = 1
            continue
        }
        var s_u := u64(cs)
        var e_u := u64(ce)
        if i == 0 && snap_override {
            s_u = last_index
        }
        if e_u <= s_u {
            tag[i] = 2
            continue
        }
        if e_u > subj_len {
            return none
        }
        if s_u == 0 && e_u == subj_len {
            tag[i] = 4
            continue
        }
        clen := e_u -% s_u
        cap_start[i] = Trunc[u32](s_u)
        cap_len[i] = Trunc[u32](clen)
        if clen >= tuning.SliceMinBytes {
            tag[i] = 5
            total_bytes = total_bytes +% string.FixedCellBytes
        } else {
            tag[i] = 3
            total_bytes = total_bytes +% string.FlatCellSize(clen)
        }
    }
    if total_bytes > halo.MediumMaxBytes {
        return none
    }
    return some(FastMatchPlan(
        tag: tag,
        cap_start: cap_start,
        cap_len: cap_len,
        num_elems: num_elems,
        store_size: store_size,
        total_bytes: total_bytes,
    ))
}

/// Stamps a freshly bump-allocated, unexposed nursery MatchArray + backing store + capture strings using
/// non-atomic `InitValueSlot` writes (zero `StoreRef32` atomics, zero `BlockTable` reads, zero write barriers).
StampFastMatchArrayCells(
    c: &cage.Cage,
    bounds: cage.NurseryBounds,
    base_idx: u32,
    empty_str_idx: u32,
    subj_word: word.Value,
    cached_sid: u32,
    match_start: u64,
    subj_span: string.Span,
    subj_bytes: []u8,
    subj_parent_uoff: u64,
    plan: &FastMatchPlan,
): word.Value {
    arr_size: u64 = 48
    arr_idx := base_idx
    store_idx := arr_idx +% Trunc[u32](arr_size >> 3)
    store_size := plan.store_size
    num_elems := plan.num_elems
    n_i := Cast[int](num_elems)
    index_val := if match_start <= 0x7FFF_FFFF {
        word.BoxInt32(Trunc[i32](match_start))
    } else {
        value.FromNumber(Cast[f64](match_start))
    }
    len_v := word.BoxInt32(Trunc[i32](num_elems))

    // 1. Stamp 48-byte MatchArray cell (`index`, `input`, `groups = undefined`), linking `OffElements = store_idx`.
    _ = c.InitWord0(bounds, arr_idx, arr_size, cached_sid, elements.KindPackedAny, 0, 0)
    _ = c.InitWord1(bounds, arr_idx, arr_size, store_idx, 0)
    _ = c.InitValueSlot(bounds, arr_idx, arr_size, elements.OffArrayLength, len_v)
    _ = c.InitValueSlot(bounds, arr_idx, arr_size, cell.InlineSlotOffset(1, 0), index_val)
    _ = c.InitValueSlot(bounds, arr_idx, arr_size, cell.InlineSlotOffset(1, 1), subj_word)
    _ = c.InitValueSlot(bounds, arr_idx, arr_size, cell.InlineSlotOffset(1, 2), word.Undefined)

    // 2. Stamp `KindPackedAny` store header.
    _ = c.InitWord0(bounds, store_idx, store_size, elements.LayoutOfKind(elements.KindPackedAny), 0, 0, 0)
    _ = c.InitWord1(bounds, store_idx, store_size, num_elems, num_elems)
    _ = c.InitValueSlot(bounds, store_idx, store_size, elements.OffStoreStart, 0)

    // 3. Stamp each capture cell directly into the unexposed nursery block via non-atomic 8-byte `InitValueSlot`.
    var cur_idx := store_idx +% Trunc[u32](store_size >> 3)
    ascii_flags := string.FlagAscii | string.FlagUtf8
    base_boff := subj_span.off -% string.OffData
    for i in 0..n_i {
        t := plan.tag[i]
        var cap_w := word.Undefined
        if t == 2 {
            cap_w = word.EncodeStringUnchecked(empty_str_idx)
        } else if t == 4 {
            cap_w = subj_word
        } else if t == 5 {
            clen := plan.cap_len[i]
            s_u := u64(plan.cap_start[i])
            w2 := u64(clen) | (u64(subj_span.idx) << 32)
            w3 := u64(Trunc[u32](base_boff +% s_u)) | (u64(Trunc[u32](subj_parent_uoff +% s_u)) << 32)
            _ = c.InitWord0(bounds, cur_idx, string.FixedCellBytes, string.FormSlice, ascii_flags, 0, 0)
            _ = c.InitWord1(bounds, cur_idx, string.FixedCellBytes, clen, 0)
            _ = c.InitValueSlot(bounds, cur_idx, string.FixedCellBytes, string.OffByteLen, w2)
            _ = c.InitValueSlot(bounds, cur_idx, string.FixedCellBytes, string.OffWord3, w3)
            cap_w = word.EncodeStringUnchecked(cur_idx)
            cur_idx = cur_idx +% Trunc[u32](string.FixedCellBytes >> 3)
        } else if t == 3 {
            clen32 := plan.cap_len[i]
            clen := u64(clen32)
            csize := string.FlatCellSize(clen)
            _ = c.InitWord0(bounds, cur_idx, csize, string.FormFlat, ascii_flags, 0, 0)
            _ = c.InitWord1(bounds, cur_idx, csize, clen32, 0)
            _ = c.InitValueSlot(bounds, cur_idx, csize, string.OffByteLen, u64(clen32))
            s_i := Cast[int](plan.cap_start[i])
            raw_end := s_i + Cast[int](clen)
            e_i := if raw_end <= subj_bytes.Len() { raw_end } else { subj_bytes.Len() }
            nwords := (clen +% 7) >> 3
            var w_i: u64 = 0
            for w_i < nwords {
                q := PackLeBytes64(subj_bytes, s_i + Cast[int](w_i << 3), e_i)
                _ = c.InitValueSlot(bounds, cur_idx, csize, string.OffData +% (w_i << 3), q)
                w_i = w_i +% 1
            }
            cap_w = word.EncodeStringUnchecked(cur_idx)
            cur_idx = cur_idx +% Trunc[u32](csize >> 3)
        }
        _ = c.InitValueSlot(bounds, store_idx, store_size, elements.StoreHeaderBytes +% (Cast[u64](i) << 3), cap_w)
    }
    return word.EncodeObjectUnchecked(arr_idx)
}

/// Pre-computed per-capture stamp layout directly from `jit/rx` raw `u64` `Loc` slots (`v >> 1`, `v == regex.NoLoc`),
/// bypassing intermediate `ConvertCapturesAscii` `[9]u32` staging .
PrepareFastMatchPlanVals(
    ss: &shape.ShapeSpace,
    realm_subspace: u16,
    capture_count: u32,
    cached_sid: u32,
    vals: []u64,
    subj_span: string.Span,
): ?(plan: FastMatchPlan, match_start: u64) {
    num_elems := capture_count +% 1
    if num_elems == 0 || num_elems > FastInlineMatchElems || subj_span.off < string.OffData || cached_sid == 0 {
        return none
    }
    rec := ss.GetShape(cached_sid)
    if rec.instance_type != cell.InstanceArray ||
        rec.realm_subspace != realm_subspace ||
        rec.inline_cap != 3 ||
        rec.prop_count != 3 {
        return none
    }
    if build.Profile != build.ProfileKind.Release {
        if rec.internal_words != 1 ||
            rec.prototype != realm.EncodeIntrinsicProto(realm.IntrinsicId.ArrayProto) ||
            rec.transition_kind != shape.EdgeAddData ||
            rec.transition_attrs != shape.AttrDefaultData ||
            (rec.flags & (shape.ShapeFlagDictionary | shape.ShapeFlagFrozen | shape.ShapeFlagLengthReadOnly)) != 0 {
            return none
        }
    }
    subj_len := subj_span.len
    n_i := Cast[int](num_elems)
    if vals.Len() < 2 * n_i {
        return none
    }

    var tag: [FastInlineMatchElems]u8 = [0; FastInlineMatchElems]
    var cap_start: [FastInlineMatchElems]u32 = [0; FastInlineMatchElems]
    var cap_len: [FastInlineMatchElems]u32 = [0; FastInlineMatchElems]

    arr_size: u64 = 48
    store_size := elements.LatticeStoreBytes(elements.KindPackedAny, num_elems)
    var total_bytes: u64 = arr_size +% store_size
    var match_start: u64 = 0
    for i in 0..n_i {
        vs := vals[2 * i]
        ve := vals[2 * i + 1]
        if vs == regex.NoLoc || ve == regex.NoLoc {
            if i == 0 {
                return none
            }
            tag[i] = 1
            continue
        }
        s_u := vs >> 1
        e_u := ve >> 1
        if i == 0 {
            match_start = s_u
        }
        if e_u > subj_len {
            return none
        }
        if e_u <= s_u {
            tag[i] = 2
            continue
        }
        if s_u == 0 && e_u == subj_len {
            tag[i] = 4
            continue
        }
        clen := e_u -% s_u
        cap_start[i] = Trunc[u32](s_u)
        cap_len[i] = Trunc[u32](clen)
        if clen >= tuning.SliceMinBytes {
            tag[i] = 5
            total_bytes = total_bytes +% string.FixedCellBytes
        } else {
            tag[i] = 3
            total_bytes = total_bytes +% string.FlatCellSize(clen)
        }
    }
    if total_bytes > halo.MediumMaxBytes {
        return none
    }
    return some((
        plan: FastMatchPlan(
            tag: tag,
            cap_start: cap_start,
            cap_len: cap_len,
            num_elems: num_elems,
            store_size: store_size,
            total_bytes: total_bytes,
        ),
        match_start: match_start,
    ))
}

/// Direct single-bump MatchArray constructor consuming `jit/rx` `vals_buf` (`[]u64` `Loc`s) directly .
export TryStampMatchFromValsBumpOnly(
    c: &cage.Cage,
    nursery: &halo.Nursery,
    agent_cx: mut cx.Cx,
    ss: &shape.ShapeSpace,
    realm_subspace: u16,
    empty_str_idx: u32,
    subj_word: word.Value,
    capture_count: u32,
    cached_sid: u32,
    vals: []u64,
    subj_span: string.Span,
    subj_bytes: []u8,
    subj_parent_uoff: u64,
): ?word.Value {
    if agent_cx.stress != 0 || agent_cx.collect_due != 0 ||
        nursery.SamplingEnabled() || nursery.OpenBlock() == 0 ||
        agent_cx.cage_base != c.ObjBase() {
        return none
    }
    prep := PrepareFastMatchPlanVals(ss, realm_subspace, capture_count, cached_sid, vals, subj_span) else {
        return none
    }
    if Cast[u64](subj_bytes.Len()) < subj_span.len {
        return none
    }
    base_idx := halo.BumpAlloc(agent_cx, prep.plan.total_bytes) else {
        return none
    }
    bounds := nursery.OpenBounds(&*agent_cx)
    return some(StampFastMatchArrayCells(c, bounds, base_idx, empty_str_idx, subj_word, cached_sid, prep.match_start, subj_span, subj_bytes, subj_parent_uoff, &prep.plan))
}

/// Strictly non-collecting nursery block-refill capability (, CS38): carries only `Nursery.Request` inputs
/// (never `StrHeap`, `OldAllocator`, or `Env`, statically proving GC cannot run across its call).
export view struct NurseryRefillCap {
    export c: &cage.Cage
    export tbl: &vm.ReservationTable
    export pool: &trusted.TrustedPool
    export bt: mut trusted.BlockTable
    export chunks: mut halo.ChunkPool
    export agent_cx: mut cx.Cx
    export nursery: mut halo.Nursery
}

/// Non-collecting 32 KiB block-boundary refill MatchArray constructor consuming `jit/rx` `vals_buf` (`[]u64` `Loc`s) directly .
export TryStampMatchFromValsRefill(
    rc: mut NurseryRefillCap,
    ss: &shape.ShapeSpace,
    realm_subspace: u16,
    empty_str_idx: u32,
    subj_word: word.Value,
    capture_count: u32,
    cached_sid: u32,
    vals: []u64,
    subj_span: string.Span,
    subj_parent_uoff: u64,
): ?word.Value {
    if rc.agent_cx.stress != 0 || rc.agent_cx.collect_due != 0 ||
        rc.nursery.SamplingEnabled() ||
        rc.agent_cx.cage_base != rc.c.ObjBase() {
        return none
    }
    prep := PrepareFastMatchPlanVals(ss, realm_subspace, capture_count, cached_sid, vals, subj_span) else {
        return none
    }
    got := rc.nursery.Request(rc.c, rc.tbl, rc.pool, mut *rc.bt, mut *rc.chunks, mut *rc.agent_cx, prep.plan.total_bytes, true) else {
        return none
    }
    base_idx := got else {
        return none
    }
    subj_bytes := string.Cells(c: rc.c, bt: &*rc.bt).SpanBytes(subj_span) else {
        return none
    }
    if Cast[u64](subj_bytes.Len()) < subj_span.len {
        return none
    }
    bounds := rc.nursery.OpenBounds(&*rc.agent_cx)
    return some(StampFastMatchArrayCells(rc.c, bounds, base_idx, empty_str_idx, subj_word, cached_sid, prep.match_start, subj_span, subj_bytes, subj_parent_uoff, &prep.plan))
}

/// Single-bump nursery fast path for pure-ASCII match Arrays with `<= FastInlineMatchElems` elements
/// (`has_named == false`, `has_indices == false`). Fast-path bump reuses already-validated `subj_bytes` with zero
/// `BlockTable` reads and zero `StoreRef32` atomics; returns `none` on 32 KiB block boundary so caller invokes
/// `TryBuildFastMatchArrayRefill` (`Nursery.Request`) without re-executing the regex!
TryBuildFastMatchArrayBumpOnly(
    c: &cage.Cage,
    nursery: &halo.Nursery,
    agent_cx: mut cx.Cx,
    ss: &shape.ShapeSpace,
    realm_subspace: u16,
    empty_str_idx: u32,
    subj_word: word.Value,
    capture_count: u32,
    cached_sid: u32,
    caps: []u32,
    match_start: u64,
    last_index: u64,
    snap_override: bool,
    subj_ascii: bool,
    subj_span: string.Span,
    subj_bytes: []u8,
    subj_parent_uoff: u64,
): ?word.Value {
    if agent_cx.stress != 0 || agent_cx.collect_due != 0 ||
        nursery.SamplingEnabled() || nursery.OpenBlock() == 0 ||
        agent_cx.cage_base != c.ObjBase() {
        return none
    }
    plan := PrepareFastMatchPlan(ss, realm_subspace, capture_count, cached_sid, caps, last_index, snap_override, subj_ascii, subj_span) else {
        return none
    }
    if Cast[u64](subj_bytes.Len()) < subj_span.len {
        return none
    }
    base_idx := halo.BumpAlloc(agent_cx, plan.total_bytes) else {
        return none
    }
    bounds := nursery.OpenBounds(&*agent_cx)
    return some(StampFastMatchArrayCells(c, bounds, base_idx, empty_str_idx, subj_word, cached_sid, match_start, subj_span, subj_bytes, subj_parent_uoff, &plan))
}

/// Non-collecting 32 KiB nursery block-boundary refill path : opens a fresh nursery block via
/// `Nursery.Request` (never triggers GC, never moves cells, sets `collect_due` cleanly if nursery reaches capacity)
/// and stamps the already-matched captures, eliminating ~9,991 double regex executions per 100k iterations.
TryBuildFastMatchArrayRefill(
    rc: mut NurseryRefillCap,
    ss: &shape.ShapeSpace,
    realm_subspace: u16,
    empty_str_idx: u32,
    subj_word: word.Value,
    capture_count: u32,
    cached_sid: u32,
    caps: []u32,
    match_start: u64,
    last_index: u64,
    snap_override: bool,
    subj_ascii: bool,
    subj_span: string.Span,
    subj_parent_uoff: u64,
): ?word.Value {
    if rc.agent_cx.stress != 0 || rc.agent_cx.collect_due != 0 ||
        rc.nursery.SamplingEnabled() ||
        rc.agent_cx.cage_base != rc.c.ObjBase() {
        return none
    }
    plan := PrepareFastMatchPlan(ss, realm_subspace, capture_count, cached_sid, caps, last_index, snap_override, subj_ascii, subj_span) else {
        return none
    }
    got := rc.nursery.Request(rc.c, rc.tbl, rc.pool, mut *rc.bt, mut *rc.chunks, mut *rc.agent_cx, plan.total_bytes, true) else {
        return none
    }
    base_idx := got else {
        return none
    }
    subj_bytes := string.Cells(c: rc.c, bt: &*rc.bt).SpanBytes(subj_span) else {
        return none
    }
    if Cast[u64](subj_bytes.Len()) < subj_span.len {
        return none
    }
    bounds := rc.nursery.OpenBounds(&*rc.agent_cx)
    return some(StampFastMatchArrayCells(rc.c, bounds, base_idx, empty_str_idx, subj_word, cached_sid, match_start, subj_span, subj_bytes, subj_parent_uoff, &plan))
}

/// Fast path for constructing a match result Array with `<= FastInlineMatchElems` elements (`has_named == false`,
/// `has_indices == false`). When `subj_ascii` is true, stages short capture bytes from `subj_span` once before
/// allocation and constructs each short capture via `NewFlatTrustedAscii` (2 HV4 checks instead of 14), then packs
/// both the `MatchArray` and its `KindPackedAny` store via `AllocMatchArrayAndStoreInline`.
BuildFastMatchArrayInline(
    env: mut runtime.Env,
    et: &runtime.Temps,
    s_slot: u64,
    arr_slot: u64,
    cap_base: u64,
    capture_count: u32,
    cached_sid: u32,
    caps: []u32,
    match_start: u64,
    last_index: u64,
    snap_override: bool,
    subj_ascii: bool,
    subj_span: string.Span,
): word.Value {
    num_elems := capture_count +% 1
    n_i := Cast[int](num_elems)
    if subj_ascii {
        var stage: [FastAsciiStageCap]u8 = [0; FastAsciiStageCap]
        var s_off: [FastInlineMatchElems]u16 = [0; FastInlineMatchElems]
        var s_len: [FastInlineMatchElems]u16 = [0; FastInlineMatchElems]
        // Tag per element: 0 = fallback Substring, 1 = Undefined, 2 = empty, 3 = staged ASCII bytes, 4 = whole subject.
        var s_tag: [FastInlineMatchElems]u8 = [0; FastInlineMatchElems]
        var staged := false
        if subj_b := env.s.Cells().SpanBytes(subj_span) {
            subj_len := Cast[u64](subj_b.Len())
            var used := 0
            for i in 0..n_i {
                cs := caps[2 * i]
                ce := caps[2 * i + 1]
                if cs == regex.NoPos {
                    s_tag[i] = 1
                    continue
                }
                var s_u := u64(cs)
                var e_u := u64(ce)
                if i == 0 && snap_override {
                    s_u = last_index
                }
                if e_u <= s_u {
                    s_tag[i] = 2
                    continue
                }
                if s_u == 0 && e_u == subj_len {
                    s_tag[i] = 4
                    continue
                }
                clen := e_u -% s_u
                if e_u <= subj_len && clen < tuning.SliceMinBytes && used + Cast[int](clen) <= FastAsciiStageCap {
                    clen_i := Cast[int](clen)
                    s_i := Cast[int](s_u)
                    (mut stage[used..used + clen_i]).CopyFrom(subj_b[s_i..s_i + clen_i])
                    s_off[i] = Trunc[u16](Cast[u64](used))
                    s_len[i] = Trunc[u16](clen)
                    s_tag[i] = 3
                    used += clen_i
                }
            }
            staged = true
        }
        if staged {
            for i in 0..n_i {
                tag := s_tag[i]
                if tag == 1 {
                    et.Store(mut *env.vs, cap_base +% Cast[u64](i), word.Undefined)
                } else if tag == 2 {
                    et.Store(mut *env.vs, cap_base +% Cast[u64](i), word.EncodeStringUnchecked(env.names.empty))
                } else if tag == 4 {
                    et.Store(mut *env.vs, cap_base +% Cast[u64](i), et.Load(&*env.vs, s_slot))
                } else if tag == 3 {
                    o := Cast[int](s_off[i])
                    l := Cast[int](s_len[i])
                    str_idx := env.s.NewFlatTrustedAscii(stage[o..o + l]) else {
                        return runtime.InternalIn(env)
                    }
                    et.Store(mut *env.vs, cap_base +% Cast[u64](i), word.EncodeStringUnchecked(str_idx))
                } else {
                    var s_u := u64(caps[2 * i])
                    var e_u := u64(caps[2 * i + 1])
                    if i == 0 && snap_override {
                        s_u = last_index
                    }
                    if e_u < s_u {
                        e_u = s_u
                    }
                    str_idx := env.s.Substring(word.RefIndex(et.Load(&*env.vs, s_slot)), s_u, e_u) else {
                        return runtime.InternalIn(env)
                    }
                    et.Store(mut *env.vs, cap_base +% Cast[u64](i), word.EncodeStringUnchecked(str_idx))
                }
            }
        } else {
            for i in 0..n_i {
                cs := caps[2 * i]
                ce := caps[2 * i + 1]
                if cs == regex.NoPos {
                    et.Store(mut *env.vs, cap_base +% Cast[u64](i), word.Undefined)
                    continue
                }
                var s_u := u64(cs)
                var e_u := u64(ce)
                if i == 0 && snap_override {
                    s_u = last_index
                }
                if e_u < s_u {
                    e_u = s_u
                }
                if e_u == s_u {
                    et.Store(mut *env.vs, cap_base +% Cast[u64](i), word.EncodeStringUnchecked(env.names.empty))
                } else {
                    sub_idx := env.s.Substring(word.RefIndex(et.Load(&*env.vs, s_slot)), s_u, e_u) else {
                        return runtime.InternalIn(env)
                    }
                    et.Store(mut *env.vs, cap_base +% Cast[u64](i), word.EncodeStringUnchecked(sub_idx))
                }
            }
        }
    } else {
        for i in 0..n_i {
            cs := caps[2 * i]
            ce := caps[2 * i + 1]
            if cs == regex.NoPos {
                et.Store(mut *env.vs, cap_base +% Cast[u64](i), word.Undefined)
                continue
            }
            var s_u := u64(cs)
            var e_u := u64(ce)
            if i == 0 && snap_override {
                s_u = last_index
            }
            if e_u < s_u {
                e_u = s_u
            }
            if e_u == s_u {
                et.Store(mut *env.vs, cap_base +% Cast[u64](i), word.EncodeStringUnchecked(env.names.empty))
            } else {
                sub_idx := env.s.Substring(word.RefIndex(et.Load(&*env.vs, s_slot)), s_u, e_u) else {
                    return runtime.InternalIn(env)
                }
                et.Store(mut *env.vs, cap_base +% Cast[u64](i), word.EncodeStringUnchecked(sub_idx))
            }
        }
    }
    var match_sid := cached_sid
    if !IsMatchArrayShape(&*env, match_sid) {
        match_sid = GetOrCreateMatchArrayShape(env) else {
            return word.Exc
        }
    }
    return AllocMatchArrayAndStoreInline(env, et, s_slot, arr_slot, cap_base, num_elems, match_sid, match_start) else {
        runtime.InternalIn(env)
    }
}

/// Fast path for constructing a match result Array when `has_named == false` and `has_indices == false`.
BuildFastMatchArray(
    env: mut runtime.Env,
    et: &runtime.Temps,
    s_slot: u64,
    arr_slot: u64,
    capture_count: u32,
    cached_sid: u32,
    caps: []u32,
    match_start: u64,
    last_index: u64,
    snap_override: bool,
): word.Value {
    var match_sid := cached_sid
    if !IsMatchArrayShape(&*env, match_sid) {
        match_sid = GetOrCreateMatchArrayShape(env) else {
            return word.Exc
        }
    }
    arr_val := AllocMatchArrayCell(env, et, s_slot, none, match_sid, match_start) else {
        return runtime.InternalIn(env)
    }
    et.Store(mut *env.vs, arr_slot, arr_val)

    num_elems := capture_count +% 1
    packed := num_elems <= FastMatchMaxElements
    if packed && !InitPackedMatchStore(env, et, arr_slot, num_elems) {
        return runtime.InternalIn(env)
    }
    if !PopulateMatchCaptures(env, et, s_slot, arr_slot, num_elems, packed, caps, last_index, snap_override) {
        return word.Exc
    }
    return et.Load(&*env.vs, arr_slot)
}

/// Builds the full match result Array (ECMA-262 22.2.7.2 steps 15-29), supporting named `groups` and `hasIndices` (`d`).
BuildMatchResult(
    env: mut runtime.Env,
    et: &runtime.Temps,
    capture_count: u32,
    named_groups: []regexp.NamedGroup,
    cached_sid: u32,
    caps: []u32,
    match_start: u64,
    last_index: u64,
    snap_override: bool,
    has_indices: bool,
): word.Value {
    has_groups := named_groups.Len() > 0
    if !has_groups && !has_indices {
        return BuildFastMatchArray(env, et, ExecS, ExecArr, capture_count, cached_sid, caps, match_start, last_index, snap_override)
    }

    // 20-22. Named capture groups object (`OrdinaryObjectCreate(null)` or `undefined`).
    if has_groups {
        g := NewNullProtoObject(env)
        if word.IsSentinel(g) {
            return g
        }
        et.Store(mut *env.vs, ExecGroups, g)
    } else {
        et.Store(mut *env.vs, ExecGroups, word.Undefined)
    }

    var match_sid := cached_sid
    if !IsMatchArrayShape(&*env, match_sid) {
        match_sid = GetOrCreateMatchArrayShape(env) else {
            return word.Exc
        }
    }
    arr_val := AllocMatchArrayCell(env, et, ExecS, some(ExecGroups), match_sid, match_start) else {
        return runtime.InternalIn(env)
    }
    et.Store(mut *env.vs, ExecArr, arr_val)

    // 23-24. If hasIndices is true, build `indices` array and attach it to A.
    if has_indices {
        if !BuildIndicesArray(env, et, capture_count, named_groups, caps, last_index, snap_override, has_groups) {
            return word.Exc
        }
        indices_atom := env.s.InternBytes(env.atoms, "indices".AsBytes()) else {
            return runtime.InternalIn(env)
        }
        if word.IsSentinel(runtime.GenericDefineNamed(env, et.Load(&*env.vs, ExecArr), indices_atom, et.Load(&*env.vs, ExecIndices))) {
            return word.Exc
        }
    }

    // 25-28. Populate A[0..n] with matched substrings (or `undefined` for non-participating groups).
    num_elems := capture_count +% 1
    packed := num_elems <= FastMatchMaxElements
    if packed && !InitPackedMatchStore(env, et, ExecArr, num_elems) {
        return runtime.InternalIn(env)
    }
    if !PopulateMatchCaptures(env, et, ExecS, ExecArr, num_elems, packed, caps, last_index, snap_override) {
        return word.Exc
    }

    // Populate `groups` in left-to-right declaration order, resolving duplicate named groups across alternatives.
    if has_groups {
        if !PopulateNamedGroups(env, et, named_groups, caps, ExecGroups, ExecArr) {
            return word.Exc
        }
    }

    // 29. Return A.
    return et.Load(&*env.vs, ExecArr)
}

// ECMA-262 22.2.7.8 MakeMatchIndicesIndexPairArray ( S, indices, groupNames, hasGroups )
/// Builds the `indices` Array for `hasIndices` (`d` flag) in `ExecIndices`.
BuildIndicesArray(
    env: mut runtime.Env,
    et: &runtime.Temps,
    capture_count: u32,
    named_groups: []regexp.NamedGroup,
    caps: []u32,
    last_index: u64,
    snap_override: bool,
    has_groups: bool,
): bool {
    if !runtime.NewListIn(env, et, ExecIndices) {
        return false
    }

    if has_groups {
        ig := NewNullProtoObject(env)
        if word.IsSentinel(ig) {
            return false
        }
        et.Store(mut *env.vs, ExecIndicesGroups, ig)
    } else {
        et.Store(mut *env.vs, ExecIndicesGroups, word.Undefined)
    }

    for i in 0..Cast[int](capture_count) + 1 {
        cs := caps[2 * i]
        ce := caps[2 * i + 1]
        if cs == regex.NoPos {
            if !runtime.SetItemIn(env, et, ExecIndices, Trunc[u32](Cast[u64](i)), word.Undefined) {
                return false
            }
        } else {
            var s_u := u64(cs)
            var e_u := u64(ce)
            if i == 0 && snap_override {
                s_u = last_index
            }
            if e_u < s_u {
                e_u = s_u
            }
            if !runtime.NewListIn(env, et, ExecPair) {
                return false
            }
            if !runtime.SetItemIn(env, et, ExecPair, 0, value.FromNumber(Cast[f64](s_u))) {
                return false
            }
            if !runtime.SetItemIn(env, et, ExecPair, 1, value.FromNumber(Cast[f64](e_u))) {
                return false
            }
            if !runtime.SetItemIn(env, et, ExecIndices, Trunc[u32](Cast[u64](i)), et.Load(&*env.vs, ExecPair)) {
                return false
            }
        }
    }

    if has_groups {
        if !PopulateNamedGroups(env, et, named_groups, caps, ExecIndicesGroups, ExecIndices) {
            return false
        }
    }

    groups_atom := env.s.InternBytes(env.atoms, "groups".AsBytes()) else {
        _ = runtime.InternalIn(env)
        return false
    }
    return !word.IsSentinel(runtime.GenericDefineNamed(env, et.Load(&*env.vs, ExecIndices), groups_atom, et.Load(&*env.vs, ExecIndicesGroups)))
}

/// Populates `groups_slot` from `src_array_slot` once per unique group name in left-to-right order, selecting the
/// participating alternative when duplicate group names appear.
PopulateNamedGroups(
    env: mut runtime.Env,
    et: &runtime.Temps,
    named_groups: []regexp.NamedGroup,
    caps: []u32,
    groups_slot: u64,
    src_array_slot: u64,
): bool {
    for k in 0..named_groups.Len() {
        name := named_groups[k].name
        // Skip duplicates already emitted at their first occurrence.
        var seen := false
        for prev in 0..k {
            if named_groups[prev].name == name {
                seen = true
                break
            }
        }
        if seen {
            continue
        }
        // Find the first capturing group with `name` that participated in the match.
        var win_idx: ?u32 = none
        for j in k..named_groups.Len() {
            if named_groups[j].name == name {
                gi := named_groups[j].index
                if caps[2 * Cast[int](gi)] != regex.NoPos {
                    win_idx = some(gi)
                    break
                }
            }
        }
        name_atom := env.s.InternBytes(env.atoms, name.AsBytes()) else {
            _ = runtime.InternalIn(env)
            return false
        }
        win_val := if idx := win_idx { runtime.ItemIn(env, et, src_array_slot, idx) } else { word.Undefined }
        if word.IsSentinel(runtime.GenericDefineNamed(env, et.Load(&*env.vs, groups_slot), name_atom, win_val)) {
            return false
        }
    }
    return true
}
