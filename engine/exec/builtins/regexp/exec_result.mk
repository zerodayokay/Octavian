// Why: Construct RegExp.prototype.exec match result arrays using a cached 3-inline-slot shape without slow property defines.
// What: Fast match-array builder allocating index, input, groups, and capture elements in a single shaped object path.
// How: Reuses the realm's cached MatchArray shape and populates dense capture elements directly with GC-safe rooting.

import oct_front.prism.regexp
import oct_heap.cage
import oct_heap.halo
import oct_heap.stack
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

// Fast match-result Array construction (ECMA-262 22.2.7.2 steps 15-29 & 22.2.7.8):
// uses a cached 3-inline-slot `InstanceArray` shape (`index`, `input`, `groups`) and a pre-sized `KindPackedAny`
// elements store to avoid overflow allocation, shape transitions, `InternBytes`, and element widening on hot `.exec()`.

/// Maximum capture array length using direct `NewLatticeStore(KindPackedAny)` pre-allocation.
const FastMatchMaxElements: u32 = 1024

/// Maximum match-array elements (`capture_count + 1`) using pre-allocated capture temp slots + packed nursery writes.
const FastInlineMatchElems: u32 = 8

/// Stack staging capacity (bytes) for batching short pure-ASCII capture substrings before allocation (`V3`).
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
/// Boxes `match_start` and reads `s_slot`/`groups_slot` after `NewObjectCell` so no raw word crosses allocation.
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
    subj_v := et.Load(&*env.vs, s_slot)
    len_v := word.BoxInt32(Trunc[i32](num_elems))
    if rec.internal_words == 1 && rec.inline_cap == 3 && arr_size == 48 && halo.IndexInNursery(h.Blocks(), arr_idx) {
        var arr_pack: [40]u8 = [0; 40]
        PackLeU64(mut arr_pack[..], 8, len_v)
        PackLeU64(mut arr_pack[..], 16, index_val)
        PackLeU64(mut arr_pack[..], 24, subj_v)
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
                    str_idx := env.s.Substring(word.RefIndex(et.Load(&*env.vs, s_slot)), s_u, e_u) else {
                        return runtime.InternalIn(env)
                    }
                    et.Store(mut *env.vs, cap_base +% Cast[u64](i), word.EncodeStringUnchecked(str_idx))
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
                str_idx := env.s.Substring(word.RefIndex(et.Load(&*env.vs, s_slot)), s_u, e_u) else {
                    return runtime.InternalIn(env)
                }
                et.Store(mut *env.vs, cap_base +% Cast[u64](i), word.EncodeStringUnchecked(str_idx))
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
