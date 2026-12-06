// Why: Construct RegExp.prototype.exec match result arrays using a cached 3-inline-slot shape without slow property defines.
// What: Fast match-array builder allocating index, input, groups, and capture elements in a single shaped object path.
// How: Reuses the realm's cached MatchArray shape and populates dense capture elements directly with GC-safe rooting.

import oct_front.prism.regexp
import oct_heap.cage
import oct_heap.stack
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_object.value
import oct_platform.vm
import regex
import runtime

// Fast match-result Array construction (ECMA-262 22.2.7.2 steps 15-29 & 22.2.7.8):
// uses a cached 3-inline-slot `InstanceArray` shape (`index`, `input`, `groups`) and a pre-sized `KindPackedAny`
// elements store to avoid overflow allocation, shape transitions, `InternBytes`, and element widening on hot `.exec()`.

/// Maximum capture array length using direct `NewLatticeStore(KindPackedAny)` pre-allocation.
const FastMatchMaxElements: u32 = 1024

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
