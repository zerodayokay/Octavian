// Why: indexed property reads, writes, definitions, deletions, and key enumeration must dispatch uniformly across lattice and dictionary element stores.
// What: CellFor, JoinCell, GetElement, GetOwnElement, SetElement, Growth, SetElementInPlace, AllocGrowth, InstallGrowth, Widen, DefineElement, DeleteElement, and ElementIndexes.
// How: widens lattice kinds monotonically along Int32 -> Double -> Ref32 -> Any (and packed -> holey), switches to Dictionary on sparse gaps or non-default attributes, and splits allocation from installation so no raw reference spans a safepoint.

import oct_heap.cage
import oct_heap.word
import oct_platform.vm
import shape
import tuning

/// Returns the least cell type holding `v` (E5): Int32 for an Int32 word, Double for a double, Ref32 for an object,
/// Any for everything else.
export CellFor(v: word.Value): u8 {
    if word.IsInt32(v) {
        return CellInt32
    }
    if word.IsDouble(v) {
        return CellDouble
    }
    return if word.IsObject(v) { CellRef32 } else { CellAny }
}

/// Returns the least cell type above both `a` and `b` in E5's lattice: Int32 and Double meet at Double; Ref32 meets
/// either number type at Any.
export JoinCell(a: u8, b: u8): u8 {
    if a == b {
        return a
    }
    if (a == CellInt32 && b == CellDouble) || (a == CellDouble && b == CellInt32) {
        return CellDouble
    }
    return CellAny
}

/// Returns the cell type a store must have to hold a value of cell type `c` (E5's join). An object with no store yet
/// has no kind fact to keep, so its first value picks the cell type (an empty array can become PackedRef32, which no
/// widening reaches); a store that exists, drained or not, only widens (narrowing happens during collection).
JoinStore(sv: &StoreView, c: u8): u8 {
    return if sv.idx == 0 { c } else { JoinCell(CellOf(sv.kind), c) }
}

/// Returns the capacity a store grows to when it must hold `needed` slots: half again (`tuning.ElementsGrowthShift`),
/// at least `tuning.ElementsMinGrowCap`, at most the largest store capacity, so appends are amortized O(1).
GrowCap(needed: u32): u32 {
    n := u64(needed) +% (u64(needed) >> tuning.ElementsGrowthShift)
    if n < u64(tuning.ElementsMinGrowCap) {
        return tuning.ElementsMinGrowCap
    }
    return if n > u64(tuning.ElementsMaxStoreCapacity) { tuning.ElementsMaxStoreCapacity } else { Trunc[u32](n) }
}

/// Returns true when storing element `index` into lattice store `sv` sends it to a Dictionary store (E9): the index is
/// past the largest capacity, or more than `tuning.ElementsSparseGap` slots past the capacity with the result under a
/// quarter dense.
GoesSparse(sv: &StoreView, index: u32): bool {
    if index >= tuning.ElementsMaxStoreCapacity {
        return true
    }
    past := u64(index) -% u64(sv.cap)
    dense_enough := tuning.ElementsSparseDensityDen *% (u64(sv.len) +% 1) >= u64(index) +% 1
    return index > sv.cap && past > tuning.ElementsSparseGap && !dense_enough
}

/// Returns true when holey store `sv`, which must grow to hold element `index`, would be under
/// `1 / tuning.ElementsSparseDensityDen` dense with it (E9). A table keyed by ever-increasing ids whose old
/// entries are deleted (an app's pending-request map) never jumps past `tuning.ElementsSparseGap`, so without this it
/// keeps every past id as a hole: its store, and every scan the collector makes of it, grow with the ids ever issued
/// rather than the entries live. Stores up to `tuning.ElementsSparseGap` slots never move. O(length), paid only when
/// the store must grow anyway, which copies as much.
SparseOnGrowth(h: &ObjectHeap, sv: &StoreView, index: u32): bool {
    if !IsHoley(sv.kind) || u64(sv.start) +% u64(index) < u64(sv.cap) || u64(index) <= tuning.ElementsSparseGap {
        return false
    }
    var live: u64 = 0
    var i: u32 = 0
    for i < sv.len {
        if v := ReadSlot(h, sv, SlotOf(sv, i)) {
            _ = v
            live = live +% 1
        }
        i = i +% 1
    }
    return tuning.ElementsSparseDensityDen *% (live +% 1) < u64(index) +% 1
}

/// Returns true when shape flags `flags` make every element non-configurable (S10: sealed or frozen).
ElementsSealed(flags: u16): bool {
    return (shape.EffectiveAttrs(flags, shape.AttrDefaultData) & shape.AttrConfigurable) == 0
}

/// Returns element `index` of the store `sv` reads, or none for a hole or an absent element: one slot read for a
/// lattice kind, one probe sequence for a Dictionary store, no allocation.
ElementIn(h: &ObjectHeap, sv: &StoreView, index: u32): ?Property {
    if IsLatticeKind(sv.kind) {
        if index >= sv.len {
            return none
        }
        v := ReadSlot(&*h, sv, SlotOf(sv, index)) else {
            return none
        }
        return some(Property(value: v, attrs: shape.AttrDefaultData))
    }
    if sv.kind == KindDictionary {
        return DictFind(&*h, sv, index)
    }
    return none
}

/// Reads object `obj`'s own element `index`, reusing the store header reader on lattice stores so only two
/// `ReadCell` calls (`obj` and its store) happen instead of three; none for a hole or absent element.
ReadOwnElementAt(h: &ObjectHeap, obj: u32, index: u32): ?Property {
    oh := h.ReadCell(obj, cage.ObjectHeaderBytes)
    kind := oh.U8(cage.OffAux8) & cage.KindMask
    idx := oh.U32(cage.OffElements)
    if idx == 0 {
        return none
    }
    if kind == KindDictionary {
        t := ViewTable(h, idx)
        sv := DictStoreView(&t)
        return DictFind(&*h, &sv, index)
    }
    if !IsLatticeKind(kind) {
        return none
    }
    sh := h.ReadCell(idx, StoreHeaderBytes)
    sv := LatticeView(&sh, idx, kind)
    if index >= sv.len {
        return none
    }
    sr := sh.Resize(sv.size) else {
        return none
    }
    v := ReadStoreSlot(&sr, &sv, SlotOf(&sv, index)) else {
        return none
    }
    return some(Property(value: v, attrs: shape.AttrDefaultData))
}

/// Returns object `obj`'s own element `index`, or none for a hole or an absent element (E8: the caller looks up the
/// prototype chain, or reads `undefined` while the no-elements protector holds). No allocation; one header read and
/// one slot read for a lattice kind, one probe sequence for a Dictionary store.
export GetElement(h: &ObjectHeap, obj: u32, index: u32): ?word.Value {
    p := ReadOwnElementAt(&*h, obj, index) else {
        return none
    }
    return some(p.value)
}

/// Returns object `obj`'s own element `index` with its attributes as the object's shape flags `flags` give them (S10:
/// a sealed or frozen object's elements are non-configurable, a frozen one's data elements non-writable; a lattice
/// element's stored attributes are the defaults, E9). The storage half of OrdinaryGetOwnProperty for an element.
export GetOwnElement(h: &ObjectHeap, obj: u32, index: u32, flags: u16): ?Property {
    p := ReadOwnElementAt(&*h, obj, index) else {
        return none
    }
    return some(Property(value: p.value, attrs: shape.EffectiveAttrs(flags, p.attrs)))
}

/// Stores `v` as object `obj`'s element `index` with default attributes for a new element, keeping an existing
/// Dictionary entry's attributes (the storage half of [[Set]] and of CreateDataProperty; the caller has checked
/// writability, extensibility and the shape's integrity flags, S10). Widens the store along E5's lattice, grows it,
/// or sends it to a Dictionary store (E9). May allocate, so a safepoint (E7).
/// OCT: allocates and installs any widening in one call; callers holding raw values across a safepoint drive `SetElementInPlace`,
/// steps with them rooted (runtime/grow.mk), and the builtins' callers move to it next
export SetElement(h: mut ObjectHeap, obj: u32, index: u32, v: word.Value): vm.Error!void {
    _ = try StoreElementIn(h, obj, index, v, false)
}

/// The lattice store a store of an element must move to first: kind `kind` with `cap` slots, keeping the
/// object's first `keep` elements.
export struct Growth {
    export kind: u8
    export cap: u32
    export keep: u32
}

/// Plans a contiguous fill that starts within the current window or at its
/// end. Preserve all prior elements, including holes, across growth because
/// termination can leave an unmodified suffix. A gap needs sparse placement.
export PlanFill(sv: &StoreView, start: u32, end: u32, v: word.Value): ?Growth {
    if !IsLatticeKind(sv.kind) || start > sv.len || start >= end || end > tuning.ElementsMaxStoreCapacity ||
        sv.start > sv.cap || sv.len > sv.cap -% sv.start || word.IsSentinel(v) || word.IsInternalSpecial(v) {
        return none
    }
    kind := KindOf(JoinStore(sv, CellFor(v)), IsHoley(sv.kind))
    cap := if end <= sv.cap { sv.cap } else if end < tuning.ElementsMinGrowCap { tuning.ElementsMinGrowCap } else { end }
    return some(Growth(kind: kind, cap: cap, keep: sv.len))
}

/// First phase of `SetElement`: stores `v` as element `index` of `obj` and returns none when the store has room (a
/// kind change that keeps its layout included), else returns the lattice store it must move to, with nothing
/// changed. A Dictionary store's put and the move to one stay one step (an internal multi-allocation, stopped).
export SetElementInPlace(h: mut ObjectHeap, obj: u32, index: u32, v: word.Value): vm.Error!?Growth {
    return try StoreElementIn(h, obj, index, v, true)
}

// The body of SetElement and SetElementInPlace: with `in_place`, a widening that reallocates is returned as the Growth
// it needs, with nothing changed; without it, Widen makes it here (none is returned then).
StoreElementIn(h: mut ObjectHeap, obj: u32, index: u32, v: word.Value, in_place: bool): vm.Error!?Growth {
    if word.IsSentinel(v) || word.IsInternalSpecial(v) {
        // V7: no sentinel or internal special reaches an element.
        fail vm.RangeError
    }
    v_r := PushWordRoot(h.root_scope, v)
    defer v_r.Pop()
    var sv := ReadStore(&*h, obj)
    if sv.kind == KindDictionary {
        try DictPut(h, obj, &sv, index, v_r.Get(), shape.AttrDefaultData, true)
        return none
    }
    if !IsLatticeKind(sv.kind) {
        fail vm.RangeError
    }
    if index >= sv.len && (GoesSparse(&sv, index) || SparseOnGrowth(&*h, &sv, index)) {
        dv := try ToDictionary(h, obj, &sv)
        try DictPut(h, obj, &dv, index, v_r.Get(), shape.AttrDefaultData, false)
        return none
    }
    // E5: the least kind above the store's and the value's; a store past the length leaves holes before `index`.
    c := JoinStore(&sv, CellFor(v_r.Get()))
    want := KindOf(c, IsHoley(sv.kind) || index > sv.len)
    fits := u64(sv.start) +% u64(index) < u64(sv.cap)
    if want != sv.kind || !fits {
        cap := if fits { sv.cap } else { GrowCap(index +% 1) }
        if in_place && (cap != sv.cap || (sv.idx != 0 && LayoutOfKind(want) != LayoutOfKind(sv.kind))) {
            // Widen would reallocate (E1, E11): the caller's allocation.
            return some(Growth(kind: want, cap: cap, keep: sv.len))
        }
        sv = try Widen(h, obj, &sv, want, cap)
    }
    if !WriteSlot(h, &sv, SlotOf(&sv, index), v_r.Get(), false) {
        fail vm.RangeError
    }
    if index >= sv.len && !SetStoreLength(&*h, mut sv, index +% 1) {
        fail vm.RangeError
    }
    return none
}

/// Allocation step of a store that must grow: allocates the lattice store `g` names with no raw word live.
/// InstallGrowth must follow before the next safepoint, since the kept window's slots are written there (AL7).
export AllocGrowth(h: mut ObjectHeap, g: &Growth): vm.Error!StoreView {
    return try NewLatticeStore(h, g.kind, g.cap, g.keep, 0)
}

/// Installation step: copies the first `keep` elements of object `obj`, read again from its rooted place,
/// into `dst` (AllocGrowth's) and points `obj` at it (Reallocate's second half, E1).
export InstallGrowth(h: mut ObjectHeap, obj: u32, dst: &StoreView, keep: u32): vm.Error!void {
    try InstallCopy(h, obj, obj, dst, keep)
}

/// Copy the first `keep` elements into a fresh, compatible store. Resolve
/// both objects after allocation and publish only the initialized store.
export InstallCopy(h: mut ObjectHeap, src: u32, target: u32, dst: &StoreView, keep: u32): vm.Error!void {
    sv := ReadStore(&*h, src)
    if keep > sv.len || keep > dst.len {
        fail vm.RangeError
    }
    try CopyElementsAt(h, &sv, dst, keep, 0)
    if !InstallStore(h, target, dst) {
        fail vm.RangeError
    }
}

/// Moves object `obj`'s store to kind `k`, at least as wide as its own, with capacity `cap` (E1, E5). A packed kind
/// becoming holey with the same store layout, or any kind change of an object with no store and no capacity asked,
/// changes only the kind byte; every other widening reallocates and swaps one reference, compacting `start` to 0
/// (E11). O(length), and a safepoint when it allocates (E7).
export Widen(h: mut ObjectHeap, obj: u32, sv: &StoreView, k: u8, cap: u32): vm.Error!StoreView {
    if cap == sv.cap && (sv.idx == 0 || LayoutOfKind(k) == LayoutOfKind(sv.kind)) {
        if !h.SetKind(obj, k) {
            fail vm.RangeError
        }
        var same := *sv
        same.kind = k
        return same
    }
    return try Reallocate(h, obj, sv, k, cap, sv.len)
}

/// Defines object `obj`'s element `index` as `v` with attributes `attrs` (the storage half of OrdinaryDefineOwnProperty
/// for an element). Non-default attributes send the store to a Dictionary store (E9).
export DefineElement(h: mut ObjectHeap, obj: u32, index: u32, v: word.Value, attrs: u8): vm.Error!void {
    var sv := ReadStore(&*h, obj)
    if attrs == shape.AttrDefaultData && sv.kind != KindDictionary {
        try SetElement(h, obj, index, v)
        return
    }
    if word.IsSentinel(v) || word.IsInternalSpecial(v) {
        fail vm.RangeError
    }
    v_r := PushWordRoot(h.root_scope, v)
    defer v_r.Pop()
    if IsLatticeKind(sv.kind) {
        sv = try ToDictionary(h, obj, &sv)
    } else if sv.kind != KindDictionary {
        fail vm.RangeError
    }
    try DictPut(h, obj, &sv, index, v_r.Get(), attrs, false)
}

/// Deletes object `obj`'s element `index`, its attributes read under the object's shape flags `flags` (S10): the
/// storage half of OrdinaryDelete (ECMA-262 10.1.10.1, esid sec-ordinarydelete). A lattice element becomes a hole,
/// widening a packed kind to holey (E5, E8); a Dictionary entry is removed. Returns false only for a non-configurable
/// element.
export DeleteElement(h: mut ObjectHeap, obj: u32, index: u32, flags: u16): vm.Error!bool {
    var sv := ReadStore(&*h, obj)
    if sv.kind == KindDictionary {
        return try DictDelete(h, obj, &sv, index, flags)
    }
    // 1. Let desc be O.[[GetOwnProperty]](P). 2. If desc is undefined, return true.
    if !IsLatticeKind(sv.kind) || index >= sv.len || ReadSlot(&*h, &sv, SlotOf(&sv, index)).IsNone() {
        return true
    }
    // 3. If desc.[[Configurable]] is true: a lattice element's is, unless the object is sealed or frozen (S10).
    if ElementsSealed(flags) {
        // 4. Return false.
        return false
    }
    // 3.a. Remove the own property: a hole, in a holey kind.
    if !IsHoley(sv.kind) {
        sv = try Widen(h, obj, &sv, sv.kind | 1, sv.cap)
    }
    if !WriteHole(h, &sv, SlotOf(&sv, index)) {
        fail vm.RangeError
    }
    // 3.b. Return true.
    return true
}

/// Appends object `obj`'s own element indexes in ascending order to `out` (the integer keys of
/// OrdinaryOwnPropertyKeys, ECMA-262 10.1.11.1, esid sec-ordinaryownpropertykeys, step 2). A Dictionary store's
/// indexes are sorted, since its insertion order is not the ascending order the specification asks for.
export ElementIndexes(h: &ObjectHeap, obj: u32, out: mut List[u32]): OutOfMemory!void {
    sv := ReadStore(&*h, obj)
    if sv.kind == KindDictionary {
        from := out.Len()
        try DictIndexes(&*h, &sv, mut *out)
        to := out.Len()
        (mut out.ItemsMut()[from..to]).Sort(LessIndex)
        return
    }
    if !IsLatticeKind(sv.kind) {
        return
    }
    var i: u32 = 0
    for i < sv.len {
        if ReadSlot(&*h, &sv, SlotOf(&sv, i)).IsSome() {
            try out.Push(i)
        }
        i = i +% 1
    }
}

LessIndex(a: &u32, b: &u32): bool {
    return *a < *b
}
