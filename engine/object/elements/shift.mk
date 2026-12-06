// Why: Array.prototype.shift and unshift on plain lattice arrays should avoid O(n) element copies whenever front room is available.
// What: ShiftResult, ShiftElements, and UnshiftElements.
// How: maintains a sliding window [start, start + len) inside lattice stores, advancing start on shift with hole-clearing and using leading slack before reallocating on unshift.

import oct_heap.word
import oct_platform.vm
import tuning

/// What a `shift` fast path removed (E11): the first element, or none for a hole or an empty store.
export struct ShiftResult {
    /// The first element, or none for a hole or an empty store.
    export value: ?word.Value
}

/// `Array.prototype.shift`'s O(1) store step, for a lattice store with no other observer of
/// the move (the caller has checked: a plain array, the fast path's protectors intact). Reads slot `start`, writes the
/// kind's hole there through the barrier, increments `start` and decrements the length; the cell keeps its size
/// and the slots before `start` hold holes, so the tracer reads valid words. None for a store that is
/// not a lattice kind (the caller takes the generic path). The caller updates the array's `length`.
export ShiftElements(h: mut ObjectHeap, obj: u32): vm.Error!?ShiftResult {
    var sv := ReadStore(&*h, obj)
    if !IsLatticeKind(sv.kind) {
        return none
    }
    if sv.len == 0 {
        return some(ShiftResult(value: none))
    }
    s := SlotOf(&sv, 0)
    if fv := ReadSlot(&*h, &sv, s) {
        fv_r := PushWordRoot(h.root_scope, fv)
        defer fv_r.Pop()
        if !WriteHole(h, &sv, s) || !SetStoreWindow(&*h, mut sv, sv.start +% 1, sv.len -% 1) {
            fail vm.RangeError
        }
        return some(ShiftResult(value: some(fv_r.Get())))
    }
    if !WriteHole(h, &sv, s) || !SetStoreWindow(&*h, mut sv, sv.start +% 1, sv.len -% 1) {
        fail vm.RangeError
    }
    return some(ShiftResult(value: none))
}

/// `Array.prototype.unshift`'s store step for `values` (E11): widens the store to hold them (E5), then writes them in
/// order into the slots before `start` when there are enough, decreasing `start`; otherwise it reallocates with room
/// at the front, so a run of unshifts is amortized O(1) too. Returns the slots written (the elements copied by a
/// reallocation and the values), or none for a store that is not a lattice kind. The caller updates the array's
/// `length`. May allocate, so a safepoint (E7).
export UnshiftElements(h: mut ObjectHeap, obj: u32, values: []word.Value): vm.Error!?u32 {
    var sv := ReadStore(&*h, obj)
    if !IsLatticeKind(sv.kind) {
        return none
    }
    m := Trunc[u32](values.Len())
    if m == 0 {
        return some(0)
    }
    if u64(sv.len) +% u64(m) > u64(tuning.ElementsMaxStoreCapacity) {
        fail vm.RangeError
    }
    var c := if sv.idx == 0 { CellFor(values[0]) } else { CellOf(sv.kind) }
    for v in values {
        if word.IsSentinel(v) || word.IsInternalSpecial(v) {
            fail vm.RangeError
        }
        c = JoinCell(c, CellFor(v))
    }
    want := KindOf(c, IsHoley(sv.kind))
    var moved: u32 = 0
    // In place when the front room holds them and the kind keeps its store: `want` keeps the store's holey bit, so an
    // equal layout is the same kind.
    in_place := sv.start >= m && want == sv.kind
    if in_place {
        if !SetStoreWindow(&*h, mut sv, sv.start -% m, sv.len +% m) {
            fail vm.RangeError
        }
    } else {
        // Not enough room at the front, or a wider kind: reallocate with a gap of half the new length (E11), less
        // when the largest capacity leaves no room for it.
        total := sv.len +% m
        cap := GrowCap(total +% (total >> 1))
        half := total >> 1
        gap := if half < cap -% total { half } else { cap -% total }
        dst := try NewLatticeStore(h, want, cap, total, gap)
        try CopyElementsAt(h, &sv, &dst, sv.len, m)
        moved = sv.len
        if !InstallStore(h, obj, &dst) {
            fail vm.RangeError
        }
        sv = dst
    }
    var i: u32 = 0
    for v in values {
        if !WriteSlot(h, &sv, SlotOf(&sv, i), v, !in_place) {
            fail vm.RangeError
        }
        i = i +% 1
    }
    return some(moved +% m)
}
