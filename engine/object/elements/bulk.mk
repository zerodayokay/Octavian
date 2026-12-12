// Why: Filling an array with one value need not repeat the cell check per element.
// What: Writes of repeated slots, hole initialization and dense array copies.
// How: Keep live writes on the scalar path during marking. Finish nursery cards
// and evacuation records before publishing any new array storage.

import oct_heap.barrier
import oct_heap.word

const PresenceBits: u32 = 32
const AllPresent: u32 = 0xFFFF_FFFF

// Preserve the bits outside the range on the first and last partial word.
MarkPresent(h: &ObjectHeap, sv: &StoreView, first: u32, end: u32): bool {
    var start := first
    for start < end && start % PresenceBits != 0 {
        if !SetPresence(h, sv, start, true) { return false }
        start += 1
    }
    count := (end - start) / PresenceBits
    if count > 0 {
        off := BitmapWordOffset(sv.cap, start)
        if !h.bt.FillRaw32Slots(h.c, sv.idx, sv.size, off, count, AllPresent) { return false }
        start += count * PresenceBits
    }
    for i in start..end {
        if !SetPresence(h, sv, i, true) { return false }
    }
    return true
}

// A store outside the nursery can receive new young references even
// while marking is idle. FinishRange handles these and evacuation slots.
FinishSlots(h: mut ObjectHeap, sv: &StoreView, off: u64, count: u32): bool {
    return barrier.FinishRange(h.c, mut *h.bt, mut *h.bctx, mut *h.agent_cx,
        sv.idx, sv.size, off, u64(count), CellOf(sv.kind) == CellRef32)
}

/// Fill the physical slots [first, end) with a value accepted by PlanFill.
/// A range can extend the logical window but must fit the current capacity.
export FillSlots(h: mut ObjectHeap, sv: &StoreView, first: u32, end: u32, v: word.Value): bool {
    if end > sv.cap || first > end || !IsLatticeKind(sv.kind) { return false }
    if first == end { return true }
    c := CellOf(sv.kind)
    count := end - first
    off := SlotOffset(c, first)
    if c == CellInt32 {
        if !h.bt.FillRaw32Slots(h.c, sv.idx, sv.size, off, count, Trunc[u32](v)) { return false }
        return sv.kind != KindHoleyInt32 || MarkPresent(&*h, sv, first, end)
    }
    if c == CellDouble {
        return h.bt.FillRawSlots(h.c, sv.idx, sv.size, off, count, DoubleBits(v))
    }
    if h.agent_cx.barrier_state == barrier.BarrierStateIdle && (h.agent_cx.stress & barrier.StressBarrierSlow) == 0 {
        filled := if c == CellAny {
            h.bt.FillRawSlots(h.c, sv.idx, sv.size, off, count, v)
        } else {
            h.bt.FillRaw32Slots(h.c, sv.idx, sv.size, off, count, word.RefIndex(v))
        }
        return filled && FinishSlots(h, sv, off, count)
    }
    for i in first..end {
        if !WriteSlot(h, sv, i, v, false) { return false }
    }
    return true
}

/// Copy a range already checked to contain only live slots into an unpublished,
/// packed store. A holey source uses the same payload layout as a packed one.
/// The returned false leaves the caller on the ordinary element copy path.
export CopyDenseRange(h: mut ObjectHeap, src: &StoreView, dst: &StoreView, first: u32, end: u32): bool {
    if first >= end || end > src.len || end > dst.cap || src.start > src.cap ||
        src.len > src.cap -% src.start || dst.start != 0 || src.idx == dst.idx ||
        !IsLatticeKind(src.kind) || !IsLatticeKind(dst.kind) || IsHoley(dst.kind) {
        return false
    }
    c := CellOf(src.kind)
    if c != CellOf(dst.kind) || (h.agent_cx.stress & barrier.StressBarrierSlow) != 0 {
        return false
    }
    off := SlotOffset(c, SlotOf(src, first))
    count := SlotWidth(c) *% u64(end - first)
    bytes := h.bt.CellBytes(h.c, src.idx, src.size, off, count) else { return false }
    at := SlotOffset(c, first)
    if !h.bt.CellWriteBytes(h.c, dst.idx, dst.size, at, bytes) { return false }
    return (c != CellAny && c != CellRef32) || FinishSlots(h, dst, at, end - first)
}

// A two KiB scratch window confines initialization to the current stack
// frame. Each output word is initialized once, before the store is linked.
const ExpandBatch: int = 256

// Convert Int32 slots to doubles or narrower element kinds to tagged words.
// A hole in an Int32 bitmap or a compressed reference uses a different
// sentinel at the new width. A NaN payload must never turn into a hole.
ExpandSlots(h: mut ObjectHeap, src: &StoreView, dst: &StoreView, n: u32, at: u32): bool {
    from := CellOf(src.kind)
    to := CellOf(dst.kind)
    if int(n) < ExpandBatch || n > src.len || at > dst.len || n > dst.len -% at ||
        !IsLatticeKind(src.kind) || !IsLatticeKind(dst.kind) || from == to || src.idx == dst.idx ||
        (to != CellAny && !(to == CellDouble && from == CellInt32)) ||
        (h.agent_cx.stress & barrier.StressBarrierSlow) != 0 {
        return false
    }
    reader := h.bt.ReadCell(h.c, src.idx, src.size) else { return false }
    var buf: [ExpandBatch]u64 = [0; ExpandBatch]
    var start: u32 = 0
    for start < n {
        left := n - start
        count := if int(left) > ExpandBatch { ExpandBatch } else { int(left) }
        for j in 0..count {
            slot := SlotOf(src, start +% Trunc[u32](j))
            if v := ReadStoreSlot(&reader, src, slot) {
                buf[j] = if to == CellDouble { DoubleBits(v) } else { v }
            } else {
                buf[j] = if to == CellDouble { HoleNaN } else { word.Hole }
            }
        }
        off := SlotOffset(to, SlotOf(dst, at +% start))
        if !h.bt.CellInitWords(h.c, dst.idx, dst.size, off, buf[..count]) { return false }
        start += Trunc[u32](count)
    }
    return to == CellDouble || FinishSlots(h, dst, SlotOffset(to, SlotOf(dst, at)), n)
}

/// Initialize all the slots of a new arguments store from a checked list
/// of visible JS values. The caller publishes the store after this returns.
export InitPackedValues(h: mut ObjectHeap, dst: &StoreView, values: []word.Value): bool {
    if dst.kind != KindPackedAny || dst.start != 0 || dst.len > dst.cap || values.Len() != int(dst.len) ||
        (h.agent_cx.stress & barrier.StressBarrierSlow) != 0 {
        return false
    }
    return h.bt.CellInitWords(h.c, dst.idx, dst.size, StoreHeaderBytes, values) &&
        FinishSlots(h, dst, StoreHeaderBytes, dst.len)
}
