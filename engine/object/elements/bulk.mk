// Why: Filling an array with one value need not repeat the cell check per element.
// What: Writes of repeated slots, hole initialization and dense array copies.
// How: Keep live writes on the scalar path during marking. Finish nursery cards
// and evacuation records before publishing any new array storage.

import oct_heap.barrier
import oct_heap.cage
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
        if !filled || !word.IsReference(v) { return filled }
        return barrier.FinishFill(h.c, mut *h.bt, mut *h.bctx, mut *h.agent_cx,
            sv.idx, sv.size, off, u64(count), c == CellRef32)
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
    return CopyPayload(h, src, dst, first, first, end - first)
}

// Same-width slots use identical encodings in packed and holey stores.
// Callers prove the destination does not require a presence bitmap and
// that any holes are permitted. The new store is still unpublished.
CopyPayload(h: mut ObjectHeap, src: &StoreView, dst: &StoreView, first: u32, at: u32, n: u32): bool {
    c := CellOf(src.kind)
    if n == 0 || src.idx == 0 || src.idx == dst.idx || !IsLatticeKind(src.kind) || !IsLatticeKind(dst.kind) ||
        c != CellOf(dst.kind) || dst.kind == KindHoleyInt32 || (h.agent_cx.stress & barrier.StressBarrierSlow) != 0 ||
        first > src.len || n > src.len -% first || src.start > src.cap || src.len > src.cap -% src.start ||
        dst.start > dst.cap || at > dst.cap -% dst.start || n > dst.cap -% dst.start -% at {
        return false
    }
    off := SlotOffset(c, SlotOf(src, first))
    count := SlotWidth(c) *% u64(n)
    bytes := h.bt.CellBytes(h.c, src.idx, src.size, off, count) else { return false }
    target := SlotOffset(c, SlotOf(dst, at))
    if !h.bt.CellWriteBytes(h.c, dst.idx, dst.size, target, bytes) { return false }
    return (c != CellAny && c != CellRef32) || FinishSlots(h, dst, target, n)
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
    if int(n) < ExpandBatch || n > src.len || src.start > src.cap || src.len > src.cap -% src.start ||
        dst.start > dst.cap || dst.len > dst.cap -% dst.start || at > dst.len || n > dst.len -% at ||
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
        if from == CellRef32 {
            base := SlotOffset(from, SlotOf(src, start))
            for j in 0..count {
                idx := reader.U32(base +% Cast[u64](j) *% SlotWidth(CellRef32))
                buf[j] = if idx == 0 { word.Hole } else { word.EncodeObjectUnchecked(idx) }
            }
        } else {
            for j in 0..count {
                slot := SlotOf(src, start +% Trunc[u32](j))
                if v := ReadStoreSlot(&reader, src, slot) {
                    buf[j] = if to == CellDouble { DoubleBits(v) } else { v }
                } else {
                    buf[j] = if to == CellDouble { HoleNaN } else { word.Hole }
                }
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

/// Copy a range of value slots into the same offsets of a fresh,
/// unpublished store. Record nursery and evacuation edges before
/// the owner links the store, just as InitValue does for one slot.
export ObjectHeap.InitValueCopy(
    mut self, src: u32, src_size: u64, dst: u32, dst_size: u64, off: u64, count: u32,
): bool {
    width := SlotWidth(CellAny)
    if off < cage.ObjectHeaderBytes || off % width != 0 || off > src_size || off > dst_size ||
        u64(count) > (src_size - off) / width || u64(count) > (dst_size - off) / width {
        return false
    }
    if count == 0 { return true }
    if src == dst || (self.agent_cx.stress & barrier.StressBarrierSlow) != 0 {
        for i in 0..count {
            pos := off +% u64(i) *% width
            v := self.LoadValue(src, src_size, pos)
            if !self.InitValue(dst, dst_size, pos, v) { return false }
        }
        return true
    }
    bytes := self.bt.CellBytes(self.c, src, src_size, off, u64(count) * width) else { return false }
    if !self.bt.CellWriteBytes(self.c, dst, dst_size, off, bytes) { return false }
    return barrier.FinishRange(self.c, mut *self.bt, mut *self.bctx, mut *self.agent_cx,
        dst, dst_size, off, u64(count), false)
}
