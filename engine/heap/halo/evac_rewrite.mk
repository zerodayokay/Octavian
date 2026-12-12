// Why: evacuating old-space blocks must update every root, copied cell, and old holder to point at the moved copies before the evacuated blocks are freed.
// What: internal slice rewrite helpers (FixCell, RewriteAll, WalkOldCells, WalkBlock, RewriteBySlots, FixSlot) and field-section classification.
// How: updates the VM stack, pending slot, root source, private large cells, walk-ID table, and old-space holders using either recorded evacuation slots in budgeted cycles or a full old-cell walk when unbudgeted.

import barrier
import cage
import cx
import std.math
import trusted
import word

// Evacuation slice reference rewriting: every reference to a cell in the slice's blocks becomes a
// reference to its copy, read through the forwarding word (O6), before the blocks are freed. The holders, complete:
// the copies themselves (which, in a budgeted cycle, also record their slots into the candidates left, OS9), the
// roots (RT1's full scope: the VM stack in place, `cx.pending`, the source's words), the source's rewrite hook for
// the indexes it keeps outside traced fields (RT1), and the old cells: in a budgeted cycle through the slot records
// (halo's, which keep only the entries still naming a candidate, and the barrier's), each checked first (OS10: the
// holder must still be a cell and the slot one of its traced fields holding a reference into the slice's blocks, else
// the entry is stale); for `evacuate-all` and OS11 by a walk of every cell of the agent's old blocks and large cells.
// The nursery and the remembered set are empty during a slice (slice.mk's step 1), so neither holds a reference.

/// A field's kind at a byte offset.
const SlotNone: u8 = 0
const SlotValue: u8 = 1
const SlotRef32: u8 = 2

/// Where cell `t` lives after the slice: its copy when `t` is in the slice's blocks and moved (O6), else `t`.
/// `unforwarded` counts a cell of the slice's blocks that did not move, which a live holder never names.
view struct Forwarder {
    c: &cage.Cage
    bt: &trusted.BlockTable
    from: []u64
    rewritten: u64
    unforwarded: u32
}

Forwarder.Resolve(mut self, t: u32, live_holder: bool): u32 {
    if !InBits(self.from, t) {
        return t
    }
    if (self.bt.CellLoadGc(self.c, t, cage.CellHeaderBytes) & cage.GcForwarded) == 0 {
        // A dead holder may still name a dead cell of the block (the sweep clears its start bit); a live one may not.
        if live_holder {
            self.unforwarded = self.unforwarded +% 1
        }
        return t
    }
    self.rewritten = self.rewritten +% 1
    return self.bt.CellLoadShapeId(self.c, t, cage.CellHeaderBytes)
}

/// One holder cell's traced fields, each reference into the slice's blocks rewritten; with `slots`'s records on, a
/// copy also records each slot that refers into a candidate left (OS9).
view struct HolderFixer {
    fw: mut Forwarder
    slots: mut EvacSlots
    holder: u32
    bytes: u64
    live: bool
    record: bool
}

impl FieldVisitor for HolderFixer {
    ValueField(mut self, off: u64) {
        w := self.fw.bt.CellLoadValue(self.fw.c, self.holder, self.bytes, off)
        if !word.IsReference(w) {
            return
        }
        t := word.RefIndex(w)
        nt := self.fw.Resolve(t, self.live)
        if nt != t {
            _ = self.fw.bt.CellStoreValue(self.fw.c, self.holder, self.bytes, off, WithIndex(w, nt))
        } else if self.record {
            self.slots.NoteIfCandidate(self.fw.bt, self.holder, off, t)
        }
    }

    Ref32Field(mut self, off: u64) {
        t := self.fw.bt.CellLoadRef32(self.fw.c, self.holder, self.bytes, off)
        if t == 0 {
            return
        }
        nt := self.fw.Resolve(t, self.live)
        if nt != t {
            _ = self.fw.bt.CellStoreRef32(self.fw.c, self.holder, self.bytes, off, nt)
        } else if self.record {
            self.slots.NoteIfCandidate(self.fw.bt, self.holder, off, t)
        }
    }
}

/// Rewrites every traced field of cell `idx`; false when it cannot be sized.
FixCell(fw: mut Forwarder, slots: mut EvacSlots, layouts: Layouts, idx: u32, record: bool): bool {
    hdr := fw.bt.ReadCell(fw.c, idx, cage.CellHeaderBytes) else {
        return false
    }
    plan := layouts.Plan(&hdr, idx, OldLimit(fw.bt, idx)) else {
        return false
    }
    live := fw.bt.HasMarkBit(idx)
    var hf := HolderFixer(fw: mut *fw, slots: mut *slots, holder: idx, bytes: plan.bytes, live: live, record: record)
    plan.Fields(0, 0xFFFF_FFFF_FFFF_FFFF, mut hf)
    if live && (plan.instance_type == WeakMapType || plan.instance_type == WeakSetType || plan.instance_type == FinalizationRegistryType) {
        tbl := fw.bt.CellLoadRef32(fw.c, idx, plan.bytes, cage.OffElements)
        if tbl != 0 && !InBits(fw.from, tbl) {
            _ = fw.bt.CellStoreRef32(fw.c, tbl, StoreHeaderBytes, OffTableOwner, idx)
        }
    }
    return true
}

// The roots' visitor (RT1): each reference into the slice's blocks becomes its copy's, tag kept (CT3.5).
impl RootWords for Forwarder {
    Word(mut self, kind: RootKind, w: word.Value): word.Value {
        _ = kind
        if !word.IsReference(w) {
            return w
        }
        t := word.RefIndex(w)
        nt := self.Resolve(t, true)
        return if nt == t { w } else { WithIndex(w, nt) }
    }
}

/// Step 4 of a slice (slice.mk): the copies, the roots, the source's hook, the private large cells, then the old cells
/// by records or by walk. False when the VM stack could not be walked to its end.
RewriteAll[S: RootSource](p: mut NurseryParts, r: mut NurseryRoots[S]): bool {
    var fw := Forwarder(c: p.c, bt: &*p.bt, from: p.cycle.ev.from.Items(), rewritten: 0, unforwarded: 0)
    walk := p.cycle.ev.walk
    if !walk {
        // The copies: a walk reaches them in their new blocks, records do not.
        for m in p.cycle.ev.moves.Items() {
            _ = FixCell(mut fw, mut p.cycle.ev.slots, p.layouts, Trunc[u32](m), true)
        }
    }
    var walked := true
    _ = ScanVmStack(&*p.agent_cx, mut *r.vs, r.code_table, mut fw) else {
        // A broken VM stack was not walked to its end: some roots may keep old indexes, so the next
        // safepoint ends the agent (G1); nothing panics.
        p.agent_cx.flags = p.agent_cx.flags | cx.FlagIntegrity
        walked = false
    }
    _ = ScanPending(mut *p.agent_cx, mut fw)
    _ = ScanSource(mut *r.source, ScanScope.Evacuation, mut fw)
    hook := Forwarding.Of(p.c, &*p.bt)
    r.source.RewriteIndexes(&hook)
    p.cycle.walk_ids.RewriteEvacuated(&hook, p.cycle.ev.from.Items())
    // OCT: private large cells are rewritten as roots by every slice because `evacuate-all`'s old-block walk
    // (`WalkOldCells`) skips large blocks; rewriting them here keeps moved targets from becoming stale.
    for rec in p.large.active.Items() {
        if !rec.is_public {
            _ = FixCell(mut fw, mut p.cycle.ev.slots, p.layouts, rec.cage_idx, false)
        }
    }
    if walk {
        WalkOldCells(mut fw, mut p.cycle.ev.slots, p.layouts, p.cycle.owner)
    } else {
        RewriteBySlots(mut fw, mut p.cycle.ev.slots, p.layouts, &*p.bctx)
    }
    p.cycle.ev.ev_stats.rewritten = p.cycle.ev.ev_stats.rewritten +% fw.rewritten
    p.cycle.ev.ev_stats.unforwarded = p.cycle.ev.ev_stats.unforwarded +% fw.unforwarded
    for j in 0..p.cycle.weak.pending_cleanups.Len() {
        fr_idx := p.cycle.weak.pending_cleanups.Items()[j]
        nfr := fw.Resolve(fr_idx, true)
        if nfr != fr_idx {
            p.cycle.weak.pending_cleanups.ItemsMut()[j] = nfr
        }
    }
    if fw.unforwarded != 0 {
        // A live cell named a cell of an evacuated block that did not move: the heap is corrupt (G1).
        p.agent_cx.flags = p.agent_cx.flags | cx.FlagIntegrity
    }
    return walked
}

/// `evacuate-all` and OS11: every cell with a start bit in the agent's old-private blocks outside the slice (fresh
/// blocks with the copies included); the large cells are rewritten by every slice (RewriteAll). O(old space), paid only
/// by these two.
WalkOldCells(fw: mut Forwarder, slots: mut EvacSlots, layouts: Layouts, owner: u32) {
    blocks := fw.bt.CommittedLen()
    var b: u32 = 0
    for b < blocks {
        b = fw.bt.NextOwnBlock(b, blocks)
        if b >= blocks {
            break
        }
        sf := fw.bt.LoadStateFlags(b)
        if sf.state == trusted.BlockStateOldPrivate && (sf.flags & trusted.BlockFlagLarge) == 0 && !InBits(fw.from, b << 12) && fw.bt.GetDesc(b).owner == owner {
            WalkBlock(mut *fw, mut *slots, layouts, b)
        }
        b = b +% 1
    }
}

/// Every start-bit cell of block `b`, one bitmap word at a time.
WalkBlock(fw: mut Forwarder, slots: mut EvacSlots, layouts: Layouts, b: u32) {
    base := b *% trusted.GranulesPerBlock
    var w: u32 = 0
    for w < trusted.BitmapWordsPerBlock {
        var starts := fw.bt.StartBitsWord(b, w)
        for starts != 0 {
            idx := base +% (w << 6) +% Trunc[u32](math.TrailingZeros64(starts))
            starts = starts & (starts -% 1)
            _ = FixCell(mut *fw, mut *slots, layouts, idx, false)
        }
        w = w +% 1
    }
}

/// A budgeted cycle's holders: halo's records, compacted to those still naming a candidate, then the barrier's set,
/// read whole every slice (it cannot be cleared from halo; OCTAVIAN in evac.mk).
RewriteBySlots(fw: mut Forwarder, slots: mut EvacSlots, layouts: Layouts, bctx: &barrier.BarrierContext) {
    items := slots.list.ItemsMut()
    var kept := 0
    for j in 0..items.Len() {
        e := items[j]
        if FixSlot(mut *fw, layouts, Trunc[u32](e >> 32), e & 0xFFFF_FFFF) {
            items[kept] = e
            kept += 1
        }
    }
    slots.list.Truncate(kept)
    n := bctx.EvacLen()
    var i: u32 = 0
    for i < n {
        s := bctx.GetEvacSlot(i)
        _ = FixSlot(mut *fw, layouts, s.obj_idx, u64(s.field_off))
        i = i +% 1
    }
}

/// One slot record (OS10's check): the holder must be a cell start of an old block outside the slice, and the offset
/// one of its traced fields (by its layout now, so a record whose cell died and whose place was reused is read as
/// what is there); a reference into the slice's blocks is rewritten. True when the slot still names a candidate left,
/// so the record is kept for a later slice.
FixSlot(fw: mut Forwarder, layouts: Layouts, holder: u32, off: u64): bool {
    if holder == 0 || InBits(fw.from, holder) {
        // A holder that moved: its copy was rescanned, and recorded its own slots.
        return false
    }
    b := holder >> 12
    if b >= fw.bt.CommittedLen() {
        return false
    }
    st := fw.bt.LoadState(b)
    if (st != trusted.BlockStateOldPrivate && st != trusted.BlockStateMixed) || !fw.bt.HasStartBit(holder) {
        return false
    }
    hdr := fw.bt.ReadCell(fw.c, holder, cage.CellHeaderBytes) else {
        return false
    }
    plan := layouts.Plan(&hdr, holder, OldLimit(fw.bt, holder)) else {
        return false
    }
    kind := plan.SlotKindAt(off)
    var t: u32 = 0
    var w: word.Value = 0
    if kind == SlotValue {
        w = fw.bt.CellLoadValue(fw.c, holder, plan.bytes, off)
        if !word.IsReference(w) {
            return false
        }
        t = word.RefIndex(w)
    } else if kind == SlotRef32 {
        t = fw.bt.CellLoadRef32(fw.c, holder, plan.bytes, off)
        if t == 0 {
            return false
        }
    } else {
        return false
    }
    if InBits(fw.from, t) {
        nt := fw.Resolve(t, fw.bt.HasMarkBit(holder))
        if nt != t {
            if kind == SlotValue {
                _ = fw.bt.CellStoreValue(fw.c, holder, plan.bytes, off, WithIndex(w, nt))
            } else {
                _ = fw.bt.CellStoreRef32(fw.c, holder, plan.bytes, off, nt)
            }
        }
        return false
    }
    return (fw.bt.LoadStateFlags(t >> 12).flags & trusted.BlockFlagEvacCandidate) != 0
}

/// The kind of the traced field at byte `off` of the planned cell, found by arithmetic in the order
/// `Fields` visits: word 1's `ref32` halves, the fixed words by kind, the variable part, the inline slots.
CellPlan.SlotKindAt(&self, off: u64): u8 {
    if self.filler || off >= self.bytes {
        return SlotNone
    }
    if self.word1_refs && (off == cage.OffElements || off == cage.OffOverflow) {
        return SlotRef32
    }
    fixed_end := self.header +% (u64(self.fixed) << 3)
    if off >= self.header && off < fixed_end {
        k := self.kinds[Cast[int]((off -% self.header) >> 3)]
        rel := (off -% self.header) & 7
        if rel == 0 && k == trusted.FieldKindValue {
            return SlotValue
        }
        if rel == 0 && (k == trusted.FieldKindRef32Lo || k == trusted.FieldKindRef32Pair) {
            return SlotRef32
        }
        if rel == 4 && (k == trusted.FieldKindRef32Hi || k == trusted.FieldKindRef32Pair) {
            return SlotRef32
        }
        return SlotNone
    }
    var_end := fixed_end +% self.var_bytes
    if off >= fixed_end && off < var_end {
        return self.VarKindAt(off -% fixed_end)
    }
    slots_end := var_end +% (u64(self.slots) << 3)
    if off >= var_end && off < slots_end && ((off -% var_end) & 7) == 0 {
        return SlotValue
    }
    return SlotNone
}

/// The variable part's kind at byte `rel` from its start (`VarFields`' units).
CellPlan.VarKindAt(&self, rel: u64): u8 {
    k := self.var_kind
    if k == trusted.VarRef32 {
        return if (rel & 3) == 0 && rel < (u64(self.var_count) << 2) { SlotRef32 } else { SlotNone }
    }
    if k == trusted.VarCaptures || k == trusted.VarSlots || k == trusted.VarElements {
        return if (rel & 7) == 0 && rel < (u64(self.var_count) << 3) { SlotValue } else { SlotNone }
    }
    return SlotNone
}
