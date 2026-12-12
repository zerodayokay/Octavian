// Why: A bulk write must leave the collector the same edges as scalar stores.
// What: The post-write half of BR8 for fresh cells, fills and moves.
// How: Validate the span once. Inspect every referent for evacuation and
// visibility, dirty each affected card once and remember the cell once.

import cage
import cx
import trusted
import word

const RefSlotBytes: u64 = 4
const ValueSlotBytes: u64 = 8

/// Finish writing a contiguous block of tagged words or compressed references.
/// The caller has initialized the slots without a safepoint and either logged
/// the old edges already, proved marking inactive, or allocated a fresh cell.
/// An evacuation record describes an individual field, even on the same card.
export FinishRange(
    c: &cage.Cage, bt: mut trusted.BlockTable, bctx: mut BarrierContext, agent_cx: mut cx.Cx,
    obj_idx: u32, obj_size: u64, off: u64, count: u64, ref32: bool,
): bool {
    return FinishSlots(c, mut *bt, mut *bctx, mut *agent_cx, obj_idx, obj_size, off, count, ref32, false)
}

/// Finish a range written with a single repeated reference. Candidates
/// and public holders still require the ordinary per-field checks.
export FinishFill(
    c: &cage.Cage, bt: mut trusted.BlockTable, bctx: mut BarrierContext, agent_cx: mut cx.Cx,
    obj_idx: u32, obj_size: u64, off: u64, count: u64, ref32: bool,
): bool {
    return FinishSlots(c, mut *bt, mut *bctx, mut *agent_cx, obj_idx, obj_size, off, count, ref32, true)
}

FinishSlots(
    c: &cage.Cage, bt: mut trusted.BlockTable, bctx: mut BarrierContext, agent_cx: mut cx.Cx,
    obj_idx: u32, obj_size: u64, off: u64, count: u64, ref32: bool, repeated: bool,
): bool {
    width := if ref32 { RefSlotBytes } else { ValueSlotBytes }
    if off < cage.CellHeaderBytes || off % width != 0 || off > obj_size || count > (obj_size - off) / width {
        return false
    }
    reader := bt.ReadCell(c, obj_idx, obj_size) else { return false }
    gc := reader.U8(cage.OffGc)
    if (gc & cage.GcBarrier) == 0 { return true }
    state := bt.LoadState(cage.Cage.BlockIndex(obj_idx))
    old := IsOldPrivateState(state)
    var carded := obj_size > CardedStoreMin && old
    var saw_nursery := false
    var next_line: u64 = 0
    // Nearby slots often point into the same young block. A cache entry
    // is local to this non-allocating operation and a private destination.
    var cached := false
    var last_block: u32 = 0
    var young := false
    for i in 0..count {
        pos := off +% (i *% width)
        var idx: u32 = 0
        if ref32 {
            idx = reader.U32(pos)
        } else {
            v := reader.Value(pos)
            if !word.IsReference(v) { continue }
            idx = word.RefIndex(v)
        }
        if idx == 0 { continue }
        block := cage.Cage.BlockIndex(idx)
        if !cached || block != last_block {
            ref := BarrierRangeReferent(c, mut *bt, mut *bctx, mut *agent_cx, obj_idx, gc, state, pos, idx)
            cached = ref.stable
            young = ref.young
            last_block = block
        }
        if repeated && cached {
            if young {
                saw_nursery = true
                limit := off +% count *% width
                var line := off
                for carded && line < limit {
                    carded = bctx.cards.Dirty(obj_idx, obj_size, line)
                    line = (line / CardLineBytes +% 1) *% CardLineBytes
                }
            }
            break
        }
        if !young { continue }
        saw_nursery = true
        if carded && pos >= next_line {
            // A full card table cannot make room without a collection.
            // Remember this store whole instead of probing for every slot.
            carded = bctx.cards.Dirty(obj_idx, obj_size, pos)
            next_line = (pos / CardLineBytes +% 1) *% CardLineBytes
        }
    }
    if old && saw_nursery {
        RememberRange(c, mut *bt, mut *bctx, agent_cx.stress, obj_idx, obj_size, gc, carded)
    }
    return true
}

/// A range barrier's duties for one moved reference to `ref_idx` in slot `slot_off` of `obj_idx`, whose block state
/// is `obj_state` (BR8 steps 3 and 4): records the slot when the referent's block is an evacuation candidate and
/// checks H9's backstop, reading the referent's descriptor once (V8). Only non-candidate private and nursery blocks
/// are stable for the entire write. Candidate selection and nursery recycling
/// run at pauses. Evacuation candidates always require per-field records.
BarrierRangeReferent(
    c: &cage.Cage,
    bt: mut trusted.BlockTable,
    bctx: mut BarrierContext,
    agent_cx: mut cx.Cx,
    obj_idx: u32,
    obj_gc: u8,
    obj_state: u8,
    slot_off: u64,
    ref_idx: u32,
): (young: bool, stable: bool) {
    ref := bt.LoadStateFlags(cage.Cage.BlockIndex(ref_idx))
    if (ref.flags & trusted.BlockFlagEvacCandidate) != 0 {
        if bctx.evac_set.Record(mut *bt, obj_idx, slot_off, ref_idx) {
            bctx.b_evac_records = bctx.b_evac_records +% 1
        }
    }
    BarrierBackstop(c, &*bt, mut *bctx, mut *agent_cx, obj_gc, obj_state, ref_idx, ref.state)
    young := ref.state == trusted.BlockStateNursery
    stable := obj_state == trusted.BlockStateOldPrivate && (ref.flags & trusted.BlockFlagEvacCandidate) == 0 &&
        (young || ref.state == trusted.BlockStateOldPrivate)
    return (young: young, stable: stable)
}
