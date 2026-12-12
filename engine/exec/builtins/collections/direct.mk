// Direct addressing for bounded integer keys. The ordered records, sequence
// numbers and cursor generations never move. Only the bucket index changes.
// Empty tables can start in this mode. The first delete, mixed write, copy or
// grow builds the usual keyed hashes once, before changing any records.

import oct_base.coll
import oct_heap.barrier
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import runtime

// The low 32 bits of TSlotUsed always hold the actual count. Keep both the
// direct capacity and the count inside the untagged 48-bit range used by table counters.
const DirectIndex: u64 = 0xFFFF_FFFF_0000_0000
const CapacityShift: u64 = 32
// Keep the one-time conversion to hashes bounded by one polling interval.
const DirectCapacity: u32 = Trunc[u32](PollMask + 1)

DirectBucket(key: word.Value, cap: u32): ?u32 {
    if !word.IsInt32(key) { return none }
    b := Trunc[u32](key)
    if b >= 2 *% cap { return none }
    return some(b)
}

DirectProbe(r: &trusted.CellReader, key: word.Value, cap: u32): ProbeResult {
    b := DirectBucket(key, cap) else { return ProbeResult(entry: none, bucket: 0) }
    i := Trunc[u32](r.Value(SlotOff(TSlotBuckets +% b)))
    return ProbeResult(entry: if i < cap { some(i) } else { none }, bucket: b)
}

// No reference stores, callbacks or allocation. A direct table contains
// primitive values, nonnegative integer keys and no deleted entries.
DirectWrite(env: &runtime.Env, r: &trusted.CellReader, tv: &TableView, used: u32, key: word.Value, val: word.Value): bool {
    b := DirectBucket(key, tv.cap) else { return false }
    if tv.cap > DirectCapacity || word.IsReference(val) || env.s.agent_cx.barrier_state != barrier.BarrierStateIdle ||
        (env.s.agent_cx.stress & barrier.StressBarrierSlow) != 0 {
        return false
    }
    off := SlotOff(TSlotBuckets +% b)
    index := Trunc[u32](r.Value(off))
    stride := tv.stride
    if index < used && index < tv.cap {
        if stride == StrideSet { return true }
        field := SlotOff(EntrySlot(tv.cap, stride, index) +% 1)
        return r.StoreRawFields(&[field], &[val])
    }
    last := TableCount(r, TSlotNextSeq)
    if index != coll.EmptyBucket || used >= tv.cap || last >= MaxSeq { return false }
    seq := last +% 1
    es := EntrySlot(tv.cap, stride, used)
    next := u64(used) +% 1
    offsets := [SlotOff(es +% 1), SlotOff(es), SlotOff(es +% stride -% 2), SlotOff(es +% stride -% 1),
        SlotOff(TSlotNextSeq), off, SlotOff(TSlotLive), SlotOff(TSlotUsed)]
    values := [val, key, TLiveBit, seq, seq, u64(used), next, (u64(tv.cap) << CapacityShift) | next]
    skip := if stride == StrideSet { 1 } else { 0 }
    return r.StoreRawFields(offsets[skip..], values[skip..])
}

// Reuse the very same buckets. This does not invalidate a suspended iterator
// since entry indices, insertion order and sequence numbers are unchanged.
EnsureHashed(env: &runtime.Env, tv: &TableView): bool {
    raw := TableSlot(env, tv, TSlotUsed)
    if raw & DirectIndex == 0 { return true }
    count := Trunc[u32](raw)
    if (raw >> CapacityShift) != u64(tv.cap) || count > tv.cap || count > DirectCapacity { return false }
    // clear() already reset every bucket. An empty direct table needs
    // only the mode change when the next key or value requires hashing.
    if count == 0 { return SetTableRaw64(env, tv, TSlotUsed, 0) }
    for i in 0..count {
        key := EntryKey(env, tv, i)
        if !word.IsInt32(key) { return false }
        hash := PrimitiveHash(env, key)
        meta := EntrySlot(tv.cap, tv.stride, i) +% tv.stride -% 2
        if !SetTableRaw64(env, tv, meta, MetaOf(hash)) { return false }
    }
    return ReindexBuckets(env, tv, count) && SetTableRaw64(env, tv, TSlotUsed, u64(count))
}

// Growth can turn a sparse set of integer keys into a dense one. Reconsider
// the representation at most once per capacity doubling, with the same bound
// on how many entries can be examined as for the reverse transition.
IndexAfterGrowth(env: &runtime.Env, tv: &TableView, count: u32): bool {
    if tv.cap > DirectCapacity || count > tv.cap { return true }
    r := env.s.bt.ReadCell(env.s.c, tv.idx, tv.size) else { return false }
    for i in 0..count {
        pos := EntrySlot(tv.cap, tv.stride, i)
        if DirectBucket(r.Value(SlotOff(pos)), tv.cap).IsNone() ||
            (tv.stride == StrideMap && word.IsReference(r.Value(SlotOff(pos +% 1)))) { return true }
    }
    if !ResetBuckets(env, tv) { return false }
    for i in 0..count {
        pos := EntrySlot(tv.cap, tv.stride, i)
        b := Trunc[u32](r.Value(SlotOff(pos)))
        if !r.StoreRawFields(&[SlotOff(TSlotBuckets +% b)], &[u64(i)]) { return false }
    }
    return r.StoreRawFields(&[SlotOff(TSlotUsed)], &[(u64(tv.cap) << CapacityShift) | u64(count)])
}

/// Layout consumed by native collection writes. Keep all byte offsets,
/// tag values and counter bounds here with the interpreted implementation.
export OrderedLayout(is_map: bool): (
    table: i32, tag: i32, brand: i32, live: i32, used: i32, seq: i32, buckets: i32,
    stride: i32, header: i32, cap: i32, live_bit: i64, seq_bits: u8,
) {
    return (
        table: Trunc[i32](OffTableRef), tag: Trunc[i32](OffColTag), brand: Trunc[i32](TagCollection),
        live: Trunc[i32](cell.OverflowSlotOffset(TSlotLive)), used: Trunc[i32](cell.OverflowSlotOffset(TSlotUsed)),
        seq: Trunc[i32](cell.OverflowSlotOffset(TSlotNextSeq)), buckets: Trunc[i32](cell.OverflowSlotOffset(TSlotBuckets)),
        stride: Trunc[i32](if is_map { StrideMap } else { StrideSet }), header: Trunc[i32](TSlotBuckets),
        cap: Trunc[i32](DirectCapacity), live_bit: Trunc[i64](TLiveBit), seq_bits: SeqBits,
    )
}
