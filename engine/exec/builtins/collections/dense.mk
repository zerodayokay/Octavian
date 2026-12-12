// Why: Growth usually doubles a packed table with no deleted entries.
// What: Preserve insertion order and sequence numbers with one contiguous copy.
// How: Copy into an unpublished table, finish the range barrier and rebuild
// only the bucket index. Sparse tables keep the compacting path.

import oct_heap.barrier
import runtime

CopyDenseTable(env: mut runtime.Env, dst: &TableView, src: &TableView, used: u32): bool {
    if used > src.cap || used > dst.cap || src.stride != dst.stride || src.idx == dst.idx { return false }
    first := SlotOff(EntrySlot(src.cap, src.stride, 0))
    target := SlotOff(EntrySlot(dst.cap, dst.stride, 0))
    words := u64(used) *% u64(src.stride)
    size := SlotOff(EntrySlot(src.cap, src.stride, used)) -% first
    bytes := env.s.bt.CellBytes(env.s.c, src.idx, src.size, first, size) else { return false }
    if !env.s.bt.CellWriteBytes(env.s.c, dst.idx, dst.size, target, bytes) { return false }
    // Hash metadata uses at most 41 bits and sequence numbers at most 48.
    // Neither can be mistaken for a tagged reference by the range barrier.
    if !barrier.FinishRange(env.s.c, mut *env.s.bt, mut *env.s.bctx, mut *env.s.agent_cx,
        dst.idx, dst.size, target, words, false) {
        return false
    }
    return ReindexBuckets(&*env, dst, used)
}
