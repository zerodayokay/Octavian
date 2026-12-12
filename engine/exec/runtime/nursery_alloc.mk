// A nursery bump cannot collect or call user code. Without room in the
// already-open block the caller uses its regular rooted allocator. The
// body starts with word 1, and all reference fields of these fresh
// nursery cells are initialized before any pointer to them is published.

import oct_heap.cage
import oct_heap.cx
import oct_heap.halo
import oct_heap.trusted
import oct_heap.word
import oct_object.elements

TryFreshObject(
    c: &cage.Cage, bt: &trusted.BlockTable, nursery: mut halo.Nursery,
    agent: mut cx.Cx, sid: u32, body: []u64,
): ?word.Value {
    if sid == 0 || agent.stress != 0 || agent.collect_due != 0 || halo.Flagged(&*agent) ||
        !nursery.Attached() || nursery.SamplingEnabled() || nursery.OpenBlock() == 0 ||
        agent.cage_base != c.ObjBase() {
        return none
    }
    bytes := cage.CellHeaderBytes +% Cast[u64](body.Len()) *% Cast[u64](SizeOf[u64]())
    idx := halo.BumpAlloc(agent, bytes) else { return none }
    if !nursery.InitPlacementOpen(c, &*agent, idx, bytes, sid, elements.KindPackedInt32, 0, 0) ||
        !bt.CellInitWords(c, idx, bytes, cage.CellHeaderBytes, body) {
        agent.flags = agent.flags | cx.FlagIntegrity
        return some(word.Term)
    }
    return some(word.EncodeObjectUnchecked(idx))
}
