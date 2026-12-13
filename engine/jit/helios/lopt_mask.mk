// Why: The loop test and a periodic address can both mention the
// start index without the test being the bounds check for the read.
// What: An independent check on the packed array in the preheader.
// How: Follow the clamped index to the same length used by the guard,
// after confirming the entire loop is free of writes and safepoints.

import helios_ir
import oct_heap.cage
import oct_object.elements

LoptUnarySource(g: &helios_ir.Graph, n: helios_ir.NodeId, op: helios_ir.Op): ?helios_ir.NodeId {
    if n == helios_ir.NoNode || g.Op(n) != op || g.InputCount(n) != 1 { return none }
    return some(g.Input(n, 0))
}

// A packed reference slot is non-null. A successful length > mask
// guard covers every lane, including lanes skipped by the remainder.
// Preserve IndexClamp and use the preheader's deopt state on a miss.
LoptPackedProof(g: &helios_ir.Graph, pre: helios_ir.BlockId, n: helios_ir.NodeId): ?helios_ir.FrameStateId {
    if n == helios_ir.NoNode || g.Op(n) != helios_ir.Op.LoadElement || g.InputCount(n) != 2 ||
        g.NodeAt(n).imm != u64(elements.KindPackedRef32) { return none }
    store := g.Input(n, 0)
    obj := LoptUnarySource(g, store, helios_ir.Op.LoadField) else { return none }
    if g.NodeAt(store).imm != cage.OffElements || g.NodeAt(store).block != pre { return none }
    idx := g.Input(n, 1)
    clamp := LoptUnarySource(g, idx, helios_ir.Op.Word64ToInt32) else { return none }
    if g.NodeAt(idx).block != pre || clamp == helios_ir.NoNode || g.Op(clamp) != helios_ir.Op.IndexClamp || g.InputCount(clamp) != 2 { return none }
    narrow := LoptUnarySource(g, g.Input(clamp, 0), helios_ir.Op.Uint32ToWord64) else { return none }
    masked := LoptUnarySource(g, narrow, helios_ir.Op.Int32ToUint32) else { return none }
    if masked == helios_ir.NoNode || g.Op(masked) != helios_ir.Op.Int32And || g.InputCount(masked) != 2 { return none }
    mask := IvConstOf(g, g.Input(masked, 0)) else { IvConstOf(g, g.Input(masked, 1)) else { return none } }
    if mask < 0 { return none }
    bound := LoptUnarySource(g, g.Input(clamp, 1), helios_ir.Op.Uint32ToWord64) else { return none }
    size := LoptUnarySource(g, bound, helios_ir.Op.Int32ToUint32) else { return none }
    base := LoptUnarySource(g, size, helios_ir.Op.LoadField) else { return none }
    if base != store || g.NodeAt(size).imm != elements.OffStoreLength { return none }
    var kind := false
    var checked := false
    var fs := helios_ir.NoFrameState
    var c := g.First(pre)
    for c != helios_ir.NoNode {
        nd := g.NodeAt(c)
        if nd.effect == helios_ir.Effect.Call || nd.effect == helios_ir.Effect.Write || nd.effect == helios_ir.Effect.Alloc {
            return none
        }
        if nd.op == helios_ir.Op.CheckElementsKind && nd.imm == u64(elements.KindPackedRef32) &&
            g.InputCount(c) == 1 && g.Input(c, 0) == obj && nd.check == helios_ir.CheckKind.Hoist {
            kind = true
            fs = nd.frame_state
        }
        if nd.op == helios_ir.Op.Guard && g.InputCount(c) == 1 {
            cmp := g.Input(c, 0)
            if cmp != helios_ir.NoNode && g.Op(cmp) == helios_ir.Op.Uint32Lt && g.InputCount(cmp) == 2 && g.Input(cmp, 1) == bound {
                if k := IvConstOf(g, g.Input(cmp, 0)) {
                    if k >= mask { checked = true }
                }
            }
        }
        c = g.Next(c)
    }
    return if kind && checked && fs != helios_ir.NoFrameState { some(fs) } else { none }
}
