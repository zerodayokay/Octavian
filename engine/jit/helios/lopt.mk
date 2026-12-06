// Why: Provides shared tuning constants, loop effect summaries, entry frame-state construction, and CFG edge-phi helpers for Helios O2 loop optimizations.
// What: `LoptPeelLimit`, `LoptUnrollLimit`, `LoptUnrollTarget`, and internal `LoptFacts`, `LoptEffects`, `LoptBodySize`, `LoptCloneSizes`, `LoptShaped`, `LoptInnermostHeaders`, `LoptEntryState`, `LoptConstBefore`, and `LoptFoldTo` helpers.
// How: Computes per-loop write sets (including conservative typed-array invalidation on calls and atomics) and preheader frame states from loop `Poll` nodes so loop passes stay modular and budget-independent.

// Loop optimizations, over HX04's loop tree (loop.mk), `CloneLoop`
// (loop_clone.mk) and HX10's induction variables and ranges (iv.mk, rng_analysis.mk). This file holds what the five
// passes share; each pass has its own file:

//   - `LoptOverflow` (lopt_overflow.mk): the `NoOverflow` check on `i + c` of a basic induction variable removed when
//     the trip bound and range analysis prove `i + c` stays in int32.
//   - `LoptStrength` (lopt_strength.mk): a derived induction variable used as an index or byte offset becomes its own
//     phi with an additive step.
//   - `LoptLicm` (lopt_licm.mk): skeleton loads with an invariant address that nothing in the loop may write move to
//     the preheader, the guards that make them valid with them under `Hoist`.
//   - `LoptPeel` (lopt_peel.mk): one iteration peeled for an invariant check every iteration runs, or a header phi
//     whose entry and back-edge values are boxed from different representations.
//   - `LoptUnroll` (lopt_unroll.mk): counted loops of at most 50 nodes with no call unrolled by 2 or 4, the original
//     loop kept as the remainder loop.

// Every pass is a `SteppedPass` whose unit is one loop. A pass that changes the CFG (peeling, unrolling) snapshots its
// candidate loops by header block when it starts, rebuilds the loop facts after each change and ends its step there,
// so its result does not depend on the budget and one step does at most one O(graph) rebuild (12 8.3). Each pass's
// own work is linear in the loop's nodes; rebuilding the facts and `CloneLoop`'s own dominator computation are linear
// in the graph, once per changed loop (status: open item).

// Pipeline (12 6.1): peeling is step 3 (after `LoopShape`, which runs again after it), the other four step 8 (after
// step 7's `RangeRefine` and bounds-check elimination), in the order overflow, strength, load motion, unrolling.

import helios_ir
import layout
import oct_heap.cage

/// Peeling's body limit in nodes (12 6.9: "bodies above 200 nodes are not peeled"; a target, a tuning constant:
/// status, coordinator deltas).
export const LoptPeelLimit: int = 200

/// Unrolling's body limit in placed nodes (12 6.9: "at most 50 nodes"; a target).
export const LoptUnrollLimit: int = 50

/// The unrolled body's aimed size in nodes, about one machine instruction each (12 6.9: "about 40 machine
/// instructions"; a target): the factor is 4 when four copies stay within it, else 2.
export const LoptUnrollTarget: int = 40

// The loop facts of one graph without range analysis (`BceFacts` adds ranges, for the passes that read them).
view struct LoptFacts {
    rpo: helios_ir.Rpo
    dom: helios_ir.DomTree
    tree: LoopTree
    ivs: IvTable
}

// Builds the loop facts of `g` in `a`. O(nodes + edges).
LoptFacts.Build(a: &Arena, g: &helios_ir.Graph): layout.CompileError!LoptFacts from a {
    rpo := try helios_ir.ComputeRpo(g, a)
    dom := try helios_ir.ComputeDominators(g, &rpo, a)
    tree := try LoopTree.Build(g, &rpo, &dom, a)
    ivs := try IvTable.Build(g, &dom, &tree, a)
    return LoptFacts(rpo: rpo, dom: dom, tree: tree, ivs: ivs)
}

// What a loop's nodes may do to memory.
struct LoptEffects {
    // Non-`StoreGlobal` write/call classes (plus every typed-array view class when it holds an `Atomic`,
    // `StoreTypedArray`, `VecStore` or any `Call`; 04 14.7, ). Global slot writes live in `global_writes`.
    writes: helios_ir.LocSet
    // Exact global slots written by `StoreGlobal`, or `all = true` if any other write/call may alias `Globals()`.
    global_writes: helios_ir.GlobalSlotSet
    // True when it holds a call other than its back-edge `Poll` (12 6.9's "no call" of unrolling).
    calls: bool
    // True when a write or call may alter word 0 header fields (shape, elements kind, brand).
    writes_header: bool
    // True when a write or call may detach/resize a typed-array buffer.
    kills_attached: bool
    // True when any node in the loop is a safepoint (`Alloc*`, `CallMayCollect`, `Poll`, JS/fast call).
    safepoint: bool
    // True when the loop holds any `StoreElement`.
    has_store_elements: bool
}

// The effects of loop `l`'s nodes, nested loops' included. O(body nodes).
LoptEffectsOf(g: &helios_ir.Graph, tree: &LoopTree, l: LoopId): LoptEffects {
    var w := helios_ir.LocSet.Empty()
    var gw := helios_ir.GlobalSlotSet.Empty()
    var calls := false
    var writes_header := false
    var kills_attached := false
    var safepoint := false
    var has_store_elements := false
    for b in tree.Body(l) {
        var n := g.First(b)
        for n != helios_ir.NoNode {
            nd := g.NodeAt(n)
            if nd.effect == helios_ir.Effect.Write || nd.effect == helios_ir.Effect.Call {
                wl := BceWriteLocs(nd)
                if nd.op == helios_ir.Op.StoreGlobal {
                    gw.AddSlot(nd.imm)
                    w = w.Union(wl.WithoutGlobals())
                } else {
                    w = w.Union(wl)
                    if wl.MayAlias(helios_ir.LocSet.Globals()) {
                        gw.AddAll()
                    }
                }
            }
            if nd.op == helios_ir.Op.StoreTypedArray || nd.op == helios_ir.Op.VecStore || (nd.flags & helios_ir.StoreSharedStruct) != 0 {
                w = w.Union(helios_ir.LocSet.TypedArrays())
            }
            if nd.effect == helios_ir.Effect.Call && nd.op != helios_ir.Op.Poll {
                calls = true
            }
            if (nd.op == helios_ir.Op.StoreField && nd.imm < cage.OffElements) || nd.op == helios_ir.Op.StoreRaw || (nd.effect == helios_ir.Effect.Call && nd.op != helios_ir.Op.Poll) {
                writes_header = true
            }
            if nd.op == helios_ir.Op.StoreRaw || (nd.op != helios_ir.Op.Poll && nd.locs.MayAlias(helios_ir.LocSet.BufferState())) || (nd.effect == helios_ir.Effect.Call && nd.op != helios_ir.Op.Poll) {
                kills_attached = true
            }
            if g.IsSafepoint(n) || nd.op == helios_ir.Op.Poll || nd.op == helios_ir.Op.CallJs || nd.op == helios_ir.Op.ConstructJs || nd.op == helios_ir.Op.CallFast {
                safepoint = true
            }
            if nd.op == helios_ir.Op.StoreElement {
                has_store_elements = true
            }
            n = g.Next(n)
        }
    }
    return LoptEffects(
        writes: w,
        global_writes: gw,
        calls: calls,
        writes_header: writes_header,
        kills_attached: kills_attached,
        safepoint: safepoint,
        has_store_elements: has_store_elements,
    )
}

// The placed nodes of loop `l`'s blocks, phis and terminators included: unrolling's size (step 8 runs after
// elaboration, so every node is placed).
LoptBodySize(g: &helios_ir.Graph, tree: &LoopTree, l: LoopId): int {
    var k := 0
    for b in tree.Body(l) {
        var n := g.FirstPhi(b)
        for n != helios_ir.NoNode {
            k += 1
            n = g.Next(n)
        }
        n = g.First(b)
        for n != helios_ir.NoNode {
            k += 1
            n = g.Next(n)
        }
        if g.Terminator(b) != helios_ir.NoNode {
            k += 1
        }
    }
    return k
}

// Per loop id, the nodes `CloneLoop` copies of an innermost loop: every live node placed in its blocks (phis and
// terminators included) or detached and anchored there (`LoopAnchors`). Peeling's size: step 3 runs while pure nodes
// are detached, and a copy holds them too. Counts land on each node's innermost loop, so only innermost loops' counts
// are whole. O(nodes).
LoptCloneSizes(g: &helios_ir.Graph, f: &LoptFacts, a: &Arena): layout.CompileError![]int from a {
    var sizes := a.Slice[int](f.tree.Count()) else { fail LoopOom() }
    sizes.Fill(0)
    anchor := try LoopAnchors(g, &f.rpo, &f.dom, a)
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        b := anchor[i]
        if b == helios_ir.NoBlock || !helios_ir.IsLiveNode(g, n) {
            continue
        }
        l := f.tree.InnermostOf(b)
        if l != NoLoop {
            sizes[int(l)] += 1
        }
    }
    return sizes[..]
}

// True when block `b` is live, has a terminator, and every phi has `Preds(b).Len()` live inputs (G1).
LoptBlockPhisOk(g: &helios_ir.Graph, b: helios_ir.BlockId): bool {
    if b == helios_ir.NoBlock || int(b) >= g.BlockCount() || g.BlockAt(b).dead || g.Terminator(b) == helios_ir.NoNode {
        return false
    }
    np := g.Preds(b).Len()
    var phi := g.FirstPhi(b)
    for phi != helios_ir.NoNode {
        if g.InputCount(phi) != np {
            return false
        }
        for k in 0..np {
            x := g.Input(phi, k)
            if x == helios_ir.NoNode || int(x) >= g.NodeCount() || g.IsDead(x) {
                return false
            }
        }
        phi = g.Next(phi)
    }
    return true
}

// True when loop `l` can be transformed: reducible, with a preheader and dedicated exits (`LoopShape` ran), and
// live blocks with valid terminators and phi arities (G1).
LoptShaped(g: &helios_ir.Graph, tree: &LoopTree, l: LoopId): bool {
    lp := tree.LoopAt(l)
    if lp.irreducible || !LoptBlockPhisOk(g, lp.preheader) {
        return false
    }
    for b in tree.Body(l) {
        if !LoptBlockPhisOk(g, b) {
            return false
        }
    }
    for e in tree.Exits(l) {
        if !tree.IsDedicatedExit(g, l, e.to) || !LoptBlockPhisOk(g, e.to) {
            return false
        }
    }
    return true
}

// The headers of the innermost reducible loops of `tree`, in loop-id order: the candidates of a pass that changes the
// CFG, named by block because loop ids change when the tree is rebuilt.
LoptInnermostHeaders(tree: &LoopTree, a: &Arena): layout.CompileError![]helios_ir.BlockId from a {
    var out := a.Slice[helios_ir.BlockId](tree.Count()) else { fail LoopOom() }
    var k := 0
    for li in 0..tree.Count() {
        lp := tree.LoopAt(Trunc[u32](li))
        if lp.size == 1 && !lp.irreducible {
            out[k] = lp.header
            k += 1
        }
    }
    return out[0..k]
}

// The loop of `tree` whose header is block `h`, or `NoLoop`.
LoptLoopOf(g: &helios_ir.Graph, tree: &LoopTree, h: helios_ir.BlockId): LoopId {
    if int(h) >= g.BlockCount() || g.BlockAt(h).dead {
        return NoLoop
    }
    l := tree.InnermostOf(h)
    if l == NoLoop || tree.LoopAt(l).header != h {
        return NoLoop
    }
    return l
}

// The frame state of loop `l`'s own `Poll` (the header's state, `helios_ir.Op.Poll`), or `NoFrameState`. Only the
// blocks whose innermost loop is `l` are looked at, so a nested loop's poll, whose state is at another bytecode
// offset, is never taken; they come first in `Body` (loop.mk), so the walk stops at the first block of a nested loop.
LoptPollState(g: &helios_ir.Graph, tree: &LoopTree, l: LoopId): helios_ir.FrameStateId {
    for b in tree.Body(l) {
        if tree.InnermostOf(b) != l {
            break
        }
        var n := g.First(b)
        for n != helios_ir.NoNode {
            if g.Op(n) == helios_ir.Op.Poll && g.NodeAt(n).frame_state != helios_ir.NoFrameState {
                return g.NodeAt(n).frame_state
            }
            n = g.Next(n)
        }
    }
    return helios_ir.NoFrameState
}

// Value `v` of the header's frame state as the preheader sees it: a header phi's operand on entry edge `entry`, a
// value invariant in `l` as it is, `NoNode` as it is; none for another value of the loop.
LoptEntryValue(g: &helios_ir.Graph, tree: &LoopTree, l: LoopId, entry: int, v: helios_ir.NodeId): ?helios_ir.NodeId {
    if v == helios_ir.NoNode {
        return some(v)
    }
    if int(v) >= g.NodeCount() || g.IsDead(v) {
        return none
    }
    nd := g.NodeAt(v)
    if nd.op == helios_ir.Op.Phi && nd.block == tree.LoopAt(l).header {
        if entry < 0 || entry >= g.InputCount(v) {
            return none
        }
        ev := g.Input(v, entry)
        if ev == helios_ir.NoNode || int(ev) >= g.NodeCount() || g.IsDead(ev) || !IvIsInvariant(g, tree, l, ev) {
            return none
        }
        return some(ev)
    }
    if IvIsInvariant(g, tree, l, v) {
        return some(v)
    }
    return none
}

// The frame state at loop `l`'s entry, interned: its own poll's (`LoptPollState`) with every header phi read on the
// entry edge, as 6.8's hoisting builds it (status, coordinator deltas: bce_hoist.mk's `Bce.EntryState` should call
// this); `NoFrameState` when the loop has no poll of its own, no single entry edge, a pending register, a chain
// deeper than `RngMaxFrames`, or a state naming another value of the loop. `vals` is scratch.
LoptEntryState(g: mut helios_ir.Graph, tree: &LoopTree, l: LoopId, vals: mut List[helios_ir.NodeId]): layout.CompileError!helios_ir.FrameStateId {
    fs := LoptPollState(&*g, tree, l)
    entry := IvEntryEdge(&*g, tree, l) else { return helios_ir.NoFrameState }
    if fs == helios_ir.NoFrameState {
        return fs
    }
    // The chain innermost first, re-interned outermost first so each parent exists before its child.
    var chain: [RngMaxFrames]helios_ir.FrameStateId = [0; RngMaxFrames]
    var depth := 0
    var x := fs
    for x != helios_ir.NoFrameState {
        if int(x) >= g.FrameStateCount() || depth == RngMaxFrames {
            return helios_ir.NoFrameState
        }
        chain[depth] = x
        depth += 1
        x = g.FrameStateAt(x).parent
    }
    var parent := helios_ir.NoFrameState
    var d := depth
    for d > 0 {
        d -= 1
        st := *g.FrameStateAt(chain[d])
        if st.pending != helios_ir.NoReg {
            return helios_ir.NoFrameState
        }
        vals.Clear()
        for i in 0..int(st.nvalues) {
            v := LoptEntryValue(&*g, tree, l, entry, g.FrameStateValue(chain[d], i)) else { return helios_ir.NoFrameState }
            vals.Push(v) else { fail LoopOom() }
        }
        parent = try g.InternFrameState(st.code, st.offset, parent, st.pending, vals.Items())
    }
    return parent
}

// An integer constant of representation `rep` (`Int32` or `Word64`) with value `v` (wrapped to the width), placed
// just before node `at`.
LoptConstBefore(g: mut helios_ir.Graph, at: helios_ir.NodeId, rep: helios_ir.Rep, v: i64): layout.CompileError!helios_ir.NodeId {
    op := if rep == helios_ir.Rep.Word64 { helios_ir.Op.ConstWord64 } else { helios_ir.Op.ConstInt32 }
    imm := if rep == helios_ir.Rep.Word64 { Trunc[u64](v) } else { u64(Trunc[u32](Trunc[u64](v))) }
    k := try g.InsertBefore(at, op, rep, helios_ir.NoInputs)
    try g.SetImm(k, imm)
    return k
}

// Saves the phi operands block `s` receives on its edge from `p` (the first such edge), so a terminator change that
// drops and re-adds the edge can refill them (`SetTerminator`'s contract, HE0's notes). Fails when `p -> s` is no
// edge, rather than leave the refilled phis' operands unset.
LoptSaveEdge(g: &helios_ir.Graph, p: helios_ir.BlockId, s: helios_ir.BlockId, out: mut List[helios_ir.NodeId]): layout.CompileError!void {
    out.Clear()
    slot := g.PredIndex(s, p) else { fail layout.CompileError.Internal() }
    var phi := g.FirstPhi(s)
    for phi != helios_ir.NoNode {
        if slot >= g.InputCount(phi) {
            fail layout.CompileError.Internal()
        }
        out.Push(g.Input(phi, slot)) else { fail LoopOom() }
        phi = g.Next(phi)
    }
}

// Refills the phi operands of block `s` for its edge from `p` with `vals` (saved by `LoptSaveEdge`, in phi order).
LoptFillEdge(g: mut helios_ir.Graph, p: helios_ir.BlockId, s: helios_ir.BlockId, vals: []helios_ir.NodeId): layout.CompileError!void {
    slot := g.PredIndex(s, p) else { fail layout.CompileError.Internal() }
    var phi := g.FirstPhi(s)
    var k := 0
    for phi != helios_ir.NoNode && k < vals.Len() {
        try g.SetInput(phi, slot, vals[k])
        phi = g.Next(phi)
        k += 1
    }
}

// Ends block `b` with a `Jump` to its successor `k`, keeping the phi operands that successor had for the edge.
LoptFoldTo(g: mut helios_ir.Graph, b: helios_ir.BlockId, k: u32, scratch: mut List[helios_ir.NodeId]): layout.CompileError!void {
    succs := g.Succs(b)
    if int(k) >= succs.Len() {
        fail layout.CompileError.Internal()
    }
    s := succs[int(k)]
    try LoptSaveEdge(&*g, b, s, scratch)
    _ = try g.SetJump(b, s)
    try LoptFillEdge(g, b, s, scratch.Items())
}
