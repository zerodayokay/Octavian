// Loop optimizations (engine docs 6.9's table; L7-11), over HX04's loop tree (loop.mk), `CloneLoop`
// (loop_clone.mk) and HX10's induction variables and ranges (iv.mk, rng_analysis.mk). This file holds what the five
// passes share; each pass has its own file:
//
// - `LoptOverflow` (lopt_overflow.mk): the `NoOverflow` check on `i + c` of a basic induction variable removed when
// the trip bound and range analysis prove `i + c` stays in int32.
// - `LoptStrength` (lopt_strength.mk): a derived induction variable used as an index or byte offset becomes its own
// phi with an additive step.
// - `LoptLicm` (lopt_licm.mk): skeleton loads with an invariant address that nothing in the loop may write move to
// the preheader, the guards that make them valid with them under `Hoist`.
// - `LoptPeel` (lopt_peel.mk): one iteration peeled for an invariant check every iteration runs, or a header phi
// whose entry and back-edge values are boxed from different representations.
// - `LoptUnroll` (lopt_unroll.mk): counted loops of at most 50 nodes with no call unrolled by 2 or 4, the original
// loop kept as the remainder loop.
//
// Every pass is a `SteppedPass` whose unit is one loop. A pass that changes the CFG (peeling, unrolling) snapshots its
// candidate loops by header block when it starts, rebuilds the loop facts after each change and ends its step there,
// so its result does not depend on the budget and one step does at most one O(graph) rebuild (12 8.3). Each pass's
// own work is linear in the loop's nodes; rebuilding the facts and `CloneLoop`'s own dominator computation are linear
// in the graph, once per changed loop (status: open item).
//
// Pipeline (12 6.1): peeling is step 3 (after `LoopShape`, which runs again after it), the other four step 8 (after
// step 7's `RangeRefine` and bounds-check elimination), in the order overflow, strength, load motion, unrolling.

import helios_ir
import layout
import oct_front.spectrum.sem
import oct_heap.cage

/// Peeling's body limit in nodes (12 6.9: "bodies above 200 nodes are not peeled"; a target, a tuning constant:
/// status, coordinator deltas).
export const LoptPeelLimit: int = 200

/// Unrolling's body limit in placed nodes (12 6.9: "at most 50 nodes"; a target).
export const LoptUnrollLimit: int = 50

/// Default node budget for an unrolled loop body.
export const LoptUnrollTarget: int = 60

// A short read-only loop with several possible receiver shapes benefits
// from independent branch histories at adjacent dispatch sites.
const LoptDispatchTarget: int = 96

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

// What a loop's nodes may do to memory (12 6.6, 6.9; 04 14.7; 01 E6/E7; per-slot global aliasing).
struct LoptEffects {
    // Non-`StoreGlobal` write/call classes (plus every typed-array view class when it holds an `Atomic`,
    // `StoreTypedArray`, `VecStore` or any `Call`; 04 14.7, ). Global slot writes live in `global_writes`.
    writes: helios_ir.LocSet
    // Exact global slots written by `StoreGlobal`, or `all = true` if any other write/call may alias `Globals`.
    global_writes: helios_ir.GlobalSlotSet
    // True when it holds a call other than its back-edge `Poll` or `CallRuntime("StringConcat")` ( unroll).
    calls: bool
    // True when it holds a call that may run JS or mutate arbitrary memory (excludes pure-alloc runtime helpers
    // with `!CallMayRunScript && locs.IsEmpty` such as `StringConcat`).
    runs_script: bool
    // True when a write or call may alter word 0 header fields (shape, elements kind, brand).
    writes_header: bool
    // True when a write or call may detach/resize a typed-array buffer.
    kills_attached: bool
    // True when any node in the loop is a safepoint (`Alloc*`, `CallMayCollect`, `Poll`, JS/fast call).
    safepoint: bool
    // True when the loop holds any `StoreElement`.
    has_store_elements: bool
    // A load dispatches on more than one shape.
    has_dispatch: bool
    // Any call or write, including a store to a known global slot.
    has_write: bool
    // True when the loop holds an `Op.Poll` node.
    has_poll: bool
    // True when the loop holds `Op.CallRuntime("StringConcat")` (inline-fast-pathed rope concat; /).
    has_string_concat: bool
}

// The effects of loop `l`'s nodes, nested loops' included. O(body nodes).
LoptEffectsOf(g: &helios_ir.Graph, tree: &LoopTree, l: LoopId): LoptEffects {
    var w := helios_ir.LocSet.Empty()
    var gw := helios_ir.GlobalSlotSet.Empty()
    var calls := false
    var runs_script := false
    var writes_header := false
    var kills_attached := false
    var safepoint := false
    var has_store_elements := false
    var has_dispatch := false
    var has_write := false
    var has_poll := false
    var has_string_concat := false
    for b in tree.Body(l) {
        var n := g.First(b)
        for n != helios_ir.NoNode {
            nd := g.NodeAt(n)
            if nd.effect == helios_ir.Effect.Write || nd.effect == helios_ir.Effect.Call {
                has_write = true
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
            if nd.op == helios_ir.Op.LoadPropPoly || nd.op == helios_ir.Op.LoadPropMega {
                has_dispatch = true
            }
            if nd.op == helios_ir.Op.Poll {
                has_poll = true
            }
            is_str_concat := nd.op == helios_ir.Op.CallRuntime &&
                nd.imm < Cast[u64](sem.RtEffects.Len()) &&
                sem.RtEffects[Cast[int](nd.imm)].name == "StringConcat"
            if is_str_concat {
                has_string_concat = true
            }
            is_non_poll_call := nd.effect == helios_ir.Effect.Call && nd.op != helios_ir.Op.Poll
            pure_alloc_call := is_non_poll_call && nd.op == helios_ir.Op.CallRuntime && (nd.flags & helios_ir.CallMayRunScript) == 0 && nd.locs.IsEmpty()
            if is_non_poll_call {
                if !is_str_concat {
                    calls = true
                }
                if !pure_alloc_call {
                    runs_script = true
                }
            }
            if (nd.op == helios_ir.Op.StoreField && nd.imm < cage.OffElements) || nd.op == helios_ir.Op.StoreRaw || (is_non_poll_call && !pure_alloc_call) {
                writes_header = true
            }
            if nd.op == helios_ir.Op.StoreRaw || (nd.op != helios_ir.Op.Poll && nd.locs.MayAlias(helios_ir.LocSet.BufferState())) || (is_non_poll_call && !pure_alloc_call) {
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
        runs_script: runs_script,
        writes_header: writes_header,
        kills_attached: kills_attached,
        safepoint: safepoint,
        has_store_elements: has_store_elements,
        has_dispatch: has_dispatch,
        has_write: has_write,
        has_poll: has_poll,
        has_string_concat: has_string_concat,
    )
}

// True for zero-cost cast/copy/unbox/overflow-flag pseudo-ops excluded from unroll body-size budgets.
LoptZeroCostOp(op: helios_ir.Op): bool {
    return match op {
        .Int32ToUint32 | .Uint32ToInt32 | .Uint32ToWord64 | .Word64ToInt32 |
            .Index32ToWord64 | .BitToInt32 | .UnboxInt32 | .UnboxIndex | .Copy | .Refine |
            .Int32AddFits | .Int32SubFits | .Int32MulFits | .Int32NegFits { true }
        _ { false }
    }
}

// True when placed node `n` emits zero extra machine instructions (cast/copy pseudo-ops, or an overflow `Guard`
// paired with `*Fits` that lowers into a single fused `jo` after its arithmetic instruction).
LoptZeroCostNode(g: &helios_ir.Graph, n: helios_ir.NodeId): bool {
    op := g.Op(n)
    if LoptZeroCostOp(op) {
        return true
    }
    if op == helios_ir.Op.Guard && g.InputCount(n) >= 1 {
        c := g.Resolve(g.Input(n, 0))
        if c != helios_ir.NoNode && int(c) < g.NodeCount() && !g.IsDead(c) {
            return match g.Op(c) {
                .Int32AddFits | .Int32SubFits | .Int32MulFits | .Int32NegFits { true }
                _ { false }
            }
        }
    }
    return false
}

// Ensures any placed zero-input pure constant reachable from `root` (directly or through detached pure ops)
// that currently sits inside loop `l` is hoisted right before `before` (preserving SSA dominance).
LoptEnsureConstsBefore(g: mut helios_ir.Graph, tree: &LoopTree, l: LoopId, root: helios_ir.NodeId, before: helios_ir.NodeId): layout.CompileError!void {
    if before == helios_ir.NoNode || root == helios_ir.NoNode {
        return
    }
    var stack: [32]helios_ir.NodeId = [0; 32]
    var top := 0
    var seen := 0
    stack[0] = g.Resolve(root)
    top = 1
    for top > 0 && seen < 32 {
        top -= 1
        x := stack[top]
        if x == helios_ir.NoNode || int(x) >= g.NodeCount() || g.IsDead(x) {
            continue
        }
        seen += 1
        b := g.NodeAt(x).block
        if b == helios_ir.DeadBlock {
            continue
        }
        if b != helios_ir.NoBlock {
            if tree.Contains(l, b) && g.InputCount(x) == 0 && helios_ir.Info(g.Op(x)).pure {
                try g.Unlink(x)
                try g.PlaceBefore(x, before)
            }
            continue
        }
        for k in 0..g.InputCount(x) {
            if top < 32 {
                stack[top] = g.Input(x, k)
                top += 1
            }
        }
    }
}

// The placed nodes of loop `l`'s blocks, phis and terminators included (excluding zero-cost casts/copies and
// empty fallthrough jump trampolines): unrolling's size (step 8 runs after elaboration, so every node is placed).
LoptBodySize(g: &helios_ir.Graph, tree: &LoopTree, l: LoopId): int {
    var k := 0
    for b in tree.Body(l) {
        var n := g.FirstPhi(b)
        var has_phi := false
        for n != helios_ir.NoNode {
            has_phi = true
            k += 1
            n = g.Next(n)
        }
        n = g.First(b)
        var has_body := false
        for n != helios_ir.NoNode {
            has_body = true
            if !LoptZeroCostNode(g, n) {
                k += 1
            }
            n = g.Next(n)
        }
        t := g.Terminator(b)
        if t != helios_ir.NoNode && (has_phi || has_body || g.Op(t) != helios_ir.Op.Jump) {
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

// True when block `b` is live, has a terminator, and every phi has `Preds(b).Len` live inputs (G1).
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

// Re-interns frame state `fs` at the entry edge `entry` of loop `l` (substituting every header phi with its entry
// operand), returning `NoFrameState` if any frame is too deep, has a pending call result, or names a body value.
LoptRebuildEntryState(g: mut helios_ir.Graph, tree: &LoopTree, l: LoopId, entry: int, fs: helios_ir.FrameStateId, vals: mut List[helios_ir.NodeId]): layout.CompileError!helios_ir.FrameStateId {
    if fs == helios_ir.NoFrameState {
        return helios_ir.NoFrameState
    }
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
    pre := tree.LoopAt(l).preheader
    pt := if pre != helios_ir.NoBlock && !g.BlockAt(pre).dead { g.Terminator(pre) } else { helios_ir.NoNode }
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
            if pt != helios_ir.NoNode {
                try LoptEnsureConstsBefore(g, tree, l, v, pt)
            }
            vals.Push(v) else { fail LoopOom() }
        }
        parent = try g.InternFrameState(st.code, st.offset, parent, st.pending, vals.Items())
    }
    return parent
}

// Structural description of a verified `LoptGlobalSink.TryStripMine` inner chunk loop (`oh -> pre -> h -> outer_latch -> oh`).
struct LoptStripChunkMatch {
    parent: LoopId
    outer_header: helios_ir.BlockId
    outer_latch: helios_ir.BlockId
    preheader: helios_ir.BlockId
    outer_phi: helios_ir.NodeId
    inner_phi: helios_ir.NodeId
    chunk_end: helios_ir.NodeId
    outer_bound: helios_ir.NodeId
}

// Recognizes a genuine `LoptGlobalSink.TryStripMine` inner chunk loop `l`:
// - `oh -> pre (chunk_prep) -> h (ih) -> outer_latch -> oh`
// - `pre` computes `chunk_end = Word64ToInt32(Word64Add(Int32ToWord64(outer_phi), Select(Word64Lt(rem, kspan), rem, kspan)))`
// where `rem = Word64Sub(Int32ToWord64(obound), Int32ToWord64(outer_phi))` and `1 <= kspan <= GlobalSinkStride`
// - `oh`'s branch onto `pre` proves `outer_phi < obound` (so `take >= 1`, guaranteeing >= 1 inner iteration and no wrap).
LoptMatchStripMinedChunk(g: &helios_ir.Graph, tree: &LoopTree, l: LoopId): ?LoptStripChunkMatch {
    lp := tree.LoopAt(l)
    parent := lp.parent
    if parent == NoLoop || lp.preheader == helios_ir.NoBlock || tree.Exits(l).Len() != 1 || tree.Latches(parent).Len() != 1 {
        return none
    }
    pre := lp.preheader
    h := lp.header
    oh := tree.LoopAt(parent).header
    outer_latch := tree.Latches(parent)[0]
    if !tree.Contains(parent, pre) || g.Preds(pre).Len() != 1 || g.Preds(pre)[0] != oh || g.FirstPhi(pre) != helios_ir.NoNode {
        return none
    }
    pt := g.Terminator(pre)
    if pt == helios_ir.NoNode || g.Op(pt) != helios_ir.Op.Jump || g.Succs(pre).Len() != 1 || g.Succs(pre)[0] != h {
        return none
    }
    ex := tree.Exits(l)[0]
    if ex.from != h || ex.to != outer_latch {
        return none
    }
    lt := g.Terminator(outer_latch)
    if lt == helios_ir.NoNode || g.Op(lt) != helios_ir.Op.Jump || g.Succs(outer_latch).Len() != 1 || g.Succs(outer_latch)[0] != oh {
        return none
    }
    entry := IvEntryEdge(g, tree, l) else { return none }
    ht := g.Terminator(h)
    if ht == helios_ir.NoNode || g.Op(ht) != helios_ir.Op.Branch || g.Succs(h).Len() != 2 || g.InputCount(ht) < 1 {
        return none
    }
    exit_s := ex.succ
    if exit_s > 1 {
        return none
    }
    var icond := IvStrip(g, g.Input(ht, 0))
    var ineg := false
    if icond != helios_ir.NoNode && !g.IsDead(icond) && g.Op(icond) == helios_ir.Op.BitNot && g.InputCount(icond) == 1 {
        ineg = true
        icond = IvStrip(g, g.Input(icond, 0))
    }
    if icond == helios_ir.NoNode || g.IsDead(icond) || g.Op(icond) != helios_ir.Op.Int32Lt || g.InputCount(icond) != 2 {
        return none
    }
    if (exit_s == 1) == ineg {
        return none
    }
    inner_phi := IvStrip(g, g.Input(icond, 0))
    chunk_end := IvStrip(g, g.Input(icond, 1))
    if inner_phi == helios_ir.NoNode || g.IsDead(inner_phi) || g.Op(inner_phi) != helios_ir.Op.Phi ||
        g.NodeAt(inner_phi).block != h || g.RepOf(inner_phi) != helios_ir.Rep.Int32 || entry >= g.InputCount(inner_phi) {
        return none
    }
    outer_phi := IvStrip(g, g.Input(inner_phi, entry))
    if outer_phi == helios_ir.NoNode || g.IsDead(outer_phi) || g.Op(outer_phi) != helios_ir.Op.Phi ||
        g.NodeAt(outer_phi).block != oh || g.RepOf(outer_phi) != helios_ir.Rep.Int32 {
        return none
    }
    if chunk_end == helios_ir.NoNode || g.IsDead(chunk_end) || g.NodeAt(chunk_end).block != pre ||
        g.Op(chunk_end) != helios_ir.Op.Word64ToInt32 || g.InputCount(chunk_end) != 1 {
        return none
    }
    end64 := IvStrip(g, g.Input(chunk_end, 0))
    if end64 == helios_ir.NoNode || g.IsDead(end64) || g.NodeAt(end64).block != pre ||
        g.Op(end64) != helios_ir.Op.Word64Add || g.InputCount(end64) != 2 {
        return none
    }
    a0 := IvStrip(g, g.Input(end64, 0))
    a1 := IvStrip(g, g.Input(end64, 1))
    var iv64 := helios_ir.NoNode
    var take := helios_ir.NoNode
    if a0 != helios_ir.NoNode && !g.IsDead(a0) && g.Op(a0) == helios_ir.Op.Int32ToWord64 && g.InputCount(a0) == 1 && IvStrip(g, g.Input(a0, 0)) == outer_phi {
        iv64 = a0
        take = a1
    } else if a1 != helios_ir.NoNode && !g.IsDead(a1) && g.Op(a1) == helios_ir.Op.Int32ToWord64 && g.InputCount(a1) == 1 && IvStrip(g, g.Input(a1, 0)) == outer_phi {
        iv64 = a1
        take = a0
    } else {
        return none
    }
    if take == helios_ir.NoNode || g.IsDead(take) || g.NodeAt(take).block != pre ||
        g.Op(take) != helios_ir.Op.Select || g.InputCount(take) != 3 {
        return none
    }
    lt_span := IvStrip(g, g.Input(take, 0))
    rem := IvStrip(g, g.Input(take, 1))
    kspan := IvStrip(g, g.Input(take, 2))
    if lt_span == helios_ir.NoNode || g.IsDead(lt_span) || g.Op(lt_span) != helios_ir.Op.Word64Lt || g.InputCount(lt_span) != 2 ||
        IvStrip(g, g.Input(lt_span, 0)) != rem || IvStrip(g, g.Input(lt_span, 1)) != kspan {
        return none
    }
    if kspan == helios_ir.NoNode || g.IsDead(kspan) || g.Op(kspan) != helios_ir.Op.ConstWord64 {
        return none
    }
    kv := g.NodeAt(kspan).imm
    if kv < 1 || kv > GlobalSinkStride {
        return none
    }
    if rem == helios_ir.NoNode || g.IsDead(rem) || g.NodeAt(rem).block != pre ||
        g.Op(rem) != helios_ir.Op.Word64Sub || g.InputCount(rem) != 2 {
        return none
    }
    b64 := IvStrip(g, g.Input(rem, 0))
    sub_rhs := IvStrip(g, g.Input(rem, 1))
    rhs_ok := sub_rhs == iv64 || (sub_rhs != helios_ir.NoNode && !g.IsDead(sub_rhs) &&
        g.Op(sub_rhs) == helios_ir.Op.Int32ToWord64 && g.InputCount(sub_rhs) == 1 && IvStrip(g, g.Input(sub_rhs, 0)) == outer_phi)
    if !rhs_ok || b64 == helios_ir.NoNode || g.IsDead(b64) || g.Op(b64) != helios_ir.Op.Int32ToWord64 || g.InputCount(b64) != 1 {
        return none
    }
    obound := IvStrip(g, g.Input(b64, 0))
    if obound == helios_ir.NoNode || g.IsDead(obound) || g.RepOf(obound) != helios_ir.Rep.Int32 {
        return none
    }
    // Verify `oh`'s branch onto `pre` proves `outer_phi < obound`.
    oht := g.Terminator(oh)
    if oht == helios_ir.NoNode || g.Op(oht) != helios_ir.Op.Branch || g.Succs(oh).Len() != 2 || g.InputCount(oht) < 1 {
        return none
    }
    pre_s := if g.Succs(oh)[0] == pre { 0 } else if g.Succs(oh)[1] == pre { 1 } else { return none }
    var oc := IvStrip(g, g.Input(oht, 0))
    var oneg := false
    if oc != helios_ir.NoNode && !g.IsDead(oc) && g.Op(oc) == helios_ir.Op.BitNot && g.InputCount(oc) == 1 {
        oneg = true
        oc = IvStrip(g, g.Input(oc, 0))
    }
    if oc == helios_ir.NoNode || g.IsDead(oc) || g.InputCount(oc) != 2 {
        return none
    }
    oc0 := IvStrip(g, g.Input(oc, 0))
    oc1 := IvStrip(g, g.Input(oc, 1))
    proves_lt := (g.Op(oc) == helios_ir.Op.Int32Lt && oc0 == outer_phi && oc1 == obound && ((pre_s == 0) != oneg)) ||
        (g.Op(oc) == helios_ir.Op.Int32Le && oc0 == obound && oc1 == outer_phi && ((pre_s == 1) != oneg))
    if !proves_lt {
        return none
    }
    return some(LoptStripChunkMatch(
        parent: parent,
        outer_header: oh,
        outer_latch: outer_latch,
        preheader: pre,
        outer_phi: outer_phi,
        inner_phi: inner_phi,
        chunk_end: chunk_end,
        outer_bound: obound,
    ))
}

// Unwraps a 1-input `LoopShape` exit phi placed in `outer_latch` back to its inner-loop value.
LoptUnwrapExitPhi(g: &helios_ir.Graph, outer_latch: helios_ir.BlockId, v: helios_ir.NodeId): helios_ir.NodeId {
    if v != helios_ir.NoNode && int(v) < g.NodeCount() && !g.IsDead(v) &&
        g.Op(v) == helios_ir.Op.Phi && g.NodeAt(v).block == outer_latch && g.InputCount(v) == 1 {
        return g.Input(v, 0)
    }
    return v
}

// True when `v` is a `Box*` node placed in `outer_latch` wrapping an operand valid at `l`'s entry edge.
LoptStripBoxEntryInput(g: &helios_ir.Graph, tree: &LoopTree, l: LoopId, entry: int, outer_latch: helios_ir.BlockId, v: helios_ir.NodeId): ?helios_ir.NodeId {
    if v == helios_ir.NoNode || int(v) >= g.NodeCount() || g.IsDead(v) || g.NodeAt(v).block != outer_latch || g.InputCount(v) != 1 {
        return none
    }
    is_box := match g.Op(v) {
        .BoxInt32 | .BoxFloat64 | .BoxUint32 | .BoxBit | .BoxIndex { true }
        _ { false }
    }
    if !is_box {
        return none
    }
    return LoptEntryValue(g, tree, l, entry, LoptUnwrapExitPhi(g, outer_latch, g.Input(v, 0)))
}

// For a verified `LoptGlobalSink.TryStripMine` inner chunk loop `l`, derives `chunk_prep`'s entry frame state from
// `outer_latch`'s `Op.Poll` frame state (whose resume PC is at the outer loop header BEFORE `outer_phi < outer_bound`,
// never an inside-body PC), remapping `ih`'s phis and `outer_latch` box wrappers back to `oh`'s header phis.
LoptStripMinedEntryState(g: mut helios_ir.Graph, tree: &LoopTree, l: LoopId, entry: int, vals: mut List[helios_ir.NodeId]): layout.CompileError!helios_ir.FrameStateId {
    m := LoptMatchStripMinedChunk(&*g, tree, l) else { return helios_ir.NoFrameState }
    var poll_fs := helios_ir.NoFrameState
    var pn := g.First(m.outer_latch)
    for pn != helios_ir.NoNode {
        if g.Op(pn) == helios_ir.Op.Poll && g.NodeAt(pn).frame_state != helios_ir.NoFrameState {
            poll_fs = g.NodeAt(pn).frame_state
            break
        }
        pn = g.Next(pn)
    }
    if poll_fs == helios_ir.NoFrameState {
        return helios_ir.NoFrameState
    }
    var chain: [RngMaxFrames]helios_ir.FrameStateId = [0; RngMaxFrames]
    var depth := 0
    var x := poll_fs
    for x != helios_ir.NoFrameState {
        if int(x) >= g.FrameStateCount() || depth == RngMaxFrames {
            return helios_ir.NoFrameState
        }
        st := g.FrameStateAt(x)
        if st.pending != helios_ir.NoReg {
            return helios_ir.NoFrameState
        }
        for i in 0..int(st.nvalues) {
            v := g.FrameStateValue(x, i)
            uv := LoptUnwrapExitPhi(&*g, m.outer_latch, v)
            if LoptEntryValue(&*g, tree, l, entry, uv).IsNone() &&
                LoptStripBoxEntryInput(&*g, tree, l, entry, m.outer_latch, v).IsNone() {
                return helios_ir.NoFrameState
            }
        }
        chain[depth] = x
        depth += 1
        x = st.parent
    }
    pt := g.Terminator(m.preheader)
    var parent := helios_ir.NoFrameState
    var d := depth
    for d > 0 {
        d -= 1
        st := *g.FrameStateAt(chain[d])
        vals.Clear()
        for i in 0..int(st.nvalues) {
            v := g.FrameStateValue(chain[d], i)
            uv := LoptUnwrapExitPhi(&*g, m.outer_latch, v)
            mv := if ev := LoptEntryValue(&*g, tree, l, entry, uv) {
                try LoptEnsureConstsBefore(g, tree, l, ev, pt)
                ev
            } else {
                in_ev := LoptStripBoxEntryInput(&*g, tree, l, entry, m.outer_latch, v) else { return helios_ir.NoFrameState }
                try LoptEnsureConstsBefore(g, tree, l, in_ev, pt)
                bop := g.Op(v)
                bimm := g.NodeAt(v).imm
                bn := try g.InsertBefore(pt, bop, helios_ir.Rep.Tagged, &[in_ev])
                if bop == helios_ir.Op.BoxIndex {
                    try g.SetImm(bn, bimm)
                }
                bn
            }
            vals.Push(mv) else { fail LoopOom() }
        }
        parent = try g.InternFrameState(st.code, st.offset, parent, st.pending, vals.Items())
    }
    return parent
}

// The frame state at loop `l`'s entry, interned: its own poll's (`LoptPollState`) with every header phi read on the
// entry edge, as 6.8's hoisting builds it (or, for a strip-mined inner chunk loop whose parent loop owns `Poll`,
// its first pre-effect check's entry state); `NoFrameState` otherwise. `vals` is scratch.
LoptEntryState(g: mut helios_ir.Graph, tree: &LoopTree, l: LoopId, vals: mut List[helios_ir.NodeId]): layout.CompileError!helios_ir.FrameStateId {
    entry := IvEntryEdge(&*g, tree, l) else { return helios_ir.NoFrameState }
    fs := LoptPollState(&*g, tree, l)
    if fs != helios_ir.NoFrameState {
        return try LoptRebuildEntryState(g, tree, l, entry, fs, vals)
    }
    return try LoptStripMinedEntryState(g, tree, l, entry, vals)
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
