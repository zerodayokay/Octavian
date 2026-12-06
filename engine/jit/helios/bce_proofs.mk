// Why: Implements interval and induction-variable bounds proofs along with independent post-pass proof re-verification.
// What: `BceIntervalHolds`, `BceProveInterval`, `BceInductionShape`, `BceProveInduction`, `BceAtMost`, and `BceRecheck`.
// How: Reads only the graph and `BceFacts` so optimization and verification reach identical decisions; proves `n <= len` via intervals, node identity, or loop-invariant length reload aliasing checks (`BceSameLoad`, `BceNoWriteBefore`).

import helios_ir
import layout

/// True when an index of interval `index` is, as a uint32, always below a length of interval `length`: both
/// non-empty, the index non-negative, below the length's least value, and both within uint32.
export BceIntervalHolds(index: Interval, length: Interval): bool {
    if index.IsEmpty() || length.IsEmpty() {
        return false
    }
    return index.lo >= 0 && index.hi < length.lo && length.hi <= RangeUint32Max
}

/// Proof 1: the intervals of the check's index and length prove it.
export BceProveInterval(f: &BceFacts, b: BceBounds): bool {
    return BceIntervalHolds(f.ranges.RangeOf(b.index), f.ranges.RangeOf(b.length))
}

/// The basic induction variable of the check at `block` with bounds `b` when it has proof 2's shape, all but
/// `n <= len`: an int32 index that renames a basic variable stepping by +1 from a start proven non-negative, whose
/// exit test `i < n` stays in the loop on an edge into a block other than the header, with that block as its one
/// predecessor's successor, dominating the check and every latch. None otherwise.
export BceInductionShape(f: &BceFacts, g: &helios_ir.Graph, block: helios_ir.BlockId, b: BceBounds): ?u32 {
    if b.index == helios_ir.NoNode || b.length == helios_ir.NoNode || g.IsDead(b.index) || g.IsDead(b.length) {
        return none
    }
    if g.RepOf(b.index) != helios_ir.Rep.Int32 || g.RepOf(b.length) != helios_ir.Rep.Uint32 {
        return none
    }
    if block == helios_ir.NoBlock || int(block) >= g.BlockCount() || g.BlockAt(block).dead || !f.rpo.Reachable(block) {
        return none
    }
    k := f.ivs.BasicOf(g, b.index)
    if k == NoIv {
        return none
    }
    iv := f.ivs.At(k)
    if iv.step != 1 || iv.bound == helios_ir.NoNode || iv.cmp != helios_ir.CmpCode.Lt || iv.on_next || iv.test_block == helios_ir.NoBlock || g.BlockAt(iv.test_block).dead {
        return none
    }
    if g.IsDead(iv.phi) || g.IsDead(iv.bound) || g.IsDead(iv.start) {
        return none
    }
    if g.RepOf(iv.phi) != helios_ir.Rep.Int32 || g.RepOf(iv.bound) != helios_ir.Rep.Int32 || g.RepOf(iv.start) != helios_ir.Rep.Int32 {
        return none
    }
    start := f.ranges.RangeOf(iv.start)
    if start.IsEmpty() || start.lo < 0 {
        return none
    }
    succs := g.Succs(iv.test_block)
    if int(iv.stay) >= succs.Len() {
        return none
    }
    s := succs[int(iv.stay)]
    l := iv.loop
    if s == helios_ir.NoBlock || g.BlockAt(s).dead || s == f.tree.LoopAt(l).header || g.Preds(s).Len() != 1 || !f.tree.Contains(l, block) || !f.dom.Dominates(s, block) {
        return none
    }
    for x in f.tree.Latches(l) {
        if !f.dom.Dominates(s, x) {
            return none
        }
    }
    return some(k)
}

/// Proof 2 (see bce.mk's file comment): the basic variable's phi when it proves the check, else none.
export BceProveInduction(f: &BceFacts, g: &helios_ir.Graph, block: helios_ir.BlockId, b: BceBounds): ?helios_ir.NodeId {
    k := BceInductionShape(f, g, block, b) else { return none }
    iv := f.ivs.At(k)
    if !BceAtMost(f, g, iv.loop, iv.bound, b.length) {
        return none
    }
    return some(iv.phi)
}

// The value a `Uint32ToInt32` of which `n` is, stripped, or `n` stripped: n <= that value always holds (a uint32 at
// 2^31 or more becomes negative).
RngBelowOf(g: &helios_ir.Graph, n: helios_ir.NodeId): helios_ir.NodeId {
    x := IvStrip(g, n)
    if x != helios_ir.NoNode && g.Op(x) == helios_ir.Op.Uint32ToInt32 {
        if g.InputCount(x) != 1 {
            return helios_ir.NoNode
        }
        u := IvStrip(g, g.Input(x, 0))
        if u == helios_ir.NoNode || g.IsDead(u) || g.RepOf(u) != helios_ir.Rep.Uint32 {
            return helios_ir.NoNode
        }
        return u
    }
    return x
}

/// True when the int32 bound `n` is at most length `len` throughout loop `l`: by intervals, by being one value, or by
/// `len` being an in-loop reload of the load `n` is, which nothing in the loop or before its entry may change.
export BceAtMost(f: &BceFacts, g: &helios_ir.Graph, l: LoopId, n: helios_ir.NodeId, len: helios_ir.NodeId): bool {
    if n == helios_ir.NoNode || len == helios_ir.NoNode || g.IsDead(n) || g.IsDead(len) {
        return false
    }
    if g.RepOf(n) != helios_ir.Rep.Int32 || g.RepOf(len) != helios_ir.Rep.Uint32 {
        return false
    }
    rn := f.ranges.RangeOf(n)
    rl := f.ranges.RangeOf(len)
    if !rn.IsEmpty() && !rl.IsEmpty() && rl.lo >= 0 && rl.hi <= RangeUint32Max && rn.hi <= rl.lo {
        return true
    }
    x := RngBelowOf(g, n)
    y := IvStrip(g, len)
    if x == helios_ir.NoNode || y == helios_ir.NoNode || g.IsDead(x) || g.IsDead(y) {
        return false
    }
    return x == y || BceSameLoad(f, g, l, x, y)
}

// True when `inner`, a load placed in loop `l`, reloads what load `outer`, placed before the loop, read: the same op,
// offset, location set and object, the object invariant, nothing in the loop that may write the class (or detach or
// resize a buffer), and nothing on the way from `outer` to the loop's entry that may.
BceSameLoad(f: &BceFacts, g: &helios_ir.Graph, l: LoopId, outer: helios_ir.NodeId, inner: helios_ir.NodeId): bool {
    if g.IsDead(outer) || g.IsDead(inner) {
        return false
    }
    op := g.Op(inner)
    if op != g.Op(outer) || (op != helios_ir.Op.LoadField && op != helios_ir.Op.StringLength) {
        return false
    }
    on := g.NodeAt(outer)
    inn := g.NodeAt(inner)
    if on.imm != inn.imm || on.locs.bits != inn.locs.bits || g.InputCount(outer) != 1 || g.InputCount(inner) != 1 {
        return false
    }
    if op == helios_ir.Op.LoadField && (inn.imm < 8 || inn.locs.IsEmpty()) {
        return false
    }
    if inn.block == helios_ir.NoBlock || inn.block == helios_ir.DeadBlock || on.block == helios_ir.NoBlock || on.block == helios_ir.DeadBlock {
        return false
    }
    if !f.tree.Contains(l, inn.block) || f.tree.Contains(l, on.block) {
        return false
    }
    obj := IvStrip(g, g.Input(inner, 0))
    if obj == helios_ir.NoNode || g.IsDead(obj) || obj != IvStrip(g, g.Input(outer, 0)) || !IvIsInvariant(g, &f.tree, l, g.Input(inner, 0)) {
        return false
    }
    class := inn.locs.Union(helios_ir.LocSet.BufferState())
    if f.LoopWrites(l).MayAlias(class) {
        return false
    }
    return BceNoWriteBefore(g, &f.tree, l, outer, class)
}

// The most nodes `BceNoWriteBefore` walks back (a target).
const RngWalkLimit: int = 256

// True when no node between load `load` and the entry of loop `l` (walking back from the end of the header's entry
// block through blocks with one predecessor) may write `class`.
BceNoWriteBefore(g: &helios_ir.Graph, tree: &LoopTree, l: LoopId, load: helios_ir.NodeId, class: helios_ir.LocSet): bool {
    entry := IvEntryEdge(g, tree, l) else { return false }
    var b := g.Preds(tree.LoopAt(l).header)[entry]
    if b == helios_ir.NoBlock || g.BlockAt(b).dead {
        return false
    }
    var n := g.Last(b)
    var walked := 0
    for walked < RngWalkLimit {
        if n == helios_ir.NoNode {
            preds := g.Preds(b)
            if preds.Len() != 1 {
                return false
            }
            b = preds[0]
            if b == helios_ir.NoBlock || g.BlockAt(b).dead {
                return false
            }
            n = g.Last(b)
            walked += 1
            continue
        }
        if n == load {
            return true
        }
        nd := g.NodeAt(n)
        if (nd.effect == helios_ir.Effect.Write || nd.effect == helios_ir.Effect.Call) && BceWriteLocs(nd).MayAlias(class) {
            return false
        }
        n = g.Prev(n)
        walked += 1
    }
    return false
}

// True when node `n` (constant or placed in a dominating block) can reach `block`.
BceValueReaches(f: &BceFacts, g: &helios_ir.Graph, n: helios_ir.NodeId, block: helios_ir.BlockId): bool {
    if n == helios_ir.NoNode || g.IsDead(n) {
        return false
    }
    nb := g.NodeAt(n).block
    if nb == helios_ir.NoBlock {
        return RngIsConst(g, n)
    }
    if nb == helios_ir.DeadBlock || int(nb) >= g.BlockCount() || g.BlockAt(nb).dead {
        return false
    }
    return f.dom.Dominates(nb, block)
}

/// True when recorded proof `p` still proves its removed check on `g` with facts `f` built from `g` after the
/// pass: the check is removed and is a `Bounds` check, and its proof, re-run for the exact values the check tests,
/// holds (an `Interval` proof's recorded intervals contain the ones `f` gives and prove the check). `search` is ABCD's
/// scratch state for `g`.
export BceRecheck(f: &BceFacts, g: &helios_ir.Graph, search: mut BceSearch, p: &BceProof): layout.CompileError!bool {
    if p.check == helios_ir.NoNode || int(p.check) >= g.NodeCount() || !g.IsDead(p.check) {
        return false
    }
    if p.block == helios_ir.NoBlock || int(p.block) >= g.BlockCount() || g.BlockAt(p.block).dead || !f.rpo.Reachable(p.block) {
        return false
    }
    b := BceBoundsOf(g, p.check) else { return false }
    if !BceValueReaches(f, g, b.index, p.block) || !BceValueReaches(f, g, b.length, p.block) {
        return false
    }
    return match p.kind {
        .Interval {
            ri := f.ranges.RangeOf(b.index)
            rl := f.ranges.RangeOf(b.length)
            !ri.IsEmpty() && !rl.IsEmpty() && ri.Within(p.index) && rl.Within(p.length) && BceIntervalHolds(p.index, p.length)
        }
        .Induction {
            phi := BceProveInduction(f, g, p.block, b) else { return false }
            phi == p.iv
        }
        .Abcd { try search.Prove(f, g, b) }
        .Hoist { BceHoistRecheck(f, g, p, b) }
    }
}
