// Why: Peels one iteration of small innermost loops to enable invariant-check elimination and eliminate loop-entry boxing mismatches.
// What: `LoptPeel` (`New`, `Peeled`, `SteppedPass`).
// How: Peels loops under `LoptPeelLimit` (200 nodes) that either execute a loop-invariant check on every iteration or carry a tagged header phi whose back-edge boxes share one representation differing from entry; relies on `CloneLoop` and leaves the loop for re-shaping.

import helios_ir
import layout

/// The peeling pass's state (see the file comment).
export view struct LoptPeel {
    arena: &Arena
    facts: LoptFacts
    // Per loop id of `facts`: the nodes a copy of the loop holds.
    sizes: []int
    // The innermost loops' headers when the pass started.
    headers: []helios_ir.BlockId
    next: int
    peeled: int
    stale: bool
    entries: List[helios_ir.NodeId]
}

/// The pass's state for `g` in `a`.
export LoptPeel.New(a: &Arena, g: &helios_ir.Graph): layout.CompileError!LoptPeel from a {
    facts := try LoptFacts.Build(a, g)
    sizes := try LoptCloneSizes(g, &facts, a)
    headers := try LoptInnermostHeaders(&facts.tree, a)
    return LoptPeel(arena: a, facts: facts, sizes: sizes, headers: headers, next: 0, peeled: 0, stale: false, entries: List[helios_ir.NodeId].New(a))
}

/// The number of loops peeled.
export LoptPeel.Peeled(&self): int {
    return self.peeled
}

impl SteppedPass for LoptPeel {
    /// Decides up to `budget` loops; a peel ends the step.
    Step(mut self, g: mut helios_ir.Graph, budget: int): layout.CompileError!StepResult {
        var left := if budget < 1 { 1 } else { budget }
        for left > 0 && self.next < self.headers.Len() {
            h := self.headers[self.next]
            self.next += 1
            left -= 1
            if self.stale {
                self.facts = try LoptFacts.Build(self.arena, &*g)
                self.sizes = try LoptCloneSizes(&*g, &self.facts, self.arena)
                self.stale = false
            }
            l := LoptLoopOf(&*g, &self.facts.tree, h)
            if l == NoLoop || !LoptShaped(&*g, &self.facts.tree, l) || self.sizes[int(l)] > LoptPeelLimit {
                continue
            }
            if LoptPeelWanted(&*g, &self.facts, l) {
                try self.Peel(g, l)
                self.peeled += 1
                self.stale = true
                left = 0
            }
        }
        return if self.next < self.headers.Len() { StepResult.More } else { StepResult.Done }
    }
}

// True when loop `l` meets the file comment's condition (a) or (b).
LoptPeelWanted(g: &helios_ir.Graph, f: &LoptFacts, l: LoopId): bool {
    return LoptHasEveryIterationCheck(g, f, l) || LoptHasMixedPhi(g, &f.tree, l)
}

// Condition (a): a check on invariant values in a block that dominates every latch.
LoptHasEveryIterationCheck(g: &helios_ir.Graph, f: &LoptFacts, l: LoopId): bool {
    for b in f.tree.Body(l) {
        if !IvDominatesLatches(&f.dom, &f.tree, l, b) {
            continue
        }
        var n := g.First(b)
        for n != helios_ir.NoNode {
            if g.NodeAt(n).effect == helios_ir.Effect.Check && g.InputCount(n) > 0 && LoptAllInvariant(g, &f.tree, l, n) {
                return true
            }
            n = g.Next(n)
        }
    }
    return false
}

// True when every operand of `n` is invariant in loop `l`.
LoptAllInvariant(g: &helios_ir.Graph, tree: &LoopTree, l: LoopId, n: helios_ir.NodeId): bool {
    for k in 0..g.InputCount(n) {
        opd := g.Input(n, k)
        if opd == helios_ir.NoNode || int(opd) >= g.NodeCount() || g.IsDead(opd) || !IvIsInvariant(g, tree, l, opd) {
            return false
        }
    }
    return true
}

// Condition (b): a tagged header phi whose back-edge inputs are boxed from one representation and whose entry input
// is not.
LoptHasMixedPhi(g: &helios_ir.Graph, tree: &LoopTree, l: LoopId): bool {
    h := tree.LoopAt(l).header
    entry := IvEntryEdge(g, tree, l) else { return false }
    var phi := g.FirstPhi(h)
    for phi != helios_ir.NoNode {
        if g.RepOf(phi) == helios_ir.Rep.Tagged && g.InputCount(phi) == g.Preds(h).Len() && LoptPhiMixed(g, phi, entry) {
            return true
        }
        phi = g.Next(phi)
    }
    return false
}

// True when tagged phi `phi`'s back-edge inputs (all but `entry`, the phi itself aside) are boxes of one
// representation and its entry input is not.
LoptPhiMixed(g: &helios_ir.Graph, phi: helios_ir.NodeId, entry: int): bool {
    var back := helios_ir.Rep.None
    for k in 0..g.InputCount(phi) {
        x := IvStrip(g, g.Input(phi, k))
        if k == entry || x == phi {
            continue
        }
        r := LoptBoxedRep(g, x)
        if r == helios_ir.Rep.Tagged || (back != helios_ir.Rep.None && r != back) {
            return false
        }
        back = r
    }
    return back != helios_ir.Rep.None && LoptBoxedRep(g, IvStrip(g, g.Input(phi, entry))) != back
}

// The representation stripped value `x` was boxed from, or `Tagged` when it is no box.
LoptBoxedRep(g: &helios_ir.Graph, x: helios_ir.NodeId): helios_ir.Rep {
    if x == helios_ir.NoNode || int(x) >= g.NodeCount() || g.IsDead(x) || g.InputCount(x) != 1 {
        return helios_ir.Rep.Tagged
    }
    return match g.Op(x) {
        .BoxInt32 | .BoxUint32 | .BoxFloat64 | .BoxBit | .BoxIndex {
            v := g.Input(x, 0)
            if v == helios_ir.NoNode || int(v) >= g.NodeCount() || g.IsDead(v) { helios_ir.Rep.Tagged } else { g.RepOf(v) }
        }
        _ { helios_ir.Rep.Tagged }
    }
}

// Peels one iteration of shaped loop `l` (see the file comment).
LoptPeel.Peel(mut self, g: mut helios_ir.Graph, l: LoopId): layout.CompileError!void {
    pre := self.facts.tree.LoopAt(l).preheader
    h := self.facts.tree.LoopAt(l).header
    // The header phis' entry values, before the preheader's edge moves to the copy.
    try LoptSaveEdge(&*g, pre, h, mut self.entries)
    clone := try CloneLoop(g, &self.facts.tree, l, h, self.arena)
    copy := clone.Header()
    _ = try g.SetJump(pre, copy)
    try LoptFillEdge(g, pre, copy, self.entries.Items())
}
