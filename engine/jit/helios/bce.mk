// Why: Eliminates provably redundant bounds checks and hoists loop-invariant bounds checks out of reducible loops in Helios O2.
// What: `BceProofKind`, `BceProof`, `BceBounds`, `BceBoundsOf`, `BceFacts` (`Build`, `Start`, `LoopWrites`), `Bce` (`New`, `Proofs`, `CheckCount`, `SteppedPass`), and `BceRun`.
// How: Proves index safety via range intervals, monotonic +1 induction variables, or bounded ABCD difference-constraint search (`bce_abcd.mk`), recording each removal in `BceProof` for post-pass verification (`BceRecheck`); unremoved IV-indexed checks in preheadered loops are hoisted (`bce_hoist.mk`) while leaving cage masks untouched.

import helios_ir
import layout

/// Which bounds-check elimination proof removed a check.
export enum BceProofKind: u8 {
    /// Proof 1: the intervals.
    Interval
    /// Proof 2: a basic induction variable and its exit test.
    Induction
    /// Proof 3: ABCD's difference constraints.
    Abcd
    /// Not a proof that the check passes: it was hoisted to a preheader `Guard` of kind `Hoist` that implies it.
    Hoist
}

/// One removed check's recorded proof: the removed node, whose operands are the values it tested, and the facts
/// its proof used.
export struct BceProof {
    /// The removed check (removed from its block; its operands still name what it tested).
    export check: helios_ir.NodeId
    /// The block the check stood in.
    export block: helios_ir.BlockId
    /// The proof.
    export kind: BceProofKind
    /// `Interval`: the index's interval the proof used.
    export index: Interval
    /// `Interval`: the length's interval the proof used.
    export length: Interval
    /// `Induction` and `Hoist`: the basic induction variable's phi.
    export iv: helios_ir.NodeId
    /// `Hoist`: the preheader guard that replaced the check.
    export hoisted: helios_ir.NodeId
}

/// The values a `Bounds` check tests.
export struct BceBounds {
    /// The index, an `Int32` (read as a uint32) or a `Uint32`.
    export index: helios_ir.NodeId
    /// The length, a `Uint32`.
    export length: helios_ir.NodeId
    /// True for the split form (`Guard` on `Uint32Lt`), false for `CheckBounds`.
    export split: bool
}

/// The index and length that node `n` tests when it is a `Bounds` check in either form (see the file comment), or
/// none. Reads a removed check's operands too.
export BceBoundsOf(g: &helios_ir.Graph, n: helios_ir.NodeId): ?BceBounds {
    if n == helios_ir.NoNode || int(n) >= g.NodeCount() {
        return none
    }
    op := g.Op(n)
    if op == helios_ir.Op.CheckBounds && g.InputCount(n) == 2 {
        idx := g.Input(n, 0)
        len := g.Input(n, 1)
        if idx == helios_ir.NoNode || len == helios_ir.NoNode || g.IsDead(idx) || g.IsDead(len) {
            return none
        }
        if (g.RepOf(idx) != helios_ir.Rep.Int32 && g.RepOf(idx) != helios_ir.Rep.Uint32) || g.RepOf(len) != helios_ir.Rep.Uint32 {
            return none
        }
        return some(BceBounds(index: idx, length: len, split: false))
    }
    if op != helios_ir.Op.Guard || g.NodeAt(n).check != helios_ir.CheckKind.Bounds || g.InputCount(n) != 1 {
        return none
    }
    cond := g.Input(n, 0)
    if cond == helios_ir.NoNode || g.IsDead(cond) || g.Op(cond) != helios_ir.Op.Uint32Lt || g.InputCount(cond) != 2 {
        return none
    }
    u := g.Input(cond, 0)
    len := g.Input(cond, 1)
    if u == helios_ir.NoNode || len == helios_ir.NoNode || g.IsDead(u) || g.IsDead(len) {
        return none
    }
    var index := u
    if g.Op(u) == helios_ir.Op.Int32ToUint32 {
        if g.InputCount(u) != 1 || g.RepOf(u) != helios_ir.Rep.Uint32 {
            return none
        }
        index = g.Input(u, 0)
        if index == helios_ir.NoNode || g.IsDead(index) || g.RepOf(index) != helios_ir.Rep.Int32 {
            return none
        }
    } else if g.RepOf(u) != helios_ir.Rep.Uint32 {
        return none
    }
    if g.RepOf(len) != helios_ir.Rep.Uint32 {
        return none
    }
    return some(BceBounds(index: index, length: len, split: true))
}

/// The facts every proof reads, built from one graph: the ranges, the orders, the loop tree, the induction variables
/// and the classes each loop may write. The pass and the post-pass verifier build their own.
export view struct BceFacts {
    /// Range analysis's result.
    export ranges: RangeAnalysis
    /// The reverse post-order.
    export rpo: helios_ir.Rpo
    /// The dominator tree.
    export dom: helios_ir.DomTree
    /// The loop tree.
    export tree: LoopTree
    /// The basic induction variables.
    export ivs: IvTable
    // Per loop: the union of the location sets its `Write` and `Call` nodes (nested loops' included) may write.
    writes: mut []helios_ir.LocSet
}

/// Builds the facts of `g` in `a`, range analysis run to its end (for standalone proof verification).
export BceFacts.Build(a: &Arena, g: &helios_ir.Graph): layout.CompileError!BceFacts from a {
    var f := try BceFacts.Start(a, g)
    for !f.ranges.Advance(g, DefaultStepBudget) {
    }
    return f
}

/// Builds the facts of `g` in `a` with range analysis started but not run: the pass steps it under the compile budget.
export BceFacts.Start(a: &Arena, g: &helios_ir.Graph): layout.CompileError!BceFacts from a {
    ranges := try RangeAnalysis.New(a, g)
    rpo := try helios_ir.ComputeRpo(g, a)
    dom := try helios_ir.ComputeDominators(g, &rpo, a)
    tree := try LoopTree.Build(g, &rpo, &dom, a)
    ivs := try IvTable.Build(g, &dom, &tree, a)
    var writes := a.Slice[helios_ir.LocSet](tree.Count()) else { fail RngOom() }
    for li in 0..tree.Count() {
        var w := helios_ir.LocSet.Empty()
        for b in tree.Body(Trunc[u32](li)) {
            var n := g.First(b)
            for n != helios_ir.NoNode {
                nd := g.NodeAt(n)
                if nd.effect == helios_ir.Effect.Write || nd.effect == helios_ir.Effect.Call {
                    w = w.Union(BceWriteLocs(nd))
                }
                n = g.Next(n)
            }
        }
        writes[li] = w
    }
    return BceFacts(ranges: ranges, rpo: rpo, dom: dom, tree: tree, ivs: ivs, writes: writes)
}

/// The classes loop `l` may write (its `Write` and `Call` nodes' location sets, nested loops' included).
export BceFacts.LoopWrites(&self, l: LoopId): helios_ir.LocSet {
    return self.writes[int(l)]
}

// The locations a `Write` or `Call` node may touch: a `Call` and an `Atomic` node write every typed-array class
// whatever their sets say (no buffer is proved unshared), and a non-Poll call that may run script may write anything.
BceWriteLocs(nd: &helios_ir.Node): helios_ir.LocSet {
    if nd.effect == helios_ir.Effect.Call {
        if nd.op != helios_ir.Op.Poll && (nd.flags & helios_ir.CallMayRunScript) != 0 {
            return helios_ir.LocSet.Unknown()
        }
        return nd.locs.Union(helios_ir.LocSet.TypedArrays())
    }
    if nd.op == helios_ir.Op.Atomic || (nd.flags & helios_ir.StoreSharedStruct) != 0 {
        return nd.locs.Union(helios_ir.LocSet.TypedArrays())
    }
    return nd.locs
}

/// The bounds-check elimination pass's state (see the file comment).
export view struct Bce {
    facts: BceFacts
    // The candidate checks, in reverse post-order of their blocks.
    checks: []helios_ir.NodeId
    next: int
    proofs: List[BceProof]
    hoisted: List[BceHoisted]
    search: BceSearch
    scratch: List[helios_ir.NodeId]
}

/// The pass's state for `g` in `a`: its facts (range analysis still to run, in the pass's first steps) and its
/// candidate checks. Run `RangeRefine` over `g` first, so the branch edges carry their refinements.
export Bce.New(a: &Arena, g: &helios_ir.Graph): layout.CompileError!Bce from a {
    facts := try BceFacts.Start(a, g)
    var checks := a.Slice[helios_ir.NodeId](g.NodeCount()) else { fail RngOom() }
    var k := 0
    for b in facts.rpo.order {
        var n := g.First(b)
        for n != helios_ir.NoNode {
            if BceBoundsOf(g, n).IsSome() {
                checks[k] = n
                k += 1
            }
            n = g.Next(n)
        }
    }
    search := try BceSearch.New(a, g.NodeCount())
    return Bce(facts: facts, checks: checks[0..k], next: 0, proofs: List[BceProof].New(a), hoisted: List[BceHoisted].New(a), search: search, scratch: List[helios_ir.NodeId].New(a))
}

/// The proofs of the checks removed so far, in removal order (for post-pass re-checking).
export Bce.Proofs(&self): []BceProof from self {
    return self.proofs.Items()
}

/// The number of candidate checks the pass looked at or will.
export Bce.CheckCount(&self): int {
    return self.checks.Len()
}

impl SteppedPass for Bce {
    /// Runs range analysis for up to `budget` node visits, then decides up to `budget` checks per step: removed on a
    /// proof, hoisted, or kept.
    Step(mut self, g: mut helios_ir.Graph, budget: int): layout.CompileError!StepResult {
        var left := if budget < 1 { 1 } else { budget }
        if !self.facts.ranges.Finished() {
            _ = self.facts.ranges.Advance(&*g, left)
            return StepResult.More
        }
        for left > 0 && self.next < self.checks.Len() {
            n := self.checks[self.next]
            self.next += 1
            left -= 1
            try self.Decide(g, n)
        }
        return if self.next < self.checks.Len() { StepResult.More } else { StepResult.Done }
    }
}

// Removes, hoists or keeps check `n`.
Bce.Decide(mut self, g: mut helios_ir.Graph, n: helios_ir.NodeId): layout.CompileError!void {
    if !helios_ir.IsLiveNode(&*g, n) {
        return
    }
    b := BceBoundsOf(&*g, n) else { return }
    block := g.NodeAt(n).block
    var proof := BceProof(check: n, block: block, kind: BceProofKind.Interval, index: Interval.Empty(), length: Interval.Empty(), iv: helios_ir.NoNode, hoisted: helios_ir.NoNode)
    if BceProveInterval(&self.facts, b) {
        proof.index = self.facts.ranges.RangeOf(b.index)
        proof.length = self.facts.ranges.RangeOf(b.length)
    } else if phi := BceProveInduction(&self.facts, &*g, block, b) {
        proof.kind = BceProofKind.Induction
        proof.iv = phi
    } else if try self.search.Prove(&self.facts, &*g, b) {
        proof.kind = BceProofKind.Abcd
    } else if plan := BceHoistPlanOf(&self.facts, &*g, block, b) {
        guard := try self.Hoist(g, n, b, plan)
        if guard == helios_ir.NoNode {
            return
        }
        proof.kind = BceProofKind.Hoist
        proof.iv = plan.phi
        proof.hoisted = guard
    } else {
        return
    }
    self.proofs.Push(proof) else { fail RngOom() }
    try g.Remove(n)
}

/// Runs bounds-check elimination over `g` in `a`: `RangeRefine`, then `Bce`, each stepped with `budget`, and returns the recorded
/// proofs of the removed checks.
export BceRun(a: &Arena, g: mut helios_ir.Graph, budget: int): layout.CompileError![]BceProof from a {
    var refine := try RangeRefine.New(a, &*g)
    _ = try RunStepped(mut refine, g, budget)
    var bce := try Bce.New(a, &*g)
    _ = try RunStepped(mut bce, g, budget)
    var out := a.Slice[BceProof](bce.proofs.Len()) else { fail RngOom() }
    for i, p in bce.proofs.Items() {
        out[i] = p
    }
    return out[..]
}
