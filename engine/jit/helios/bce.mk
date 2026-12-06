// Why: Eliminates provably redundant bounds checks and hoists loop-invariant bounds checks out of reducible loops in Helios O2.
// What: `BceProofKind`, `BceProof`, `BceBounds`, `BceBoundsOf`, `BceFacts` (`Build`, `Start`, `LoopWrites`), `Bce` (`New`, `Proofs`, `CheckCount`, `SteppedPass`), and `BceRun`.
// How: Proves index safety via range intervals, monotonic +1 induction variables, or bounded ABCD difference-constraint search (`bce_abcd.mk`), recording each removal in `BceProof` for post-pass verification (`BceRecheck`); unremoved IV-indexed checks in preheadered loops are hoisted (`bce_hoist.mk`) while leaving cage masks untouched.

// Bounds-check elimination, Helios O2's pipeline step 7 after range
// analysis (rng_analysis.mk). A `Bounds` check is `CheckBounds(i, len)` or, after the skeleton split, `Guard` of kind
// `Bounds` on `Uint32Lt(Int32ToUint32(i), len)` (or on `Uint32Lt(u, len)` of a uint32 `u`); it passes when the index,
// as a uint32, is below the length. The pass removes one only by 6.8's three proofs, for the exact values it tests:

//   1. Interval: the index's interval is non-negative and below the length's least value.
//   2. Induction: the index is a basic induction variable (iv.mk) from a start proven non-negative, stepping by +1,
//      in a loop whose exit test `i < n` stays in the loop on an edge that dominates the check and every latch (so i
//      never wraps), with n <= len proven: by intervals, by n and len being one value, or by len being a reload in
//      the loop of the load n is, with nothing in the loop that may write its class, detach or resize the buffer
//      (a `Write` or `Call` whose location set meets the length's or the buffer state's), and nothing between n's
//      load and the loop's entry that may (bce_proofs.mk).
//   3. ABCD: a demand-driven search over difference constraints `v <= w + c` from refinements, adds and phis proves
//      `i - len <= -1`, within 1,000 steps (a target), and the index's interval is non-negative (bce_abcd.mk).

// Facts come only from range analysis, validated refinement nodes and induction variables, never from another
// check, so no proof rests on a check that is itself removed. Each removal records its proof (`BceProof`), which
// J34's verifier row re-checks on the graph after the pass (`BceRecheck`; `oct_jit.verify`'s rows_bce.mk).

// A check no proof removes, whose index is such an induction variable but whose length is not proven, is hoisted
// when its loop has a preheader and its length and bound are available there: one `Guard` of kind `Hoist` in the
// preheader, `n <= start || (n - 1) <u len`, at the check's site, with the loop entry's frame state (the header's,
// from the loop's `Poll`, its phis read on the entry edge); checks of one loop with one bound, start and length share
// it (bce_hoist.mk). The pass never touches the Cage's `CageMask` or `IndexClamp` nodes (J35): a wrong proof can read a
// wrong element inside the cage, never outside it.

// Cost. Building the facts is range analysis's and the loop tree's O(nodes + edges) plus O(body nodes x depth) for
// each loop's written classes (range analysis stepped in the pass's first steps); each check then costs O(1) for proofs 1 and 2, at most 1,000 search steps for proof 3,
// and O(hoisted guards of its loop) for hoisting. One unit of step budget is one check.

import helios_ir
import layout

/// Which of 6.8's proofs removed a check.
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

/// One removed check's recorded proof (J34): the removed node, whose operands are the values it tested, and the facts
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
/// and the classes each loop may write. The pass and J34's verifier row build their own.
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

/// Builds the facts of `g` in `a`, range analysis run to its end (what J34's row calls).
export BceFacts.Build(a: &Arena, g: &helios_ir.Graph): layout.CompileError!BceFacts from a {
    var f := try BceFacts.Start(a, g)
    for !f.ranges.Advance(g, DefaultStepBudget) {
    }
    return f
}

/// Builds the facts of `g` in `a` with range analysis started but not run: the pass steps it (12 8.3).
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
// whatever their sets say, and a non-Poll call that may run script may write anything.
BceWriteLocs(nd: &helios_ir.Node): helios_ir.LocSet {
    if nd.effect == helios_ir.Effect.Call {
        if nd.op == helios_ir.Op.Poll {
            // `Op.Poll` is a GC/watchdog safepoint, never a JS
            // mutation on fields, elements, or globals, even when `BuildPass.BackEdge` leaves `locs == Unknown`.
            return helios_ir.LocSet.TypedArrays()
        }
        if (nd.flags & helios_ir.CallMayRunScript) != 0 {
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

/// The proofs of the checks removed so far, in removal order (J34's row re-checks them).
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
    } else if mplan := BceMaskedPlanOf(&self.facts, &*g, block, b) {
        guard := try self.HoistMasked(g, n, mplan)
        if guard == helios_ir.NoNode {
            return
        }
        proof.kind = BceProofKind.Hoist
        proof.iv = helios_ir.NoNode
        proof.hoisted = guard
    } else {
        return
    }
    self.proofs.Push(proof) else { fail RngOom() }
    try g.Remove(n)
}

/// Runs 6.8 over `g` in `a`: `RangeRefine`, then the pass, each stepped with `budget`, and returns the recorded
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
