// Why: Unrolls small counted call-free innermost loops by 2x or 4x with an explicit remainder loop and per-copy deoptimization frame states.
// What: `LoptUnroll` (`New`, `NewWithSkipBlocks`, `Unrolled`, `Factors`, `SteppedPass`).
// How: Selects factor 4 when four copies stay near `LoptUnrollTarget` (40 nodes) else 2 up to `LoptUnrollLimit` (50 nodes), clones a remainder loop behind a split exit block, doubles the main body, and rewrites the header test in 64-bit arithmetic to guard `f` remaining iterations without overflow.

// Loop unrolling: a counted innermost loop whose body is at most 50 placed
// nodes and holds no call is unrolled by 2 or 4 (targets: 4 when four copies stay within about 40 nodes, else 2),
// the original loop kept as the remainder loop; each copy's exits get frame states from that copy's values, so an
// exit in copy k resumes iteration k.

// Counted: a basic induction variable `i` (iv.mk) of Int32 representation whose exit test, `i cmp n` on the phi
// itself with `cmp` one of `<`, `<=` stepping up or `>`, `>=` stepping down, is the header's `Branch` and the loop's
// only exit edge; one latch ending in a `Jump`; and a header whose other nodes are pure, reads or checks, so running
// them once more on the way into the remainder loop changes nothing. OCTAVIAN: "no call" is read as no `Call` node other
// than the back-edge `Poll`, which every loop has (CT11.2; status: question Q3); each copy keeps its poll.

// The transformation, for factor f and step c:

//   1. Remainder: R = `CloneLoop` of the loop as an independent copy, its exits going to the loop's exit block E.
//      The header's exit edge is split by a block D, which gets one phi per header phi and jumps to R's header,
//      whose phis read D's on that edge. So the loop now leaves through D into R, and R into E.
//   2. Doubling, once for f = 2, twice for f = 4: C = `CloneLoop` of the loop with its back-edges sent to the header;
//      the latch's edge moves from the header to C's header, whose phis get the latch's values; C's copy of the
//      header test becomes a `Jump` to the body. The body is now two copies, one test.
//   3. The header's test becomes "f iterations remain": `i + (f - 1) c cmp n`, computed exactly in Word64 (int32
//      operands sign-extended, the signed compare by flipping bit 63), so it never wraps. When it fails, D carries
//      the values into R, which runs the last iterations (fewer than f) with the original test.

// Inside the unrolled loop every intermediate value is between i and n, so each copy's own `i + c` is exact; every
// copy's checks and exits keep their frame states, mapped by `CloneLoop` to that copy's values. Unit of step budget:
// one candidate loop; the loop facts are rebuilt after each clone, and an unrolled loop ends the step.

import helios_ir
import layout

const LoptNoSkipBlocks: []bool = []

/// The unrolling pass's state (see the file comment).
export view struct LoptUnroll {
    arena: &Arena
    facts: LoptFacts
    // The innermost loops' headers when the pass started.
    headers: []helios_ir.BlockId
    next: int
    unrolled: int
    factors: List[int]
    stale: bool
    vals: List[helios_ir.NodeId]
    skip_blocks: []bool
}

/// The pass's state for `g` in `a`.
export LoptUnroll.New(a: &Arena, g: &helios_ir.Graph): layout.CompileError!LoptUnroll from a {
    return try LoptUnroll.NewWithSkipBlocks(a, g, LoptNoSkipBlocks)
}

/// Like `LoptUnroll.New`, skipping any loop that contains a block marked in `skip_blocks` (e.g. Spectre BCE-proven blocks).
export LoptUnroll.NewWithSkipBlocks(a: &Arena, g: &helios_ir.Graph, skip_blocks: []bool): layout.CompileError!LoptUnroll from a, skip_blocks {
    facts := try LoptFacts.Build(a, g)
    headers := try LoptInnermostHeaders(&facts.tree, a)
    return LoptUnroll(arena: a, facts: facts, headers: headers, next: 0, unrolled: 0, factors: List[int].New(a), stale: false, vals: List[helios_ir.NodeId].New(a), skip_blocks: skip_blocks)
}

/// The number of loops unrolled.
export LoptUnroll.Unrolled(&self): int {
    return self.unrolled
}

/// The factor of each unrolled loop, in unrolling order.
export LoptUnroll.Factors(&self): []int from self {
    return self.factors.Items()
}

LoptUnroll.LoopHasSkippedBlock(&self, l: LoopId): bool {
    if self.skip_blocks.Len() == 0 {
        return false
    }
    for bi in 0..self.skip_blocks.Len() {
        if self.skip_blocks[bi] && self.facts.tree.Contains(l, Trunc[u32](bi)) {
            return true
        }
    }
    return false
}

impl SteppedPass for LoptUnroll {
    /// Decides up to `budget` loops; an unrolled loop ends the step.
    Step(mut self, g: mut helios_ir.Graph, budget: int): layout.CompileError!StepResult {
        var left := if budget < 1 { 1 } else { budget }
        for left > 0 && self.next < self.headers.Len() {
            h := self.headers[self.next]
            self.next += 1
            left -= 1
            try self.Refresh(&*g)
            l := LoptLoopOf(&*g, &self.facts.tree, h)
            if l == NoLoop || self.LoopHasSkippedBlock(l) {
                continue
            }
            plan := LoptCountedPlan(&*g, &self.facts, l) else { continue }
            try self.Unroll(g, h, plan)
            self.unrolled += 1
            self.factors.Push(plan.factor) else { fail LoopOom() }
            left = 0
        }
        return if self.next < self.headers.Len() { StepResult.More } else { StepResult.Done }
    }
}

// Rebuilds the loop facts when the CFG changed since they were built.
LoptUnroll.Refresh(mut self, g: &helios_ir.Graph): layout.CompileError!void {
    if self.stale {
        self.facts = try LoptFacts.Build(self.arena, g)
        self.stale = false
    }
}

// What unrolling one loop needs (see the file comment).
struct LoptUnrollPlan {
    factor: int
    // The induction variable's phi, step, bound and compare.
    phi: helios_ir.NodeId
    step: i64
    bound: helios_ir.NodeId
    cmp: helios_ir.CmpCode
    // The header's successor that stays in the loop.
    stay: u32
}

// The plan for unrolling loop `l`, or none when it is not a counted loop the file comment allows.
LoptCountedPlan(g: &helios_ir.Graph, f: &LoptFacts, l: LoopId): ?LoptUnrollPlan {
    tree := &f.tree
    lp := tree.LoopAt(l)
    if lp.size != 1 || !LoptShaped(g, tree, l) || tree.Exits(l).Len() != 1 || tree.Latches(l).Len() != 1 {
        return none
    }
    size := LoptBodySize(g, tree, l)
    if size > LoptUnrollLimit || LoptEffectsOf(g, tree, l).calls {
        return none
    }
    h := lp.header
    ht := g.Terminator(h)
    if ht == helios_ir.NoNode || g.Op(ht) != helios_ir.Op.Branch || g.Succs(h).Len() != 2 {
        return none
    }
    latch := g.Terminator(tree.Latches(l)[0])
    if latch == helios_ir.NoNode || g.Op(latch) != helios_ir.Op.Jump || !LoptHeaderRepeatable(g, h) {
        return none
    }
    exit := tree.Exits(l)[0]
    if exit.from != h {
        return none
    }
    // The header's phis are the only candidates: O(phis), not O(every induction variable of the graph).
    var phi := g.FirstPhi(h)
    for phi != helios_ir.NoNode {
        k := f.ivs.BasicOf(g, phi)
        phi = g.Next(phi)
        if k == NoIv {
            continue
        }
        iv := f.ivs.At(k)
        if iv.test_block != h || iv.on_next || iv.stay > 1 || g.RepOf(iv.phi) != helios_ir.Rep.Int32 || iv.bound == helios_ir.NoNode || int(iv.bound) >= g.NodeCount() || g.IsDead(iv.bound) || g.RepOf(iv.bound) != helios_ir.Rep.Int32 || !IvIsBoundAvailable(g, tree, l, iv.bound) || exit.succ == iv.stay || !Interval.Int32().Has(iv.step) {
            continue
        }
        up := (iv.cmp == helios_ir.CmpCode.Lt || iv.cmp == helios_ir.CmpCode.Le) && iv.step > 0
        down := (iv.cmp == helios_ir.CmpCode.Gt || iv.cmp == helios_ir.CmpCode.Ge) && iv.step < 0
        if !up && !down {
            continue
        }
        factor := if size * 4 <= LoptUnrollTarget { 4 } else { 2 }
        return some(LoptUnrollPlan(factor: factor, phi: iv.phi, step: iv.step, bound: iv.bound, cmp: iv.cmp, stay: iv.stay))
    }
    return none
}

// True when the header's nodes (phis and the terminator aside) are pure, reads or checks: running them twice in a
// row on the same values is running them once.
LoptHeaderRepeatable(g: &helios_ir.Graph, h: helios_ir.BlockId): bool {
    var n := g.First(h)
    for n != helios_ir.NoNode {
        e := g.NodeAt(n).effect
        if e != helios_ir.Effect.Pure && e != helios_ir.Effect.Read && e != helios_ir.Effect.Check {
            return false
        }
        n = g.Next(n)
    }
    return true
}

// Unrolls the loop headed by `h` by `plan` (see the file comment's steps).
LoptUnroll.Unroll(mut self, g: mut helios_ir.Graph, h: helios_ir.BlockId, plan: LoptUnrollPlan): layout.CompileError!void {
    try self.AddRemainder(g, h, plan.stay)
    var copies := 1
    for copies < plan.factor {
        try self.Double(g, h, plan.stay)
        copies *= 2
    }
    try LoptRemainTest(g, h, plan)
}

// Step 1: the remainder loop R, entered from a new block D on the header's exit edge.
LoptUnroll.AddRemainder(mut self, g: mut helios_ir.Graph, h: helios_ir.BlockId, stay: u32): layout.CompileError!void {
    l := LoptLoopOf(&*g, &self.facts.tree, h)
    r := try CloneLoop(g, &self.facts.tree, l, helios_ir.NoBlock, self.arena)
    d := try g.SplitEdge(h, int(1 - stay))
    rh := r.Header()
    _ = try g.SetJump(d, rh)
    slot := g.PredIndex(rh, d) else { fail layout.CompileError.Internal() }
    var phi := g.FirstPhi(h)
    for phi != helios_ir.NoNode {
        x := try g.AddPhi(d, g.RepOf(phi))
        try g.SetInput(x, 0, phi)
        try g.SetInput(r.Node(phi), slot, x)
        phi = g.Next(phi)
    }
    self.stale = true
}

// Step 2: one doubling of the loop headed by `h`: a copy C after the body, C's header test folded.
LoptUnroll.Double(mut self, g: mut helios_ir.Graph, h: helios_ir.BlockId, stay: u32): layout.CompileError!void {
    try self.Refresh(&*g)
    l := LoptLoopOf(&*g, &self.facts.tree, h)
    if l == NoLoop || self.facts.tree.Latches(l).Len() != 1 {
        fail layout.CompileError.Internal()
    }
    x := self.facts.tree.Latches(l)[0]
    try LoptSaveEdge(&*g, x, h, mut self.vals)
    c := try CloneLoop(g, &self.facts.tree, l, h, self.arena)
    ch := c.Header()
    _ = try g.SetJump(x, ch)
    try LoptFillEdge(g, x, ch, self.vals.Items())
    try LoptFoldTo(g, ch, stay, mut self.vals)
    self.stale = true
}

// Step 3: the header's test becomes `i + (f - 1) c cmp n`, exactly, in Word64 (see the file comment).
LoptRemainTest(g: mut helios_ir.Graph, h: helios_ir.BlockId, plan: LoptUnrollPlan): layout.CompileError!void {
    t := g.Terminator(h)
    w := helios_ir.Rep.Word64
    // |(f - 1) c| < 2^33: the factor is at most 4 and c an int32.
    ahead := try LoptConstBefore(g, t, w, i64(plan.factor - 1) * plan.step)
    bias := try LoptConstBefore(g, t, w, -9223372036854775807 - 1)
    i := try g.InsertBefore(t, helios_ir.Op.Int32ToWord64, w, [plan.phi][..])
    last := try g.InsertBefore(t, helios_ir.Op.Word64Add, w, [i, ahead][..])
    n := try g.InsertBefore(t, helios_ir.Op.Int32ToWord64, w, [plan.bound][..])
    ls := try g.InsertBefore(t, helios_ir.Op.Word64Xor, w, [last, bias][..])
    ns := try g.InsertBefore(t, helios_ir.Op.Word64Xor, w, [n, bias][..])
    // Signed order on the biased words is unsigned order.
    var cond := match plan.cmp {
        .Lt { try g.InsertBefore(t, helios_ir.Op.Word64Lt, helios_ir.Rep.Bit, [ls, ns][..]) }
        .Le { try g.InsertBefore(t, helios_ir.Op.Word64Le, helios_ir.Rep.Bit, [ls, ns][..]) }
        .Gt { try g.InsertBefore(t, helios_ir.Op.Word64Lt, helios_ir.Rep.Bit, [ns, ls][..]) }
        _ { try g.InsertBefore(t, helios_ir.Op.Word64Le, helios_ir.Rep.Bit, [ns, ls][..]) }
    }
    if plan.stay == 1 {
        cond = try g.InsertBefore(t, helios_ir.Op.BitNot, helios_ir.Rep.Bit, [cond][..])
    }
    try g.SetInput(t, 0, cond)
}
