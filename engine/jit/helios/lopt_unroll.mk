// Loop unrolling (engine docs 6.9's last row; L7-11): a counted innermost loop whose body is at most 50 placed
// nodes and holds no call is unrolled by 2 or 4 (targets: 4 when four copies stay within about 40 nodes, else 2),
// the original loop kept as the remainder loop; each copy's exits get frame states from that copy's values, so an
// exit in copy k resumes iteration k.
//
// Counted: a basic induction variable `i` (iv.mk) of Int32 representation whose exit test, `i cmp n` on the phi
// itself with `cmp` one of `<`, `<=` stepping up or `>`, `>=` stepping down, is the header's `Branch` and the loop's
// only exit edge; one latch ending in a `Jump`; and a header whose other nodes are pure, reads or checks, so running
// them once more on the way into the remainder loop changes nothing. OCTAVIAN: "no call" is read as no `Call` node other
// than the back-edge `Poll`, which every loop has (CT11.2; status: question Q3); each copy keeps its poll.
//
// The transformation, for factor f and step c:
//
// 1. Remainder: R = `CloneLoop` of the loop as an independent copy, its exits going to the loop's exit block E.
// The header's exit edge is split by a block D, which gets one phi per header phi and jumps to R's header,
// whose phis read D's on that edge. So the loop now leaves through D into R, and R into E.
// 2. Doubling, once for f = 2, twice for f = 4: C = `CloneLoop` of the loop with its back-edges sent to the header;
// the latch's edge moves from the header to C's header, whose phis get the latch's values; C's copy of the
// header test becomes a `Jump` to the body. The body is now two copies, one test.
// 3. The header's test becomes "f iterations remain": `i + (f - 1) c cmp n`, computed exactly in Word64 (int32
// operands sign-extended, the signed compare by flipping bit 63), so it never wraps. When it fails, D carries
// the values into R, which runs the last iterations (fewer than f) with the original test.
//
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
    masked: bool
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
    return LoptUnroll(arena: a, facts: facts, headers: headers, next: 0, unrolled: 0, masked: false, factors: List[int].New(a), stale: false, vals: List[helios_ir.NodeId].New(a), skip_blocks: skip_blocks)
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
    // The induction variable's phi, step, bound, start and compare.
    phi: helios_ir.NodeId
    step: i64
    bound: helios_ir.NodeId
    start: helios_ir.NodeId
    preheader: helios_ir.BlockId
    // True when `bound` is guaranteed >= -2^31 + (factor - 1) * step (so `bound - span` never underflows i32).
    bound_nonneg: bool
    // True when intermediate unrolled copies drop redundant cloned `Op.Poll` nodes (keeping 1 latch `Poll`).
    drop_inner_polls: bool
    cmp: helios_ir.CmpCode
    // The header's successor that stays in the loop.
    stay: u32
}

// True when `l` is a verified `LoptGlobalSink.TryStripMine` inner chunk loop (`chunk_end = outer_phi + take`,
// `1 <= take <= min(outer_bound - outer_phi, GlobalSinkStride)`) whose outer header phi starts at a non-negative
// constant (`>= 0`) and advances via `inner_phi` (`step == 1`), proving `chunk_end >= 1` so `chunk_end - span`
// cannot wrap signed int32.
LoptIsNonNegChunkBound(g: &helios_ir.Graph, f: &LoptFacts, l: LoopId, iv_phi: helios_ir.NodeId, start: helios_ir.NodeId, bound: helios_ir.NodeId): bool {
    m := LoptMatchStripMinedChunk(g, &f.tree, l) else { return false }
    if IvStrip(g, iv_phi) != m.inner_phi || IvStrip(g, start) != m.outer_phi || IvStrip(g, bound) != m.chunk_end {
        return false
    }
    p_entry := IvEntryEdge(g, &f.tree, m.parent) else { return false }
    if p_entry < 0 || p_entry >= g.InputCount(m.outer_phi) {
        return false
    }
    s0 := IvConstOf(g, IvStrip(g, g.Input(m.outer_phi, p_entry))) else { return false }
    if s0 < 0 {
        return false
    }
    latch_slot := g.PredIndex(m.outer_header, m.outer_latch) else { return false }
    if latch_slot < 0 || latch_slot >= g.InputCount(m.outer_phi) {
        return false
    }
    lv := LoptUnwrapExitPhi(g, m.outer_latch, IvStrip(g, g.Input(m.outer_phi, latch_slot)))
    return IvStrip(g, lv) == m.inner_phi
}

// The plan for unrolling loop `l`, or none when it is not a counted loop the file comment allows.
LoptCountedPlan(g: &helios_ir.Graph, f: &LoptFacts, l: LoopId): ?LoptUnrollPlan {
    tree := &f.tree
    lp := tree.LoopAt(l)
    if lp.size != 1 || !LoptShaped(g, tree, l) || tree.Exits(l).Len() != 1 || tree.Latches(l).Len() != 1 {
        return none
    }
    size := LoptBodySize(g, tree, l)
    eff := LoptEffectsOf(g, tree, l)
    if size > LoptUnrollLimit || eff.calls {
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
        target := if eff.has_dispatch && !eff.safepoint && !eff.has_write {
            LoptDispatchTarget
        } else if eff.has_poll && !eff.has_string_concat {
            40
        } else {
            LoptUnrollTarget
        }
        factor := if size * 4 <= target { 4 } else { 2 }
        drop_inner_polls := factor == 4 || eff.has_string_concat
        bn := up && iv.cmp == helios_ir.CmpCode.Lt && iv.step == 1 && LoptIsNonNegChunkBound(g, f, l, iv.phi, iv.start, iv.bound)
        return some(LoptUnrollPlan(factor: factor, phi: iv.phi, step: iv.step, bound: iv.bound, start: iv.start, preheader: lp.preheader, bound_nonneg: bn, drop_inner_polls: drop_inner_polls, cmp: iv.cmp, stay: iv.stay))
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

// For a factor F in {2,4}, advancing by F * step leaves the low
// log2(F) bits of the induction variable unchanged. Track each copy of
// a masked index so its low bits can come from the entry value. This
// remains true on signed wrap and with a nonzero or negative start.
struct LoptMaskedIndex {
    node: helios_ir.NodeId
    operand: int
    lane: int
}

LoptUnroll.MaskedIndices(&self, g: &helios_ir.Graph, h: helios_ir.BlockId, plan: LoptUnrollPlan,
    indices: mut List[LoptMaskedIndex]): layout.CompileError!void {
    l := LoptLoopOf(g, &self.facts.tree, h)
    if l == NoLoop || plan.start == helios_ir.NoNode || g.RepOf(plan.start) != helios_ir.Rep.Int32 ||
        !IvIsInvariant(g, &self.facts.tree, l, plan.start) {
        return
    }
    for block in self.facts.tree.Body(l) {
        var n := g.First(block)
        for n != helios_ir.NoNode {
            if g.Op(n) == helios_ir.Op.Int32And && g.InputCount(n) == 2 {
                for j in 0..2 {
                    if IvStrip(g, g.Input(n, j)) != plan.phi { continue }
                    k := IvConstOf(g, IvStrip(g, g.Input(n, 1 - j))) else { continue }
                    if k > 0 && k < i64(plan.factor) {
                        indices.Push(LoptMaskedIndex(node: n, operand: j, lane: 0)) else { fail LoopOom() }
                    }
                }
            }
            n = g.Next(n)
        }
    }
}

// Unrolls the loop headed by `h` by `plan` (see the file comment's steps).
LoptUnroll.Unroll(mut self, g: mut helios_ir.Graph, h: helios_ir.BlockId, plan: LoptUnrollPlan): layout.CompileError!void {
    var indices := List[LoptMaskedIndex].New(self.arena)
    try self.MaskedIndices(&*g, h, plan, mut indices)
    try self.AddRemainder(g, h, plan.stay)
    var copies := 1
    for copies < plan.factor {
        try self.Double(g, h, plan.stay, plan.drop_inner_polls, copies, mut indices)
        copies *= 2
    }
    // The remainder still consumes its original induction variable.
    for item in indices.Items() {
        var x := plan.start
        if item.lane != 0 {
            pt := g.Terminator(plan.preheader)
            step := i64(item.lane) * plan.step
            k := try LoptConstBefore(g, pt, helios_ir.Rep.Int32, step)
            x = try g.InsertBefore(pt, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, &[plan.start, k])
        }
        try g.SetInput(item.node, item.operand, x)
        self.masked = true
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
// When `drop_inner_polls` holds, drops cloned intermediate `Op.Poll` nodes from the earlier half so only
// the final latch `Poll` runs once per unrolled iteration.
LoptUnroll.Double(mut self, g: mut helios_ir.Graph, h: helios_ir.BlockId, stay: u32, drop_inner_polls: bool, copies: int, indices: mut List[LoptMaskedIndex]): layout.CompileError!void {
    try self.Refresh(&*g)
    l := LoptLoopOf(&*g, &self.facts.tree, h)
    if l == NoLoop || self.facts.tree.Latches(l).Len() != 1 {
        fail layout.CompileError.Internal()
    }
    x := self.facts.tree.Latches(l)[0]
    try LoptSaveEdge(&*g, x, h, mut self.vals)
    c := try CloneLoop(g, &self.facts.tree, l, h, self.arena)
    before := indices.Len()
    for i in 0..before {
        item := indices.Items()[i]
        indices.Push(LoptMaskedIndex(node: c.Node(item.node), operand: item.operand, lane: item.lane + copies)) else { fail LoopOom() }
    }
    if drop_inner_polls {
        for b in self.facts.tree.Body(l) {
            var n := g.First(b)
            for n != helios_ir.NoNode {
                nxt := g.Next(n)
                if g.Op(n) == helios_ir.Op.Poll {
                    try g.Remove(n)
                }
                n = nxt
            }
        }
    }
    ch := c.Header()
    _ = try g.SetJump(x, ch)
    try LoptFillEdge(g, x, ch, self.vals.Items())
    try LoptFoldTo(g, ch, stay, mut self.vals)
    self.stale = true
}

// Step 3: the header's test becomes `i + (f - 1) c cmp n`: uses exact 32-bit `cmp i, n - span` when `n` is a
// constant (or non-negative strip-mined chunk bound) where `n - span` cannot wrap int32, else exact biased Word64.
LoptRemainTest(g: mut helios_ir.Graph, h: helios_ir.BlockId, plan: LoptUnrollPlan): layout.CompileError!void {
    t := g.Terminator(h)
    span := i64(plan.factor - 1) * plan.step
    // Fast exact 32-bit path for constant bounds where `bound - span` fits in signed int32.
    if bval := IvConstOf(&*g, IvStrip(&*g, plan.bound)) {
        limit := bval - span
        if limit >= -2147483648 && limit <= 2147483647 {
            kl := try LoptConstBefore(g, t, helios_ir.Rep.Int32, limit)
            var cond := match plan.cmp {
                .Lt { try g.InsertBefore(t, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, &[plan.phi, kl]) }
                .Le { try g.InsertBefore(t, helios_ir.Op.Int32Le, helios_ir.Rep.Bit, &[plan.phi, kl]) }
                .Gt { try g.InsertBefore(t, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, &[kl, plan.phi]) }
                _ { try g.InsertBefore(t, helios_ir.Op.Int32Le, helios_ir.Rep.Bit, &[kl, plan.phi]) }
            }
            if plan.stay == 1 {
                cond = try g.InsertBefore(t, helios_ir.Op.BitNot, helios_ir.Rep.Bit, &[cond])
            }
            try g.SetInput(t, 0, cond)
            return
        }
    }
    // Fast exact 32-bit path for non-negative strip-mined chunk bounds: hoist `limit = bound - span` to preheader.
    if plan.bound_nonneg && plan.cmp == helios_ir.CmpCode.Lt && span > 0 && span <= 2147483647 &&
        plan.preheader != helios_ir.NoBlock && !g.BlockAt(plan.preheader).dead && g.Terminator(plan.preheader) != helios_ir.NoNode {
        pt := g.Terminator(plan.preheader)
        ks := try LoptConstBefore(g, pt, helios_ir.Rep.Int32, span)
        limit := try g.InsertBefore(pt, helios_ir.Op.Int32Sub, helios_ir.Rep.Int32, &[plan.bound, ks])
        var cond := try g.InsertBefore(t, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, &[plan.phi, limit])
        if plan.stay == 1 {
            cond = try g.InsertBefore(t, helios_ir.Op.BitNot, helios_ir.Rep.Bit, &[cond])
        }
        try g.SetInput(t, 0, cond)
        return
    }
    w := helios_ir.Rep.Word64
    // |(f - 1) c| < 2^33: the factor is at most 4 and c an int32.
    ahead := try LoptConstBefore(g, t, w, span)
    bias := try LoptConstBefore(g, t, w, -9223372036854775807 - 1)
    i := try g.InsertBefore(t, helios_ir.Op.Int32ToWord64, w, &[plan.phi])
    last := try g.InsertBefore(t, helios_ir.Op.Word64Add, w, &[i, ahead])
    n := try g.InsertBefore(t, helios_ir.Op.Int32ToWord64, w, &[plan.bound])
    ls := try g.InsertBefore(t, helios_ir.Op.Word64Xor, w, &[last, bias])
    ns := try g.InsertBefore(t, helios_ir.Op.Word64Xor, w, &[n, bias])
    // Signed order on the biased words is unsigned order.
    var cond := match plan.cmp {
        .Lt { try g.InsertBefore(t, helios_ir.Op.Word64Lt, helios_ir.Rep.Bit, &[ls, ns]) }
        .Le { try g.InsertBefore(t, helios_ir.Op.Word64Le, helios_ir.Rep.Bit, &[ls, ns]) }
        .Gt { try g.InsertBefore(t, helios_ir.Op.Word64Lt, helios_ir.Rep.Bit, &[ns, ls]) }
        _ { try g.InsertBefore(t, helios_ir.Op.Word64Le, helios_ir.Rep.Bit, &[ns, ls]) }
    }
    if plan.stay == 1 {
        cond = try g.InsertBefore(t, helios_ir.Op.BitNot, helios_ir.Rep.Bit, &[cond])
    }
    try g.SetInput(t, 0, cond)
}
