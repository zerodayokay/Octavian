// Why: Helios O2 needs branch-edge range refinement and a stepped sparse range propagation pass over integer IR nodes.
// What: RangeRefine (New, Made) and RangeAnalysis (New, Run, RangeOf, Ranges, Finished).
// How: RangeRefine inserts Refine nodes at single-predecessor comparison branch targets for dominated uses; RangeAnalysis propagates Interval values on a worklist with bounded loop-header widening followed by an RPO narrowing sweep.

import helios_ir
import layout

// The error an exhausted arena becomes.
RngOom(): layout.CompileError {
    return helios_ir.LimitError()
}

/// The refinement pass's state (step 1 of the file comment).
export view struct RangeRefine {
    rpo: helios_ir.Rpo
    dom: helios_ir.DomTree
    uses: helios_ir.UseIndex
    // The node count when the index was built: nodes from it on have no entry.
    indexed: int
    next: int
    made: int
    // Maps each refinement node (`id >= indexed`) to its original pre-refinement node (`< indexed`).
    origin: List[helios_ir.NodeId]
}

/// The pass's state for `g`, in `a`: the order, the dominators and the use index of `g` before any refinement.
export RangeRefine.New(a: &Arena, g: &helios_ir.Graph): layout.CompileError!RangeRefine from a {
    rpo := try helios_ir.ComputeRpo(g, a)
    dom := try helios_ir.ComputeDominators(g, &rpo, a)
    uses := try helios_ir.BuildUseIndex(g, a)
    origin := List[helios_ir.NodeId].New(a)
    return RangeRefine(rpo: rpo, dom: dom, uses: uses, indexed: g.NodeCount(), next: 0, made: 0, origin: origin)
}

/// The number of refinement nodes the pass made.
export RangeRefine.Made(&self): int {
    return self.made
}

impl SteppedPass for RangeRefine {
    /// Refines the entries of up to `budget` blocks, in reverse post-order.
    Step(mut self, g: mut helios_ir.Graph, budget: int): layout.CompileError!StepResult {
        var left := if budget < 1 { 1 } else { budget }
        for left > 0 && self.next < self.rpo.order.Len() {
            s := self.rpo.order[self.next]
            self.next += 1
            left -= 1
            fact := RangeEdgeFact(&*g, s) else { continue }
            // Both refinements go before the block's first node, in order: x's, then y's.
            anchor := g.First(s)
            try self.RefineValue(g, s, anchor, fact.x, fact.y, fact.code)
            if fact.x != fact.y {
                if swapped := RngSwap(fact.code) {
                    try self.RefineValue(g, s, anchor, fact.y, fact.x, swapped)
                }
            }
        }
        return if self.next < self.rpo.order.Len() { StepResult.More } else { StepResult.Done }
    }
}

// True for a constant node: refining it tells nothing.
RngIsConst(g: &helios_ir.Graph, n: helios_ir.NodeId): bool {
    return match g.Op(n) {
        .ConstInt32 | .ConstUint32 | .ConstBit | .ConstWord64 | .ConstIndex32 { true }
        _ { false }
    }
}

// Original pre-refinement node id of `x` (< indexed), or `NoNode` if `x` was not created by `RangeRefine`.
RangeRefine.Origin(&self, x: helios_ir.NodeId): helios_ir.NodeId {
    if x == helios_ir.NoNode || int(x) >= self.indexed + self.origin.Len() {
        return helios_ir.NoNode
    }
    if int(x) < self.indexed {
        return x
    }
    return self.origin[int(x) - self.indexed]
}

// Puts `Refine(x, y)` with `code` in `s` before `anchor` (at the end when `anchor` is `NoNode`) and points the uses
// of `x` that `s` dominates at it.
RangeRefine.RefineValue(mut self, g: mut helios_ir.Graph, s: helios_ir.BlockId, anchor: helios_ir.NodeId, x: helios_ir.NodeId, y: helios_ir.NodeId, code: helios_ir.CmpCode): layout.CompileError!void {
    if x == helios_ir.NoNode || y == helios_ir.NoNode || g.IsDead(x) || g.IsDead(y) || RngIsConst(&*g, x) {
        return
    }
    orig := self.Origin(x)
    if orig == helios_ir.NoNode || int(orig) >= self.indexed {
        return
    }
    var r: helios_ir.NodeId = helios_ir.NoNode
    if anchor == helios_ir.NoNode {
        r = try g.Add(s, helios_ir.Op.Refine, g.RepOf(x), [x, y][..])
    } else {
        r = try g.InsertBefore(anchor, helios_ir.Op.Refine, g.RepOf(x), [x, y][..])
    }
    try g.SetImm(r, u64(u8(code)))
    for int(r) - self.indexed > self.origin.Len() {
        self.origin.Push(helios_ir.NoNode) else { fail RngOom() }
    }
    if int(r) - self.indexed == self.origin.Len() {
        self.origin.Push(orig) else { fail RngOom() }
    } else if int(r) >= self.indexed {
        self.origin[int(r) - self.indexed] = orig
    }
    self.made += 1
    // The index was built before this pass made nodes, so every user it lists is an old node.
    for u in self.uses.Users(orig) {
        if u == r || !helios_ir.IsLiveNode(&*g, u) {
            continue
        }
        try self.Repoint(g, s, u, x, r)
    }
}

// Rewrites the operands of user `u` naming `x` to `r` where `s` dominates the use.
RangeRefine.Repoint(&self, g: mut helios_ir.Graph, s: helios_ir.BlockId, u: helios_ir.NodeId, x: helios_ir.NodeId, r: helios_ir.NodeId): layout.CompileError!void {
    ub := g.NodeAt(u).block
    if ub == helios_ir.NoBlock || ub == helios_ir.DeadBlock {
        return
    }
    phi := g.Op(u) == helios_ir.Op.Phi
    npreds := g.Preds(ub).Len()
    for k in 0..g.InputCount(u) {
        // A phi with more operands than edges is malformed (the verifier's): its extra operands are left alone.
        if g.Input(u, k) != x || (phi && k >= npreds) {
            continue
        }
        // A phi's operand is used at the end of its predecessor edge's block.
        at := if phi { g.Preds(ub)[k] } else { ub }
        if self.dom.Dominates(s, at) {
            try g.SetInput(u, k, r)
        }
    }
}

// What a `RangeAnalysis` step is doing.
enum RngPhase {
    // Draining the worklist.
    Propagate
    // The narrowing sweep.
    Narrow
    // Finished.
    Done
}

// A node's growth count past which its interval goes to its representation's bound whatever it is: the worklist
// terminates on any graph, cycles not through a loop header's phi included (a target).
const RngGrowCap: u8 = 32

// The growth count past which a loop header's phi is widened (two iterations).
const RngWidenAfter: u8 = 2

/// Range analysis's result and state (step 2 of the file comment). `RangeOf` reads it once the pass is done.
export view struct RangeAnalysis {
    ranges: mut []Interval
    grown: mut []u8
    queued: mut []bool
    // Per node: a phi of a block some retreating edge enters (a loop header, reducible or not).
    header_phi: mut []bool
    // Every live non-terminator node, placed ones in reverse post-order then the rest by id: the seed and the
    // narrowing order.
    order: []helios_ir.NodeId
    uses: helios_ir.UseIndex
    work: List[helios_ir.NodeId]
    phase: RngPhase
    cursor: int
}

/// The analysis's state for `g`, in `a`: every node's interval empty, every node queued.
export RangeAnalysis.New(a: &Arena, g: &helios_ir.Graph): layout.CompileError!RangeAnalysis from a {
    nn := g.NodeCount()
    rpo := try helios_ir.ComputeRpo(g, a)
    var ranges := a.Slice[Interval](nn) else { fail RngOom() }
    var grown := a.Slice[u8](nn) else { fail RngOom() }
    var queued := a.Slice[bool](nn) else { fail RngOom() }
    var header_phi := a.Slice[bool](nn) else { fail RngOom() }
    ranges.Fill(Interval.Empty())
    order := try RngOrder(g, &rpo, header_phi, a)
    uses := try helios_ir.BuildUseIndex(g, a)
    var work := List[helios_ir.NodeId].New(a)
    // A stack: pushed in reverse so the first pops come in order.
    var i := order.Len()
    for i > 0 {
        i -= 1
        work.Push(order[i]) else { fail RngOom() }
        queued[int(order[i])] = true
    }
    return RangeAnalysis(ranges: ranges, grown: grown, queued: queued, header_phi: header_phi, order: order, uses: uses, work: work, phase: RngPhase.Propagate, cursor: 0)
}

/// Runs the analysis over `g` to its end in `a` (what the IR verifier and the passes after it call).
export RangeAnalysis.Run(a: &Arena, g: &helios_ir.Graph): layout.CompileError!RangeAnalysis from a {
    var ra := try RangeAnalysis.New(a, g)
    for !ra.Advance(g, DefaultStepBudget) {
    }
    return ra
}

/// The interval of node `n`: empty when no execution reaches it, its whole representation's bound when the analysis
/// does not follow it, and every value for a node made after the analysis ran.
export RangeAnalysis.RangeOf(&self, n: helios_ir.NodeId): Interval {
    if int(n) >= self.ranges.Len() {
        return Interval.Full()
    }
    return self.ranges[int(n)]
}

/// Every node's interval, indexed by node id (for transfer functions that read many).
export RangeAnalysis.Ranges(&self): []Interval from self {
    return self.ranges[..]
}

/// True once the analysis is done.
export RangeAnalysis.Finished(&self): bool {
    return self.phase == RngPhase.Done
}

impl SteppedPass for RangeAnalysis {
    /// Does up to `budget` node visits; the graph is only read.
    Step(mut self, g: mut helios_ir.Graph, budget: int): layout.CompileError!StepResult {
        return if self.Advance(&*g, budget) { StepResult.Done } else { StepResult.More }
    }
}

// The seed order (see the struct), and the header-phi flags.
RngOrder(g: &helios_ir.Graph, rpo: &helios_ir.Rpo, header_phi: mut []bool, a: &Arena): layout.CompileError![]helios_ir.NodeId from a {
    nn := g.NodeCount()
    var seen := a.Slice[bool](nn) else { fail RngOom() }
    var order := a.Slice[helios_ir.NodeId](nn) else { fail RngOom() }
    var k := 0
    for b in rpo.order {
        header := RngIsHeader(g, rpo, b)
        var n := g.FirstPhi(b)
        for n != helios_ir.NoNode {
            header_phi[int(n)] = header
            seen[int(n)] = true
            order[k] = n
            k += 1
            n = g.Next(n)
        }
        n = g.First(b)
        for n != helios_ir.NoNode {
            seen[int(n)] = true
            order[k] = n
            k += 1
            n = g.Next(n)
        }
    }
    for i in 0..nn {
        n := Trunc[u32](i)
        if !seen[i] && helios_ir.IsLiveNode(g, n) && !helios_ir.Info(g.Op(n)).terminator {
            order[k] = n
            k += 1
        }
    }
    return order[0..k]
}

// True when a retreating edge (from a block not before `b` in reverse post-order) enters reachable block `b`.
RngIsHeader(g: &helios_ir.Graph, rpo: &helios_ir.Rpo, b: helios_ir.BlockId): bool {
    bi := rpo.index[int(b)]
    for p in g.Preds(b) {
        if rpo.Reachable(p) && rpo.index[int(p)] >= bi {
            return true
        }
    }
    return false
}

// Does up to `budget` visits; true when the analysis is done.
RangeAnalysis.Advance(mut self, g: &helios_ir.Graph, budget: int): bool {
    var left := if budget < 1 { 1 } else { budget }
    for left > 0 {
        match self.phase {
            .Propagate {
                n := self.work.Pop() else {
                    self.phase = RngPhase.Narrow
                    continue
                }
                self.queued[int(n)] = false
                self.Visit(g, n)
            }
            .Narrow {
                if self.cursor >= self.order.Len() {
                    self.phase = RngPhase.Done
                    continue
                }
                n := self.order[self.cursor]
                self.cursor += 1
                // A post-fixpoint stays sound under one more application of the transfer functions.
                self.ranges[int(n)] = RangeTransfer(g, self.ranges[..], n).Meet(self.ranges[int(n)])
            }
            .Done {
                return true
            }
        }
        left -= 1
    }
    return self.phase == RngPhase.Done
}

// One worklist visit: the node's interval joins its transfer, widened at a loop header's phi; a change queues its
// users.
RangeAnalysis.Visit(mut self, g: &helios_ir.Graph, n: helios_ir.NodeId) {
    old := self.ranges[int(n)]
    var next := old.Join(RangeTransfer(g, self.ranges[..], n))
    if next.Same(old) {
        return
    }
    if self.grown[int(n)] < 255 {
        self.grown[int(n)] += 1
    }
    bound := Interval.ForRep(g.RepOf(n))
    if self.grown[int(n)] > RngGrowCap {
        next = bound
    } else if self.header_phi[int(n)] && self.grown[int(n)] > RngWidenAfter {
        next = old.Widen(next, bound)
    }
    self.ranges[int(n)] = next
    for u in self.uses.Users(n) {
        if !self.queued[int(u)] {
            self.queued[int(u)] = true
            self.work.Push(u) else {
                // OCT: Limit (an exhausted arena stops the propagation: every node goes to its bound, still sound).
                self.Saturate(g)
                return
            }
        }
    }
}

// Every node's interval its representation's bound: the sound answer when the worklist cannot grow.
RangeAnalysis.Saturate(mut self, g: &helios_ir.Graph) {
    for i in 0..self.ranges.Len() {
        self.ranges[i] = Interval.ForRep(g.RepOf(Trunc[u32](i)))
    }
    self.work.Clear()
    self.phase = RngPhase.Done
}
