// Why: Transforms every reducible loop to have a single preheader, dedicated exit blocks, and exit phis for post-loop uses.
// What: `LoopShape` (`New`, `Tree`, `Changed`, `SteppedPass`).
// How: Processes reducible loops innermost-first so outer loops inherit inner preheaders and exits, merging entry edges into a preheader, splitting shared exit targets, and rewriting external uses to exit phis (leaving `LoopTree` to be rebuilt afterward).

import helios_ir
import layout

/// The loop-shaping pass's state (see the file comment), in a compile's arena.
export view struct LoopShape {
    tree: LoopTree
    // The innermost loop of every block, the blocks this pass made included.
    block_loop: List[LoopId]
    // The block of each node's anchor: its own block when placed, else its deepest operand's block; NoBlock for a
    // detached node with no placed operand. Computed once (the pass moves no node and rewrites no detached node).
    anchor: mut []helios_ir.BlockId
    next: int
    changed: bool
    // Scratch.
    memo: List[helios_ir.NodeId]
    touched: List[helios_ir.BlockId]
    stack: List[helios_ir.BlockId]
    joins: List[helios_ir.NodeId]
    edges: List[u64]
    vals: List[helios_ir.NodeId]
    exit_phi: List[u64]
    exit_vals: List[helios_ir.NodeId]
    targets: List[helios_ir.BlockId]
    states: List[helios_ir.FrameStateId]
    fsvals: List[helios_ir.NodeId]
    loop: LoopId
}

/// The pass's state for `g`, in `a`: builds the order, the dominators and the loop tree.
export LoopShape.New(a: &Arena, g: &helios_ir.Graph): layout.CompileError!LoopShape from a {
    rpo := try helios_ir.ComputeRpo(g, a)
    dom := try helios_ir.ComputeDominators(g, &rpo, a)
    tree := try LoopTree.Build(g, &rpo, &dom, a)
    var block_loop := List[LoopId].New(a)
    for b in 0..g.BlockCount() {
        block_loop.Push(tree.InnermostOf(Trunc[u32](b))) else { fail LoopOom() }
    }
    anchor := try LoopAnchors(g, &rpo, &dom, a)
    nloops := tree.Count()
    return LoopShape(
        tree: tree,
        block_loop: block_loop,
        anchor: anchor,
        next: nloops,
        changed: false,
        memo: List[helios_ir.NodeId].New(a),
        touched: List[helios_ir.BlockId].New(a),
        stack: List[helios_ir.BlockId].New(a),
        joins: List[helios_ir.NodeId].New(a),
        edges: List[u64].New(a),
        vals: List[helios_ir.NodeId].New(a),
        exit_phi: List[u64].New(a),
        exit_vals: List[helios_ir.NodeId].New(a),
        targets: List[helios_ir.BlockId].New(a),
        states: List[helios_ir.FrameStateId].New(a),
        fsvals: List[helios_ir.NodeId].New(a),
        loop: NoLoop,
    )
}

/// The loop tree the pass shapes (stale for membership once `Changed()`; ids and nesting stay valid).
export LoopShape.Tree(&self): &LoopTree from self {
    return &self.tree
}

/// True when the pass changed the graph.
export LoopShape.Changed(&self): bool {
    return self.changed
}

impl SteppedPass for LoopShape {
    /// Shapes up to `budget` loops, innermost (highest id) first.
    Step(mut self, g: mut helios_ir.Graph, budget: int): layout.CompileError!StepResult {
        var left := if budget < 1 { 1 } else { budget }
        for left > 0 && self.next > 0 {
            self.next -= 1
            left -= 1
            l := Trunc[u32](self.next)
            if self.tree.LoopAt(l).irreducible {
                continue
            }
            try self.ShapeLoop(g, l)
        }
        return if self.next == 0 { StepResult.Done } else { StepResult.More }
    }
}

// The innermost loop of block `b` as the pass knows it.
LoopShape.LoopOf(&self, b: helios_ir.BlockId): LoopId {
    if int(b) >= self.block_loop.Len() {
        return NoLoop
    }
    return self.block_loop[int(b)]
}

// True when block `b` lies in loop `l` (its body or a nested loop's), new blocks included.
LoopShape.InLoop(&self, l: LoopId, b: helios_ir.BlockId): bool {
    x := self.LoopOf(b)
    return x != NoLoop && self.tree.Encloses(l, x)
}

// The innermost loop enclosing both `x` and `y` (either may be NoLoop).
LoopShape.Common(&self, x: LoopId, y: LoopId): LoopId {
    var a := x
    for a != NoLoop && (y == NoLoop || !self.tree.Encloses(a, y)) {
        a = self.tree.LoopAt(a).parent
    }
    return a
}

// Records a block the pass made, in loop `l`.
LoopShape.NewBlock(mut self, b: helios_ir.BlockId, l: LoopId): layout.CompileError!void {
    for self.block_loop.Len() <= int(b) {
        self.block_loop.Push(NoLoop) else { fail LoopOom() }
    }
    self.block_loop[int(b)] = l
    self.changed = true
}

// Steps 1 to 3 for loop `l`.
LoopShape.ShapeLoop(mut self, g: mut helios_ir.Graph, l: LoopId): layout.CompileError!void {
    h := self.tree.LoopAt(l).header
    par := self.tree.LoopAt(l).parent
    // 1. Preheader: the header's entry edges.
    self.edges.Clear()
    for p in g.Preds(h) {
        if !self.InLoop(l, p) {
            try self.AddEdgesTo(&*g, p, h)
        }
    }
    single := self.edges.Len() == 1 && g.Succs(Trunc[u32](self.edges[0] >> 32)).Len() == 1
    if self.edges.Len() > 0 && !single {
        _ = try self.Merge(g, h, par)
    }
    // 2. Dedicated exits: each exit target with an outside predecessor, from the current CFG.
    try self.ExitTargets(&*g, l)
    for ti in 0..self.targets.Len() {
        t := self.targets[ti]
        var dedicated := true
        for p in g.Preds(t) {
            if !self.InLoop(l, p) {
                dedicated = false
            }
        }
        if dedicated {
            continue
        }
        self.edges.Clear()
        for p in g.Preds(t) {
            if self.InLoop(l, p) {
                try self.AddEdgesTo(&*g, p, t)
            }
        }
        _ = try self.Merge(g, t, self.Common(l, self.LoopOf(t)))
    }
    // 3. Exit phis.
    try self.ExitPhis(g, l)
}

// Appends every edge p -> t as `(p << 32) | successor index` to the edge scratch list, once per edge.
LoopShape.AddEdgesTo(mut self, g: &helios_ir.Graph, p: helios_ir.BlockId, t: helios_ir.BlockId): layout.CompileError!void {
    for e in self.edges.Items() {
        if Trunc[u32](e >> 32) == p {
            return
        }
    }
    for k, s in g.Succs(p) {
        if s == t {
            self.edges.Push((u64(p) << 32) | u64(Trunc[u32](k))) else { fail LoopOom() }
        }
    }
}

// Fills the target scratch list with the distinct blocks outside loop `l` that its blocks have edges into, from the
// current CFG (the body's blocks and the blocks this pass added inside it). O(blocks + edges).
LoopShape.ExitTargets(mut self, g: &helios_ir.Graph, l: LoopId): layout.CompileError!void {
    self.targets.Clear()
    for bi in 0..g.BlockCount() {
        b := Trunc[u32](bi)
        if g.BlockAt(b).dead || !self.InLoop(l, b) {
            continue
        }
        for s in g.Succs(b) {
            if self.InLoop(l, s) {
                continue
            }
            var seen := false
            for x in self.targets.Items() {
                if x == s {
                    seen = true
                }
            }
            if !seen {
                self.targets.Push(s) else { fail LoopOom() }
            }
        }
    }
}

// Merges the edges of the edge scratch list, all into block `t`, into one new block in loop `in_loop` that jumps to
// `t`, and returns it; a single edge is split instead (`SplitEdge`). Each phi of `t` keeps one operand for the new
// block: the edges' common value, or a new phi of the merged block over them.
LoopShape.Merge(mut self, g: mut helios_ir.Graph, t: helios_ir.BlockId, in_loop: LoopId): layout.CompileError!helios_ir.BlockId {
    if self.edges.Len() == 1 {
        e := self.edges[0]
        m := try g.SplitEdge(Trunc[u32](e >> 32), int(Trunc[u32](e)))
        try self.NewBlock(m, in_loop)
        return m
    }
    // Each edge's phi operands, read before any edge moves: vals[e * nphi + k] for phi k.
    self.vals.Clear()
    var nphi := 0
    var phi := g.FirstPhi(t)
    for phi != helios_ir.NoNode {
        nphi += 1
        phi = g.Next(phi)
    }
    for e in self.edges.Items() {
        slot := LoopPredSlot(&*g, Trunc[u32](e >> 32), int(Trunc[u32](e)))
        phi = g.FirstPhi(t)
        for phi != helios_ir.NoNode {
            self.vals.Push(g.Input(phi, slot)) else { fail LoopOom() }
            phi = g.Next(phi)
        }
    }
    m := try g.AddBlock()
    try self.NewBlock(m, in_loop)
    // The merged block's phis, one per phi of t whose edges disagree (NoNode where they agree).
    self.joins.Clear()
    phi = g.FirstPhi(t)
    var k := 0
    for phi != helios_ir.NoNode {
        var same := true
        for j in 1..self.edges.Len() {
            if self.vals[j * nphi + k] != self.vals[k] {
                same = false
            }
        }
        mp := if same { helios_ir.NoNode } else { try g.AddPhi(m, g.RepOf(phi)) }
        self.joins.Push(mp) else { fail LoopOom() }
        phi = g.Next(phi)
        k += 1
    }
    // Move each edge to m: a Jump is retargeted, any other terminator's edge is split first.
    for j in 0..self.edges.Len() {
        e := self.edges[j]
        p := Trunc[u32](e >> 32)
        var src := p
        if g.Succs(p).Len() != 1 {
            src = try g.SplitEdge(p, int(Trunc[u32](e)))
            try self.NewBlock(src, self.Common(self.LoopOf(p), in_loop))
        }
        _ = try g.SetJump(src, m)
        slot := g.Preds(m).Len() - 1
        for kk in 0..nphi {
            mp := self.joins[kk]
            if mp != helios_ir.NoNode {
                try g.SetInput(mp, slot, self.vals[j * nphi + kk])
            }
        }
    }
    _ = try g.SetJump(m, t)
    slot := g.Preds(t).Len() - 1
    phi = g.FirstPhi(t)
    k = 0
    for phi != helios_ir.NoNode {
        v := if self.joins[k] == helios_ir.NoNode { self.vals[k] } else { self.joins[k] }
        try g.SetInput(phi, slot, v)
        phi = g.Next(phi)
        k += 1
    }
    return m
}

// The predecessor slot of `t` (where `t` is successor `k` of `p`) that edge feeds: the n-th occurrence of `p` among
// `t`'s predecessors, n the number of earlier successor slots of `p` naming `t` (as `SplitEdge` counts them).
LoopPredSlot(g: &helios_ir.Graph, p: helios_ir.BlockId, k: int): int {
    succs := g.Succs(p)
    t := succs[k]
    var nth := 0
    for i in 0..k {
        if succs[i] == t {
            nth += 1
        }
    }
    var seen := 0
    for i, x in g.Preds(t) {
        if x == p {
            if seen == nth {
                return i
            }
            seen += 1
        }
    }
    return 0
}

// The block of each node's anchor (see `LoopShape.anchor`): placed nodes their block; a detached node the block of
// its deepest operand anchor (greatest dominator-tree depth), by an explicit-stack post-order over detached nodes.
LoopAnchors(g: &helios_ir.Graph, rpo: &helios_ir.Rpo, dom: &helios_ir.DomTree, a: &Arena): layout.CompileError!mut []helios_ir.BlockId from a {
    nb := g.BlockCount()
    var depth := a.Slice[u32](nb) else { fail LoopOom() }
    for b in rpo.order {
        d := dom.Idom(b)
        depth[int(b)] = if d == b || d == helios_ir.NoBlock { 0 } else { depth[int(d)] + 1 }
    }
    nn := g.NodeCount()
    var anchor := a.Slice[helios_ir.BlockId](nn) else { fail LoopOom() }
    // 0 unvisited, 1 on the stack, 2 done.
    var state := a.Slice[u8](nn) else { fail LoopOom() }
    var stack := List[helios_ir.NodeId].New(a)
    for i in 0..nn {
        n := Trunc[u32](i)
        anchor[i] = if g.IsFloating(n) || g.IsDead(n) { helios_ir.NoBlock } else { g.NodeAt(n).block }
        if !g.IsFloating(n) {
            state[i] = 2
        }
    }
    for i in 0..nn {
        if state[i] != 0 {
            continue
        }
        stack.Push(Trunc[u32](i)) else { fail LoopOom() }
        state[i] = 1
        for stack.Len() > 0 {
            n := stack[stack.Len() - 1]
            var pushed := false
            for k in 0..g.InputCount(n) {
                d := g.Input(n, k)
                if d != helios_ir.NoNode && state[int(d)] == 0 {
                    state[int(d)] = 1
                    stack.Push(d) else { fail LoopOom() }
                    pushed = true
                    break
                }
            }
            if pushed {
                continue
            }
            _ = stack.Pop()
            var best := helios_ir.NoBlock
            for k in 0..g.InputCount(n) {
                d := g.Input(n, k)
                if d == helios_ir.NoNode {
                    continue
                }
                b := anchor[int(d)]
                if b != helios_ir.NoBlock && int(b) < nb && (best == helios_ir.NoBlock || depth[int(b)] > depth[int(best)]) {
                    best = b
                }
            }
            anchor[int(n)] = best
            state[int(n)] = 2
        }
    }
    return anchor
}
