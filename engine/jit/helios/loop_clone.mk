// Why: Clones a shaped reducible loop body (including nested loops and loop-dependent detached pure nodes) with full SSA and frame-state repair.
// What: `LoopClone` (`Block`, `Node`, `Header`) and `CloneLoop`.
// How: Relies on `LoopShape`'s dedicated exits so SSA repair only needs to populate header and exit phi operands; maps cloned blocks, placed nodes, detached pure nodes, sites, and re-interned frame states in linear time.

import helios_ir
import layout

/// A loop's copy: the map from each original block and node to its copy (`NoBlock`, `NoNode` when not copied).
export view struct LoopClone {
    blocks: []helios_ir.BlockId
    nodes: []helios_ir.NodeId
    header: helios_ir.BlockId
}

/// The copy of block `b`, or `NoBlock`.
export LoopClone.Block(&self, b: helios_ir.BlockId): helios_ir.BlockId {
    return if int(b) < self.blocks.Len() { self.blocks[int(b)] } else { helios_ir.NoBlock }
}

/// The copy of node `n`, or `NoNode` when it was not copied.
export LoopClone.Node(&self, n: helios_ir.NodeId): helios_ir.NodeId {
    return if int(n) < self.nodes.Len() { self.nodes[int(n)] } else { helios_ir.NoNode }
}

/// The copy of the loop's header.
export LoopClone.Header(&self): helios_ir.BlockId {
    return self.header
}

// The state of one copy.
view struct LoopCloner {
    tree: &LoopTree
    l: LoopId
    // The block a back-edge of the copy goes to.
    back: helios_ir.BlockId
    blocks: mut []helios_ir.BlockId
    nodes: mut []helios_ir.NodeId
    ins: List[helios_ir.NodeId]
    succs: List[helios_ir.BlockId]
    fsvals: List[helios_ir.NodeId]
    chain: List[helios_ir.FrameStateId]
}

// The error of a loop that is not shaped (no preheader, an exit that is not dedicated) or is irreducible.
LoopCloneBad(): layout.CompileError {
    return layout.CompileError.Internal()
}

/// Copies loop `l` of `tree` (built after `LoopShape` ran, so `l` has a preheader and dedicated exits) into new blocks
/// and nodes of `g`, its back-edges going to `back`, which is the original header (peeling, unrolling) or `NoBlock`
/// for the copy's own header (an independent copy). Fails on an irreducible or unshaped loop and on any other `back`.
/// Allocates the maps in `a`.
export CloneLoop(g: mut helios_ir.Graph, tree: &LoopTree, l: LoopId, back: helios_ir.BlockId, a: &Arena): layout.CompileError!LoopClone from a, tree {
    lp := tree.LoopAt(l)
    if lp.irreducible || lp.preheader == helios_ir.NoBlock || (back != helios_ir.NoBlock && back != lp.header) {
        fail LoopCloneBad()
    }
    for e in tree.Exits(l) {
        if !tree.IsDedicatedExit(&*g, l, e.to) {
            fail LoopCloneBad()
        }
    }
    nb := g.BlockCount()
    nn := g.NodeCount()
    var blocks := a.Slice[helios_ir.BlockId](nb) else { fail LoopOom() }
    var nodes := a.Slice[helios_ir.NodeId](nn) else { fail LoopOom() }
    for i in 0..nb {
        blocks[i] = helios_ir.NoBlock
    }
    for i in 0..nn {
        nodes[i] = helios_ir.NoNode
    }
    var c := LoopCloner(
        tree: tree,
        l: l,
        back: back,
        blocks: blocks,
        nodes: nodes,
        ins: List[helios_ir.NodeId].New(a),
        succs: List[helios_ir.BlockId].New(a),
        fsvals: List[helios_ir.NodeId].New(a),
        chain: List[helios_ir.FrameStateId].New(a),
    )
    for b in tree.Body(l) {
        c.blocks[int(b)] = try g.AddBlock()
    }
    if c.back == helios_ir.NoBlock {
        c.back = c.blocks[int(lp.header)]
    }
    try c.CopyNodes(g, a)
    try c.CopyTerminators(g)
    try c.RemapNodes(g)
    try c.FillEdges(g)
    return LoopClone(blocks: c.blocks[..], nodes: c.nodes[..], header: c.blocks[int(lp.header)])
}

// Makes the copy of every placed node of the body (phis with no operand yet, others with the original operands) and
// of every detached node defined in the loop.
LoopCloner.CopyNodes(mut self, g: mut helios_ir.Graph, a: &Arena): layout.CompileError!void {
    rpo := try helios_ir.ComputeRpo(&*g, a)
    dom := try helios_ir.ComputeDominators(&*g, &rpo, a)
    anchor := try LoopAnchors(&*g, &rpo, &dom, a)
    for b in self.tree.Body(self.l) {
        m := self.blocks[int(b)]
        var n := g.FirstPhi(b)
        for n != helios_ir.NoNode {
            self.nodes[int(n)] = try g.AddPhi(m, g.RepOf(n))
            n = g.Next(n)
        }
        n = g.First(b)
        for n != helios_ir.NoNode {
            self.nodes[int(n)] = try LoopCopyNode(g, n, m)
            n = g.Next(n)
        }
    }
    for i in 0..anchor.Len() {
        n := Trunc[u32](i)
        ab := anchor[i]
        if g.IsFloating(n) && helios_ir.IsLiveNode(&*g, n) && ab != helios_ir.NoBlock && self.tree.Contains(self.l, ab) {
            self.nodes[i] = try LoopCopyNode(g, n, helios_ir.NoBlock)
        }
    }
}

// A copy of node `n` (not a phi) at the end of block `m` (detached for `NoBlock`), with its immediate, flags, check
// kind, site, location set and frame state; `RemapNodes` gives it its operands.
LoopCopyNode(g: mut helios_ir.Graph, n: helios_ir.NodeId, m: helios_ir.BlockId): layout.CompileError!helios_ir.NodeId {
    nd := *g.NodeAt(n)
    x := try g.Add(m, nd.op, nd.rep, helios_ir.NoInputs)
    try g.SetImm(x, nd.imm)
    try g.SetFlags(x, nd.flags)
    try g.SetCheckKind(x, nd.check)
    try g.SetLocs(x, nd.locs)
    try g.SetFrameState(x, nd.frame_state)
    if nd.site != helios_ir.NoSite {
        s := g.SiteOf(n)
        try g.SetSite(x, s.code, s.offset)
    }
    return x
}

// The copy of `d` if it was copied, else `d` (a value from outside the loop).
LoopCloner.Map(&self, d: helios_ir.NodeId): helios_ir.NodeId {
    if d == helios_ir.NoNode || int(d) >= self.nodes.Len() || self.nodes[int(d)] == helios_ir.NoNode {
        return d
    }
    return self.nodes[int(d)]
}

// The copy's successor for an original successor `s`: a back-edge to the loop's header goes to `back`, a body block
// to its copy, an exit block stays.
LoopCloner.MapSucc(&self, s: helios_ir.BlockId): helios_ir.BlockId {
    if s == self.tree.LoopAt(self.l).header {
        return self.back
    }
    if self.blocks[int(s)] != helios_ir.NoBlock {
        return self.blocks[int(s)]
    }
    return s
}

// Ends every copied block like its original, operands and successors mapped, with its immediate, flags, check kind,
// location set and site; a `Switch` shares its case run, an `Exit` keeps its kind and its frame state is mapped.
LoopCloner.CopyTerminators(mut self, g: mut helios_ir.Graph): layout.CompileError!void {
    for b in self.tree.Body(self.l) {
        t := g.Terminator(b)
        if t == helios_ir.NoNode {
            fail LoopCloneBad()
        }
        self.ins.Clear()
        for k in 0..g.InputCount(t) {
            self.ins.Push(self.Map(g.Input(t, k))) else { fail LoopOom() }
        }
        self.succs.Clear()
        for s in g.Succs(b) {
            self.succs.Push(self.MapSucc(s)) else { fail LoopOom() }
        }
        nd := *g.NodeAt(t)
        x := try g.SetTerminator(self.blocks[int(b)], nd.op, self.ins.Items(), self.succs.Items())
        try g.SetImm(x, nd.imm)
        try g.SetFlags(x, nd.flags)
        try g.SetCheckKind(x, nd.check)
        try g.SetLocs(x, nd.locs)
        // An `Exit`'s site is the (site, kind) its exit records in the ledger: the copy records the same one.
        if nd.site != helios_ir.NoSite {
            s := g.SiteOf(t)
            try g.SetSite(x, s.code, s.offset)
        }
        try g.SetFrameState(x, try self.MapState(g, nd.frame_state))
    }
}

// Maps the operands and frame states of every copied non-phi node.
LoopCloner.RemapNodes(mut self, g: mut helios_ir.Graph): layout.CompileError!void {
    for i in 0..self.nodes.Len() {
        x := self.nodes[i]
        n := Trunc[u32](i)
        if x == helios_ir.NoNode || g.Op(n) == helios_ir.Op.Phi {
            continue
        }
        self.ins.Clear()
        for k in 0..g.InputCount(n) {
            self.ins.Push(self.Map(g.Input(n, k))) else { fail LoopOom() }
        }
        try g.SetInputs(x, self.ins.Items())
        try g.SetFrameState(x, try self.MapState(g, g.NodeAt(n).frame_state))
    }
}

// Frame state `fs` with every value of its chain mapped to its copy, re-interned from the outermost frame; `fs` when
// it names no copied value.
LoopCloner.MapState(mut self, g: mut helios_ir.Graph, fs: helios_ir.FrameStateId): layout.CompileError!helios_ir.FrameStateId {
    self.chain.Clear()
    var any := false
    var x := fs
    for x != helios_ir.NoFrameState {
        self.chain.Push(x) else { fail LoopOom() }
        for k in 0..int(g.FrameStateAt(x).nvalues) {
            if self.Map(g.FrameStateValue(x, k)) != g.FrameStateValue(x, k) {
                any = true
            }
        }
        x = g.FrameStateAt(x).parent
    }
    if !any {
        return fs
    }
    var parent := helios_ir.NoFrameState
    var i := self.chain.Len()
    for i > 0 {
        i -= 1
        s := self.chain[i]
        st := *g.FrameStateAt(s)
        self.fsvals.Clear()
        for k in 0..int(st.nvalues) {
            self.fsvals.Push(self.Map(g.FrameStateValue(s, k))) else { fail LoopOom() }
        }
        parent = try g.InternFrameState(st.code, st.offset, parent, st.pending, self.fsvals.Items())
    }
    return parent
}

// Fills, for every edge a copied block's terminator made, the target's phi operand for it: the copy of the value the
// original edge carries into the original target's phi (the copy's phi when the target is a copied block, the phi
// itself when it is an exit block or the original header).
LoopCloner.FillEdges(mut self, g: mut helios_ir.Graph): layout.CompileError!void {
    for b in self.tree.Body(self.l) {
        m := self.blocks[int(b)]
        succs := g.Succs(b).Len()
        for k in 0..succs {
            s := g.Succs(b)[k]
            t := g.Succs(m)[k]
            slot := LoopPredSlot(&*g, b, k)
            tslot := LoopPredSlot(&*g, m, k)
            var phi := g.FirstPhi(s)
            for phi != helios_ir.NoNode {
                v := self.Map(g.Input(phi, slot))
                target_phi := if t == s { phi } else { self.nodes[int(phi)] }
                if target_phi != helios_ir.NoNode {
                    try g.SetInput(target_phi, tslot, v)
                }
                phi = g.Next(phi)
            }
        }
    }
}
