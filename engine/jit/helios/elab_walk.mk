// Why: Drives the dominator-tree preorder traversal and detached-use rewriting work items for `Elaborate`.
// What: Internal `Elaborate` traversal methods (`IsDetached`, `IdOf`, `IsRecipe`, `EnterBlock`, `NodeUses`, `StateUses`, `Reintern`, `SuccUses`).
// How: Queues block children, node inputs, frame-state value chains (re-interning mutated frame states on demand), and successor edge phi operands onto the explicit elaboration stack.

import helios_ir
import layout

// True when operand or frame-state value `d` is a detached pure node the e-graph's intake saw.
Elaborate.IsDetached(&self, g: &helios_ir.Graph, d: helios_ir.NodeId): bool {
    return d != helios_ir.NoNode && int(d) < self.nir && g.IsFloating(d) && !g.IsDead(d)
}

// The e-graph id detached node `d` entered as.
Elaborate.IdOf(&self, d: helios_ir.NodeId): layout.CompileError!EgraphId {
    c := self.ext.eg.ClassOf(d)
    if c == EgraphNone {
        // A detached node intake did not enter: not pure, or forwarded (Input resolves forwarding).
        fail layout.CompileError.Internal()
    }
    return c
}

// True when frame-state value `d` is a pre-existing virtual-object recipe (`RematObject` or `RematArguments`).
Elaborate.IsRecipe(&self, g: &helios_ir.Graph, d: helios_ir.NodeId): bool {
    if d == helios_ir.NoNode || int(d) >= self.nir || !g.IsFloating(d) || g.IsDead(d) {
        return false
    }
    op := g.Op(d)
    return op == helios_ir.Op.RematObject || op == helios_ir.Op.RematArguments
}

// Walks block `b`: its uses first, then its dominator-tree children in order.
Elaborate.EnterBlock(mut self, g: &helios_ir.Graph, b: helios_ir.BlockId): layout.CompileError!void {
    if int(b) >= g.BlockCount() || g.BlockAt(b).dead {
        fail layout.CompileError.Internal()
    }
    self.block = b
    // Children last first, so the first is walked first; the list grows only here, by the children's count.
    kids := self.dom.Children(b)
    var k := kids.Len()
    for k > 0 {
        k -= 1
        self.work.Push(ElabItem(kind: ElabKind.Enter, a: kids[k], b: 0)) else { fail ElabOom() }
    }
    term := g.Terminator(b)
    if term == helios_ir.NoNode {
        fail layout.CompileError.Internal()
    }
    first := g.First(b)
    try self.Push(ElabKind.Uses, if first != helios_ir.NoNode { first } else { term }, 0)
}

// Rewrites the uses of node `n` of the current block: its operands, then its frame-state chain; then continues with
// the next node, the terminator, or (after the terminator) the successors' phi operands.
Elaborate.NodeUses(mut self, g: &helios_ir.Graph, n: helios_ir.NodeId): layout.CompileError!void {
    self.at = n
    // The walk reaches only the intake's nodes: what elaboration places goes before a node already reached, or at
    // the end of an enclosing block, walked already.
    if int(n) < self.walked.Len() {
        self.walked[int(n)] = true
    }
    term := g.Terminator(self.block)
    if n == term {
        try self.Push(ElabKind.Succ, self.block, 0)
    } else {
        nx := g.Next(n)
        try self.Push(ElabKind.Uses, if nx != helios_ir.NoNode { nx } else { term }, 0)
    }
    if g.NodeAt(n).frame_state != helios_ir.NoFrameState {
        try self.StateUses(g, n)
    }
    k := g.InputCount(n)
    for i in 0..k {
        slot := k - 1 - i
        d := g.Input(n, slot)
        if self.IsDetached(g, d) {
            c := try self.IdOf(d)
            try self.Push(ElabKind.FixInput, Trunc[u32](slot), 0)
            try self.Push(ElabKind.Elab, c, 0)
        }
    }
}

// Copies node `n`'s frame-state chain (innermost frame first) into the scratch lists and, when a value is a detached
// node, queues its rewriting and the chain's re-interning (`Reintern`). A state the previous node of this block
// re-interned is given that node's result directly: its values elaborate to the same nodes (the scoped map's, the
// block's constants), so consecutive guards on one state cost O(1).
Elaborate.StateUses(mut self, g: &helios_ir.Graph, n: helios_ir.NodeId): layout.CompileError!void {
    fs_in := g.NodeAt(n).frame_state
    if fs_in == self.memo_in && self.block == self.memo_block {
        try self.Push(ElabKind.Reintern, n, 1)
        return
    }
    self.fs_frames.Clear()
    self.fs_vals.Clear()
    self.fs_has_addr = false
    // A parent is interned before its child, so the chain ends; reject invalid/cyclic chains.
    var fs := g.NodeAt(n).frame_state
    limit := g.FrameStateCount()
    for fs != helios_ir.NoFrameState {
        if int(fs) >= limit || self.fs_frames.Len() >= limit {
            fail layout.CompileError.Internal()
        }
        self.fs_frames.Push(fs) else { fail ElabOom() }
        nv := int(g.FrameStateAt(fs).nvalues)
        for k in 0..nv {
            self.fs_vals.Push(g.FrameStateValue(fs, k)) else { fail ElabOom() }
        }
        fs = g.FrameStateAt(fs).parent
    }
    var queued := false
    for idx in 0..self.fs_vals.Len() {
        d := self.fs_vals[idx]
        if self.IsRecipe(g, d) {
            try self.EnsureRematTables()
            if !queued {
                try self.Push(ElabKind.Reintern, n, 0)
                queued = true
            }
            try self.Push(ElabKind.FixState, Trunc[u32](idx), 0)
            try self.Push(ElabKind.ElabRemat, d, 0)
            continue
        }
        if !self.IsDetached(g, d) {
            continue
        }
        if !queued {
            try self.Push(ElabKind.Reintern, n, 0)
            queued = true
        }
        c := try self.IdOf(d)
        try self.Push(ElabKind.FixState, Trunc[u32](idx), 0)
        try self.Push(ElabKind.Elab, c, 0)
    }
}

// Interns node `n`'s rewritten frame-state chain, outermost frame first, and gives it to `n`; or, with `memo`, gives
// it the previous re-interning's result (see `StateUses`). The result is remembered unless a value is an address,
// which is rematerialized at each use.
Elaborate.Reintern(mut self, g: mut helios_ir.Graph, n: helios_ir.NodeId, memo: bool): layout.CompileError!void {
    if memo {
        try g.SetFrameState(n, self.memo_out)
        return
    }
    fs_in := g.NodeAt(n).frame_state
    var remember := !self.fs_has_addr
    var parent := helios_ir.NoFrameState
    var end := self.fs_vals.Len()
    var j := self.fs_frames.Len()
    for j > 0 {
        j -= 1
        st := *g.FrameStateAt(self.fs_frames[j])
        start := end - int(st.nvalues)
        if start < 0 {
            fail layout.CompileError.Internal()
        }
        parent = try g.InternFrameState(st.code, st.offset, parent, st.pending, self.fs_vals.Items()[start..end])
        end = start
    }
    if parent != g.NodeAt(n).frame_state {
        try g.SetFrameState(n, parent)
    }
    for v in self.fs_vals.Items() {
        if v != helios_ir.NoNode && g.RepOf(v) == helios_ir.Rep.Addr {
            remember = false
        }
    }
    self.memo_in = if remember { fs_in } else { helios_ir.NoFrameState }
    self.memo_out = parent
    self.memo_block = self.block
}

// Queues the rewriting of the phi operands that the edges of block `b` from its successor index `k` give to that
// successor, then continues with index `k + 1`. A successor named twice (a `Switch`) is done once, for every edge
// from `b` (`seen` holds the block whose edges into it were done last; each terminator is walked once). O(the
// successor's predecessors + its phis times the edges from `b`).
Elaborate.SuccUses(mut self, g: &helios_ir.Graph, b: helios_ir.BlockId, k: u32): layout.CompileError!void {
    if int(k) >= g.Succs(b).Len() {
        return
    }
    try self.Push(ElabKind.Succ, b, k + 1)
    s := g.Succs(b)[int(k)]
    if int(s) >= g.BlockCount() || g.BlockAt(s).dead {
        fail layout.CompileError.Internal()
    }
    if self.seen[int(s)] == b || g.FirstPhi(s) == helios_ir.NoNode {
        return
    }
    self.seen[int(s)] = b
    self.slots.Clear()
    for j, p in g.Preds(s) {
        if p == b {
            self.slots.Push(Trunc[u32](j)) else { fail ElabOom() }
        }
    }
    npreds := g.Preds(s).Len()
    var phi := g.FirstPhi(s)
    for phi != helios_ir.NoNode {
        if g.InputCount(phi) != npreds {
            fail layout.CompileError.Internal()
        }
        for si in 0..self.slots.Len() {
            j := int(self.slots[si])
            d := g.Input(phi, j)
            if self.IsDetached(g, d) {
                c := try self.IdOf(d)
                try self.Push(ElabKind.FixPhi, phi, Trunc[u32](j))
                try self.Push(ElabKind.Elab, c, 0)
            }
        }
        phi = g.Next(phi)
    }
}
