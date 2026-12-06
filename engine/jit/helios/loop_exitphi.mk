// Why: Inserts dedicated exit phis and join phis for loop-defined values used outside a loop during loop shaping.
// What: Internal `LoopShape` exit-phi methods (`ExitPhis`, `RewriteDetached`, `Defined`, `IsExit`, `ExitPhi`, `ValueIn`, `RewriteState`, `RemoveTrivialJoins`).
// How: Uses Braun et al.'s on-demand predecessor walk with an explicit stack from post-loop uses (including frame states and detached-node anchors) back to dedicated exit blocks, then strips trivial join phis.

import helios_ir
import layout

// Step 3 for loop `l`.
LoopShape.ExitPhis(mut self, g: mut helios_ir.Graph, l: LoopId): layout.CompileError!void {
    self.loop = l
    self.exit_phi.Clear()
    self.exit_vals.Clear()
    self.joins.Clear()
    // Only the nodes that exist now are users; the phis this step makes are not rewritten.
    nn := g.NodeCount()
    for i in 0..nn {
        n := Trunc[u32](i)
        if !helios_ir.IsLiveNode(&*g, n) {
            continue
        }
        if g.IsFloating(n) {
            try self.RewriteDetached(g, l, n)
            continue
        }
        b := g.NodeAt(n).block
        if self.InLoop(l, b) {
            continue
        }
        phi := g.Op(n) == helios_ir.Op.Phi
        for k in 0..g.InputCount(n) {
            d := g.Input(n, k)
            if d == helios_ir.NoNode || !self.Defined(&*g, l, d) {
                continue
            }
            var at := b
            if phi {
                at = g.Preds(b)[k]
                if self.InLoop(l, at) {
                    continue
                }
            }
            v := try self.ValueIn(g, d, at)
            try g.SetInput(n, k, v)
        }
        fs := g.NodeAt(n).frame_state
        if fs != helios_ir.NoFrameState {
            nfs := try self.RewriteState(g, fs, b)
            if nfs != fs {
                try g.SetFrameState(n, nfs)
            }
        }
    }
    try self.RemoveTrivialJoins(g)
}

// Detached node `n`, when it lies after loop `l` (its anchor, the deepest of its operands' blocks, is outside the loop
// and so below the loop's exits) and reads a value defined in the loop: each such operand becomes the value reaching
// its anchor block, so that once the loop is cloned the node is still placeable at or below its anchor (the loop
// value alone no longer dominates there). A detached node whose anchor is in the loop is a loop value itself
// (`Defined`), copied with the loop; one with no placed operand is loop-invariant.
LoopShape.RewriteDetached(mut self, g: mut helios_ir.Graph, l: LoopId, n: helios_ir.NodeId): layout.CompileError!void {
    if int(n) >= self.anchor.Len() {
        return
    }
    ab := self.anchor[int(n)]
    if ab == helios_ir.NoBlock || self.InLoop(l, ab) {
        return
    }
    for k in 0..g.InputCount(n) {
        d := g.Input(n, k)
        if d != helios_ir.NoNode && self.Defined(&*g, l, d) {
            v := try self.ValueIn(g, d, ab)
            try g.SetInput(n, k, v)
        }
    }
}

// True when `d` is defined in loop `l`: placed in its body, or detached with its anchor there. Nodes made after the
// pass started are this pass's phis, placed.
LoopShape.Defined(&self, g: &helios_ir.Graph, l: LoopId, d: helios_ir.NodeId): bool {
    if int(d) >= self.anchor.Len() {
        return !g.IsFloating(d) && self.InLoop(l, g.NodeAt(d).block)
    }
    ab := self.anchor[int(d)]
    return ab != helios_ir.NoBlock && self.InLoop(l, ab)
}

// True when `x`, outside the loop being shaped, is one of its (dedicated) exit blocks.
LoopShape.IsExit(&self, g: &helios_ir.Graph, x: helios_ir.BlockId): bool {
    for p in g.Preds(x) {
        if self.InLoop(self.loop, p) {
            return true
        }
    }
    return false
}

// The exit phi of `v` in exit block `x`, made on first request with every operand `v`.
LoopShape.ExitPhi(mut self, g: mut helios_ir.Graph, x: helios_ir.BlockId, v: helios_ir.NodeId): layout.CompileError!helios_ir.NodeId {
    key := (u64(x) << 32) | u64(v)
    for i, e in self.exit_phi.Items() {
        if e == key {
            return self.exit_vals[i]
        }
    }
    phi := try g.AddPhi(x, g.RepOf(v))
    for k in 0..g.InputCount(phi) {
        try g.SetInput(phi, k, v)
    }
    self.exit_phi.Push(key) else { fail LoopOom() }
    self.exit_vals.Push(phi) else { fail LoopOom() }
    return phi
}

// The value of `v` (defined in the loop being shaped) throughout block `b`, outside it (see the file comment).
LoopShape.ValueIn(mut self, g: mut helios_ir.Graph, v: helios_ir.NodeId, b: helios_ir.BlockId): layout.CompileError!helios_ir.NodeId {
    for x in self.touched.Items() {
        self.memo[int(x)] = helios_ir.NoNode
    }
    self.touched.Clear()
    for self.memo.Len() < g.BlockCount() {
        self.memo.Push(helios_ir.NoNode) else { fail LoopOom() }
    }
    first_join := self.joins.Len()
    self.stack.Clear()
    self.stack.Push(b) else { fail LoopOom() }
    for self.stack.Len() > 0 {
        x := self.stack[self.stack.Len() - 1]
        if self.memo[int(x)] != helios_ir.NoNode {
            _ = self.stack.Pop()
            continue
        }
        var val := helios_ir.NoNode
        np := g.Preds(x).Len()
        if self.IsExit(&*g, x) {
            val = try self.ExitPhi(g, x, v)
        } else if np == 0 {
            val = v
        } else if np == 1 {
            p := g.Preds(x)[0]
            val = self.memo[int(p)]
            if val == helios_ir.NoNode {
                self.stack.Push(p) else { fail LoopOom() }
                continue
            }
        } else {
            val = try g.AddPhi(x, g.RepOf(v))
            self.joins.Push(val) else { fail LoopOom() }
            for p in g.Preds(x) {
                if self.memo[int(p)] == helios_ir.NoNode {
                    self.stack.Push(p) else { fail LoopOom() }
                }
            }
        }
        self.memo[int(x)] = val
        self.touched.Push(x) else { fail LoopOom() }
        // A join stays on the stack under its predecessors only until they are memoized; drop it now if on top.
        if self.stack[self.stack.Len() - 1] == x {
            _ = self.stack.Pop()
        }
    }
    // Fill the joins this walk made, now that every predecessor's value is known.
    for j in first_join..self.joins.Len() {
        phi := self.joins[j]
        jb := g.NodeAt(phi).block
        for k in 0..g.InputCount(phi) {
            p := g.Preds(jb)[k]
            pv := self.memo[int(p)]
            try g.SetInput(phi, k, if pv == helios_ir.NoNode { v } else { pv })
        }
    }
    return self.memo[int(b)]
}

// Frame state `fs` of a node in block `b` outside the loop, with every entry of its chain that names a value defined
// in the loop replaced by the value reaching `b`; `fs` itself when it names none. Re-interned from the outermost
// frame, so states shared with nodes inside the loop are left alone.
LoopShape.RewriteState(mut self, g: mut helios_ir.Graph, fs: helios_ir.FrameStateId, b: helios_ir.BlockId): layout.CompileError!helios_ir.FrameStateId {
    self.states.Clear()
    var any := false
    var x := fs
    for x != helios_ir.NoFrameState {
        self.states.Push(x) else { fail LoopOom() }
        for k in 0..int(g.FrameStateAt(x).nvalues) {
            d := g.FrameStateValue(x, k)
            if d != helios_ir.NoNode && self.Defined(&*g, self.loop, d) {
                any = true
            }
        }
        x = g.FrameStateAt(x).parent
    }
    if !any {
        return fs
    }
    var parent := helios_ir.NoFrameState
    var i := self.states.Len()
    for i > 0 {
        i -= 1
        s := self.states[i]
        st := *g.FrameStateAt(s)
        self.fsvals.Clear()
        for k in 0..int(st.nvalues) {
            var d := g.FrameStateValue(s, k)
            if d != helios_ir.NoNode && self.Defined(&*g, self.loop, d) {
                d = try self.ValueIn(g, d, b)
            }
            self.fsvals.Push(d) else { fail LoopOom() }
        }
        parent = try g.InternFrameState(st.code, st.offset, parent, st.pending, self.fsvals.Items())
    }
    return parent
}

// Removes the join phis whose operands are all one value (or the phi itself), until none is left.
LoopShape.RemoveTrivialJoins(mut self, g: mut helios_ir.Graph): layout.CompileError!void {
    var changed := true
    for changed {
        changed = false
        for j in 0..self.joins.Len() {
            phi := self.joins[j]
            if g.IsDead(phi) {
                continue
            }
            var same := helios_ir.NoNode
            var trivial := true
            for k in 0..g.InputCount(phi) {
                d := g.Input(phi, k)
                if d == phi || d == same {
                    continue
                }
                if same != helios_ir.NoNode {
                    trivial = false
                    break
                }
                same = d
            }
            if trivial && same != helios_ir.NoNode {
                try g.ReplaceUses(phi, same)
                try g.Remove(phi)
                changed = true
            }
        }
    }
}
