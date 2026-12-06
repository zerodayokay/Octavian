// Why: Elaborates extracted e-nodes back into placed Helios IR nodes along the dominator tree with scoped value numbering and loop-invariant hoisting.
// What: `Elaborate` (`New`, `Placed`, `SteppedPass`) and explicit work/value stack types.
// How: Walks reachable blocks in dominator-tree preorder using an explicit arena stack; reuses dominating `placed[e]` entries via O(1) dominance checks, places new pure nodes at the shallowest loop preheader between operands and use, rematerializes constants/addresses locally, and updates uses individually.

import helios_ir
import layout

/// The elaboration pass's state (see the file comment), in a compile's arena.
export view struct Elaborate {
    arena: &Arena
    ext: Extraction
    dom: helios_ir.DomTree
    tree: LoopTree
    // The IR node count the e-graph's intake saw (a detached operand is one of those nodes).
    nir: int
    // Per chosen e-node: its placed node, or `NoNode` (the scoped map); for a constant, its copy in the block being
    // walked (`ConstIn`).
    placed: mut []helios_ir.NodeId
    // Per constant e-node: its copy last made in an enclosing block, or `NoNode` (`ConstIn`).
    konst: mut []helios_ir.NodeId
    // Per IR node of the intake: true once the walk reached it (`Available`).
    walked: mut []bool
    // Lazy tables for frame-state recipes (`RematObject`, `RematArguments`), indexed by intake node id `< nir`.
    remat_ready: bool
    remat_node: mut []helios_ir.NodeId
    remat_block: mut []helios_ir.BlockId
    remat_has_addr: mut []bool
    remat_active: mut []bool
    remat_replaced: mut []bool
    old_remats: List[helios_ir.NodeId]
    remat_ins: List[helios_ir.NodeId]
    work: List[ElabItem]
    vals: List[ElabVal]
    // The current frame-state chain: its frames innermost first, and their values in that order.
    fs_frames: List[helios_ir.FrameStateId]
    fs_vals: List[helios_ir.NodeId]
    // Per block: the block whose edges into it had their phi operands queued last (`SuccUses`); scratch for the
    // predecessor slots of those edges.
    seen: mut []helios_ir.BlockId
    slots: List[u32]
    // The last re-interned frame state of block `memo_block` (`NoFrameState`: none) and its result.
    memo_in: helios_ir.FrameStateId
    memo_out: helios_ir.FrameStateId
    memo_block: helios_ir.BlockId
    fs_has_addr: bool
    // The block being walked and the node whose uses are being rewritten (a terminator for phi operands).
    block: helios_ir.BlockId
    at: helios_ir.NodeId
    // The IR nodes placed so far (`Placed`).
    nplaced: int
    // True after any step error; further steps refuse to run on the partially elaborated graph.
    failed: bool
}

// What a work item does.
enum ElabKind: u8 {
    // Walk block `a`: its nodes, its terminator, its successors' phi operands, then its dominator-tree children.
    Enter
    // Rewrite the uses of node `a` (a list node or the terminator), then continue with the next one.
    Uses
    // Rewrite block `a`'s successors' phi operands from successor index `b` on.
    Succ
    // Push the value of e-graph id `a`.
    Elab
    // Push the rewritten frame-state recipe node `a` (`RematObject` or `RematArguments`).
    ElabRemat
    // Place chosen e-node `a` over the values on top of the value stack, in block `b` (or `NoBlock`: choose one).
    Build
    // Rebuild frame-state recipe `a` (`RematObject` or `RematArguments`) over its operands on the value stack.
    BuildRemat
    // Push pre-existing IR node `a` (or `NoNode`) directly onto the value stack.
    PushNode
    // Rematerialize the deferred value at value-stack index `a` in block `b`.
    Mat
    // Move the value on top into value-stack index `a`.
    MatDone
    // Rewrite operand `a` of `at` with the value on top.
    FixInput
    // Rewrite phi `a`'s operand `b` with the value on top.
    FixPhi
    // Rewrite entry `a` of the current frame-state chain with the value on top.
    FixState
    // Re-intern node `a`'s frame-state chain from the rewritten values (`b` 1: reuse the previous result).
    Reintern
}

// One work item: 12 bytes.
struct ElabItem {
    kind: ElabKind
    a: u32
    b: u32
}

// A value: a node, or a rematerialized e-node (`pending`) not placed yet, waiting for its user's block.
struct ElabVal {
    node: helios_ir.NodeId
    pending: EgraphId
}

// The error of an exhausted arena.
ElabOom(): layout.CompileError {
    return helios_ir.LimitError()
}

/// The pass's state for `g`, in `a`, from `ext` (done) and the e-graph it owns, whose intake ran on `g` as it is:
/// the order, the dominators, the loop tree (shape the loops first, so they have preheaders), two arrays per e-graph
/// id and a flag per IR node. Elaboration walks the reachable blocks only, assuming unreachable ones were removed
/// (a use there would keep naming a detached node).
export Elaborate.New(a: &Arena, g: &helios_ir.Graph, ext: Extraction): layout.CompileError!Elaborate from a, ext {
    if !ext.Done() || ext.eg.failed || ext.eg.depth != 0 || ext.eg.classes.Len() != g.NodeCount() {
        fail layout.CompileError.Internal()
    }
    if g.BlockCount() == 0 || g.BlockAt(helios_ir.EntryBlock).dead {
        fail layout.CompileError.Internal()
    }
    rpo := try helios_ir.ComputeRpo(g, a)
    dom := try helios_ir.ComputeDominators(g, &rpo, a)
    tree := try LoopTree.Build(g, &rpo, &dom, a)
    n := ext.eg.Count()
    var placed := a.Slice[helios_ir.NodeId](n) else { fail ElabOom() }
    var konst := a.Slice[helios_ir.NodeId](n) else { fail ElabOom() }
    placed.Fill(helios_ir.NoNode)
    konst.Fill(helios_ir.NoNode)
    // Zero-filled: no node walked yet.
    walked := a.Slice[bool](g.NodeCount()) else { fail ElabOom() }
    no_remat_node := a.Slice[helios_ir.NodeId](0) else { fail ElabOom() }
    no_remat_block := a.Slice[helios_ir.BlockId](0) else { fail ElabOom() }
    no_remat_addr := a.Slice[bool](0) else { fail ElabOom() }
    no_remat_active := a.Slice[bool](0) else { fail ElabOom() }
    no_remat_replaced := a.Slice[bool](0) else { fail ElabOom() }
    var seen := a.Slice[helios_ir.BlockId](g.BlockCount()) else { fail ElabOom() }
    seen.Fill(helios_ir.NoBlock)
    var work := List[ElabItem].New(a)
    work.Push(ElabItem(kind: ElabKind.Enter, a: helios_ir.EntryBlock, b: 0)) else { fail ElabOom() }
    return Elaborate(
        arena: a,
        ext: ext,
        dom: dom,
        tree: tree,
        nir: g.NodeCount(),
        placed: placed,
        konst: konst,
        walked: walked,
        remat_ready: false,
        remat_node: no_remat_node,
        remat_block: no_remat_block,
        remat_has_addr: no_remat_addr,
        remat_active: no_remat_active,
        remat_replaced: no_remat_replaced,
        old_remats: List[helios_ir.NodeId].New(a),
        remat_ins: List[helios_ir.NodeId].New(a),
        work: work,
        vals: List[ElabVal].New(a),
        fs_frames: List[helios_ir.FrameStateId].New(a),
        fs_vals: List[helios_ir.NodeId].New(a),
        seen: seen,
        slots: List[u32].New(a),
        memo_in: helios_ir.NoFrameState,
        memo_out: helios_ir.NoFrameState,
        memo_block: helios_ir.NoBlock,
        fs_has_addr: false,
        block: helios_ir.EntryBlock,
        at: helios_ir.NoNode,
        nplaced: 0,
        failed: false,
    )
}

/// The number of IR nodes the pass has placed so far.
export Elaborate.Placed(&self): int {
    return self.nplaced
}

impl SteppedPass for Elaborate {
    /// Runs up to `budget` work items on `g`, the graph the pass was made for. Fails on an elaboration pass a step
    /// failed before.
    Step(mut self, g: mut helios_ir.Graph, budget: int): layout.CompileError!StepResult {
        if self.failed || g.NodeCount() < self.nir || g.BlockCount() != self.seen.Len() {
            fail layout.CompileError.Internal()
        }
        onerr {
            self.failed = true
        }
        var left := if budget < 1 { 1 } else { budget }
        for left > 0 {
            if self.work.Len() > 0 {
                it := self.work.Pop() else { return StepResult.Done }
                try self.RunItem(g, it)
                left -= 1
                continue
            }
            if self.old_remats.Len() > 0 {
                r := self.old_remats.Pop() else { break }
                if helios_ir.IsLiveNode(&*g, r) {
                    try g.Remove(r)
                }
                left -= 1
                continue
            }
            return StepResult.Done
        }
        return if self.work.Len() == 0 && self.old_remats.Len() == 0 { StepResult.Done } else { StepResult.More }
    }
}

// Runs one work item.
Elaborate.RunItem(mut self, g: mut helios_ir.Graph, it: ElabItem): layout.CompileError!void {
    match it.kind {
        .Enter { try self.EnterBlock(&*g, it.a) }
        .Uses { try self.NodeUses(&*g, it.a) }
        .Succ { try self.SuccUses(&*g, it.a, it.b) }
        .Elab { try self.ElabId(&*g, it.a) }
        .ElabRemat { try self.ElabRemat(&*g, it.a) }
        .Build { try self.BuildNode(g, it.a, it.b) }
        .BuildRemat { try self.BuildRemat(g, it.a) }
        .PushNode { try self.PushVal(it.a, EgraphNone) }
        .Mat { try self.MatValue(g, it.a, it.b) }
        .MatDone {
            v := self.vals.Pop() else { fail layout.CompileError.Internal() }
            if int(it.a) >= self.vals.Len() {
                fail layout.CompileError.Internal()
            }
            self.vals[int(it.a)] = v
        }
        .FixInput {
            if v := try self.TakeValue(it) {
                if g.Input(self.at, int(it.a)) != v {
                    try g.SetInput(self.at, int(it.a), v)
                }
            }
        }
        .FixPhi {
            if v := try self.TakeValue(it) {
                if g.Input(it.a, int(it.b)) != v {
                    try g.SetInput(it.a, int(it.b), v)
                }
            }
        }
        .FixState {
            if v := try self.TakeValue(it) {
                if int(it.a) >= self.fs_vals.Len() {
                    fail layout.CompileError.Internal()
                }
                self.fs_vals[int(it.a)] = v
            }
        }
        .Reintern { try self.Reintern(g, it.a, it.b == 1) }
    }
}

// Pushes a work item.
Elaborate.Push(mut self, kind: ElabKind, a: u32, b: u32): layout.CompileError!void {
    self.work.Push(ElabItem(kind: kind, a: a, b: b)) else { fail ElabOom() }
}

// Pushes a value.
Elaborate.PushVal(mut self, node: helios_ir.NodeId, pending: EgraphId): layout.CompileError!void {
    self.vals.Push(ElabVal(node: node, pending: pending)) else { fail ElabOom() }
}

// The value on top for fix item `it`, popped; or none when it is still deferred, in which case `it` is pushed again
// over the item that rematerializes the value just before the use, in the current block.
Elaborate.TakeValue(mut self, it: ElabItem): layout.CompileError!?helios_ir.NodeId {
    top := self.vals.Len() - 1
    if top < 0 {
        fail layout.CompileError.Internal()
    }
    v := self.vals[top]
    if v.node == helios_ir.NoNode {
        if v.pending == EgraphNone {
            fail layout.CompileError.Internal()
        }
        try self.Push(it.kind, it.a, it.b)
        try self.Push(ElabKind.Mat, Trunc[u32](top), self.block)
        return none
    }
    _ = self.vals.Pop()
    return some(v.node)
}
