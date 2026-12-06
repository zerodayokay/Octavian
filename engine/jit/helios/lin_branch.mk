// Why: Folds `Branch` and `Switch` terminators with constant conditions into unconditional jumps and prunes newly unreachable blocks.
// What: `LinBranchFold` (`New`, `Changed`, `SteppedPass`).
// How: Runs in two stepped phases—retargeting constant branches/switches while preserving target phi operands, then BFS-pruning unreachable blocks and stripping their outgoing phi arguments.

import helios_ir
import layout

// The phases of branch folding.
enum LinBranchPhase {
    // Folding each block's terminator.
    Fold
    // Removing each block the folds left unreachable.
    Prune
}

/// Branch folding, in stepped form.
export view struct LinBranchFold {
    a: &Arena
    phase: LinBranchPhase
    cursor: int
    reach: []u32
    // The kept edge's phi operands, saved across `SetJump`.
    saved: List[helios_ir.NodeId]
    /// The number of terminators folded and blocks removed.
    export changed: int
}

/// The pass's state for `g`, in `a`.
export LinBranchFold.New(a: &Arena, g: &helios_ir.Graph): LinBranchFold from a {
    _ = g
    return LinBranchFold(a: a, phase: LinBranchPhase.Fold, cursor: 0, reach: helios_ir.NoInputs, saved: List[helios_ir.NodeId].New(a), changed: 0)
}

// The index of the successor `b`'s terminator `t` takes when its condition is a constant, or none.
LinTakenSuccessor(g: &helios_ir.Graph, b: helios_ir.BlockId, t: helios_ir.NodeId): ?int {
    op := g.Op(t)
    if (op != helios_ir.Op.Branch && op != helios_ir.Op.Switch) || g.InputCount(t) < 1 {
        return none
    }
    v := LinConstValue(g, g.Input(t, 0)) else { return none }
    nsucc := g.Succs(b).Len()
    // A terminator whose successors do not match its op (a malformed graph) is left alone.
    if op == helios_ir.Op.Branch {
        return if nsucc == 2 { some(if v != 0 { 0 } else { 1 }) } else { none }
    }
    // A switch goes to the successor of the first case equal to its key, else to its last (the default).
    cases := g.ExtraRun(g.NodeAt(t).imm)
    if nsucc != cases.Len() + 1 {
        return none
    }
    for i, c in cases {
        if c == LinU32(v) {
            return some(i)
        }
    }
    return some(nsucc - 1)
}

// The index, among `s`'s predecessors, of edge `k` of `b` (which goes to `s`): the occurrence of `b` that counts the
// earlier successor slots of `b` naming `s`.
LinEdgeSlot(g: &helios_ir.Graph, b: helios_ir.BlockId, k: int, s: helios_ir.BlockId): ?int {
    succs := g.Succs(b)
    var nth := 0
    for i in 0..k {
        if succs[i] == s {
            nth += 1
        }
    }
    for i, p in g.Preds(s) {
        if p == b {
            if nth == 0 {
                return some(i)
            }
            nth -= 1
        }
    }
    return none
}

// Ends `b` with a `Jump` along its successor edge `k`, the target's phis keeping that edge's operands.
LinBranchFold.Retarget(mut self, g: mut helios_ir.Graph, b: helios_ir.BlockId, k: int): layout.CompileError!void {
    s := g.Succs(b)[k]
    slot := LinEdgeSlot(&*g, b, k, s) else { fail layout.CompileError.Internal() }
    self.saved.Clear()
    var phi := g.FirstPhi(s)
    for phi != helios_ir.NoNode {
        self.saved.Push(g.Input(phi, slot)) else { fail helios_ir.LimitError() }
        phi = g.Next(phi)
    }
    _ = try g.SetJump(b, s)
    // The new edge is `s`'s last predecessor; its operands are the saved ones, in phi order.
    last := g.Preds(s).Len() - 1
    var i := 0
    phi = g.FirstPhi(s)
    for phi != helios_ir.NoNode {
        try g.SetInput(phi, last, self.saved[i])
        i += 1
        phi = g.Next(phi)
    }
}

impl SteppedPass for LinBranchFold {
    Step(mut self, g: mut helios_ir.Graph, budget: int): layout.CompileError!StepResult {
        var left := budget
        nb := g.BlockCount()
        for left > 0 {
            if self.cursor == nb {
                if self.phase == LinBranchPhase.Prune {
                    return StepResult.Done
                }
                // Reachability after every fold (O(blocks + edges), once).
                rpo := try helios_ir.ComputeRpo(&*g, self.a)
                self.reach = rpo.index
                self.phase = LinBranchPhase.Prune
                self.cursor = 0
                continue
            }
            b := Trunc[u32](self.cursor)
            self.cursor += 1
            left -= 1
            if g.BlockAt(b).dead {
                continue
            }
            if self.phase == LinBranchPhase.Fold {
                t := g.Terminator(b)
                if t == helios_ir.NoNode {
                    continue
                }
                k := LinTakenSuccessor(&*g, b, t) else { continue }
                try self.Retarget(g, b, k)
                self.changed += 1
            } else if self.reach[int(b)] == helios_ir.NoIndex {
                try g.RemoveBlock(b)
                self.changed += 1
            }
        }
        return StepResult.More
    }
}

/// Merges single-predecessor jump chains `A -> B` (`A` ends in `Jump -> B`, `B != A`, `B != 0`, `B` not in `pinned`,
/// `Preds(B) == [A]`, and `B` does not jump back to `A`), collapsing trivial 1-input phis in `B` so inlined leaf
/// bodies and folded diamonds collapse cleanly back into single-block loop bodies while preserving `InlineFrame` entries.
export O2CfgMerge(a: &Arena, g: mut helios_ir.Graph, pinned: []helios_ir.BlockId): layout.CompileError!int {
    var saved := List[helios_ir.NodeId].New(a)
    var succs_buf := List[helios_ir.BlockId].New(a)
    var cases_buf := List[u32].New(a)
    var edge_counts := List[u32].New(a)
    var total := 0
    for _ in 0..8 {
        var merged := 0
        for ai in 0..g.BlockCount() {
            blk_a := Trunc[u32](ai)
            if g.BlockAt(blk_a).dead {
                continue
            }
            ta := g.Terminator(blk_a)
            if ta == helios_ir.NoNode || g.Op(ta) != helios_ir.Op.Jump || g.Succs(blk_a).Len() != 1 {
                continue
            }
            blk_b := g.Succs(blk_a)[0]
            if blk_b == blk_a || blk_b == 0 || g.BlockAt(blk_b).dead {
                continue
            }
            var is_pinned := false
            for pb in pinned {
                if pb == blk_b {
                    is_pinned = true
                    break
                }
            }
            if is_pinned {
                continue
            }
            if g.Preds(blk_b).Len() != 1 || g.Preds(blk_b)[0] != blk_a {
                continue
            }
            tb := g.Terminator(blk_b)
            if tb == helios_ir.NoNode {
                continue
            }
            // Never collapse a 2-block loop into a 1-block self-loop (BCE / Unroll / GlobalSink need header + body).
            var back_to_a := false
            for s in g.Succs(blk_b) {
                if s == blk_a {
                    back_to_a = true
                    break
                }
            }
            if back_to_a {
                continue
            }
            // Collapse trivial 1-input phis in `blk_b` first.
            var phi := g.FirstPhi(blk_b)
            var bad_phi := false
            for phi != helios_ir.NoNode {
                next_p := g.Next(phi)
                if g.InputCount(phi) != 1 {
                    bad_phi = true
                    break
                }
                v := g.Input(phi, 0)
                if v == helios_ir.NoNode || v == phi || g.IsDead(v) {
                    bad_phi = true
                    break
                }
                try g.ReplaceUses(phi, v)
                try g.Remove(phi)
                phi = next_p
            }
            if bad_phi || g.FirstPhi(blk_b) != helios_ir.NoNode {
                continue
            }
            // Move all body nodes of `blk_b` to the end of `blk_a`.
            var cur := g.First(blk_b)
            for cur != helios_ir.NoNode {
                next := g.Next(cur)
                try g.Unlink(cur)
                try g.Place(cur, blk_a)
                cur = next
            }
            // Save outgoing edges and their target phi operands before retargeting `blk_a`.
            nsucc := g.Succs(blk_b).Len()
            succs_buf.Clear()
            for k in 0..nsucc {
                succs_buf.Push(g.Succs(blk_b)[k]) else { fail helios_ir.LimitError() }
            }
            saved.Clear()
            edge_counts.Clear()
            for k in 0..nsucc {
                s := succs_buf[k]
                slot := LinEdgeSlot(&*g, blk_b, k, s) else { fail layout.CompileError.Internal() }
                var p := g.FirstPhi(s)
                var cnt: u32 = 0
                for p != helios_ir.NoNode {
                    saved.Push(g.Input(p, slot)) else { fail helios_ir.LimitError() }
                    cnt += 1
                    p = g.Next(p)
                }
                edge_counts.Push(cnt) else { fail helios_ir.LimitError() }
            }
            tb_nd := *g.NodeAt(tb)
            var new_t := helios_ir.NoNode
            match tb_nd.op {
                .Jump {
                    new_t = try g.SetJump(blk_a, succs_buf[0])
                }
                .Branch {
                    new_t = try g.SetBranch(blk_a, g.Input(tb, 0), succs_buf[0], succs_buf[1])
                }
                .Switch {
                    cases_buf.Clear()
                    for c in g.ExtraRun(tb_nd.imm) {
                        cases_buf.Push(c) else { fail helios_ir.LimitError() }
                    }
                    new_t = try g.SetSwitch(blk_a, g.Input(tb, 0), cases_buf.Items(), succs_buf.Items()[0..nsucc - 1], succs_buf[nsucc - 1])
                }
                .Return {
                    new_t = try g.SetReturn(blk_a, g.Input(tb, 0))
                }
                .ReturnSentinel {
                    new_t = try g.SetReturnSentinel(blk_a, tb_nd.imm)
                }
                .Exit {
                    new_t = try g.SetExit(blk_a, tb_nd.check, tb_nd.frame_state)
                }
                _ {
                    fail layout.CompileError.Internal()
                }
            }
            if tb_nd.site != helios_ir.NoSite {
                s := g.SiteOf(tb)
                try g.SetSite(new_t, s.code, s.offset)
            }
            var off := 0
            for k in 0..nsucc {
                s := succs_buf[k]
                slot := LinEdgeSlot(&*g, blk_a, k, s) else { fail layout.CompileError.Internal() }
                var p := g.FirstPhi(s)
                for _ in 0..int(edge_counts[k]) {
                    try g.SetInput(p, slot, saved[off])
                    off += 1
                    p = g.Next(p)
                }
            }
            try g.RemoveBlock(blk_b)
            merged += 1
        }
        if merged == 0 {
            break
        }
        g.CompactForwarding()
        total += merged
    }
    return total
}
