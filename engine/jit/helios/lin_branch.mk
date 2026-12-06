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
