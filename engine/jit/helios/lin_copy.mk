// Why: Performs copy propagation, trivial-phi elimination, and dead pure-node sweeping.
// What: `LinCopyProp` (`New`, `Changed`, `SteppedPass`).
// How: Builds a one-shot `UseIndex` to propagate `Copy` nodes and single-value/self-referencing phis in O(1) via `ReplaceUses`, revisits affected phi users, and finishes with `DeadNodes`.

import helios_ir
import layout

// The phases of copy propagation.
enum LinCopyPhase {
    // Forwarding copies and trivial phis, node by node.
    Forward
    // Looking again at the phi users of forwarded phis.
    Revisit
    // Sweeping dead nodes via `DeadNodes`.
    Sweep
}

/// Copy propagation with trivial-phi and dead-code removal, in stepped form.
export view struct LinCopyProp {
    phase: LinCopyPhase
    cursor: int
    uses: helios_ir.UseIndex
    work: List[helios_ir.NodeId]
    dce: DeadNodes
    /// The number of copies and phis forwarded.
    export changed: int
}

/// The pass's state for `g`, in `a`: the use index and dead-node removal's counts, both sized by `g` now (the pass
/// adds no node).
export LinCopyProp.New(a: &Arena, g: &helios_ir.Graph): layout.CompileError!LinCopyProp from a {
    uses := try helios_ir.BuildUseIndex(g, a)
    dce := try DeadNodes.New(a, g)
    return LinCopyProp(phase: LinCopyPhase.Forward, cursor: 0, uses: uses, work: List[helios_ir.NodeId].New(a), dce: dce, changed: 0)
}

// The one value phi `p`'s operands name besides `p` itself, or none when they name two, or an operand is unset.
LinTrivialPhi(g: &helios_ir.Graph, p: helios_ir.NodeId): ?helios_ir.NodeId {
    var v := helios_ir.NoNode
    for i in 0..g.InputCount(p) {
        x := g.Input(p, i)
        if x == p {
            continue
        }
        if x == helios_ir.NoNode || (v != helios_ir.NoNode && x != v) {
            return none
        }
        v = x
    }
    return if v == helios_ir.NoNode { none } else { some(v) }
}

// The value `n` forwards to when it is a live copy or a trivial phi, or none.
LinCopyTarget(g: &helios_ir.Graph, n: helios_ir.NodeId): ?helios_ir.NodeId {
    if !helios_ir.IsLiveNode(g, n) || g.NodeAt(n).forward != helios_ir.NoNode {
        return none
    }
    op := g.Op(n)
    if op == helios_ir.Op.Phi {
        return LinTrivialPhi(g, n)
    }
    if op != helios_ir.Op.Copy || g.InputCount(n) != 1 {
        return none
    }
    x := g.Input(n, 0)
    return if x == helios_ir.NoNode || x == n { none } else { some(x) }
}

// Forwards `n` when it is a live copy or a trivial phi, and queues its phi users, which may have become trivial: a
// phi visited before the copy it names was forwarded (a loop header and a copy later in the body) is seen again.
// True when it forwarded `n`.
LinCopyProp.Visit(mut self, g: mut helios_ir.Graph, n: helios_ir.NodeId): layout.CompileError!bool {
    v := LinCopyTarget(&*g, n) else { return false }
    try g.ReplaceUses(n, v)
    for u in self.uses.Users(n) {
        if g.Op(u) == helios_ir.Op.Phi && u != n {
            self.work.Push(u) else { fail helios_ir.LimitError() }
        }
    }
    return true
}

impl SteppedPass for LinCopyProp {
    Step(mut self, g: mut helios_ir.Graph, budget: int): layout.CompileError!StepResult {
        var left := budget
        for left > 0 {
            match self.phase {
                .Forward {
                    if self.cursor == g.NodeCount() {
                        self.phase = LinCopyPhase.Revisit
                        continue
                    }
                    n := Trunc[u32](self.cursor)
                    self.cursor += 1
                    if try self.Visit(g, n) {
                        self.changed += 1
                    }
                }
                .Revisit {
                    n := self.work.Pop() else {
                        self.phase = LinCopyPhase.Sweep
                        continue
                    }
                    if try self.Visit(g, n) {
                        self.changed += 1
                    }
                }
                .Sweep {
                    // Dead-node removal takes the rest of this step's budget, and is done when it says so.
                    return try self.dce.Step(g, left)
                }
            }
            left -= 1
        }
        return StepResult.More
    }
}
