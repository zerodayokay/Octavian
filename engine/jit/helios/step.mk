// Why: Long-running Helios passes must yield cooperatively between bounded units of work so compile threads can check cancellation and resource limits.
// What: StepResult, SteppedPass, DefaultStepBudget, RunStepped, and DeadNodes.New.
// How: Defines the SteppedPass interface and DefaultStepBudget (1000 units), runs passes in a step loop via RunStepped, and provides stepped mark-and-sweep DeadNodes elimination from effectful/control roots.

import helios_ir
import layout

/// What a step leaves to do.
export enum StepResult {
    /// The pass has finished.
    Done
    /// The pass has more work; call `Step` again.
    More
}

/// A Helios pass in stepped form.
export interface SteppedPass {
    /// Does at most `budget` (at least 1) units of work on `g` and says whether the pass is done.
    Step(mut self, g: mut helios_ir.Graph, budget: int): layout.CompileError!StepResult
}

/// Default per-step work budget (1,000 nodes or blocks) between cancellation and limit checks.
export const DefaultStepBudget: int = 1000

/// Runs `pass` over `g` to completion in steps of `budget` units, as a worker does between its checks, and returns
/// the number of steps taken. A budget below 1 is 1.
export RunStepped[P: SteppedPass](pass: mut P, g: mut helios_ir.Graph, budget: int): layout.CompileError!int {
    b := if budget < 1 { 1 } else { budget }
    var steps := 0
    for {
        steps += 1
        r := try pass.Step(g, b)
        if r == StepResult.Done {
            return steps
        }
    }
}

// The phases of dead-node removal.
enum DcePhase {
    // Marking every live node that must stay (the roots).
    Roots
    // Marking what the marked nodes use, from the worklist.
    Mark
    // Removing every removable node left unmarked.
    Sweep
}

/// Dead-node removal, stepped, by marking from the roots: every live node that is not
/// removable (an effect, a terminator, a recipe) is a root; whatever a marked node uses, by operand or frame state,
/// is marked; every removable node (a pure node, J30, a phi, a parameter or a refinement) left unmarked is removed, dead cycles
/// included (a loop's unused induction phi and its increment). O(nodes + operands + distinct frame-state entries):
/// each frame state's values are marked once, however many nodes carry it. One unit of budget is one node rooted,
/// traced or swept.
export view struct DeadNodes {
    phase: DcePhase
    cursor: int
    marked: mut []bool
    traced_states: mut []bool
    work: List[helios_ir.NodeId]
}

/// The pass's state for `g`, in `a` (a node-sized and a frame-state-sized mark array and the worklist).
export DeadNodes.New(a: &Arena, g: &helios_ir.Graph): layout.CompileError!DeadNodes from a {
    var marked := a.Slice[bool](g.NodeCount()) else { fail helios_ir.LimitError() }
    var traced := a.Slice[bool](g.FrameStateCount()) else { fail helios_ir.LimitError() }
    return DeadNodes(phase: DcePhase.Roots, cursor: 0, marked: marked, traced_states: traced, work: List[helios_ir.NodeId].New(a))
}

// True when `n` may go once nothing that stays uses it: it computes a value and has no effect.
DceRemovable(g: &helios_ir.Graph, n: helios_ir.NodeId): bool {
    op := g.Op(n)
    return helios_ir.Info(op).pure || op == helios_ir.Op.Phi || op == helios_ir.Op.Param || op == helios_ir.Op.Refine
}

// Marks `n` and queues it to be traced, once.
DeadNodes.Mark(mut self, n: helios_ir.NodeId): layout.CompileError!void {
    if !self.marked[int(n)] {
        self.marked[int(n)] = true
        self.work.Push(n) else { fail helios_ir.LimitError() }
    }
}

// Marks every node marked node `n` uses: its operands, and the values of its frame state's chain not traced yet.
DeadNodes.Trace(mut self, g: &helios_ir.Graph, n: helios_ir.NodeId): layout.CompileError!void {
    for k in 0..g.InputCount(n) {
        d := g.Input(n, k)
        if d != helios_ir.NoNode {
            try self.Mark(d)
        }
    }
    var fs := g.NodeAt(n).frame_state
    for fs != helios_ir.NoFrameState && !self.traced_states[int(fs)] {
        self.traced_states[int(fs)] = true
        st := g.FrameStateAt(fs)
        for k in 0..int(st.nvalues) {
            d := g.FrameStateValue(fs, k)
            if d != helios_ir.NoNode {
                try self.Mark(d)
            }
        }
        fs = st.parent
    }
}

impl SteppedPass for DeadNodes {
    Step(mut self, g: mut helios_ir.Graph, budget: int): layout.CompileError!StepResult {
        var left := budget
        nn := g.NodeCount()
        for left > 0 {
            match self.phase {
                .Roots {
                    if self.cursor == nn {
                        self.phase = DcePhase.Mark
                        continue
                    }
                    n := Trunc[u32](self.cursor)
                    if helios_ir.IsLiveNode(&*g, n) && !DceRemovable(&*g, n) {
                        try self.Mark(n)
                    }
                    self.cursor += 1
                }
                .Mark {
                    n := self.work.Pop() else {
                        self.phase = DcePhase.Sweep
                        self.cursor = 0
                        continue
                    }
                    try self.Trace(&*g, n)
                }
                .Sweep {
                    if self.cursor == nn {
                        return StepResult.Done
                    }
                    n := Trunc[u32](self.cursor)
                    if helios_ir.IsLiveNode(&*g, n) && !self.marked[self.cursor] && DceRemovable(&*g, n) {
                        try g.Remove(n)
                    }
                    self.cursor += 1
                }
            }
            left -= 1
        }
        return StepResult.More
    }
}
