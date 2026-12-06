// Why: Folds pure operations, checked integer arithmetic, guards, bounds checks, and selects with constant inputs in reverse post-order.
// What: `LinConstFold` (`New`, `NewWithSpectre`, `Changed`, `SteppedPass`).
// How: Walks reachable blocks forward once so folded operands feed downstream users in place without allocating new nodes; respects `preserve_spectre` around `CageMask` nodes and leaves malformed or runtime-addressed nodes untouched.

import helios_ir
import layout

/// Constant folding, in stepped form.
export view struct LinConstFold {
    order: []helios_ir.BlockId
    // The next block's index in `order`, and the next node of the current block (NoNode: start the block).
    at: int
    next: helios_ir.NodeId
    started: bool
    preserve_spectre: bool
    protected: []bool
    /// The number of nodes folded or removed (for tests and the compile's statistics).
    export changed: int
}

/// The pass's state for `g`, in `a`: the reverse post-order of `g`'s reachable blocks (O(blocks + edges), computed
/// once here, before the first step).
export LinConstFold.New(a: &Arena, g: &helios_ir.Graph): layout.CompileError!LinConstFold from a {
    return try LinConstFold.NewWithSpectre(a, g, false)
}

/// Constant folding with explicit `preserve_spectre`: when true, Spectre index masks and bounds checks are preserved.
export LinConstFold.NewWithSpectre(a: &Arena, g: &helios_ir.Graph, preserve_spectre: bool): layout.CompileError!LinConstFold from a {
    rpo := try helios_ir.ComputeRpo(g, a)
    protected := if preserve_spectre {
        try HeliosSpectreProtectedNodes(a, g)
    } else {
        (a.Slice[bool](0) else { fail layout.CompileError(kind: layout.CompileErrorKind.Limit) })[..]
    }
    return LinConstFold(order: rpo.order, at: 0, next: helios_ir.NoNode, started: false,
        preserve_spectre: preserve_spectre, protected: protected, changed: 0)
}

// The constant values of the first two operands of `n`, or none when one of them is not a constant. An op with one
// operand gives 0 for the second.
LinOperands(g: &helios_ir.Graph, n: helios_ir.NodeId): ?[2]u64 {
    k := g.InputCount(n)
    if k == 0 || k > 2 {
        return none
    }
    a := LinConstValue(g, g.Input(n, 0)) else { return none }
    if k == 1 {
        return some([a, 0])
    }
    b := LinConstValue(g, g.Input(n, 1)) else { return none }
    return some([a, b])
}

// Turns `n` into the constant `v` of its representation, in place: no operands, no exit, a pure op.
LinBecomeConst(g: mut helios_ir.Graph, n: helios_ir.NodeId, v: u64): layout.CompileError!bool {
    op := LinConstOp(g.RepOf(n)) else { return false }
    try g.SetOp(n, op)
    try g.SetInputs(n, helios_ir.NoInputs)
    try g.SetImm(n, v)
    try g.SetFlags(n, 0)
    try g.SetLocs(n, helios_ir.LocSet.Empty())
    return true
}

// Folds node `n` if it can; true when it changed the graph. A node an earlier pass forwarded has no use left and is
// not looked at.
LinFoldNode(g: mut helios_ir.Graph, n: helios_ir.NodeId): layout.CompileError!bool {
    if g.NodeAt(n).forward != helios_ir.NoNode {
        return false
    }
    op := g.Op(n)
    if op == helios_ir.Op.Select {
        // A malformed select (fewer than its three operands) is left alone.
        if g.InputCount(n) != 3 {
            return false
        }
        c := LinConstValue(&*g, g.Input(n, 0)) else { return false }
        pick := g.Input(n, if c != 0 { 1 } else { 2 })
        if pick == helios_ir.NoNode {
            return false
        }
        // Every use, frame states included, now names `pick`, so the select goes at once.
        try g.ReplaceUses(n, pick)
        try g.Remove(n)
        return true
    }
    if op == helios_ir.Op.Guard || op == helios_ir.Op.CheckBounds {
        vals := LinOperands(&*g, n) else { return false }
        pass := if op == helios_ir.Op.Guard { vals[0] != 0 } else { LinU32(vals[0]) < LinU32(vals[1]) }
        if !pass {
            return false
        }
        try g.Remove(n)
        return true
    }
    info := helios_ir.Info(op)
    check := LinCheckOf(op)
    if !info.pure && check.IsNone() {
        return false
    }
    vals := LinOperands(&*g, n) else { return false }
    if pred := check {
        // A checked op folds only when its check holds; otherwise it exits on every run and stays.
        holds := LinEval(pred, vals[0], vals[1]) else { return false }
        if holds == 0 {
            return false
        }
    }
    v := LinEval(op, vals[0], vals[1]) else { return false }
    return try LinBecomeConst(g, n, v)
}

impl SteppedPass for LinConstFold {
    Step(mut self, g: mut helios_ir.Graph, budget: int): layout.CompileError!StepResult {
        var left := budget
        for left > 0 {
            if !self.started {
                if self.at >= self.order.Len() {
                    return StepResult.Done
                }
                self.next = g.First(self.order[self.at])
                self.started = true
            }
            n := self.next
            if n == helios_ir.NoNode {
                self.at += 1
                self.started = false
                continue
            }
            // The successor first: folding may remove `n` from its list.
            self.next = g.Next(n)
            op := g.Op(n)
            skip := self.preserve_spectre && (op == helios_ir.Op.Guard || op == helios_ir.Op.CheckBounds ||
                (int(n) < self.protected.Len() && self.protected[int(n)]))
            if !skip && (try LinFoldNode(g, n)) {
                self.changed += 1
            }
            left -= 1
        }
        return StepResult.More
    }
}
