// Why: Eliminates `NoOverflow` checks on `i + c` and `i - c` of basic induction variables when range and trip-bound facts prove no int32 overflow.
// What: `LoptOverflow` (`New`, `Removed`, `SteppedPass`).
// How: Replaces `Int32AddChecked`/`Int32SubChecked` with wrapping ops and drops `Guard !NoOverflow` over `Int32AddFits`/`Int32SubFits` when the operand's range intersected with dominating exit-test bounds plus constant `c` fits within int32.

import helios_ir
import layout

/// The overflow-check removal pass's state (see the file comment).
export view struct LoptOverflow {
    facts: BceFacts
    next: int
    removed: int
}

/// The pass's state for `g` in `a`; range analysis runs in its first steps.
export LoptOverflow.New(a: &Arena, g: &helios_ir.Graph): layout.CompileError!LoptOverflow from a {
    facts := try BceFacts.Start(a, g)
    return LoptOverflow(facts: facts, next: 0, removed: 0)
}

/// The number of `NoOverflow` checks removed so far.
export LoptOverflow.Removed(&self): int {
    return self.removed
}

impl SteppedPass for LoptOverflow {
    /// Runs range analysis for up to `budget` node visits, then visits up to `budget` loops.
    Step(mut self, g: mut helios_ir.Graph, budget: int): layout.CompileError!StepResult {
        var left := if budget < 1 { 1 } else { budget }
        if !self.facts.ranges.Finished() {
            _ = try self.facts.ranges.Step(g, left)
            return StepResult.More
        }
        for left > 0 && self.next < self.facts.tree.Count() {
            l := Trunc[u32](self.next)
            self.next += 1
            left -= 1
            if !self.facts.tree.LoopAt(l).irreducible {
                try self.VisitLoop(g, l)
            }
        }
        return if self.next < self.facts.tree.Count() { StepResult.More } else { StepResult.Done }
    }
}

// Removes every provable `NoOverflow` check in the blocks whose innermost loop is `l`.
LoptOverflow.VisitLoop(mut self, g: mut helios_ir.Graph, l: LoopId): layout.CompileError!void {
    for b in self.facts.tree.Body(l) {
        if self.facts.tree.InnermostOf(b) != l {
            continue
        }
        var n := g.First(b)
        for n != helios_ir.NoNode {
            next := g.Next(n)
            if try self.Visit(g, n, b) {
                self.removed += 1
            }
            n = next
        }
    }
}

// An `x + d` the check tests: the operand and the constant added (negated for a subtract).
struct LoptAddend {
    x: helios_ir.NodeId
    d: i64
}

// The `x + d` that add or subtract `n` (`Int32Add*` or `Int32Sub*` over two operands) computes with a constant, or
// none.
LoptAddendOf(g: &helios_ir.Graph, n: helios_ir.NodeId, sub: bool): ?LoptAddend {
    if n == helios_ir.NoNode || int(n) >= g.NodeCount() || g.IsDead(n) || g.InputCount(n) != 2 {
        return none
    }
    a := g.Input(n, 0)
    b := g.Input(n, 1)
    if a == helios_ir.NoNode || int(a) >= g.NodeCount() || g.IsDead(a) || b == helios_ir.NoNode || int(b) >= g.NodeCount() || g.IsDead(b) {
        return none
    }
    sb := IvStrip(g, b)
    if sb != helios_ir.NoNode && int(sb) < g.NodeCount() && !g.IsDead(sb) {
        if c := IvConstOf(g, sb) {
            if sub {
                if c == Interval.Full().lo {
                    return none
                }
                return some(LoptAddend(x: a, d: -c))
            }
            return some(LoptAddend(x: a, d: c))
        }
    }
    if !sub {
        sa := IvStrip(g, a)
        if sa != helios_ir.NoNode && int(sa) < g.NodeCount() && !g.IsDead(sa) {
            if c := IvConstOf(g, sa) {
                return some(LoptAddend(x: b, d: c))
            }
        }
    }
    return none
}

// Removes `n` when it is a provable `NoOverflow` check of either form (see the file comment); true when it did.
LoptOverflow.Visit(&self, g: mut helios_ir.Graph, n: helios_ir.NodeId, b: helios_ir.BlockId): layout.CompileError!bool {
    if n == helios_ir.NoNode || int(n) >= g.NodeCount() || g.IsDead(n) {
        return false
    }
    op := g.Op(n)
    if op == helios_ir.Op.Int32AddChecked || op == helios_ir.Op.Int32SubChecked {
        if g.RepOf(n) != helios_ir.Rep.Int32 {
            return false
        }
        sub := op == helios_ir.Op.Int32SubChecked
        e := LoptAddendOf(&*g, n, sub) else { return false }
        if !self.Proves(&*g, e, b) {
            return false
        }
        plain := if sub { helios_ir.Op.Int32Sub } else { helios_ir.Op.Int32Add }
        v := try g.InsertBefore(n, plain, helios_ir.Rep.Int32, [g.Input(n, 0), g.Input(n, 1)][..])
        try g.ReplaceUses(n, v)
        try g.Remove(n)
        return true
    }
    if op != helios_ir.Op.Guard || g.NodeAt(n).check != helios_ir.CheckKind.NoOverflow || g.InputCount(n) != 1 {
        return false
    }
    cond := g.Input(n, 0)
    if cond == helios_ir.NoNode || int(cond) >= g.NodeCount() || g.IsDead(cond) {
        return false
    }
    cop := g.Op(cond)
    if cop != helios_ir.Op.Int32AddFits && cop != helios_ir.Op.Int32SubFits {
        return false
    }
    e := LoptAddendOf(&*g, cond, cop == helios_ir.Op.Int32SubFits) else { return false }
    if !self.Proves(&*g, e, b) {
        return false
    }
    try g.Remove(n)
    return true
}

// True when `e.x` renames a basic induction variable and `e.x + e.d` stays in int32 at block `b`.
LoptOverflow.Proves(&self, g: &helios_ir.Graph, e: LoptAddend, b: helios_ir.BlockId): bool {
    if e.x == helios_ir.NoNode || int(e.x) >= g.NodeCount() || g.IsDead(e.x) || g.RepOf(e.x) != helios_ir.Rep.Int32 {
        return false
    }
    k := self.facts.ivs.BasicOf(g, e.x)
    if k == NoIv {
        return false
    }
    iv := self.facts.ivs.At(k)
    if g.IsDead(iv.phi) || g.RepOf(iv.phi) != helios_ir.Rep.Int32 {
        return false
    }
    r := self.facts.ranges.RangeOf(e.x).Meet(LoptTripFact(&self.facts, g, k, b))
    return r.Add(Interval.Const(e.d)).Within(Interval.Int32())
}

// What basic induction variable `k`'s exit test says of its value at block `b` (see the file comment): an interval
// holding it there, or every i64 when the test does not hold at `b`.
LoptTripFact(f: &BceFacts, g: &helios_ir.Graph, k: u32, b: helios_ir.BlockId): Interval {
    iv := f.ivs.At(k)
    full := Interval.Full()
    if iv.test_block == helios_ir.NoBlock || int(iv.test_block) >= g.BlockCount() || g.BlockAt(iv.test_block).dead || iv.on_next || iv.bound == helios_ir.NoNode || int(iv.bound) >= g.NodeCount() || g.IsDead(iv.bound) || g.RepOf(iv.bound) != helios_ir.Rep.Int32 {
        return full
    }
    succs := g.Succs(iv.test_block)
    if int(iv.stay) >= succs.Len() {
        return full
    }
    s := succs[int(iv.stay)]
    if s == helios_ir.NoBlock || int(s) >= g.BlockCount() || g.BlockAt(s).dead || g.Preds(s).Len() != 1 || !f.dom.Dominates(s, b) {
        return full
    }
    n := f.ranges.RangeOf(iv.bound)
    if n.IsEmpty() {
        return full
    }
    return match iv.cmp {
        .Lt { if n.hi == full.lo { Interval.Empty() } else { Interval.Of(full.lo, n.hi - 1) } }
        .Le { Interval.Of(full.lo, n.hi) }
        .Gt { if n.lo == full.hi { Interval.Empty() } else { Interval.Of(n.lo + 1, full.hi) } }
        .Ge { Interval.Of(n.lo, full.hi) }
        _ { full }
    }
}
