// Overflow-check removal on induction variables (engine docs 6.9's second row; L7-11): "the `NoOverflow` check
// on `i + c` is removed when the trip bound proves `i + c` stays in range". The check has two forms:
//
// - O1's `Int32AddChecked(x, c)` (or `c + x`) and `Int32SubChecked(x, c)`: it becomes `Int32Add` (`Int32Sub`), its
// uses reading the wrapping op, which is exact where it cannot overflow;
// - the skeleton split's `Guard !NoOverflow` on `Int32AddFits(x, c)` (or `Int32SubFits`): the guard is removed, the
// pure add stays.
//
// `x` must rename (through `Copy` and `Refine`) a basic induction variable `i` (iv.mk) and `c` must be a constant. The
// proof: `i`'s interval from range analysis, met with its trip bound where that holds, plus `c`, lies in int32. The
// trip bound holds at a check that the staying edge of `i`'s exit test dominates (its target has the test's block as
// its one predecessor): there `i cmp bound` holds for this iteration's `i`, so `i < n` gives `i <= n.hi - 1` (`<=`,
// `>`, `>=` likewise; a test on the next value or an unsigned compare gives nothing). The interval read is the add's
// operand's, never the checked add's own, which range analysis has already met with int32.
//
// Unit of step budget: range analysis's node visits first, then one loop (the blocks whose innermost loop it is).

import helios_ir
import layout
import std.math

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

// Removes `n` when it is a provable `NoOverflow` or `NotMinusZero` check (see the file comment); true when it did.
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
    if op == helios_ir.Op.Int32MulChecked {
        if g.RepOf(n) != helios_ir.Rep.Int32 || !self.ProvesMul(&*g, n, b) {
            return false
        }
        v := try g.InsertBefore(n, helios_ir.Op.Int32Mul, helios_ir.Rep.Int32, [g.Input(n, 0), g.Input(n, 1)][..])
        try g.ReplaceUses(n, v)
        try g.Remove(n)
        return true
    }
    if op != helios_ir.Op.Guard || g.InputCount(n) != 1 {
        return false
    }
    cond := g.Input(n, 0)
    if cond == helios_ir.NoNode || int(cond) >= g.NodeCount() || g.IsDead(cond) {
        return false
    }
    ck := g.NodeAt(n).check
    cop := g.Op(cond)
    if ck == helios_ir.CheckKind.NotMinusZero && cop == helios_ir.Op.Int32MulNotMinusZero {
        if !self.ProvesMulNotMinusZero(&*g, cond, b) {
            return false
        }
        try g.Remove(n)
        return true
    }
    if ck != helios_ir.CheckKind.NoOverflow {
        return false
    }
    if cop == helios_ir.Op.Int32MulFits {
        if !self.ProvesMul(&*g, cond, b) {
            return false
        }
        try g.Remove(n)
        return true
    }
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

// Interval of `v` at block `b`, narrowed by its basic induction variable's trip fact (and non-wrapping start bound)
// when available.
LoptOverflow.NarrowRange(&self, g: &helios_ir.Graph, v: helios_ir.NodeId, b: helios_ir.BlockId): Interval {
    var r := self.facts.ranges.RangeOf(v)
    k := self.facts.ivs.BasicOf(g, v)
    if k != NoIv {
        iv := self.facts.ivs.At(k)
        if !g.IsDead(iv.phi) && g.RepOf(iv.phi) == helios_ir.Rep.Int32 {
            r = r.Meet(LoptTripFact(&self.facts, g, k, b))
            if !iv.on_next && iv.step != 0 &&
                iv.test_block != helios_ir.NoBlock && int(iv.test_block) < g.BlockCount() && !g.BlockAt(iv.test_block).dead &&
                iv.start != helios_ir.NoNode && int(iv.start) < g.NodeCount() && !g.IsDead(iv.start) &&
                iv.bound != helios_ir.NoNode && int(iv.bound) < g.NodeCount() && !g.IsDead(iv.bound) &&
                g.RepOf(iv.bound) == helios_ir.Rep.Int32 {
                succs := g.Succs(iv.test_block)
                if int(iv.stay) < succs.Len() {
                    s := succs[int(iv.stay)]
                    if s != helios_ir.NoBlock && int(s) < g.BlockCount() && !g.BlockAt(s).dead &&
                        g.Preds(s).Len() == 1 && self.facts.dom.Dominates(s, b) {
                        i32_rng := Interval.Int32()
                        s_p := self.facts.ranges.RangeOf(iv.start)
                        b_p := self.facts.ranges.RangeOf(iv.bound)
                        if !s_p.IsEmpty() && !b_p.IsEmpty() && s_p.Within(i32_rng) && b_p.Within(i32_rng) {
                            if iv.step > 0 && (iv.cmp == helios_ir.CmpCode.Lt || iv.cmp == helios_ir.CmpCode.Le) {
                                stay_hi := if iv.cmp == helios_ir.CmpCode.Lt { b_p.hi - 1 } else { b_p.hi }
                                if stay_hi >= s_p.lo && (iv.checked || stay_hi + iv.step <= i32_rng.hi) {
                                    r = r.Meet(Interval.Of(s_p.lo, stay_hi))
                                }
                            } else if iv.step < 0 && (iv.cmp == helios_ir.CmpCode.Gt || iv.cmp == helios_ir.CmpCode.Ge) {
                                stay_lo := if iv.cmp == helios_ir.CmpCode.Gt { b_p.lo + 1 } else { b_p.lo }
                                if stay_lo <= s_p.hi && (iv.checked || stay_lo + iv.step >= i32_rng.lo) {
                                    r = r.Meet(Interval.Of(stay_lo, s_p.hi))
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    return r
}

// True when `op_node`'s two `Int32` operands cannot produce JS `-0` (`a < 0 && b == 0` or `b < 0 && a == 0`).
LoptOverflow.ProvesMulNotMinusZero(&self, g: &helios_ir.Graph, op_node: helios_ir.NodeId, b: helios_ir.BlockId): bool {
    if op_node == helios_ir.NoNode || int(op_node) >= g.NodeCount() || g.IsDead(op_node) || g.InputCount(op_node) != 2 {
        return false
    }
    a := g.Input(op_node, 0)
    c := g.Input(op_node, 1)
    if a == helios_ir.NoNode || int(a) >= g.NodeCount() || g.IsDead(a) || g.RepOf(a) != helios_ir.Rep.Int32 ||
        c == helios_ir.NoNode || int(c) >= g.NodeCount() || g.IsDead(c) || g.RepOf(c) != helios_ir.Rep.Int32 {
        return false
    }
    ra := self.NarrowRange(g, a, b)
    rc := self.NarrowRange(g, c, b)
    if ra.IsEmpty() || rc.IsEmpty() {
        return false
    }
    return !(ra.lo < 0 && rc.lo <= 0 && rc.hi >= 0) && !(rc.lo < 0 && ra.lo <= 0 && ra.hi >= 0)
}

// True when signed 32-bit multiply `a * b` at block `b` stays in signed `Int32` AND cannot produce `-0` .
LoptOverflow.ProvesMul(&self, g: &helios_ir.Graph, op_node: helios_ir.NodeId, b: helios_ir.BlockId): bool {
    if !self.ProvesMulNotMinusZero(g, op_node, b) {
        return false
    }
    ra := self.NarrowRange(g, g.Input(op_node, 0), b)
    rc := self.NarrowRange(g, g.Input(op_node, 1), b)
    return ra.Mul(rc).Within(Interval.Int32())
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
    if r.Add(Interval.Const(e.d)).Within(Interval.Int32()) {
        return true
    }
    return LoptSecondaryTripProves(&self.facts, g, k, b, e.d)
}

// Proves a secondary basic IV `k` (without its own exit test, e.g., accumulator `n += 1` inside `for (i = 0; i < N; i++)`)
// stays in `Int32` (both on all prior iterations and after adding `d`) by consulting a primary non-wrapping counted
// exit-tested basic IV `p` of the same loop whose staying edge dominates `b`.
LoptSecondaryTripProves(f: &BceFacts, g: &helios_ir.Graph, k: u32, b: helios_ir.BlockId, d: i64): bool {
    iv := f.ivs.At(k)
    if iv.step == 0 || iv.start == helios_ir.NoNode || int(iv.start) >= g.NodeCount() || g.IsDead(iv.start) {
        return false
    }
    if !f.tree.Contains(iv.loop, b) {
        return false
    }
    s_n := f.ranges.RangeOf(iv.start)
    if s_n.IsEmpty() || !s_n.Within(Interval.Int32()) {
        return false
    }
    i32_rng := Interval.Int32()
    for pi in 0..f.ivs.Count() {
        p := Trunc[u32](pi)
        if p == k {
            continue
        }
        piv := f.ivs.At(p)
        if piv.loop != iv.loop || piv.step == 0 || piv.on_next ||
            piv.test_block == helios_ir.NoBlock || int(piv.test_block) >= g.BlockCount() || g.BlockAt(piv.test_block).dead ||
            piv.bound == helios_ir.NoNode || int(piv.bound) >= g.NodeCount() || g.IsDead(piv.bound) ||
            g.RepOf(piv.bound) != helios_ir.Rep.Int32 || g.RepOf(piv.phi) != helios_ir.Rep.Int32 ||
            piv.start == helios_ir.NoNode || int(piv.start) >= g.NodeCount() || g.IsDead(piv.start) {
            continue
        }
        succs := g.Succs(piv.test_block)
        if int(piv.stay) >= succs.Len() {
            continue
        }
        s := succs[int(piv.stay)]
        if s == helios_ir.NoBlock || int(s) >= g.BlockCount() || g.BlockAt(s).dead ||
            g.Preds(s).Len() != 1 || !f.dom.Dominates(s, b) {
            continue
        }
        s_p := f.ranges.RangeOf(piv.start)
        b_p := f.ranges.RangeOf(piv.bound)
        if s_p.IsEmpty() || b_p.IsEmpty() || !s_p.Within(i32_rng) || !b_p.Within(i32_rng) {
            continue
        }
        var total_opt: ?i64 = none
        if piv.step > 0 && (piv.cmp == helios_ir.CmpCode.Lt || piv.cmp == helios_ir.CmpCode.Le) {
            stay_hi := if piv.cmp == helios_ir.CmpCode.Lt { b_p.hi - 1 } else { b_p.hi }
            if !piv.checked && stay_hi + piv.step > i32_rng.hi {
                continue
            }
            total_opt = IvTripCount(s_p.lo, b_p.hi, piv.step, piv.cmp)
        } else if piv.step < 0 && (piv.cmp == helios_ir.CmpCode.Gt || piv.cmp == helios_ir.CmpCode.Ge) {
            stay_lo := if piv.cmp == helios_ir.CmpCode.Gt { b_p.lo + 1 } else { b_p.lo }
            if !piv.checked && stay_lo + piv.step < i32_rng.lo {
                continue
            }
            total_opt = IvTripCount(s_p.hi, b_p.lo, piv.step, piv.cmp)
        }
        total := total_opt else { continue }
        if total <= 0 {
            return true
        }
        iter_max := total - 1
        mul_res := math.MulOverflow[i64](iv.step, iter_max)
        if mul_res.overflow {
            continue
        }
        delta := mul_res.value
        shift := if delta >= 0 { Interval.Of(0, delta) } else { Interval.Of(delta, 0) }
        n_at_b := s_n.Add(shift)
        if n_at_b.Within(i32_rng) && n_at_b.Add(Interval.Const(d)).Within(i32_rng) {
            return true
        }
    }
    return false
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
