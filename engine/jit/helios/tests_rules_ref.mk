// Why: Differential and planted-rule tests need an independent naive backtracking rule matcher over the static rule tables that shares no code with the generated decision-tree matcher.
// What: `RulesTable`, `RulesBind`, `RulesTodo`, `RulesExprFrame`, `RulesBuildFrame`, `RulesEvalExpr`, `RulesBuildTerm`, `RulesBindParams`, `RulesRefMatch`, `RulesRefMatchIn`, `RulesRefMatchTracked`, `RulesRefSolve`, `RulesRefFire`, and `RulesCondsHold`.
// How: Reads `RulesRules`/`RulesTerms`/`RulesFires`/`RulesExprs` as data and tries every rule in priority order by backtracking over e-nodes in each operand class (and both orders for commutative ops).
//
// Note: matching walks only e-nodes created before node `n` (the graph as `n` found it). Uniting `n` with
// an older class places `n` and subsequent right-hand sides on that class's ring, so later walks may
// observe them depending on rule order.

import helios_ir
import layout
import std.math

/// The rules a reference matcher reads: the four tables of one rule set.
view struct RulesTable {
    rules: []RulesRule
    fires: []RulesFire
    terms: []RulesTerm
    exprs: []RulesTerm
}

/// A match's bindings: each value variable's class (`EgraphNone` until bound) and each constant variable's value.
struct RulesBind {
    vals: [RulesMaxVars]EgraphId
    consts: [RulesMaxVars]u32
}

/// No variable bound.
RulesBindNone(): RulesBind {
    return RulesBind(vals: [EgraphNone; RulesMaxVars], consts: [0; RulesMaxVars])
}

// A left-side term still to match, against a class; the most a match keeps pending.
struct RulesTodo {
    t: int
    c: EgraphId
}

const RulesMaxTodo: int = 16

// ---- Terms as data ----

const RulesMaxTermDepth: int = 68

struct RulesExprFrame {
    slot: u8
    arity: u8
    got: u8
    args: [2]u32
}

struct RulesBuildFrame {
    op: helios_ir.Op
    rep: helios_ir.Rep
    imm: u64
    arity: u8
    got: u8
    args: [3]EgraphId
}

/// The index after term `terms[i]` and its kids.
RulesTermEnd(terms: []RulesTerm, i: int): int {
    var j := i
    var need := 1
    for need > 0 {
        t := terms[j]
        j += 1
        need -= 1
        if t.kind == RulesTermKind.Node && t.imm {
            need += 1
        }
        if t.kind == RulesTermKind.Node || t.kind == RulesTermKind.Call {
            need += int(t.arity)
        }
    }
    return j
}

/// Constant function `f` of the rule language on `x` and `y`, written from rule_ast.mk's `RuleFn` lines: u32
/// arithmetic modulo 2^32, a shift count taken modulo 32, a condition 1 or 0.
RulesFnApply(f: RulesFn, x: u32, y: u32): u32 {
    return match f {
        .IsPow2 { if x != 0 && (x & (x -% 1)) == 0 { 1 } else { 0 } }
        .Eq { if x == y { 1 } else { 0 } }
        .Ne { if x != y { 1 } else { 0 } }
        .Add { x +% y }
        .Sub { x -% y }
        .Mul { x *% y }
        .And { x & y }
        .Or { x | y }
        .Xor { x ^ y }
        .Shl { x << (y & 31) }
        .Not { ~x }
        .Neg { 0 -% x }
        .Log2 { Cast[u32](math.TrailingZeros32(x)) }
    }
}

/// The value of constant expression `exprs[i]` under `b`, and the index after it.
RulesEvalExpr(exprs: []RulesTerm, i: int, b: &RulesBind): layout.CompileError!(v: u32, next: int) {
    empty := RulesExprFrame(slot: 0, arity: 0, got: 0, args: [0, 0])
    var frames: [RulesMaxTermDepth]RulesExprFrame = [empty; RulesMaxTermDepth]
    var sp := 0
    var cursor := i
    for {
        if cursor < 0 || cursor >= exprs.Len() {
            fail layout.CompileError.Internal()
        }
        t := exprs[cursor]
        cursor += 1
        var val: u32 = 0
        match t.kind {
            .Lit { val = Trunc[u32](t.value) }
            .Const {
                if int(t.slot) >= RulesMaxVars {
                    fail layout.CompileError.Internal()
                }
                val = b.consts[int(t.slot)]
            }
            .Call {
                if int(t.slot) > int(u8(RulesFn.Log2)) || sp >= RulesMaxTermDepth {
                    fail layout.CompileError.Internal()
                }
                frames[sp] = RulesExprFrame(slot: t.slot, arity: if t.arity < 2 { 1 } else { 2 }, got: 0, args: [0, 0])
                sp += 1
                continue
            }
            _ { fail layout.CompileError.Internal() }
        }
        for sp > 0 {
            got := int(frames[sp - 1].got)
            frames[sp - 1].args[got] = val
            frames[sp - 1].got += 1
            if frames[sp - 1].got < frames[sp - 1].arity {
                break
            }
            val = RulesFnApply(Cast[RulesFn](frames[sp - 1].slot), frames[sp - 1].args[0], frames[sp - 1].args[1])
            sp -= 1
        }
        if sp == 0 {
            return (v: val, next: cursor)
        }
    }
}

/// The immediate and the operands of node term `terms[i]` under `b` (each operand built with `RulesBuildTerm`), and
/// the index after it.
RulesBuildArgs(eg: mut Egraph, terms: []RulesTerm, i: int, b: &RulesBind): layout.CompileError!(imm: u64, args: [3]EgraphId, next: int) {
    t := terms[i]
    if t.kind != RulesTermKind.Node || int(t.arity) > 3 {
        fail layout.CompileError.Internal()
    }
    var j := i + 1
    var imm: u64 = 0
    if t.imm {
        e := try RulesEvalExpr(terms, j, b)
        imm = u64(e.v)
        j = e.next
    }
    var args: [3]EgraphId = [EgraphNone; 3]
    for k in 0..int(t.arity) {
        r := try RulesBuildTerm(eg, terms, j, b)
        args[k] = r.id
        j = r.next
    }
    return (imm: imm, args: args, next: j)
}

/// Builds term `terms[i]` (a left or right side) under `b` with `Make`: a value variable is its bound class.
RulesBuildTerm(eg: mut Egraph, terms: []RulesTerm, i: int, b: &RulesBind): layout.CompileError!(id: EgraphId, next: int) {
    empty := RulesBuildFrame(op: helios_ir.Op.Phi, rep: helios_ir.Rep.None, imm: 0, arity: 0, got: 0, args: [EgraphNone; 3])
    var frames: [RulesMaxTermDepth]RulesBuildFrame = [empty; RulesMaxTermDepth]
    var sp := 0
    var cursor := i
    for {
        if cursor < 0 || cursor >= terms.Len() {
            fail layout.CompileError.Internal()
        }
        t := terms[cursor]
        cursor += 1
        var val := EgraphNone
        if t.kind == RulesTermKind.Var {
            if int(t.slot) >= RulesMaxVars {
                fail layout.CompileError.Internal()
            }
            val = b.vals[int(t.slot)]
        } else if t.kind == RulesTermKind.Node {
            if int(t.arity) > 3 {
                fail layout.CompileError.Internal()
            }
            var imm: u64 = 0
            if t.imm {
                e := try RulesEvalExpr(terms, cursor, b)
                imm = u64(e.v)
                cursor = e.next
            }
            if t.arity == 0 {
                val = try eg.Make(t.op, t.rep, imm, EgraphNoArgs)
            } else {
                if sp >= RulesMaxTermDepth {
                    fail layout.CompileError.Internal()
                }
                frames[sp] = RulesBuildFrame(op: t.op, rep: t.rep, imm: imm, arity: t.arity, got: 0, args: [EgraphNone; 3])
                sp += 1
                continue
            }
        } else {
            fail layout.CompileError.Internal()
        }
        for sp > 0 {
            got := int(frames[sp - 1].got)
            frames[sp - 1].args[got] = val
            frames[sp - 1].got += 1
            if frames[sp - 1].got < frames[sp - 1].arity {
                break
            }
            f := frames[sp - 1]
            val = try eg.Make(f.op, f.rep, f.imm, f.args[0..int(f.arity)])
            sp -= 1
        }
        if sp == 0 {
            return (id: val, next: cursor)
        }
    }
}

/// Bindings for building left side `lhs` as an instance: a `Param` leaf of its rep per value variable, `consts` for
/// the constant variables.
RulesBindParams(eg: mut Egraph, lhs: []RulesTerm, consts: []u32): layout.CompileError!RulesBind {
    var b := RulesBindNone()
    for k in 0..consts.Len() {
        if k < RulesMaxVars {
            b.consts[k] = consts[k]
        }
    }
    for t in lhs {
        if t.kind == RulesTermKind.Var {
            if int(t.slot) >= RulesMaxVars {
                fail layout.CompileError.Internal()
            }
            if b.vals[int(t.slot)] == EgraphNone {
                b.vals[int(t.slot)] = try eg.MakeLeaf(Trunc[u32](t.slot), helios_ir.Op.Param, t.rep)
            }
        }
    }
    return b
}

// ---- Matching ----

/// The reference matcher over one rule set's four tables: every rule rooted at `n`'s op, in priority order.
RulesRefMatchIn(eg: mut Egraph, n: EgraphId, rules: []RulesRule, fires: []RulesFire, terms: []RulesTerm, exprs: []RulesTerm): layout.CompileError!void {
    _ = try RulesRefMatchTracked(eg, n, rules, fires, terms, exprs)
}

/// Like `RulesRefMatchIn`, returning `true` if every matching rule ran without `Rewrite` stopping early.
RulesRefMatchTracked(eg: mut Egraph, n: EgraphId, rules: []RulesRule, fires: []RulesFire, terms: []RulesTerm, exprs: []RulesTerm): layout.CompileError!bool {
    tab := RulesTable(rules: rules, fires: fires, terms: terms, exprs: exprs)
    return try RulesRefLevels(eg, n, &tab)
}

// Tries the rules of `tab` on `n` from the highest priority level down, each level in file order.
RulesRefLevels(eg: mut Egraph, n: EgraphId, tab: &RulesTable): layout.CompileError!bool {
    var below: u64 = 1 << 32
    for {
        var level: u64 = below
        for f in tab.fires {
            if u64(f.prio) < below && (level == below || u64(f.prio) > level) {
                level = u64(f.prio)
            }
        }
        if level == below {
            return true
        }
        for ri in 0..tab.rules.Len() {
            if u64(tab.fires[ri].prio) == level && !try RulesRefRule(eg, tab, ri, n) {
                return false
            }
        }
        below = level
    }
}

/// The reference matcher of ir.rules, an `EgraphMatcher`.
RulesRefMatch(eg: mut Egraph, n: EgraphId): layout.CompileError!void {
    try RulesRefMatchIn(eg, n, RulesRules[..], RulesFires[..], RulesTerms[..], RulesExprs[..])
}

// Tries rule `ri` on node `n`; false once `n` takes no more rewrites.
RulesRefRule(eg: mut Egraph, tab: &RulesTable, ri: int, n: EgraphId): layout.CompileError!bool {
    r := tab.rules[ri]
    lhs := tab.terms[int(r.first)..int(r.first) + int(r.count)]
    if lhs[0].kind != RulesTermKind.Node || lhs[0].op != eg.Op(n) {
        return true
    }
    todo: [RulesMaxTodo]RulesTodo = [RulesTodo(t: 0, c: EgraphNone); RulesMaxTodo]
    return try RulesRefNode(eg, tab, ri, n, lhs, todo, 0, RulesBindNone(), 0, n)
}

// Matches node term `lhs[ti]` at e-node `m`: its immediate now, its operands pushed on `todo` (in both orders when
// its op is commutative), then the rest.
RulesRefNode(eg: mut Egraph, tab: &RulesTable, ri: int, n: EgraphId, lhs: []RulesTerm, todo: [RulesMaxTodo]RulesTodo, k: int, b: RulesBind, ti: int, m: EgraphId): layout.CompileError!bool {
    t := lhs[ti]
    var j := ti + 1
    var bb := b
    if t.imm {
        it := lhs[j]
        imm := Trunc[u32](eg.Imm(m))
        if it.kind == RulesTermKind.Lit {
            if u64(imm) != it.value {
                return true
            }
        } else {
            bb.consts[int(it.slot)] = imm
        }
        j += 1
    }
    var kids: [3]int = [0; 3]
    for o in 0..int(t.arity) {
        kids[o] = j
        j = RulesTermEnd(lhs, j)
    }
    orders := if t.arity == 2 && helios_ir.Info(t.op).commutative { 2 } else { 1 }
    for s in 0..orders {
        var td := todo
        var kk := k
        // Pushed last first, so the first operand is matched first.
        var o := int(t.arity)
        for o > 0 {
            o -= 1
            if kk >= RulesMaxTodo {
                fail layout.CompileError.Internal()
            }
            td[kk] = RulesTodo(t: kids[o], c: eg.Arg(m, if s == 1 { 1 - o } else { o }))
            kk += 1
        }
        if !try RulesRefSolve(eg, tab, ri, n, lhs, td, kk, bb) {
            return false
        }
    }
    return true
}

// Matches the terms pending on `todo[0 .. k]`, the last first; fires the rule on each complete match.
RulesRefSolve(eg: mut Egraph, tab: &RulesTable, ri: int, n: EgraphId, lhs: []RulesTerm, todo: [RulesMaxTodo]RulesTodo, k: int, b: RulesBind): layout.CompileError!bool {
    if k == 0 {
        return try RulesRefFire(eg, tab, ri, n, &b)
    }
    d := todo[k - 1]
    t := lhs[d.t]
    if t.kind == RulesTermKind.Var {
        s := int(t.slot)
        if b.vals[s] == EgraphNone {
            var bb := b
            bb.vals[s] = d.c
            return try RulesRefSolve(eg, tab, ri, n, lhs, todo, k - 1, bb)
        }
        if !eg.Same(b.vals[s], d.c) {
            return true
        }
        return try RulesRefSolve(eg, tab, ri, n, lhs, todo, k - 1, b)
    }
    // A nested node: every e-node of the class with its op, of the graph as `n` found it (ids below `n`).
    var m := eg.FirstNode(d.c)
    for m != EgraphNone {
        if m < n && eg.Op(m) == t.op && !try RulesRefNode(eg, tab, ri, n, lhs, todo, k - 1, b, d.t, m) {
            return false
        }
        m = eg.NextNode(d.c, m)
    }
    return true
}

// Fires rule `ri` with bindings `b` when its conditions hold: builds its right side and rewrites `n` to it.
RulesRefFire(eg: mut Egraph, tab: &RulesTable, ri: int, n: EgraphId, b: &RulesBind): layout.CompileError!bool {
    if !RulesCondsHold(tab, ri, b) {
        return true
    }
    rhs := try RulesBuildTerm(eg, tab.exprs, int(tab.fires[ri].rhs), b)
    return try eg.Rewrite(n, rhs.id)
}

/// True when every condition of rule `ri` holds under `b`.
RulesCondsHold(tab: &RulesTable, ri: int, b: &RulesBind): bool {
    f := tab.fires[ri]
    var i := int(f.cond)
    end := i + int(f.ncond)
    for i < end {
        c := RulesEvalExpr(tab.exprs, i, b) else { return false }
        if c.v == 0 {
            return false
        }
        i = c.next
    }
    return true
}
