// Why: The generated e-graph rewrite matcher must keep e-graph growth bounded on straight-line programs and constant-add chains while maintaining fast per-node matching throughput.
// What: `RulesBenchLen`, `RulesBenchBuffer`, `RulesBenchChain`, `RulesBenchFlat`, `RulesBenchProgram`, `RulesBenchRun`, 2 growth-bound `test` blocks, and 6 benchmark `test` blocks.
// How: Measures e-class allocation counts on random programs and 256-step chain/flat workloads across no-rule, 4-rule, and full generated-rule configurations using stack-backed `mem.Fixed` arenas.

import helios_ir
import layout
import std.mem
import std.testing

const RulesBenchLen: int = 256
const RulesBenchBuffer: int = 512 * 1024

/// Value-numbering chain: `len` steps of a constant, an add, the add again, and a multiply by one, or, without
/// `mul`, `v = v + c_i`; returns the ids made. Its IR has `3 * len + 2` nodes with `mul`, `2 * len + 1` without.
RulesBenchChain(a: &Arena, matcher: EgraphMatcher, len: int, mul: bool, limit: int): layout.CompileError!int {
    ri := helios_ir.Rep.Int32
    var eg := try Egraph.WithLimit(a, 3 * len + 2, limit, matcher)
    one := try eg.Make(helios_ir.Op.ConstInt32, ri, 1, EgraphNoArgs)
    var v := try eg.MakeLeaf(0, helios_ir.Op.Param, ri)
    for i in 0..len {
        c := try eg.Make(helios_ir.Op.ConstInt32, ri, u64(Cast[u32](i + 2)), EgraphNoArgs)
        s := try eg.Make(helios_ir.Op.Int32Add, ri, 0, [v, c][..])
        _ = try eg.Make(helios_ir.Op.Int32Add, ri, 0, [c, v][..])
        v = if mul { try eg.Make(helios_ir.Op.Int32Mul, ri, 0, [s, one][..]) } else { s }
    }
    return eg.Count()
}

/// `len` steps of `v = (v + q) ^ p` over two params: no rule rewrites a node; returns the ids made.
RulesBenchFlat(a: &Arena, matcher: EgraphMatcher, len: int): layout.CompileError!int {
    ri := helios_ir.Rep.Int32
    var eg := try Egraph.WithLimit(a, 2 * len + 2, 2 * len + 2, matcher)
    p := try eg.MakeLeaf(0, helios_ir.Op.Param, ri)
    q := try eg.MakeLeaf(1, helios_ir.Op.Param, ri)
    var v := p
    for _ in 0..len {
        s := try eg.Make(helios_ir.Op.Int32Add, ri, 0, [v, q][..])
        v = try eg.Make(helios_ir.Op.Int32Xor, ri, 0, [s, p][..])
    }
    return eg.Count()
}

/// A random straight-line program of `len` ops over three params and constants from `RulesConsts`, its operands
/// mostly the last four values made, as straight-line code uses them; returns the ids made under `matcher`.
RulesBenchProgram(a: &Arena, matcher: EgraphMatcher, seed: u64, len: int): layout.CompileError!int {
    ri := helios_ir.Rep.Int32
    var eg := try Egraph.WithLimit(a, len + 3, EgraphGrowth * (len + 3), matcher)
    var rng := RulesRng(s: seed)
    var pool := List[EgraphId].New(a)
    for s in 0..3 {
        pool.Push(try eg.MakeLeaf(Cast[u32](s), helios_ir.Op.Param, ri)) else { fail EgLimit() }
    }
    for _ in 0..len {
        if rng.Below(4) == 0 {
            c := RulesConsts[rng.Below(RulesConsts.Len())]
            pool.Push(try eg.Make(helios_ir.Op.ConstInt32, ri, u64(c), EgraphNoArgs)) else { fail EgLimit() }
            continue
        }
        info := helios_ir.Info(RulesDiffInner[rng.Below(RulesDiffInner.Len())])
        var args: [2]EgraphId = [EgraphNone; 2]
        for k in 0..int(info.fixed) {
            args[k] = pool[pool.Len() - 1 - rng.Below(if pool.Len() < 4 { pool.Len() } else { 4 })]
        }
        pool.Push(try eg.Make(info.op, ri, 0, args[0..int(info.fixed)])) else { fail EgLimit() }
    }
    return eg.Count()
}

test "L7-04 matcher: random straight-line programs stay within 2 ids per IR node" (sys: &System) {
    var worst := 0
    for k in 0..100 {
        var sub := try Arena.New(sys.heap)
        defer sub.Free()
        ids := try RulesBenchProgram(&sub, RulesMatch, 0xABC0_0000 + Cast[u64](k), 200)
        worst = if ids > worst { ids } else { worst }
    }
    // 203 IR nodes each. Measured 2026-11-26 over 200 seeds: the 47 rules made 286 ids on average, 351 at worst; the
    // 51 with reassociation (F8) 327 and 740, which this bound refuses.
    Assert(worst <= 2 * 203)
}

test "L7-04 matcher: a chain of constant adds grows the e-graph linearly, within 4 ids per IR node (12 section 11)" (sys: &System) {
    for mul in [false, true] {
        nir := if mul { 3 * RulesBenchLen + 2 } else { 2 * RulesBenchLen + 1 }
        var sub := try Arena.New(sys.heap)
        defer sub.Free()
        // Under a limit of 4 ids per IR node, as `Egraph.New` sets it, the chain compiles.
        ids := try RulesBenchChain(&sub, RulesMatch, RulesBenchLen, mul, EgraphGrowth * nir)
        Assert(ids <= EgraphGrowth * nir)
        // And twice as long costs twice as much: no rule makes a step's work grow with the chain.
        var sub2 := try Arena.New(sys.heap)
        defer sub2.Free()
        ids2 := try RulesBenchChain(&sub2, RulesMatch, 2 * RulesBenchLen, mul, EgraphGrowth * 2 * nir)
        Assert(ids2 <= 2 * ids)
    }
    var sub3 := try Arena.New(sys.heap)
    defer sub3.Free()
    Assert((try RulesBenchFlat(&sub3, RulesMatch, RulesBenchLen)) == 2 * RulesBenchLen + 2)
}

// One benchmark repetition: `n` builds in a fresh fixed arena each, checking the ids made.
RulesBenchRun(n: int, matcher: EgraphMatcher, flat: bool, want: int) {
    // Zeroed once: the repetitions reuse it, so the timing is the e-graph's, not the fill's.
    var buf: [RulesBenchBuffer]u8 = [0; RulesBenchBuffer]
    for _ in 0..n {
        f := mem.Fixed.New(mut buf[..])
        var a := Arena.NewIn(f.Alloc()) else { return }
        made := if flat { RulesBenchFlat(&a, matcher, RulesBenchLen) else { 0 } } else { RulesBenchChain(&a, matcher, RulesBenchLen, true, 8 * RulesBenchLen) else { 0 } }
        // INVARIANT RB1: the builds are deterministic, so each makes the ids its benchmark names.
        Assert(made == want)
        a.Free()
    }
}

RulesBenchChainNone(n: int) {
    RulesBenchRun(n, EgTestNoRules, false, 3 * RulesBenchLen + 2)
}

RulesBenchChainFour(n: int) {
    RulesBenchRun(n, EgTestMatch, false, 4 * RulesBenchLen + 2)
}

RulesBenchChainRules(n: int) {
    RulesBenchRun(n, RulesMatch, false, 6 * RulesBenchLen + 3)
}

RulesBenchFlatNone(n: int) {
    RulesBenchRun(n, EgTestNoRules, true, 2 * RulesBenchLen + 2)
}

RulesBenchFlatFour(n: int) {
    RulesBenchRun(n, EgTestMatch, true, 2 * RulesBenchLen + 2)
}

RulesBenchFlatRules(n: int) {
    RulesBenchRun(n, RulesMatch, true, 2 * RulesBenchLen + 2)
}

test "L7-04 bench: chain, no rules (770 ids: 256 steps of a constant, an add, a multiply)" {
    testing.Bench(RulesBenchChainNone)
}

test "L7-04 bench: chain, four test rules (1,026 ids: each multiply rewritten)" {
    testing.Bench(RulesBenchChainFour)
}

test "L7-04 bench: chain, generated rules (1,539 ids: each multiply rewritten twice)" {
    testing.Bench(RulesBenchChainRules)
}

test "L7-04 bench: flat, no rules (514 ids: 256 steps of an add and a xor, nothing rewritten)" {
    testing.Bench(RulesBenchFlatNone)
}

test "L7-04 bench: flat, four test rules (514 ids, nothing rewritten)" {
    testing.Bench(RulesBenchFlatFour)
}

test "L7-04 bench: flat, generated rules (514 ids, nothing rewritten)" {
    testing.Bench(RulesBenchFlatRules)
}
