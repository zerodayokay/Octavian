// Why: Detects basic and derived linear induction variables, exit tests, and closed-form trip counts over the loop tree.
// What: `NoIv`, `IvChainLimit`, `IvBasic`, `IvLinear`, `IvTable` (`Build`, `Count`, `At`, `BasicOf`, `LinearOf`), `IvStrip`, `IvIsInvariant`, and `IvTripCount`.
// How: Identifies header phis stepped by constant integer adds/subs (wrapping or checked), matches loop-exit comparisons dominating every latch, and traces affine `scale * i + offset` chains up to `IvChainLimit` while skipping irreducible loops.

// Induction variables and trip counts (the engine specification 6.9's first row; for 's bounds proofs and 's
// loop optimizations), over HX04's loop tree (loop.mk):

// - A basic induction variable is a phi of a loop's header whose operand on the loop's one entry edge is its start
//   and whose operand on every back-edge is the phi plus (or minus) one constant step: `Int32Add`, `Int32Sub`, their
//   checked forms, `Word64Add` or `Word64Sub`, looked at through `Copy` and 6.8's `Refine` (which only rename a
//   value). A step op that wraps keeps the relation modulo 2^32 (2^64); `checked` says every step exits instead.
// - A derived induction variable is `scale * i + offset` of a basic one `i`, with constant scale and offset, through
//   adds, subtracts, multiplies and left shifts by constants (`IvTable.LinearOf`); the relation holds modulo the
//   representation's width, so a user that needs it exact proves no overflow with range analysis.
// - The exit test of a basic variable is an exit edge's `Branch` on an integer compare of the variable (or of its
//   next value, `on_next`) with a loop-invariant bound, in a block that dominates every latch, so it runs on every
//   iteration; `cmp` is the comparison that holds on the edge staying in the loop. 6.9's trip count of `i = s;
//   i < n; i += c` is `(n - s + c - 1) / c` when `n > s` (`IvTripCount`).

// Loops whose `irreducible` flag is set get none (6.9). The table is dense: one entry per basic variable and one
// index per node id. Building it is O(nodes + loop exits); `LinearOf` walks at most `IvChainLimit` nodes.

import helios_ir
import layout
import std.math

/// No basic induction variable: a node that is not one's phi.
export const NoIv: u32 = 0xFFFF_FFFF

/// The longest chain of adds, multiplies and shifts `LinearOf` follows from a node to its basic variable (a target).
export const IvChainLimit: int = 16

/// One basic induction variable and its exit test (see the file comment).
export struct IvBasic {
    /// The header phi.
    export phi: helios_ir.NodeId
    /// The loop whose header holds the phi.
    export loop: LoopId
    /// The value on the loop's entry edge.
    export start: helios_ir.NodeId
    /// The constant added on each back-edge (negative for a subtract).
    export step: i64
    /// True when every back-edge's step op is overflow-checked (it exits rather than wraps).
    export checked: bool
    /// The exit test's loop-invariant bound, or `NoNode` when the variable has no exit test.
    export bound: helios_ir.NodeId
    /// The block whose `Branch` is the exit test, or `NoBlock`.
    export test_block: helios_ir.BlockId
    /// The successor index of `test_block` that stays in the loop.
    export stay: u32
    /// The comparison `variable cmp bound` that holds on the staying edge.
    export cmp: helios_ir.CmpCode
    /// True when the test compares the next value (the phi plus its step) rather than the phi.
    export on_next: bool
}

/// A derived induction variable: `scale * basic + offset`, modulo the representation's width.
export struct IvLinear {
    /// The basic variable's index in its table.
    export basic: u32
    /// The constant factor.
    export scale: i64
    /// The constant term.
    export offset: i64
}

/// The induction variables of a graph's loops, valid while its CFG and the variables' nodes stay as they were.
export view struct IvTable {
    basic: List[IvBasic]
    // Per node id: the index of the basic variable whose phi it is, or NoIv.
    of_phi: mut []u32
}

/// The value `n` renames: `n` resolved, then through `Copy` and `Refine` to the value they copy.
export IvStrip(g: &helios_ir.Graph, n: helios_ir.NodeId): helios_ir.NodeId {
    var x := g.Resolve(n)
    var left := g.NodeCount() + 1
    for x != helios_ir.NoNode && left > 0 {
        left -= 1
        if int(x) >= g.NodeCount() || g.IsDead(x) {
            return helios_ir.NoNode
        }
        op := g.Op(x)
        if op != helios_ir.Op.Copy && op != helios_ir.Op.Refine {
            return x
        }
        if g.InputCount(x) == 0 {
            return helios_ir.NoNode
        }
        x = g.Input(x, 0)
    }
    return helios_ir.NoNode
}

// The value of constant integer node `n`, or none.
IvConstOf(g: &helios_ir.Graph, n: helios_ir.NodeId): ?i64 {
    if n == helios_ir.NoNode {
        return none
    }
    imm := g.NodeAt(n).imm
    return match g.Op(n) {
        .ConstInt32 { some(i64(Trunc[i32](imm))) }
        .ConstUint32 { some(i64(Trunc[u32](imm))) }
        .ConstWord64 { some(Trunc[i64](imm)) }
        _ { none }
    }
}

/// True when `n` is loop-invariant in `l` OR is a pure zero-input constant placed in `l`'s header (e.g. rematerialized
/// by `Elaborate`), so it is loop-invariant and dominates the header's terminator and all loop body blocks.
export IvIsBoundAvailable(g: &helios_ir.Graph, tree: &LoopTree, l: LoopId, n: helios_ir.NodeId): bool {
    if IvIsInvariant(g, tree, l, n) {
        return true
    }
    x := g.Resolve(n)
    if x == helios_ir.NoNode || int(x) >= g.NodeCount() || g.IsDead(x) {
        return false
    }
    return g.InputCount(x) == 0 && helios_ir.Info(g.Op(x)).pure && g.NodeAt(x).block == tree.LoopAt(l).header
}

/// True when `n`'s value is the same on every iteration of loop `l`: a node placed outside the loop, or a detached
/// node whose operands all are (looked at up to 32 nodes deep; a deeper one counts as varying).
export IvIsInvariant(g: &helios_ir.Graph, tree: &LoopTree, l: LoopId, n: helios_ir.NodeId): bool {
    var stack: [32]helios_ir.NodeId = [0; 32]
    var top := 0
    var seen := 0
    stack[0] = g.Resolve(n)
    top = 1
    for top > 0 {
        top -= 1
        x := stack[top]
        if x == helios_ir.NoNode {
            return false
        }
        seen += 1
        if seen > 32 {
            return false
        }
        b := g.NodeAt(x).block
        if b == helios_ir.DeadBlock {
            return false
        }
        if b != helios_ir.NoBlock {
            if tree.Contains(l, b) {
                return false
            }
            continue
        }
        // A detached pure node: invariant when its operands are.
        for k in 0..g.InputCount(x) {
            if top == 32 {
                return false
            }
            stack[top] = g.Input(x, k)
            top += 1
        }
    }
    return true
}

/// Finds the basic induction variables and exit tests of every reducible loop of `tree` over `g` (`dom` its
/// dominator tree), in `a`.
export IvTable.Build(g: &helios_ir.Graph, dom: &helios_ir.DomTree, tree: &LoopTree, a: &Arena): layout.CompileError!IvTable from a {
    var of_phi := a.Slice[u32](g.NodeCount()) else { fail RngOom() }
    of_phi.Fill(NoIv)
    var t := IvTable(basic: List[IvBasic].New(a), of_phi: of_phi)
    for li in 0..tree.Count() {
        l := Trunc[u32](li)
        if tree.LoopAt(l).irreducible {
            continue
        }
        h := tree.LoopAt(l).header
        entry := IvEntryEdge(g, tree, l) else { continue }
        var phi := g.FirstPhi(h)
        for phi != helios_ir.NoNode {
            if iv := IvBasicOf(g, tree, l, phi, entry) {
                t.of_phi[int(phi)] = Trunc[u32](t.basic.Len())
                t.basic.Push(IvFindTest(g, dom, tree, iv)) else { fail RngOom() }
            }
            phi = g.Next(phi)
        }
    }
    return t
}

// The index of the header's one predecessor edge from outside loop `l`, or none when there are several.
IvEntryEdge(g: &helios_ir.Graph, tree: &LoopTree, l: LoopId): ?int {
    var entry := -1
    for i, p in g.Preds(tree.LoopAt(l).header) {
        if tree.Contains(l, p) {
            continue
        }
        if entry >= 0 {
            return none
        }
        entry = i
    }
    return if entry < 0 { none } else { some(entry) }
}

// `phi` as a basic variable of loop `l` (entry edge `entry`), with no exit test yet, or none.
IvBasicOf(g: &helios_ir.Graph, tree: &LoopTree, l: LoopId, phi: helios_ir.NodeId, entry: int): ?IvBasic {
    rep := g.RepOf(phi)
    if rep != helios_ir.Rep.Int32 && rep != helios_ir.Rep.Word64 {
        return none
    }
    h := tree.LoopAt(l).header
    if g.InputCount(phi) != g.Preds(h).Len() {
        // A malformed phi (the verifier's finding) is no induction variable.
        return none
    }
    var step: i64 = 0
    var checked := true
    var any := false
    for k, p in g.Preds(h) {
        if k == entry {
            continue
        }
        if !tree.Contains(l, p) {
            return none
        }
        s := IvStepOf(g, phi, g.Input(phi, k)) else { return none }
        if any && s.step != step {
            return none
        }
        step = s.step
        checked = checked && s.checked
        any = true
    }
    start := g.Input(phi, entry)
    if !any || start == helios_ir.NoNode {
        return none
    }
    return some(IvBasic(phi: phi, loop: l, start: start, step: step, checked: checked, bound: helios_ir.NoNode, test_block: helios_ir.NoBlock, stay: 0, cmp: helios_ir.CmpCode.Lt, on_next: false))
}

// A back-edge value's step over `phi`.
struct IvStep {
    step: i64
    checked: bool
}

// The constant step of back-edge value `v` over `phi` (`phi + c`, `c + phi` or `phi - c`), or none.
IvStepOf(g: &helios_ir.Graph, phi: helios_ir.NodeId, v: helios_ir.NodeId): ?IvStep {
    x := IvStrip(g, v)
    if x == helios_ir.NoNode || g.IsDead(x) || g.RepOf(x) != g.RepOf(phi) || g.InputCount(x) != 2 {
        return none
    }
    op := g.Op(x)
    a := IvStrip(g, g.Input(x, 0))
    b := IvStrip(g, g.Input(x, 1))
    return match op {
        .Int32Add | .Int32AddChecked | .Word64Add {
            checked := op == helios_ir.Op.Int32AddChecked
            if a == phi {
                c := IvConstOf(g, b) else { return none }
                some(IvStep(step: c, checked: checked))
            } else if b == phi {
                c := IvConstOf(g, a) else { return none }
                some(IvStep(step: c, checked: checked))
            } else {
                none
            }
        }
        .Int32Sub | .Int32SubChecked | .Word64Sub {
            if a != phi {
                return none
            }
            c := IvConstOf(g, b) else { return none }
            if c == Interval.Full().lo {
                return none
            }
            some(IvStep(step: -c, checked: op == helios_ir.Op.Int32SubChecked))
        }
        _ { none }
    }
}

// `iv` with its exit test filled in: the first exit edge of its loop whose `Branch` compares the variable (or its
// next value) with a loop-invariant bound, from a block that dominates every latch.
IvFindTest(g: &helios_ir.Graph, dom: &helios_ir.DomTree, tree: &LoopTree, iv: IvBasic): IvBasic {
    l := iv.loop
    for e in tree.Exits(l) {
        if !IvDominatesLatches(dom, tree, l, e.from) {
            continue
        }
        t := g.Terminator(e.from)
        succs := g.Succs(e.from)
        if t == helios_ir.NoNode || g.Op(t) != helios_ir.Op.Branch || succs.Len() != 2 || succs[0] == succs[1] {
            continue
        }
        stay := 1 - e.succ
        if !tree.Contains(l, succs[int(stay)]) {
            continue
        }
        if found := IvMatchTest(g, tree, iv, t, stay) {
            return found
        }
    }
    return iv
}

// True when block `b` dominates every latch of loop `l`.
IvDominatesLatches(dom: &helios_ir.DomTree, tree: &LoopTree, l: LoopId, b: helios_ir.BlockId): bool {
    for x in tree.Latches(l) {
        if !dom.Dominates(b, x) {
            return false
        }
    }
    return true
}

// `iv` with exit test `t` (a `Branch` whose successor `stay` stays in the loop), when its compare reads the
// variable or its next value against an invariant bound; else none.
IvMatchTest(g: &helios_ir.Graph, tree: &LoopTree, iv: IvBasic, t: helios_ir.NodeId, stay: u32): ?IvBasic {
    if t == helios_ir.NoNode || g.IsDead(t) || g.InputCount(t) != 1 {
        return none
    }
    var taken := stay == 0
    var cond := g.Input(t, 0)
    if cond != helios_ir.NoNode && !g.IsDead(cond) && g.Op(cond) == helios_ir.Op.BitNot {
        if g.InputCount(cond) != 1 {
            return none
        }
        taken = !taken
        cond = g.Input(cond, 0)
    }
    if cond == helios_ir.NoNode || g.IsDead(cond) || g.InputCount(cond) != 2 {
        return none
    }
    var code := RngCmpOf(g.Op(cond)) else { return none }
    if !taken {
        code = RngNegate(code) else { return none }
    }
    x := IvStrip(g, g.Input(cond, 0))
    y := IvStrip(g, g.Input(cond, 1))
    var out := iv
    if IvReads(g, iv, x, mut out) && IvIsBoundAvailable(g, tree, iv.loop, g.Input(cond, 1)) {
        out.bound = g.Input(cond, 1)
        out.cmp = code
    } else if IvReads(g, iv, y, mut out) && IvIsBoundAvailable(g, tree, iv.loop, g.Input(cond, 0)) {
        out.bound = g.Input(cond, 0)
        out.cmp = RngSwap(code) else { return none }
    } else {
        return none
    }
    out.test_block = g.NodeAt(t).block
    out.stay = stay
    return some(out)
}

// True when stripped value `x` is `iv`'s phi or its next value (setting `out.on_next`).
IvReads(g: &helios_ir.Graph, iv: IvBasic, x: helios_ir.NodeId, out: mut IvBasic): bool {
    if x == iv.phi {
        out.on_next = false
        return true
    }
    s := IvStepOf(g, iv.phi, x) else { return false }
    if s.step != iv.step {
        return false
    }
    out.on_next = true
    return true
}

/// The number of basic induction variables.
export IvTable.Count(&self): int {
    return self.basic.Len()
}

/// Basic induction variable `k`.
export IvTable.At(&self, k: u32): &IvBasic from self {
    return &self.basic[int(k)]
}

/// The index of the basic induction variable whose phi `n` renames (through `Copy` and `Refine`), or `NoIv`.
export IvTable.BasicOf(&self, g: &helios_ir.Graph, n: helios_ir.NodeId): u32 {
    x := IvStrip(g, n)
    if x == helios_ir.NoNode || int(x) >= self.of_phi.Len() {
        return NoIv
    }
    return self.of_phi[int(x)]
}

/// `n` as `scale * i + offset` of a basic induction variable `i` (see the file comment), or none.
export IvTable.LinearOf(&self, g: &helios_ir.Graph, n: helios_ir.NodeId): ?IvLinear {
    var x := IvStrip(g, n)
    var scale: i64 = 1
    var offset: i64 = 0
    for _ in 0..IvChainLimit {
        if x == helios_ir.NoNode {
            return none
        }
        if int(x) < self.of_phi.Len() && self.of_phi[int(x)] != NoIv {
            return some(IvLinear(basic: self.of_phi[int(x)], scale: scale, offset: offset))
        }
        if g.InputCount(x) != 2 {
            return none
        }
        a := IvStrip(g, g.Input(x, 0))
        b := IvStrip(g, g.Input(x, 1))
        ca := IvConstOf(g, a)
        cb := IvConstOf(g, b)
        // x = f * y + c over the next value y; then n = (scale * f) * y + (scale * c + offset).
        var f: i64 = 1
        var c: i64 = 0
        var y := helios_ir.NoNode
        match g.Op(x) {
            .Int32Add | .Int32AddChecked | .Word64Add {
                if k := cb {
                    c = k
                    y = a
                } else if k := ca {
                    c = k
                    y = b
                }
            }
            .Int32Sub | .Int32SubChecked | .Word64Sub {
                if k := cb {
                    if k == Interval.Full().lo {
                        return none
                    }
                    c = -k
                    y = a
                }
            }
            .Int32Mul | .Int32MulChecked | .Word64Mul {
                if k := cb {
                    f = k
                    y = a
                } else if k := ca {
                    f = k
                    y = b
                }
            }
            .Int32Shl | .Word64Shl {
                if k := cb {
                    if k >= 0 && k < 31 {
                        f = i64(1) << k
                        y = a
                    }
                }
            }
            _ {}
        }
        if y == helios_ir.NoNode {
            return none
        }
        sf := math.MulOverflow[i64](scale, f)
        sc := math.MulOverflow[i64](scale, c)
        if sf.overflow || sc.overflow {
            return none
        }
        oc := math.AddOverflow[i64](sc.value, offset)
        if oc.overflow {
            return none
        }
        scale = sf.value
        offset = oc.value
        x = y
    }
    return none
}

/// 6.9's trip count of a loop from `start` while `i cmp bound`, stepping by `step`: `(n - s + c - 1) / c` for `i < n`
/// with c > 0 and n > s, 0 when n <= s; `<=` and the counting-down forms (`>`, `>=` with c < 0) likewise. None for a
/// zero step, an unsigned or equality compare, or a count that does not fit an i64.
export IvTripCount(start: i64, bound: i64, step: i64, cmp: helios_ir.CmpCode): ?i64 {
    // Normalize to counting up over a half-open span [lo, hi): the iterations are ceil((hi - lo) / c).
    var lo: i64 = 0
    var hi: i64 = 0
    var c: i64 = 0
    match cmp {
        .Lt | .Le {
            if step <= 0 {
                return none
            }
            lo = start
            hi = bound
            c = step
        }
        .Gt | .Ge {
            if step >= 0 || step == Interval.Full().lo {
                return none
            }
            lo = bound
            hi = start
            c = -step
        }
        _ {
            return none
        }
    }
    if cmp == helios_ir.CmpCode.Le || cmp == helios_ir.CmpCode.Ge {
        // i <= n is i < n + 1 (i >= n is n - 1 < i).
        if cmp == helios_ir.CmpCode.Le {
            h := math.AddOverflow[i64](hi, 1)
            if h.overflow {
                return none
            }
            hi = h.value
        } else {
            l := math.SubOverflow[i64](lo, 1)
            if l.overflow {
                return none
            }
            lo = l.value
        }
    }
    if hi <= lo {
        return some(0)
    }
    span := math.SubOverflow[i64](hi, lo)
    if span.overflow {
        return none
    }
    num := math.AddOverflow[i64](span.value, c - 1)
    if num.overflow {
        return none
    }
    return some(num.value / c)
}
