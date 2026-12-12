// Why: Range analysis needs sound per-opcode interval transfer functions and comparison refinement extraction for Helios IR ops.
// What: RangeTransfer, RangeFact, RangeEdgeFact, and RangeRefineHolds.
// How: Computes exact or representation-bounded output intervals for integer arithmetic, bitwise ops, shifts, min/max, conversions, CageMask, length loads, and Refine nodes, and extracts/evaluates branch comparison facts.

import helios_ir
import std.math

// The interval of operand `i` of `n`: its node's, or every value when the operand is unset.
RngIn(g: &helios_ir.Graph, r: []Interval, n: helios_ir.NodeId, i: int): Interval {
    if i < 0 || i >= g.InputCount(n) {
        return Interval.Full()
    }
    d := g.Input(n, i)
    if d == helios_ir.NoNode || int(d) >= r.Len() {
        return Interval.Full()
    }
    return r[int(d)]
}

// `x + k` saturated to i64 (a refinement bound one past a limit).
RngSat(x: i64, k: i64): i64 {
    s := math.AddOverflow[i64](x, k)
    if !s.overflow {
        return s.value
    }
    return if k < 0 { Interval.Full().lo } else { Interval.Full().hi }
}

/// The interval of node `n` given the intervals `r` of every node (indexed by node id), met with the bound of `n`'s
/// representation. Empty when an operand that decides it is still empty (not reached by the analysis yet).
export RangeTransfer(g: &helios_ir.Graph, r: []Interval, n: helios_ir.NodeId): Interval {
    rep := g.RepOf(n)
    bound := Interval.ForRep(rep)
    if !RangeTracks(rep) {
        return bound
    }
    return RngRule(g, r, n, bound).Meet(bound)
}

// The rule of `n`'s op (see the file comment); `bound` is its representation's.
RngRule(g: &helios_ir.Graph, r: []Interval, n: helios_ir.NodeId, bound: Interval): Interval {
    nd := g.NodeAt(n)
    imm := nd.imm
    return match nd.op {
        .ConstInt32 { Interval.Const(i64(Trunc[i32](imm))) }
        .ConstUint32 | .ConstIndex32 { Interval.Const(i64(Trunc[u32](imm))) }
        .ConstBit { Interval.Const(i64(Trunc[u32](imm & 1))) }
        .ConstWord64 { Interval.Const(Trunc[i64](imm)) }
        .Copy { RngIn(g, r, n, 0) }
        .Refine { RngRefine(g, r, n) }
        .Phi { RngPhi(g, r, n) }
        .Select { RngIn(g, r, n, 1).Join(RngIn(g, r, n, 2)) }
        .Int32Add | .Int32Sub | .Int32Mul | .Int32Neg | .Int32Shl | .Word64Add | .Word64Sub | .Word64Mul | .Word64Shl { RngExact(g, r, n).WrapTo(bound) }
        .Int32AddChecked | .Int32SubChecked | .Int32MulChecked | .Int32NegChecked { RngExact(g, r, n).Meet(bound) }
        .Int32Div | .Int32DivChecked { RngDiv(RngIn(g, r, n, 0), RngIn(g, r, n, 1)) }
        .Int32Mod | .Int32ModChecked { RngMod(RngIn(g, r, n, 0), RngIn(g, r, n, 1)) }
        .Int32And | .Word64And { RngAnd(RngIn(g, r, n, 0), RngIn(g, r, n, 1), bound) }
        .Int32Or | .Word64Or { RngOrXor(RngIn(g, r, n, 0), RngIn(g, r, n, 1), true, bound) }
        .Int32Xor | .Word64Xor { RngOrXor(RngIn(g, r, n, 0), RngIn(g, r, n, 1), false, bound) }
        .Int32Not { RngNot(RngIn(g, r, n, 0)) }
        .Int32Sar { RngSar(RngIn(g, r, n, 0), RngIn(g, r, n, 1)) }
        .Int32Shr { RngShr32(RngIn(g, r, n, 0), RngIn(g, r, n, 1)) }
        .Word64Shr { RngShr64(RngIn(g, r, n, 0), RngIn(g, r, n, 1)) }
        .Int32Min { RngIn(g, r, n, 0).Min(RngIn(g, r, n, 1)) }
        .Int32Max { RngIn(g, r, n, 0).Max(RngIn(g, r, n, 1)) }
        .Int32Clz { Interval.Of(0, 32) }
        .BitNot { Interval.Const(1).Sub(RngIn(g, r, n, 0)) }
        .Int32ToUint32 { RngToUint32(RngIn(g, r, n, 0)) }
        .Uint32ToInt32 | .Word64ToInt32 { RngToInt32(RngIn(g, r, n, 0)) }
        .Int32ToWord64 | .Uint32ToWord64 | .Index32ToWord64 | .BitToInt32 { RngIn(g, r, n, 0) }
        .IndexClamp { RngClamp(RngIn(g, r, n, 0), RngIn(g, r, n, 1)) }
        .CageMask { RngAnd(RngIn(g, r, n, 0), Interval.Const(Trunc[i64](imm)), bound) }
        .LoadField { RngLengthLoad(nd.locs, nd.rep, bound) }
        .StringLength { Interval.Of(0, RangeInt32Max) }
        _ { bound }
    }
}

// The exact interval of an add, subtract, multiply, negate or constant shift left, before wrapping.
RngExact(g: &helios_ir.Graph, r: []Interval, n: helios_ir.NodeId): Interval {
    a := RngIn(g, r, n, 0)
    return match g.Op(n) {
        .Int32Add | .Int32AddChecked | .Word64Add { a.Add(RngIn(g, r, n, 1)) }
        .Int32Sub | .Int32SubChecked | .Word64Sub { a.Sub(RngIn(g, r, n, 1)) }
        .Int32Mul | .Int32MulChecked | .Word64Mul { a.Mul(RngIn(g, r, n, 1)) }
        .Int32Neg | .Int32NegChecked { a.Neg() }
        .Int32Shl { RngShlBy(a, RngIn(g, r, n, 1), 31) }
        .Word64Shl { RngShlBy(a, RngIn(g, r, n, 1), 63) }
        _ { Interval.Full() }
    }
}

// `a` shifted left by a constant amount (masked by `mask`), exactly; every value for an amount that is not constant.
RngShlBy(a: Interval, s: Interval, mask: i64): Interval {
    if a.IsEmpty() || s.IsEmpty() {
        return Interval.Empty()
    }
    if !s.IsConst() {
        return Interval.Full()
    }
    k := s.lo & mask
    if k < 0 || k > 61 {
        // 2^62 and up overflow every non-zero operand's product bound or flip its sign.
        return Interval.Full()
    }
    return a.Mul(Interval.Const(i64(1) << k))
}

// A phi: the join of its operands (an unset operand is any value).
RngPhi(g: &helios_ir.Graph, r: []Interval, n: helios_ir.NodeId): Interval {
    var acc := Interval.Empty()
    for i in 0..g.InputCount(n) {
        acc = acc.Join(RngIn(g, r, n, i))
    }
    return acc
}

// Int32 division truncated toward zero (0 for a zero divisor, a for -2^31 / -1): the magnitude never grows, and a
// non-negative dividend over a non-negative divisor stays non-negative.
RngDiv(x: Interval, b: Interval): Interval {
    if x.IsEmpty() || b.IsEmpty() {
        return Interval.Empty()
    }
    // The op reads int32 operands, so its magnitudes fit an i64.
    a := x.WrapTo(Interval.Int32())
    if a.lo >= 0 && b.lo >= 0 {
        return Interval.Of(0, a.hi)
    }
    m := if -a.lo > a.hi { -a.lo } else { a.hi }
    return Interval.Of(-m, m)
}

// Int32 remainder with the dividend's sign (0 for a zero divisor): |result| < |b| and |result| <= |a|.
RngMod(x: Interval, y: Interval): Interval {
    if x.IsEmpty() || y.IsEmpty() {
        return Interval.Empty()
    }
    // The op reads int32 operands, so its magnitudes fit an i64.
    a := x.WrapTo(Interval.Int32())
    b := y.WrapTo(Interval.Int32())
    bm := if -b.lo > b.hi { -b.lo } else { b.hi }
    lim := if bm > 0 { bm - 1 } else { 0 }
    lo := if a.lo < 0 { (if a.lo > -lim { a.lo } else { -lim }) } else { 0 }
    hi := if a.hi > 0 { (if a.hi < lim { a.hi } else { lim }) } else { 0 }
    return Interval.Of(lo, hi)
}

// Bitwise and: with a non-negative operand the result lies in [0, that operand's bound].
RngAnd(a: Interval, b: Interval, bound: Interval): Interval {
    if a.IsEmpty() || b.IsEmpty() {
        return Interval.Empty()
    }
    if a.lo >= 0 && b.lo >= 0 {
        return Interval.Of(0, if a.hi < b.hi { a.hi } else { b.hi })
    }
    if a.lo >= 0 {
        return Interval.Of(0, a.hi)
    }
    if b.lo >= 0 {
        return Interval.Of(0, b.hi)
    }
    return bound
}

// Bitwise or (`is_or` true) or xor of non-negative operands: below the all-ones mask over the larger bound; an or is
// at least the larger lower bound.
RngOrXor(a: Interval, b: Interval, is_or: bool, bound: Interval): Interval {
    if a.IsEmpty() || b.IsEmpty() {
        return Interval.Empty()
    }
    if a.lo < 0 || b.lo < 0 {
        return bound
    }
    top := RangeOnes(if a.hi > b.hi { a.hi } else { b.hi })
    lo := if is_or { (if a.lo > b.lo { a.lo } else { b.lo }) } else { 0 }
    return Interval.Of(lo, top)
}

// Bitwise not of an int32: -x - 1, exact.
RngNot(x: Interval): Interval {
    if x.IsEmpty() {
        return x
    }
    a := x.WrapTo(Interval.Int32())
    return Interval.Of(-a.hi - 1, -a.lo - 1)
}

// Arithmetic shift right by b & 31: exact for a constant amount; otherwise toward zero from either side.
RngSar(a: Interval, s: Interval): Interval {
    if a.IsEmpty() || s.IsEmpty() {
        return Interval.Empty()
    }
    if s.IsConst() {
        k := s.lo & 31
        return Interval.Of(a.lo >> k, a.hi >> k)
    }
    lo := if a.lo < 0 { a.lo } else { 0 }
    hi := if a.hi >= 0 { a.hi } else { -1 }
    return Interval.Of(lo, hi)
}

// `>>>`: a's bits as a uint32 shifted right logically by b & 31.
RngShr32(a: Interval, s: Interval): Interval {
    if a.IsEmpty() || s.IsEmpty() {
        return Interval.Empty()
    }
    u := RngToUint32(a)
    if s.IsConst() {
        k := s.lo & 31
        return Interval.Of(u.lo >> k, u.hi >> k)
    }
    return Interval.Of(0, u.hi)
}

// A logical 64-bit shift right: exact on non-negative values for a constant amount.
RngShr64(a: Interval, s: Interval): Interval {
    if a.IsEmpty() || s.IsEmpty() {
        return Interval.Empty()
    }
    if a.lo < 0 {
        return Interval.Full()
    }
    if s.IsConst() {
        k := s.lo & 63
        return Interval.Of(a.lo >> k, a.hi >> k)
    }
    return Interval.Of(0, a.hi)
}

// An int32's bits as a uint32: the same values when non-negative, shifted by 2^32 when all negative.
RngToUint32(a: Interval): Interval {
    if a.IsEmpty() {
        return Interval.Empty()
    }
    if a.lo >= 0 {
        if a.hi <= RangeInt32Max {
            return a.Meet(Interval.Uint32())
        }
        return Interval.Uint32()
    }
    if a.hi < 0 && a.lo >= RangeInt32Min {
        return a.Add(Interval.Const(RangeUint32Max + 1))
    }
    return Interval.Uint32()
}

// A uint32's (or a word's low 32) bits as an int32: the same values below 2^31, shifted by 2^32 when all at or above.
RngToInt32(a: Interval): Interval {
    if a.IsEmpty() || a.Within(Interval.Int32()) {
        return a
    }
    if a.lo > RangeInt32Max && a.hi <= RangeUint32Max {
        return a.Sub(Interval.Const(RangeUint32Max + 1))
    }
    return Interval.Int32()
}

// `IndexClamp(a, b)`: a when a < b unsigned, else 0, so in [0, b - 1] or 0 when b is non-negative.
RngClamp(a: Interval, b: Interval): Interval {
    if a.IsEmpty() || b.IsEmpty() {
        return Interval.Empty()
    }
    if b.lo < 0 {
        return Interval.Full()
    }
    top := if b.hi > 0 { b.hi - 1 } else { 0 }
    if a.lo >= 0 && a.hi < top {
        return Interval.Of(0, a.hi)
    }
    return Interval.Of(0, top)
}

// A field load: a length when its location set is the lengths' or the buffer state's class (see the file comment).
// `Rep.Word64` loads from `BufferState()` (such as `OffBufferMeta` with bit 63 `FlagBufferResizable` or `OffTaLength`
// with `-1` `AutoLength`) keep the full representation bound (`NB-1`).
RngLengthLoad(locs: helios_ir.LocSet, rep: helios_ir.Rep, bound: Interval): Interval {
    if locs.bits == helios_ir.LocSet.Lengths().bits {
        return Interval.Uint32()
    }
    if locs.bits == helios_ir.LocSet.BufferState().bits {
        if rep == helios_ir.Rep.Word64 {
            return bound
        }
        return Interval.Of(0, bound.hi)
    }
    return bound
}

// `CmpCode` of an integer compare op, or none (float compares refine nothing: their false edge is not the negation).
RngCmpOf(op: helios_ir.Op): ?helios_ir.CmpCode {
    return match op {
        .Int32Lt { some(helios_ir.CmpCode.Lt) }
        .Int32Le { some(helios_ir.CmpCode.Le) }
        .Int32Eq | .Uint32Eq | .Word64Eq { some(helios_ir.CmpCode.Eq) }
        .Int32Ne { some(helios_ir.CmpCode.Ne) }
        .Uint32Lt | .Word64Lt { some(helios_ir.CmpCode.ULt) }
        .Uint32Le | .Word64Le { some(helios_ir.CmpCode.ULe) }
        _ { none }
    }
}

// The code of `x code y` negated (the false edge), as a fact on (x, y), or none when it has no `CmpCode`.
RngNegate(c: helios_ir.CmpCode): ?helios_ir.CmpCode {
    return match c {
        .Lt { some(helios_ir.CmpCode.Ge) }
        .Le { some(helios_ir.CmpCode.Gt) }
        .Gt { some(helios_ir.CmpCode.Le) }
        .Ge { some(helios_ir.CmpCode.Lt) }
        .Eq { some(helios_ir.CmpCode.Ne) }
        .Ne { some(helios_ir.CmpCode.Eq) }
        _ { none }
    }
}

// The code of `x code y` read as a fact on (y, x), or none.
RngSwap(c: helios_ir.CmpCode): ?helios_ir.CmpCode {
    return match c {
        .Lt { some(helios_ir.CmpCode.Gt) }
        .Le { some(helios_ir.CmpCode.Ge) }
        .Gt { some(helios_ir.CmpCode.Lt) }
        .Ge { some(helios_ir.CmpCode.Le) }
        .Eq { some(helios_ir.CmpCode.Eq) }
        .Ne { some(helios_ir.CmpCode.Ne) }
        _ { none }
    }
}

/// A comparison fact `x code y` on two nodes for branch-edge refinement.
export struct RangeFact {
    /// The left operand.
    export x: helios_ir.NodeId
    /// The right operand.
    export y: helios_ir.NodeId
    /// The comparison that holds.
    export code: helios_ir.CmpCode
}

/// The fact `x code y` that holds on entry to block `s` from the `Branch` of its one predecessor, as (x, y, code);
/// none when `s` has several predecessors, its predecessor does not end in a `Branch` on an integer compare (or the
/// `BitNot` of one), or both of the branch's edges reach `s`. A fact on (x, y) whose negation has no `CmpCode` (the
/// false edge of an unsigned compare) is given swapped: `y ULe x` for `!(x ULt y)`, `y ULt x` for `!(x ULe y)`.
export RangeEdgeFact(g: &helios_ir.Graph, s: helios_ir.BlockId): ?RangeFact {
    preds := g.Preds(s)
    if preds.Len() != 1 {
        return none
    }
    p := preds[0]
    if p == helios_ir.NoBlock || g.BlockAt(p).dead {
        return none
    }
    t := g.Terminator(p)
    if t == helios_ir.NoNode || g.Op(t) != helios_ir.Op.Branch || g.InputCount(t) != 1 {
        return none
    }
    succs := g.Succs(p)
    if succs.Len() != 2 || succs[0] == succs[1] || (succs[0] != s && succs[1] != s) {
        return none
    }
    var taken := succs[0] == s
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
    code := RngCmpOf(g.Op(cond)) else { return none }
    x := g.Input(cond, 0)
    y := g.Input(cond, 1)
    if taken {
        return some(RangeFact(x: x, y: y, code: code))
    }
    if neg := RngNegate(code) {
        return some(RangeFact(x: x, y: y, code: neg))
    }
    // !(x ULt y) is y ULe x; !(x ULe y) is y ULt x.
    swapped := if code == helios_ir.CmpCode.ULt { helios_ir.CmpCode.ULe } else { helios_ir.CmpCode.ULt }
    return some(RangeFact(x: y, y: x, code: swapped))
}

/// True when refinement node `n` (`Refine(a, b)` with code imm) states a fact that holds where it stands: it is
/// placed at a block whose entry fact (`RangeEdgeFact`) is `a code b`, or that fact read swapped. Any other `Refine`
/// (detached, moved, or written by hand) is only a copy of `a` to range analysis and to bounds-check elimination, so
/// a stale or forged refinement proves nothing.
export RangeRefineHolds(g: &helios_ir.Graph, n: helios_ir.NodeId): bool {
    if n == helios_ir.NoNode || int(n) >= g.NodeCount() || g.InputCount(n) != 2 {
        return false
    }
    nd := g.NodeAt(n)
    if nd.op != helios_ir.Op.Refine || nd.block == helios_ir.NoBlock || nd.block == helios_ir.DeadBlock || nd.imm > 7 {
        return false
    }
    fact := RangeEdgeFact(g, nd.block) else { return false }
    // INVARIANT RNG1: imm <= 7 was checked above, and CmpCode has the eight tags 0 to 7.
    code := Cast[helios_ir.CmpCode](Trunc[u8](nd.imm))
    a := g.Input(n, 0)
    b := g.Input(n, 1)
    if a == fact.x && b == fact.y && code == fact.code {
        return true
    }
    sw := RngSwap(fact.code) else { return false }
    return a == fact.y && b == fact.x && code == sw
}

// A refinement node: its operand met with what the fact says, when the fact holds where the node stands.
RngRefine(g: &helios_ir.Graph, r: []Interval, n: helios_ir.NodeId): Interval {
    a := RngIn(g, r, n, 0)
    if !RangeRefineHolds(g, n) {
        return a
    }
    b := RngIn(g, r, n, 1)
    if b.IsEmpty() {
        return Interval.Empty()
    }
    lo := Interval.Full().lo
    hi := Interval.Full().hi
    // INVARIANT RNG1: RangeRefineHolds checked imm <= 7.
    code := Cast[helios_ir.CmpCode](Trunc[u8](g.NodeAt(n).imm))
    return match code {
        .Lt { a.Meet(Interval.Of(lo, RngSat(b.hi, -1))) }
        .Le { a.Meet(Interval.Of(lo, b.hi)) }
        .Gt { a.Meet(Interval.Of(RngSat(b.lo, 1), hi)) }
        .Ge { a.Meet(Interval.Of(b.lo, hi)) }
        .Eq { a.Meet(b) }
        .Ne { RngNotEqual(a, b) }
        .ULt { RngBelowUnsigned(g, n, a, b, 1) }
        .ULe { RngBelowUnsigned(g, n, a, b, 0) }
    }
}

// `a != b`: a constant b trims an end of a.
RngNotEqual(a: Interval, b: Interval): Interval {
    if !b.IsConst() || a.IsEmpty() {
        return a
    }
    if a.lo == b.lo {
        return Interval.Of(RngSat(a.lo, 1), a.hi)
    }
    if a.hi == b.lo {
        return Interval.Of(a.lo, RngSat(a.hi, -1))
    }
    return a
}

// `a <u b` (`strict` 1) or `a <=u b` (0) with b non-negative: a's unsigned value is at most b.hi - strict, so a lies
// in [0, b.hi - strict] unless a is an int32 and that bound reaches 2^31 (a negative int32 is 2^31 or more unsigned).
RngBelowUnsigned(g: &helios_ir.Graph, n: helios_ir.NodeId, a: Interval, b: Interval, strict: i64): Interval {
    if b.lo < 0 {
        return a
    }
    top := b.hi - strict
    if g.RepOf(n) == helios_ir.Rep.Int32 && top > RangeInt32Max {
        return a
    }
    return a.Meet(Interval.Of(0, top))
}
