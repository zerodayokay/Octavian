// Why: BigInt cell operations must enforce size limits, preserve sign rules, and avoid holding raw cell pointers across allocation.
// What: Add, Subtract, Multiply, ProductTooBig, Divide, and Remainder.
// How: checks BigIntMaxLimbs before allocating, copies operand limbs into a caller Arena scratch buffer, runs kernels/Mul/DivMod, and allocates the normalized result cell via NewBigInt last.

import elements
import tuning

// The BigInt operations on cells (ECMA-262 6.1.6.2), on sign and magnitude. Each reads its
// operands' sizes first and refuses a result past BG2's limit before it allocates (BG2); copies the operands' limbs
// into a frame of the caller's `scratch` arena (limbs_io.mk); computes the result there with the kernels; and makes
// the result cell last, through `NewBigInt`, at its exact normalized size. Rooting: the operands are cage
// indexes the caller keeps in rooted cells; nothing here reads them after the allocation, so no raw word is live
// across it.

/// A refused span of an operand (HV4: a corrupted cell) ends the operation as a lack of memory would.
LoadOperand(cl: &Cells, idx: u32, n: u64, out: mut []u64): OutOfMemory!void {
    if !cl.LoadLimbs(idx, n, out) {
        fail OutOfMemory
    }
}

/// The magnitude of zero.
const NoLimbs: [0]u64 = []

/// The larger of two lengths.
MaxLen(a: u64, b: u64): u64 {
    return if a < b { b } else { a }
}

// ECMA-262 6.1.6.2.7 BigInt::add (sec-numeric-types-bigint-add)
/// `x + y`. The result has at most max(len x, len y) + 1 limbs; the limit is checked on its exact length.
export Add(h: mut elements.ObjectHeap, scratch: &Arena, x: u32, y: u32): BigIntError!u32 {
    // 1. Return ℤ(ℝ(x) + ℝ(y)).
    return try AddSigned(h, scratch, x, y, false)
}

// ECMA-262 6.1.6.2.8 BigInt::subtract (sec-numeric-types-bigint-subtract)
/// `x - y`, as `x + (-y)` on sign and magnitude.
export Subtract(h: mut elements.ObjectHeap, scratch: &Arena, x: u32, y: u32): BigIntError!u32 {
    // 1. Return ℤ(ℝ(x) - ℝ(y)).
    return try AddSigned(h, scratch, x, y, true)
}

/// `x + y`, or `x - y` when `flip`: equal signs add the magnitudes, unequal ones subtract the smaller from the larger,
/// which gives the sign.
AddSigned(h: mut elements.ObjectHeap, scratch: &Arena, x: u32, y: u32, flip: bool): BigIntError!u32 {
    cl := CellsOf(&*h)
    nx := cl.LimbCount(x)
    ny := cl.LimbCount(y)
    xneg := cl.IsNegative(x)
    yneg := cl.IsNegative(y) != flip
    var f := Arena.NewIn(scratch.Alloc()) else {
        fail OutOfMemory
    }
    defer f.Free()
    lx := Cast[int](nx)
    ly := Cast[int](ny)
    buf := try f.Slice[u64](lx + ly + Cast[int](MaxLen(nx, ny)) + 1)
    (left: xs, right: s1) := buf.SplitAt(lx)
    (left: ys, right: r) := s1.SplitAt(ly)
    try LoadOperand(&cl, x, nx, xs)
    try LoadOperand(&cl, y, ny, ys)
    // The longer magnitude first, as the kernels take it.
    xl := xs[..]
    yl := ys[..]
    a := if lx >= ly { xl } else { yl }
    b := if lx >= ly { yl } else { xl }
    var neg := xneg
    if xneg == yneg {
        r[a.Len()] = AddMag(mut r[0..a.Len()], a, b)
    } else {
        // |x| - |y| or |y| - |x|: the larger magnitude's sign wins, and zero is positive (NewBigInt).
        neg = if Cmp(xl, yl) >= 0 { xneg } else { yneg }
        _ = AbsDiff(r, xl, yl)
    }
    return try NewBigInt(h, neg, r[..])
}

// ECMA-262 6.1.6.2.4 BigInt::multiply (sec-numeric-types-bigint-multiply)
/// `x * y`. A product of nonzero operands has at least len x + len y - 1 limbs, so past the limit it is refused before
/// any work; otherwise the limit is checked on its exact length.
export Multiply(h: mut elements.ObjectHeap, scratch: &Arena, x: u32, y: u32): BigIntError!u32 {
    cl := CellsOf(&*h)
    nx := cl.LimbCount(x)
    ny := cl.LimbCount(y)
    neg := cl.IsNegative(x) != cl.IsNegative(y)
    if ProductTooBig(nx, ny) {
        fail BigIntTooBig
    }
    var f := Arena.NewIn(scratch.Alloc()) else {
        fail OutOfMemory
    }
    defer f.Free()
    lx := Cast[int](nx)
    ly := Cast[int](ny)
    buf := try f.Slice[u64](2 * (lx + ly) + MulScratchLimbs(lx, ly))
    (left: xs, right: s1) := buf.SplitAt(lx)
    (left: ys, right: s2) := s1.SplitAt(ly)
    (left: r, right: rest) := s2.SplitAt(lx + ly)
    try LoadOperand(&cl, x, nx, xs)
    try LoadOperand(&cl, y, ny, ys)
    // 1. Return x × y.
    Mul(r, xs[..], ys[..], rest)
    return try NewBigInt(h, neg, r[..])
}

/// BG2's refusal of a product from its operands' lengths alone: nonzero operands of nx and ny limbs have a product of
/// at least nx + ny - 1 limbs (u64 arithmetic on zero-extended counts, CS20).
export ProductTooBig(nx: u64, ny: u64): bool {
    return nx != 0 && ny != 0 && nx +% ny -% 1 > tuning.BigIntMaxLimbs
}

// ECMA-262 6.1.6.2.5 BigInt::divide (sec-numeric-types-bigint-divide)
/// `x / y`, truncated toward zero. The quotient has at most len x limbs, so it never passes the limit.
export Divide(h: mut elements.ObjectHeap, scratch: &Arena, x: u32, y: u32): BigIntError!u32 {
    // 1. If y is 0ℤ, throw a RangeError exception (DivideCells' BigIntDivideByZero).
    // 2. Let quotient be ℝ(x) / ℝ(y).
    // 3. Return ℤ(truncate(quotient)).
    return try DivideCells(h, scratch, x, y, false)
}

// ECMA-262 6.1.6.2.6 BigInt::remainder (sec-numeric-types-bigint-remainder)
/// `n % d`, with the dividend's sign. The remainder has at most len d limbs.
export Remainder(h: mut elements.ObjectHeap, scratch: &Arena, n: u32, d: u32): BigIntError!u32 {
    // 1. If d is 0ℤ, throw a RangeError exception (DivideCells' BigIntDivideByZero).
    // 2. If n is 0ℤ, return 0ℤ: a zero dividend has a zero remainder below.
    // 3. Let quotient be ℝ(n) / ℝ(d).
    // 4. Let q be ℤ(truncate(quotient)).
    // 5. Return n - (d × q): the truncated division's remainder, with n's sign.
    return try DivideCells(h, scratch, n, d, true)
}

/// The truncated division of `x` by `y`: the quotient, with the sign of the product of the signs, or (`rem`) the
/// remainder, with `x`'s sign.
DivideCells(h: mut elements.ObjectHeap, scratch: &Arena, x: u32, y: u32, rem: bool): BigIntError!u32 {
    cl := CellsOf(&*h)
    nx := cl.LimbCount(x)
    ny := cl.LimbCount(y)
    xneg := cl.IsNegative(x)
    neg := if rem { xneg } else { xneg != cl.IsNegative(y) }
    if ny == 0 {
        fail BigIntDivideByZero
    }
    var f := Arena.NewIn(scratch.Alloc()) else {
        fail OutOfMemory
    }
    defer f.Free()
    lx := Cast[int](nx)
    ly := Cast[int](ny)
    if lx < ly {
        // |x| < |y|: the quotient is 0 and the remainder is x.
        if !rem {
            return try NewBigInt(h, false, NoLimbs[..])
        }
        xs := try f.Slice[u64](lx)
        try LoadOperand(&cl, x, nx, xs)
        return try NewBigInt(h, neg, xs[..])
    }
    lq := lx - ly + 1
    buf := try f.Slice[u64](lx + ly + lq + ly + DivScratchLimbs(lx, ly))
    (left: xs, right: s1) := buf.SplitAt(lx)
    (left: ys, right: s2) := s1.SplitAt(ly)
    (left: q, right: s3) := s2.SplitAt(lq)
    (left: r, right: rest) := s3.SplitAt(ly)
    try LoadOperand(&cl, x, nx, xs)
    try LoadOperand(&cl, y, ny, ys)
    DivMod(q, r, xs[..], ys[..], rest)
    return try NewBigInt(h, neg, if rem { r[..] } else { q[..] })
}
