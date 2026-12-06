// Why: BigInt cell operations must handle all sign combinations, zero canonicalization, and limb-count limits without premature allocation.
// What: tests for Add, Subtract, Multiply, Divide, and Remainder against std.big and BigIntMaxLimbs boundary checks.
// How: verifies sign combinations and threshold crossings via PairAgrees, checks positive zero normalization, and confirms out-of-range operations leave CellCount unchanged.

import std.big
import std.math
import tuning

/// The operations under test, in order.
const OpCount: int = 5

/// Runs operation `op` (0 add, 1 subtract, 2 multiply, 3 divide, 4 remainder) on cells `x` and `y`.
RunOp(env: mut Env, op: int, x: u32, y: u32): BigIntError!u32 {
    return match op {
        0 { try Add(mut *env.h, env.a, x, y) }
        1 { try Subtract(mut *env.h, env.a, x, y) }
        2 { try Multiply(mut *env.h, env.a, x, y) }
        3 { try Divide(mut *env.h, env.a, x, y) }
        _ { try Remainder(mut *env.h, env.a, x, y) }
    }
}

/// std.big's value of operation `op` on `x` and `y` (y nonzero for 3 and 4).
Model(a: &Arena, op: int, x: &big.Int, y: &big.Int): OutOfMemory!big.Int from a {
    return match op {
        0 { try x.Add(a, y) }
        1 { try x.Sub(a, y) }
        2 { try x.Mul(a, y) }
        3 {
            (q: q, r: _) := try x.DivMod(a, y)
            q
        }
        _ {
            (q: _, r: r) := try x.DivMod(a, y)
            r
        }
    }
}

/// True when BigInt cell `idx` is normalized (BG1's check) and holds std.big's `want`.
CellIs(env: &Env, idx: u32, want: &big.Int): bool {
    cl := CellsOf(&*env.h)
    w := want.Words()
    n := cl.LimbCount(idx)
    if CheckBigIntCell(cl.c, cl.bt, idx) != VerifyOk || cl.IsNegative(idx) != (want.Sign() < 0) || n != Cast[u64](w.Len()) {
        return false
    }
    for i in 0..w.Len() {
        if cl.Limb(idx, n, Cast[u64](i)) != w[i] {
            return false
        }
    }
    return true
}

/// The outcome kind of an operation: 0 a cell, 1 BigIntTooBig, 2 BigIntDivideByZero, 3 OutOfMemory.
Kind(r: BigIntError!u32): int {
    match r {
        ok(_) {
            return 0
        }
        err(e) {
            match e {
                BigIntTooBig {
                    return 1
                }
                BigIntDivideByZero {
                    return 2
                }
                _ {
                    return 3
                }
            }
        }
    }
}

/// One operand pair of `nx` and `ny` limbs at every sign combination, through every operation.
PairAgrees(env: mut Env, rng: mut math.Rng, nx: int, ny: int): bool {
    var t := Arena.NewIn(env.a.Alloc()) else {
        return false
    }
    defer t.Free()
    xs := t.Slice[u64](nx) else {
        return false
    }
    ys := t.Slice[u64](ny) else {
        return false
    }
    Fill(rng, xs, true)
    Fill(rng, ys, true)
    for signs in 0..4 {
        xneg := (signs & 1) != 0 && nx > 0
        yneg := (signs & 2) != 0 && ny > 0
        x := NewBigInt(mut *env.h, xneg, xs[..]) else {
            return false
        }
        y := NewBigInt(mut *env.h, yneg, ys[..]) else {
            return false
        }
        bx := big.FromWords(xs[..], xneg)
        by := big.FromWords(ys[..], yneg)
        for op in 0..OpCount {
            if op >= 3 && ny == 0 {
                // BigInt::divide and ::remainder, step 1: a zero divisor is the RangeError's value.
                if Kind(RunOp(mut *env, op, x, y)) != 2 {
                    return false
                }
                continue
            }
            idx := RunOp(mut *env, op, x, y) else {
                return false
            }
            want := Model(&t, op, &bx, &by) else {
                return false
            }
            if !CellIs(&*env, idx, &want) {
                return false
            }
        }
    }
    return true
}

OpsBody(env: mut Env, ck: mut Checks) {
    var rng := math.Rng.New(0x6F70_735F_6269_3731)
    kt := tuning.BigIntKaratsubaLimbs
    tt := tuning.BigIntToom3Limbs
    bz := tuning.BigIntBurnikelZieglerLimbs
    sizes: [13]int = [0, 1, 2, kt - 1, kt, kt + 1, tt - 1, tt, tt + 1, bz - 1, bz, bz + 1, 2 * bz + 3]
    for nx in sizes {
        for ny in sizes {
            ck.That(PairAgrees(mut *env, mut rng, nx, ny))
        }
    }
    // Equal magnitudes: x - x and x + (-x) are zero, positive.
    ck.That(PairAgrees(mut *env, mut rng, 3, 3))
}

test "BI7: add, sub, mul, div and mod on cells at every sign combination, across every threshold" (sys: &System) {
    Assert(WithEnv(sys, OpsBody).AllHeld())
}

ZeroBody(env: mut Env, ck: mut Checks) {
    mag: [2]u64 = [9, 4]
    x := NewBigInt(mut *env.h, true, mag[0..2]) else {
        ck.That(false)
        return
    }
    y := NewBigInt(mut *env.h, false, mag[0..2]) else {
        ck.That(false)
        return
    }
    zero := big.FromWords(mag[0..0], false)
    // -x + x, -x % x and x - x are zero with a positive sign (BG1).
    for op in [0, 4] {
        idx := RunOp(mut *env, op, x, y) else {
            ck.That(false)
            return
        }
        ck.That(CellIs(&*env, idx, &zero))
    }
    d := Subtract(mut *env.h, env.a, y, y) else {
        ck.That(false)
        return
    }
    ck.That(CellIs(&*env, d, &zero))
}

test "BG1: zero results of add, sub and mod are positive" (sys: &System) {
    Assert(WithEnv(sys, ZeroBody).AllHeld())
}

test "BG2: a product is refused from its operands' lengths alone, at the limit and past it" (sys: &System) {
    max := tuning.BigIntMaxLimbs
    // nx + ny - 1 limbs at least: at the limit it may fit, one past it never does.
    Assert(!ProductTooBig(max, 1) && !ProductTooBig(max / 2, max / 2 + 1) && !ProductTooBig(max - 1, 1))
    Assert(ProductTooBig(max, 2) && ProductTooBig(max / 2 + 1, max / 2 + 1) && ProductTooBig(max + 1, 1))
    Assert(!ProductTooBig(max + 5, 0) && !ProductTooBig(0, max + 5))
}

/// The cells HV1's walk counts now, or 0 when it fails.
CellCount(env: &Env): u32 {
    r := WalkWithBigIntCheck(env) else {
        return 0
    }
    return if r.Ok() { r.cells } else { 0 }
}

/// The largest BigInt, 2^(64 * 2^24) - 1: 2^24 limbs, every bit set; its limbs are built in a frame freed at once.
MaxBigInt(env: mut Env): ?u32 {
    var t := Arena.NewIn(env.a.Alloc()) else {
        return none
    }
    defer t.Free()
    xs := t.Slice[u64](Cast[int](tuning.BigIntMaxLimbs)) else {
        return none
    }
    xs.Fill(0xFFFF_FFFF_FFFF_FFFF)
    x := NewBigInt(mut *env.h, false, xs[..]) else {
        return none
    }
    return some(x)
}

LimitOpsBody(env: mut Env, ck: mut Checks) {
    max := tuning.BigIntMaxLimbs
    x := MaxBigInt(mut *env) else {
        ck.That(false)
        return
    }
    small: [1]u64 = [1]
    one := NewBigInt(mut *env.h, false, small[0..1]) else {
        ck.That(false)
        return
    }
    minus_one := NewBigInt(mut *env.h, true, small[0..1]) else {
        ck.That(false)
        return
    }
    two_limbs: [2]u64 = [0, 1]
    big2 := NewBigInt(mut *env.h, false, two_limbs[0..2]) else {
        ck.That(false)
        return
    }
    before := CellCount(&*env)
    // Past the limit: x + 1, x - (-1) and -1 - x need 2^24 + 1 limbs, and x * 2^64 at least that many from the
    // operands' lengths. Each is BigIntTooBig, the RangeError's value, with nothing allocated.
    ck.That(Kind(Add(mut *env.h, env.a, x, one)) == 1)
    ck.That(Kind(Subtract(mut *env.h, env.a, x, minus_one)) == 1)
    ck.That(Kind(Subtract(mut *env.h, env.a, minus_one, x)) == 1)
    ck.That(Kind(Multiply(mut *env.h, env.a, x, big2)) == 1)
    ck.That(before != 0 && CellCount(&*env) == before)
    // At the limit: x / 1 has exactly 2^24 limbs (a quotient never passes the dividend's length), and x % 3 is 0
    // (2^64 is 1 mod 3), positive (a remainder never passes the divisor's length). One-limb divisors keep the scratch
    // to the operand and quotient copies.
    three_limb: [1]u64 = [3]
    three := NewBigInt(mut *env.h, false, three_limb[0..1]) else {
        ck.That(false)
        return
    }
    quot := Divide(mut *env.h, env.a, x, one) else {
        ck.That(false)
        return
    }
    rem := Remainder(mut *env.h, env.a, x, three) else {
        ck.That(false)
        return
    }
    cl := CellsOf(&*env.h)
    ck.That(cl.LimbCount(quot) == max && CheckBigIntCell(cl.c, cl.bt, quot) == VerifyOk && cl.Limb(quot, max, max - 1) == 0xFFFF_FFFF_FFFF_FFFF)
    ck.That(cl.LimbCount(rem) == 0 && !cl.IsNegative(rem) && cl.LimbCount(x) == max)
}

test "BG2: add, sub and mul past the 2^24-limb limit are refused before any allocation; div and mod at it" (sys: &System) {
    Assert(WithEnv(sys, LimitOpsBody).AllHeld())
}
