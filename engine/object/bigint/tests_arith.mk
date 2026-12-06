// Why: BigInt limb kernels, multiplications, and divisions must match an exact reference across every algorithm threshold.
// What: tests covering single-limb kernels, schoolbook/Karatsuba/Toom-3 multiplication, and Knuth D / Burnikel-Ziegler division.
// How: compares outputs against std.big and the schoolbook model using edge-biased limb patterns (0, 1, Max, top-bit transitions) on both sides of each tuning cutoff.

import std.big
import std.math
import tuning

const Max: u64 = 0xFFFF_FFFF_FFFF_FFFF

/// The limbs the generator favours: carries, borrows, a divisor's top bit, and the wide divide's edge.
const Edgy: [6]u64 = [0, 1, Max, Max - 1, 1 << 63, (1 << 63) - 1]

/// A random limb, an edge value one time in two.
Limb(rng: mut math.Rng): u64 {
    x := rng.U64()
    if (x & 1) == 0 {
        return Edgy[Cast[int](rng.Below(6))]
    }
    return rng.U64()
}

/// Fills `x` with random limbs and, when `top` is set, a nonzero top limb (a normalized magnitude).
Fill(rng: mut math.Rng, x: mut []u64, top: bool) {
    // One run in four is all one edge value, which keeps a carry or borrow running the whole length.
    run := rng.Below(4) == 0
    edge := Edgy[Cast[int](rng.Below(6))]
    for i in 0..x.Len() {
        x[i] = if run { edge } else { Limb(rng) }
    }
    if top && x.Len() > 0 && x[x.Len() - 1] == 0 {
        x[x.Len() - 1] = rng.U64() | 1
    }
}

/// True when `x` (any length, leading zeros allowed) equals std.big's `want`, a magnitude.
SameAs(x: []u64, want: &big.Int): bool {
    w := want.Words()
    n := NormLen(x)
    if n != w.Len() {
        return false
    }
    for i in 0..n {
        if x[i] != w[i] {
            return false
        }
    }
    return true
}

/// True when `x` and `y` are equal limb for limb.
SameLimbs(x: []u64, y: []u64): bool {
    if x.Len() != y.Len() {
        return false
    }
    for i in 0..x.Len() {
        if x[i] != y[i] {
            return false
        }
    }
    return true
}

test "kernels: carries, borrows and the one-limb products agree with std.big" (sys: &System) {
    a := Arena.New(sys.heap).Must()
    defer a.Free()
    var rng := math.Rng.New(0x6B65_726E_656C_7331)
    for round in 0..400 {
        n := 1 + Cast[int](rng.Below(40))
        m := 1 + Cast[int](rng.Below(Cast[u64](n)))
        x := a.Slice[u64](n).Must()
        y := a.Slice[u64](m).Must()
        Fill(mut rng, x, true)
        Fill(mut rng, y, true)
        k := Limb(mut rng)
        bx := big.FromWords(x[..], false)
        by := big.FromWords(y[..], false)
        kw: [1]u64 = [k]
        bk := big.FromWords(kw[..], false)
        r := a.Slice[u64](n + 1).Must()
        // AddMag with its carry out.
        r[n] = AddMag(mut r[0..n], x[..], y[..])
        Assert(SameAs(r[..], &bx.Add(&a, &by).Must()))
        // SubMag when x >= y, and its borrow when x < y.
        if Cmp(x[..], y[..]) >= 0 {
            Assert(SubMag(mut r[0..n], x[..], y[..]) == 0 && SameAs(r[0..n], &bx.Sub(&a, &by).Must()))
        }
        // mul_1, addmul_1 and submul_1.
        r[n] = Mul1(mut r[0..n], x[..], k)
        Assert(SameAs(r[..], &bx.Mul(&a, &bk).Must()))
        acc := a.Slice[u64](n + 1).Must()
        (mut acc[0..n]).CopyFrom(x[..])
        acc[n] = AddMul1(mut acc[0..n], x[..], k)
        Assert(SameAs(acc[..], &bx.Add(&a, &bx.Mul(&a, &bk).Must()).Must()))
        // x * (k + 1) - x * k == x, through submul_1 on the product above.
        b := SubMul1(mut acc[0..n], x[..], k)
        acc[n] = acc[n] -% b
        Assert(SameAs(acc[..], &bx))
        // divrem_1 by a nonzero limb.
        d := k | 1
        qx := a.Slice[u64](n).Must()
        qx.CopyFrom(x[..])
        rem := DivRem1(qx, d).Must()
        dw: [1]u64 = [d]
        remw: [1]u64 = [rem]
        qr := bx.DivMod(&a, &big.FromWords(dw[..], false)).Must()
        Assert(SameAs(qx[..], &qr.q) && SameAs(remw[..], &qr.r))
        // The shifts invert each other.
        s := Cast[int](rng.Below(64))
        sh := a.Slice[u64](n + 1).Must()
        sh[n] = ShlInto(mut sh[0..n], x[..], s)
        Assert(SameAs(sh[..], &bx.Shl(&a, s).Must()))
        ShrInPlace(sh, s)
        Assert(SameLimbs(sh[0..n], x[..]) && sh[n] == 0)
        _ = round
    }
    // divrem_1 by zero is the wide divide's error, never a panic.
    var z: [2]u64 = [5, 6]
    zr := DivRem1(mut z[0..2], 0) else { 7 }
    Assert(zr == 7)
}

/// Checks `Mul` and the schoolbook model against std.big on random n- and m-limb magnitudes.
MulAgrees(a: &Arena, rng: mut math.Rng, n: int, m: int): bool {
    x := a.Slice[u64](n) else {
        return false
    }
    y := a.Slice[u64](m) else {
        return false
    }
    Fill(rng, x, true)
    Fill(rng, y, true)
    r := a.Slice[u64](n + m) else {
        return false
    }
    s := a.Slice[u64](MulScratchLimbs(n, m)) else {
        return false
    }
    Mul(r, x[..], y[..], s)
    want := big.FromWords(x[..], false).Mul(a, &big.FromWords(y[..], false)) else {
        return false
    }
    if !SameAs(r[..], &want) {
        return false
    }
    if m == 0 || n == 0 {
        return true
    }
    model := a.Slice[u64](n + m) else {
        return false
    }
    if n >= m {
        Schoolbook(model, x[..], y[..])
    } else {
        Schoolbook(model, y[..], x[..])
    }
    return SameLimbs(r[..], model[..])
}

test "BI7: multiplication on both sides of the Karatsuba and Toom-3 thresholds and unbalanced" (sys: &System) {
    a := Arena.New(sys.heap) else {
        return false
    }
    defer a.Free()
    var rng := math.Rng.New(0x6D75_6C74_6970_6C79)
    kt := tuning.BigIntKaratsubaLimbs
    tt := tuning.BigIntToom3Limbs
    sizes: [12]int = [0, 1, 2, kt - 1, kt, kt + 1, 2 * kt + 1, tt - 1, tt, tt + 1, 2 * tt + 3, 3 * tt + 1]
    for n in sizes {
        for m in sizes {
            Assert(MulAgrees(&a, mut rng, n, m))
        }
    }
    // Unbalanced shapes: the pieces path, and Karatsuba where Toom-3's three pieces do not fit.
    Assert(MulAgrees(&a, mut rng, 1000, 300) && MulAgrees(&a, mut rng, 700, tt) && MulAgrees(&a, mut rng, 2 * tt - 1, tt))
}

/// Checks Karatsuba or Toom-3 called directly (whatever the thresholds) against the schoolbook model.
DirectAgrees(a: &Arena, rng: mut math.Rng, n: int, m: int, toom: bool): bool {
    x := a.Slice[u64](n) else {
        return false
    }
    y := a.Slice[u64](m) else {
        return false
    }
    Fill(rng, x, true)
    Fill(rng, y, true)
    r := a.Slice[u64](n + m) else {
        return false
    }
    // Called directly below the thresholds, the forms need the bound of the longer operand.
    s := a.Slice[u64](8 * n + 64) else {
        return false
    }
    if toom {
        Toom3(r, x[..], y[..], s)
    } else {
        Karatsuba(r, x[..], y[..], s)
    }
    model := a.Slice[u64](n + m) else {
        return false
    }
    Schoolbook(model, x[..], y[..])
    return SameLimbs(r[..], model[..])
}

test "BI7: Karatsuba and Toom-3 at small, odd and unbalanced sizes against the schoolbook model" (sys: &System) {
    a := Arena.New(sys.heap) else {
        return false
    }
    defer a.Free()
    var rng := math.Rng.New(0x7465_6E64_6972_6563)
    for n in 2..40 {
        // Karatsuba: ceil(n / 2) <= m <= n.
        for m in (n + 1) / 2..n + 1 {
            Assert(DirectAgrees(&a, mut rng, n, m, false))
        }
        // Toom-3: 2 * ceil(n / 3) < m <= n.
        for m in 2 * ((n + 2) / 3) + 1..n + 1 {
            Assert(DirectAgrees(&a, mut rng, n, m, true))
        }
    }
}

/// Checks DivMod against std.big's truncated DivMod, and q * b + r == a with r < b, on an n-limb dividend and an
/// m-limb normalized divisor.
DivAgrees(a: &Arena, rng: mut math.Rng, n: int, m: int): bool {
    x := a.Slice[u64](n) else {
        return false
    }
    y := a.Slice[u64](m) else {
        return false
    }
    Fill(rng, x, true)
    Fill(rng, y, true)
    return DivAgreesOn(a, x[..], y[..])
}

DivAgreesOn(a: &Arena, x: []u64, y: []u64): bool {
    n := x.Len()
    m := y.Len()
    q := a.Slice[u64](n - m + 1) else {
        return false
    }
    r := a.Slice[u64](m) else {
        return false
    }
    s := a.Slice[u64](DivScratchLimbs(n, m)) else {
        return false
    }
    DivMod(q, r, x, y, s)
    qr := big.FromWords(x, false).DivMod(a, &big.FromWords(y, false)) else {
        return false
    }
    return SameAs(q[..], &qr.q) && SameAs(r[..], &qr.r) && Cmp(r[..], y) < 0
}

test "BI7: division on both sides of the Burnikel-Ziegler threshold, with Knuth's corrections reached" (sys: &System) {
    a := Arena.New(sys.heap).Must()
    defer a.Free()
    var rng := math.Rng.New(0x6469_7669_6465_7273)
    bz := tuning.BigIntBurnikelZieglerLimbs
    for m in [1, 2, 3, 17, bz - 1, bz, bz + 1, 2 * bz + 7] {
        for extra in [0, 1, 5, m / 2 + 1, m + 3, 2 * m + 1] {
            Assert(DivAgrees(&a, mut rng, m + extra, m))
        }
    }
    // q-hat at its largest: the dividend's top limbs equal the divisor's, so the wide divide is skipped; and a
    // divisor whose second limb makes the refinement and the add-back run.
    var u: [6]u64 = [Max, Max, 0, Max, Max, 1 << 63]
    var v: [3]u64 = [Max, Max, 1 << 63]
    Assert(DivAgreesOn(&a, u[0..6], v[0..3]))
    var u2: [5]u64 = [0, 0, 0, 0, (1 << 63) - 1]
    var v2: [3]u64 = [1, Max, 1 << 63]
    Assert(DivAgreesOn(&a, u2[0..5], v2[0..3]))
    for _ in 0..300 {
        m := 2 + Cast[int](rng.Below(3))
        Assert(DivAgrees(&a, mut rng, m + Cast[int](rng.Below(30)), m))
    }
}

test "BI7: Burnikel-Ziegler agrees with Knuth's algorithm D on the same shifted dividend" (sys: &System) {
    a := Arena.New(sys.heap).Must()
    defer a.Free()
    var rng := math.Rng.New(0x627A_6B6E_7574_6831)
    n := tuning.BigIntBurnikelZieglerLimbs + 9
    // Shape 0 is any dividend; 1 has v at its top, so the top step takes a quotient limb; 2 has v - 1 there, so the
    // top half's recursive call over v's top part takes one and the correction folds it in.
    for round in 0..9 {
        m := if round % 3 == 0 { n / 2 } else if round % 3 == 1 { n - 1 } else { n }
        shape := round / 3
        v := a.Slice[u64](n).Must()
        Fill(mut rng, v, true)
        v[n - 1] = v[n - 1] | (1 << 63)
        v[0] = v[0] | 1
        u1 := a.Slice[u64](n + m).Must()
        Fill(mut rng, u1, false)
        if shape > 0 {
            (mut u1[m..m + n]).CopyFrom(v[..])
        }
        if shape == 2 {
            _ = SubLimb(mut u1[m..m + n], 1)
        }
        u2 := a.Slice[u64](n + m).Must()
        u2.CopyFrom(u1[..])
        q1 := a.Slice[u64](m).Must()
        q2 := a.Slice[u64](m).Must()
        s := a.Slice[u64](DivScratchLimbs(n + m, n)).Must()
        t1 := DivRecursive(q1, u1, v[..], s)
        t2 := DivBasecase(q2, u2, v[..])
        Assert(t1 == t2 && SameLimbs(q1[..], q2[..]) && SameLimbs(u1[..], u2[..]))
    }
}
