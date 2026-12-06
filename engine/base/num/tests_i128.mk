// Why: Verifies `I128` boundary arithmetic, error returns, and exact agreement with `std.big.Int`.
// What: Reference conversion helpers (`I128ToBig`, `BigToI128Opt`) and unit, boundary-matrix, and PRNG property tests for `I128`.
// How: Tests all pairwise combinations of edge values (`0`, `+/-1`, `+/-2^63`, `+/-2^64`, `I128Min`, `I128Max`) plus pseudorandom draws against `std.big.Int`.

import std.big

// Converts an I128 into an exact std.big.Int in arena a.
I128ToBig(a: &Arena, x: I128): OutOfMemory!big.Int from a {
    if x.hi == 0 && x.lo == 0 {
        return try big.FromI64(a, 0)
    }
    mag := ToSignMag(x)
    var words: [2]u64 = [mag.lo, mag.hi]
    tmp := big.FromWords(words[..], mag.neg)
    return try tmp.Clone(a)
}

// Converts a std.big.Int to I128, returning none if outside [-2^127, 2^127 - 1].
BigToI128Opt(x: &big.Int): ?I128 {
    w := x.Words()
    if w.Len() == 0 {
        return some(I128Zero)
    }
    if w.Len() > 2 {
        return none
    }
    lo := w[0]
    hi := if w.Len() == 2 { w[1] } else { 0 }
    val := FromSignMag(x.Sign() < 0, hi, lo) else { return none }
    return some(val)
}

// Computes exact floor division (q = floor(a / b), r = a - q * b) in std.big.Int.
BigDivFloor(a: &Arena, x: &big.Int, y: &big.Int): OutOfMemory!(q: big.Int, r: big.Int) from a {
    tr := try x.DivMod(a, y)
    if tr.r.Sign() != 0 && (tr.r.Sign() < 0) != (y.Sign() < 0) {
        one := try big.FromI64(a, 1)
        qf := try tr.q.Sub(a, &one)
        rf := try tr.r.Add(a, y)
        return (q: qf, r: rf)
    }
    return tr
}

// Formats x using its Format impl into a str in arena a.
FormatI128Str(a: &Arena, x: I128): OutOfMemory!str from a {
    var t := Text.New(a)
    var w := t.Writer()
    Print(mut w, "{x}", (x)) else { return "" }
    return t.Done()
}

// Checks all binary I128 x I128 operations against std.big.Int, returning false on any mismatch.
CheckPairAgainstBig(a: &Arena, x: I128, y: I128): OutOfMemory!bool {
    bx := try I128ToBig(a, x)
    by := try I128ToBig(a, y)

    // Compare, Eq, Ord
    if x.Cmp(y) != bx.Cmp(&by) || x.Eq(&y) != bx.Eq(&by) || x.Less(&y) != bx.Less(&by) {
        return false
    }
    if (x.Cmp(y) <= 0) != (bx.Cmp(&by) <= 0) || (x.Cmp(y) > 0) != (bx.Cmp(&by) > 0) || (x.Cmp(y) >= 0) != (bx.Cmp(&by) >= 0) {
        return false
    }

    // Add
    b_add := try bx.Add(a, &by)
    if exp := BigToI128Opt(&b_add) {
        v := x.Add(y) else { return false }
        if !v.Eq(&exp) {
            return false
        }
    } else {
        match x.Add(y) {
            ok(_) { return false }
            err(e) { match e { I128Overflow {} } }
        }
    }

    // Sub
    b_sub := try bx.Sub(a, &by)
    if exp := BigToI128Opt(&b_sub) {
        v := x.Sub(y) else { return false }
        if !v.Eq(&exp) {
            return false
        }
    } else {
        match x.Sub(y) {
            ok(_) { return false }
            err(e) { match e { I128Overflow {} } }
        }
    }

    // Mul
    b_mul := try bx.Mul(a, &by)
    if exp := BigToI128Opt(&b_mul) {
        v := x.Mul(y) else { return false }
        if !v.Eq(&exp) {
            return false
        }
    } else {
        match x.Mul(y) {
            ok(_) { return false }
            err(e) { match e { I128Overflow {} } }
        }
    }

    // DivRem, Div, Rem, DivRemFloor, DivFloor, ModFloor
    if y.IsZero() {
        match x.DivRem(y) {
            ok(_) { return false }
            err(e) {
                match e {
                    I128DivByZero {}
                    I128Overflow { return false }
                }
            }
        }
        match x.Div(y) {
            ok(_) { return false }
            err(e) {
                match e {
                    I128DivByZero {}
                    I128Overflow { return false }
                }
            }
        }
        match x.Rem(y) {
            ok(_) { return false }
            err(e) { match e { I128DivByZero {} } }
        }
        match x.DivRemFloor(y) {
            ok(_) { return false }
            err(e) {
                match e {
                    I128DivByZero {}
                    I128Overflow { return false }
                }
            }
        }
        match x.DivFloor(y) {
            ok(_) { return false }
            err(e) {
                match e {
                    I128DivByZero {}
                    I128Overflow { return false }
                }
            }
        }
        match x.ModFloor(y) {
            ok(_) { return false }
            err(e) { match e { I128DivByZero {} } }
        }
        return true
    }

    btr := try bx.DivMod(a, &by)
    exp_r := BigToI128Opt(&btr.r) else { return false }
    got_r := x.Rem(y) else { return false }
    if !got_r.Eq(&exp_r) {
        return false
    }
    if exp_q := BigToI128Opt(&btr.q) {
        g := x.DivRem(y) else { return false }
        gq := x.Div(y) else { return false }
        if !g.q.Eq(&exp_q) || !g.r.Eq(&exp_r) || !gq.Eq(&exp_q) {
            return false
        }
        // Identity: x == q * y + r
        prod := g.q.Mul(y) else { return false }
        rebuilt := prod.Add(g.r) else { return false }
        if !rebuilt.Eq(&x) {
            return false
        }
    } else {
        match x.DivRem(y) {
            ok(_) { return false }
            err(e) {
                match e {
                    I128Overflow {}
                    I128DivByZero { return false }
                }
            }
        }
        match x.Div(y) {
            ok(_) { return false }
            err(e) {
                match e {
                    I128Overflow {}
                    I128DivByZero { return false }
                }
            }
        }
    }

    bfl := try BigDivFloor(a, &bx, &by)
    exp_fr := BigToI128Opt(&bfl.r) else { return false }
    got_fr := x.ModFloor(y) else { return false }
    if !got_fr.Eq(&exp_fr) {
        return false
    }
    if exp_fq := BigToI128Opt(&bfl.q) {
        gf := x.DivRemFloor(y) else { return false }
        gfq := x.DivFloor(y) else { return false }
        if !gf.q.Eq(&exp_fq) || !gf.r.Eq(&exp_fr) || !gfq.Eq(&exp_fq) {
            return false
        }
        if !gf.r.IsZero() && gf.r.IsNeg() != y.IsNeg() {
            return false
        }
        rebuilt := try (try bfl.q.Mul(a, &by)).Add(a, &bfl.r)
        if !rebuilt.Eq(&bx) {
            return false
        }
        match gf.q.Mul(y) {
            ok(prod) {
                sum := prod.Add(gf.r) else { return false }
                if !sum.Eq(&x) {
                    return false
                }
            }
            err(_) {}
        }
    } else {
        match x.DivRemFloor(y) {
            ok(_) { return false }
            err(e) {
                match e {
                    I128Overflow {}
                    I128DivByZero { return false }
                }
            }
        }
        match x.DivFloor(y) {
            ok(_) { return false }
            err(e) {
                match e {
                    I128Overflow {}
                    I128DivByZero { return false }
                }
            }
        }
    }

    return true
}

// Checks unary and I64/U64 I128 operations against std.big.Int, returning false on any mismatch.
CheckUnaryAndSmallAgainstBig(a: &Arena, x: I128, s: i64, u: u64): OutOfMemory!bool {
    bx := try I128ToBig(a, x)

    if x.Sign() != bx.Sign() || x.IsZero() != (bx.Sign() == 0) || x.IsNeg() != (bx.Sign() < 0) || x.IsPos() != (bx.Sign() > 0) {
        return false
    }

    // Format vs big.Int.Text(10)
    fmt_str := try FormatI128Str(a, x)
    big_str := try bx.Text(a, 10)
    if fmt_str != big_str {
        return false
    }

    // ToI64
    if opt_i := bx.ToI64() {
        got_i := x.ToI64() else { return false }
        if got_i != opt_i {
            return false
        }
    } else {
        match x.ToI64() {
            ok(_) { return false }
            err(e) { match e { I128Overflow {} } }
        }
    }

    // ToU64
    if x.hi == 0 {
        got_u := x.ToU64() else { return false }
        if got_u != x.lo {
            return false
        }
    } else {
        match x.ToU64() {
            ok(_) { return false }
            err(e) { match e { I128Overflow {} } }
        }
    }

    // Neg
    b_neg := try bx.Neg(a)
    if exp := BigToI128Opt(&b_neg) {
        v := x.Neg() else { return false }
        if !v.Eq(&exp) {
            return false
        }
    } else {
        match x.Neg() {
            ok(_) { return false }
            err(e) { match e { I128Overflow {} } }
        }
    }

    // Abs
    b_abs := if bx.Sign() < 0 { try bx.Neg(a) } else { try bx.Clone(a) }
    if exp := BigToI128Opt(&b_abs) {
        v := x.Abs() else { return false }
        if !v.Eq(&exp) {
            return false
        }
    } else {
        match x.Abs() {
            ok(_) { return false }
            err(e) { match e { I128Overflow {} } }
        }
    }

    // AddI64, SubI64, MulI64
    bs := try big.FromI64(a, s)
    b_add := try bx.Add(a, &bs)
    if exp := BigToI128Opt(&b_add) {
        v := x.AddI64(s) else { return false }
        if !v.Eq(&exp) {
            return false
        }
    } else {
        match x.AddI64(s) {
            ok(_) { return false }
            err(e) { match e { I128Overflow {} } }
        }
    }

    b_sub := try bx.Sub(a, &bs)
    if exp := BigToI128Opt(&b_sub) {
        v := x.SubI64(s) else { return false }
        if !v.Eq(&exp) {
            return false
        }
    } else {
        match x.SubI64(s) {
            ok(_) { return false }
            err(e) { match e { I128Overflow {} } }
        }
    }

    b_mul := try bx.Mul(a, &bs)
    if exp := BigToI128Opt(&b_mul) {
        v := x.MulI64(s) else { return false }
        if !v.Eq(&exp) {
            return false
        }
    } else {
        match x.MulI64(s) {
            ok(_) { return false }
            err(e) { match e { I128Overflow {} } }
        }
    }

    // MulU64
    var u_words: [1]u64 = [u]
    bu := big.FromWords(u_words[..], false)
    b_mulu := try bx.Mul(a, &bu)
    if exp := BigToI128Opt(&b_mulu) {
        v := x.MulU64(u) else { return false }
        if !v.Eq(&exp) {
            return false
        }
    } else {
        match x.MulU64(u) {
            ok(_) { return false }
            err(e) { match e { I128Overflow {} } }
        }
    }

    // DivRemI64, DivI64, RemI64, DivRemFloorI64, DivFloorI64, ModFloorI64
    if s == 0 {
        match x.DivRemI64(0) {
            ok(_) { return false }
            err(e) {
                match e {
                    I128DivByZero {}
                    I128Overflow { return false }
                }
            }
        }
        match x.DivI64(0) {
            ok(_) { return false }
            err(e) {
                match e {
                    I128DivByZero {}
                    I128Overflow { return false }
                }
            }
        }
        match x.RemI64(0) {
            ok(_) { return false }
            err(e) { match e { I128DivByZero {} } }
        }
        match x.DivRemFloorI64(0) {
            ok(_) { return false }
            err(e) {
                match e {
                    I128DivByZero {}
                    I128Overflow { return false }
                }
            }
        }
        match x.DivFloorI64(0) {
            ok(_) { return false }
            err(e) {
                match e {
                    I128DivByZero {}
                    I128Overflow { return false }
                }
            }
        }
        match x.ModFloorI64(0) {
            ok(_) { return false }
            err(e) { match e { I128DivByZero {} } }
        }
        return true
    }

    btr := try bx.DivMod(a, &bs)
    exp_r := btr.r.ToI64() else { return false }
    got_r := x.RemI64(s) else { return false }
    if got_r != exp_r {
        return false
    }
    if exp_q := BigToI128Opt(&btr.q) {
        g := x.DivRemI64(s) else { return false }
        gq := x.DivI64(s) else { return false }
        if !g.q.Eq(&exp_q) || g.r != exp_r || !gq.Eq(&exp_q) {
            return false
        }
    } else {
        match x.DivRemI64(s) {
            ok(_) { return false }
            err(e) {
                match e {
                    I128Overflow {}
                    I128DivByZero { return false }
                }
            }
        }
        match x.DivI64(s) {
            ok(_) { return false }
            err(e) {
                match e {
                    I128Overflow {}
                    I128DivByZero { return false }
                }
            }
        }
    }

    bfl := try BigDivFloor(a, &bx, &bs)
    exp_fr := bfl.r.ToI64() else { return false }
    got_fr := x.ModFloorI64(s) else { return false }
    if got_fr != exp_fr {
        return false
    }
    if exp_fq := BigToI128Opt(&bfl.q) {
        gf := x.DivRemFloorI64(s) else { return false }
        gfq := x.DivFloorI64(s) else { return false }
        if !gf.q.Eq(&exp_fq) || gf.r != exp_fr || !gfq.Eq(&exp_fq) {
            return false
        }
    } else {
        match x.DivRemFloorI64(s) {
            ok(_) { return false }
            err(e) {
                match e {
                    I128Overflow {}
                    I128DivByZero { return false }
                }
            }
        }
        match x.DivFloorI64(s) {
            ok(_) { return false }
            err(e) {
                match e {
                    I128Overflow {}
                    I128DivByZero { return false }
                }
            }
        }
    }

    return true
}

// Runs one boundary row against all small operands and all pair operands in a fresh sub-arena.
RunBoundaryRow(a: &Arena, x: I128, vals: []I128, small_i64s: []i64): OutOfMemory!bool {
    var sub := try a.Sub()
    defer sub.Free()
    for j in 0..small_i64s.Len() {
        if !(try CheckUnaryAndSmallAgainstBig(&sub, x, small_i64s[j], Trunc[u64](small_i64s[j]))) {
            return false
        }
    }
    for k in 0..vals.Len() {
        if !(try CheckPairAgainstBig(&sub, x, vals[k])) {
            return false
        }
    }
    return true
}

// Runs one PRNG iteration in a fresh sub-arena.
RunPrngStep(a: &Arena, x: I128, y: I128, s: i64, u: u64): OutOfMemory!bool {
    var sub := try a.Sub()
    defer sub.Free()
    if !(try CheckPairAgainstBig(&sub, x, y)) {
        return false
    }
    return try CheckUnaryAndSmallAgainstBig(&sub, x, s, u)
}

test "I128 exact boundaries, overflow, and divide-by-zero errors (G1, BI9)" (sys: &System) {
    a := sys.arena

    // Constants & decimal formatting
    Assert(I128Zero.Eq(&I128.FromI64(0)))
    Assert(I128One.Eq(&I128.FromI64(1)))
    Assert(I128NegOne.Eq(&I128.FromI64(-1)))
    Assert(try FormatI128Str(a, I128Zero) == "0")
    Assert(try FormatI128Str(a, I128One) == "1")
    Assert(try FormatI128Str(a, I128NegOne) == "-1")
    Assert(try FormatI128Str(a, I128Max) == "170141183460469231731687303715884105727")
    Assert(try FormatI128Str(a, I128Min) == "-170141183460469231731687303715884105728")

    // Hash + Eq consistency via Map
    var m := Map[I128, int].New(a)
    try m.Set(I128Max, 42)
    try m.Set(I128Min, -7)
    Assert(*m.Get(&I128.FromWords(I64Max, MaxU64)).Must() == 42)
    Assert(*m.Get(&I128.FromWords(I64Min, 0)).Must() == -7)
    Assert(m.Get(&I128Zero).IsNone())

    // Exact boundary arithmetic & zero-panic overflow checks
    match I128Min.Neg() {
        ok(_) { Assert(false) }
        err(e) { match e { I128Overflow {} } }
    }
    match I128Min.Abs() {
        ok(_) { Assert(false) }
        err(e) { match e { I128Overflow {} } }
    }
    Assert(I128Max.Neg().Must().Eq(&I128Min.Add(I128One).Must()))
    Assert(I128Min.Add(I128One).Must().Neg().Must().Eq(&I128Max))

    match I128Max.Add(I128One) {
        ok(_) { Assert(false) }
        err(e) { match e { I128Overflow {} } }
    }
    match I128Min.Add(I128NegOne) {
        ok(_) { Assert(false) }
        err(e) { match e { I128Overflow {} } }
    }
    match I128Max.Add(I128Max) {
        ok(_) { Assert(false) }
        err(e) { match e { I128Overflow {} } }
    }
    match I128Min.Add(I128Min) {
        ok(_) { Assert(false) }
        err(e) { match e { I128Overflow {} } }
    }
    Assert(I128Max.Add(I128Min).Must().Eq(&I128NegOne))

    match I128Min.Sub(I128One) {
        ok(_) { Assert(false) }
        err(e) { match e { I128Overflow {} } }
    }
    match I128Max.Sub(I128NegOne) {
        ok(_) { Assert(false) }
        err(e) { match e { I128Overflow {} } }
    }
    match I128Zero.Sub(I128Min) {
        ok(_) { Assert(false) }
        err(e) { match e { I128Overflow {} } }
    }
    Assert(I128NegOne.Sub(I128Min).Must().Eq(&I128Max))
    Assert(I128Min.Sub(I128Min).Must().Eq(&I128Zero))

    // Add/Sub carry/borrow across 64-bit word boundary and opposite-sign i64 extremes
    pow2_64 := I128.FromWords(1, 0)
    Assert(I128.FromU64(0xFFFF_FFFF_FFFF_FFFF).Add(I128One).Must().Eq(&pow2_64))
    Assert(pow2_64.Sub(I128One).Must().Eq(&I128.FromU64(0xFFFF_FFFF_FFFF_FFFF)))
    neg_pow2_64 := pow2_64.Neg().Must()
    Assert(neg_pow2_64.Eq(&I128.FromWords(-1, 0)))
    Assert(neg_pow2_64.Sub(I128One).Must().Eq(&I128.FromWords(-2, 0xFFFF_FFFF_FFFF_FFFF)))
    Assert(I128.FromWords(I64Max, 0).Add(I128.FromWords(-1, 0xFFFF_FFFF_FFFF_FFFF)).Must().Eq(&I128.FromWords(I64Max - 1, 0xFFFF_FFFF_FFFF_FFFF)))
    Assert(I128.FromWords(I64Min, 0xFFFF_FFFF_FFFF_FFFF).Add(I128.FromWords(-1, 1)).Must().Eq(&I128Min))

    // Mul boundaries
    pow2_63 := I128.FromU64(0x8000_0000_0000_0000)
    neg_pow2_63 := I128.FromI64(I64Min)
    match I128Min.Mul(I128NegOne) {
        ok(_) { Assert(false) }
        err(e) { match e { I128Overflow {} } }
    }
    match I128Min.MulI64(-1) {
        ok(_) { Assert(false) }
        err(e) { match e { I128Overflow {} } }
    }
    match I128Min.MulI64(2) {
        ok(_) { Assert(false) }
        err(e) { match e { I128Overflow {} } }
    }
    match I128Max.MulI64(2) {
        ok(_) { Assert(false) }
        err(e) { match e { I128Overflow {} } }
    }
    match I128Max.MulU64(2) {
        ok(_) { Assert(false) }
        err(e) { match e { I128Overflow {} } }
    }
    Assert(I128Min.Mul(I128Zero).Must().Eq(&I128Zero))
    Assert(I128Min.Mul(I128One).Must().Eq(&I128Min))
    match pow2_64.Mul(pow2_63) {
        ok(_) { Assert(false) }
        err(e) { match e { I128Overflow {} } }
    }
    Assert(pow2_64.Mul(neg_pow2_63).Must().Eq(&I128Min))

    // Div / Rem / Floor boundaries
    Assert(I128Min.Rem(I128NegOne).Must().Eq(&I128Zero))
    Assert(I128Min.RemI64(-1).Must() == 0)
    Assert(I128Min.ModFloor(I128NegOne).Must().Eq(&I128Zero))
    Assert(I128Min.ModFloorI64(-1).Must() == 0)

    // ToI64 / ToU64 boundaries
    Assert(I128.FromI64(I64Min).ToI64().Must() == I64Min)
    Assert(I128.FromI64(I64Max).ToI64().Must() == I64Max)
    match I128.FromI64(I64Min).SubI64(1).Must().ToI64() {
        ok(_) { Assert(false) }
        err(e) { match e { I128Overflow {} } }
    }
    match I128.FromI64(I64Max).AddI64(1).Must().ToI64() {
        ok(_) { Assert(false) }
        err(e) { match e { I128Overflow {} } }
    }
    Assert(I128.FromU64(MaxU64).ToU64().Must() == MaxU64)
    match I128NegOne.ToU64() {
        ok(_) { Assert(false) }
        err(e) { match e { I128Overflow {} } }
    }
    match pow2_64.ToU64() {
        ok(_) { Assert(false) }
        err(e) { match e { I128Overflow {} } }
    }

    // Knuth 2-by-2 q_est overestimation cases (dhi > 0 with shift > 0 and shift == 0)
    d_knuth := I128.FromWords(1, MaxU64)
    a_knuth := I128.FromWords(0x7FFF_FFFF_FFFF_FFFF, 0)
    Assert(try CheckPairAgainstBig(a, a_knuth, d_knuth))
    Assert(try CheckPairAgainstBig(a, I128Max, I128.FromWords(1, 0xFFFF_FFFF_FFFF_FFFF)))
    Assert(try CheckPairAgainstBig(a, I128Min, I128.FromWords(1, 0xFFFF_FFFF_FFFF_FFFF)))
    Assert(try CheckPairAgainstBig(a, I128Max, I128.FromWords(I64Max, 0)))
    Assert(try CheckPairAgainstBig(a, I128Min, I128.FromWords(I64Min, 1)))
    Assert(try CheckPairAgainstBig(a, I128Max, I128Min))
    Assert(try CheckPairAgainstBig(a, I128One, I128Min))
}

test "I128 BI9 boundary matrix against std.big.Int" (sys: &System) {
    a := sys.arena
    ns_day := I128.FromI64(86_400_000_000_000)
    temporal_max := ns_day.MulI64(100_000_000).Must()
    temporal_min := temporal_max.Neg().Must()

    vals: [26]I128 = [
        I128Zero,
        I128One,
        I128NegOne,
        I128.FromI64(2),
        I128.FromI64(-2),
        I128.FromI64(I64Max),
        I128.FromI64(I64Min),
        I128.FromI64(I64Max).AddI64(1).Must(),
        I128.FromI64(I64Min).SubI64(1).Must(),
        I128.FromU64(MaxU64),
        I128.FromWords(1, 0),
        I128.FromWords(1, 1),
        I128.FromWords(-1, 0),
        I128.FromWords(-2, MaxU64),
        I128.FromWords(1, MaxU64),
        I128.FromWords(-2, 1),
        I128.FromWords(0x4000_0000_0000_0000, 0),
        I128.FromWords(-0x4000_0000_0000_0000, 0),
        temporal_max,
        temporal_min,
        I128Max,
        I128Max.SubI64(1).Must(),
        I128Min,
        I128Min.AddI64(1).Must(),
        I128.FromWords(I64Max, 0),
        I128.FromWords(I64Min, MaxU64),
    ]

    small_i64s: [10]i64 = [
        0,
        1,
        -1,
        2,
        -2,
        1_000_000_000,
        86_400_000_000_000,
        -86_400_000_000_000,
        I64Max,
        I64Min,
    ]

    for i in 0..26 {
        Assert(try RunBoundaryRow(a, vals[i], vals[..], small_i64s[..]))
    }
}

test "I128 BI9 PRNG property test against std.big.Int" (sys: &System) {
    a := sys.arena
    var rng: u64 = 0x517C_C1B7_2722_0A95

    for iter in 0..1500 {
        // Generate diverse bit patterns: full 128-bit, 64-bit, small, and shift-boundary divisors.
        mode := iter % 5
        var x := I128Zero
        var y := I128Zero
        if mode == 0 {
            // Full 128-bit random words
            x = I128.FromWords(Trunc[i64](NextRng(mut rng)), NextRng(mut rng))
            y = I128.FromWords(Trunc[i64](NextRng(mut rng)), NextRng(mut rng))
        } else if mode == 1 {
            // Large dividend, 1-word (64-bit) divisor
            x = I128.FromWords(Trunc[i64](NextRng(mut rng)), NextRng(mut rng))
            y = I128.FromI64(Trunc[i64](NextRng(mut rng)))
        } else if mode == 2 {
            // 65..128-bit dividend and divisor targeting DivMag2By2 across all leading-zero shifts
            shift := iter % 64
            mask := if shift == 63 { 1 } else { u64(1) << (63 - shift) }
            dhi := (NextRng(mut rng) & (mask - 1)) | mask
            x = I128.FromWords(Trunc[i64](NextRng(mut rng)), NextRng(mut rng))
            y_pos := I128.FromWords(Trunc[i64](dhi & 0x7FFF_FFFF_FFFF_FFFF), NextRng(mut rng))
            y = if (NextRng(mut rng) & 1) == 0 { y_pos } else { y_pos.Neg() else { I128NegOne } }
        } else if mode == 3 {
            // Medium products near 2^64 boundary (testing Mul without constant overflow)
            x = I128.FromI64(Trunc[i64](NextRng(mut rng)))
            y = I128.FromI64(Trunc[i64](NextRng(mut rng)))
        } else {
            // Temporal epoch-nanosecond scale (~±10^22) with small/day divisors
            hi_small := Trunc[i64](NextRng(mut rng) % 1024) - 512
            x = I128.FromWords(hi_small, NextRng(mut rng))
            y = I128.FromWords(Trunc[i64](NextRng(mut rng) % 16) - 8, NextRng(mut rng))
        }

        s := Trunc[i64](NextRng(mut rng))
        u := NextRng(mut rng)
        Assert(try RunPrngStep(a, x, y, s, u))
    }
}
