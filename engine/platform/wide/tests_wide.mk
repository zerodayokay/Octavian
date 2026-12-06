// Why: Verifies `MulWide` and `DivWide` across edge cases and 1,000,000 random inputs against a software 128-bit reference model.
// What: `ModelMul`, `ModelDiv`, check helpers, and four `test` blocks covering model sanity, edge operands, random pairs, and `QuotientOverflow` boundary conditions.
// How: Uses 32-bit half schoolbook multiplication and bit-by-bit restoring division as an independent oracle.

import std.math

const Max: u64 = 0xFFFF_FFFF_FFFF_FFFF
const Edges: [3]u64 = [0, 1, Max]
const RandomPairs: int = 1_000_000

// ModelMul is a * b by schoolbook multiplication of 32-bit halves, whose
// partial products each fit a u64.
ModelMul(a: u64, b: u64): (hi: u64, lo: u64) {
    mask: u64 = 0xFFFF_FFFF
    a0 := a & mask
    a1 := a >> 32
    b0 := b & mask
    b1 := b >> 32
    p00 := a0 * b0
    p01 := a0 * b1
    p10 := a1 * b0
    p11 := a1 * b1
    mid := (p00 >> 32) + (p01 & mask) + (p10 & mask)
    lo := (p00 & mask) | (mid << 32)
    hi := p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32)
    return (hi: hi, lo: lo)
}

// ModelDiv is (hi * 2^64 + lo) / d for hi < d, by restoring division one
// bit of lo at a time; `top` is the bit the shift moves out of r.
ModelDiv(hi: u64, lo: u64, d: u64): (q: u64, r: u64) {
    var r := hi
    var q: u64 = 0
    var i := 63
    for i >= 0 {
        top := r >> 63
        r = (r << 1) | ((lo >> i) & 1)
        q = q << 1
        if top == 1 || r >= d {
            r = r -% d
            q = q | 1
        }
        i -= 1
    }
    return (q: q, r: r)
}

// MulOk: MulWide equals the model.
MulOk(a: u64, b: u64): bool {
    got := MulWide(a, b)
    want := ModelMul(a, b)
    return got.hi == want.hi && got.lo == want.lo
}

// DivOk: DivWide, for hi < d, succeeds, equals the model, and q * d + r
// rebuilds the dividend with r < d.
DivOk(hi: u64, lo: u64, d: u64): bool {
    got := DivWide(hi, lo, d) else {
        return false
    }
    want := ModelDiv(hi, lo, d)
    back := ModelMul(got.q, d)
    (sum, carry) := math.AddCarry(back.lo, got.r, 0)
    return got.q == want.q && got.r == want.r && got.r < d && sum == lo && back.hi + carry == hi
}

// Refuses: DivWide fails with its error value QuotientOverflow.
Refuses(hi: u64, lo: u64, d: u64): bool {
    match DivWide(hi, lo, d) {
        ok(_) { return false }
        err(e) {
            match e {
                QuotientOverflow { return true }
            }
        }
    }
}

test "the model is right on hand-checked values" (sys: &System) {
    m := ModelMul(Max, Max)
    Assert(m.hi == Max - 1 && m.lo == 1)
    m3 := ModelMul(Max, 3)
    Assert(m3.hi == 2 && m3.lo == Max - 2)
    d := ModelDiv(2, Max - 2, 3)
    Assert(d.q == Max && d.r == 0)
    Assert(Layer() == 2)
}

test "MulWide and DivWide agree with the model at 0, 1 and the largest u64" (sys: &System) {
    for a in Edges {
        for b in Edges {
            Assert(MulOk(a, b))
        }
    }
    for hi in Edges {
        for lo in Edges {
            for d in Edges {
                if hi < d {
                    Assert(DivOk(hi, lo, d))
                } else {
                    Assert(Refuses(hi, lo, d))
                }
            }
        }
    }
}

test "MulWide and DivWide agree with the model on 10^6 random pairs" (sys: &System) {
    var rng := math.Rng.New(0x4C55_584A_5357_4944)
    for _ in 0..RandomPairs {
        a := rng.U64()
        b := rng.U64()
        Assert(MulOk(a, b))
        // A random divisor and a high word below it, so the pair divides;
        // the same pair with hi >= d must be refused.
        d := b | 1
        hi := a % d
        Assert(DivOk(hi, rng.U64(), d))
        Assert(Refuses(d + (a % (Max - d + 1)), a, d))
    }
}

test "DivWide refuses every hi >= d, d = 0 included, and is exact at hi = d - 1" (sys: &System) {
    var rng := math.Rng.New(7)
    for hi in Edges {
        Assert(Refuses(hi, 0, 0))
        Assert(Refuses(hi, Max, 0))
    }
    Assert(Refuses(Max, 0, Max))
    for _ in 0..10_000 {
        x := rng.U64()
        Assert(Refuses(x, rng.U64(), 0))
        d := x | 1
        Assert(Refuses(d, rng.U64(), d))
        if d > 1 {
            Assert(DivOk(d - 1, rng.U64(), d))
            Assert(DivOk(d - 1, Max, d))
            Assert(DivOk(d - 1, 0, d))
        }
    }
    // hi = d - 1 at the largest divisor: the largest quotient that fits.
    Assert(DivOk(Max - 1, Max, Max))
    q := DivWide(Max - 1, Max, Max).Must()
    Assert(q.q == Max && q.r == Max - 1)
}
