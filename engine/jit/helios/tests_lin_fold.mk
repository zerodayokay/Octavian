// Why: The constant folder must agree with both the IR interpreter and ECMA-262 numeric semantics across all foldable ops without panicking or producing non-canonical NaNs.
// What: `LinTFoldOps`, `LinTOperand`, `LinTGenericInt`, `LinTGenericFloat`, `LinTDefinition`, `LinTFoldOne`, `LinFuzzFold`, `LinTEcma`, and 4 `test` blocks (including the `fold` fuzz target).
// How: Sweeps `LinTFoldOps` over random and boundary inputs, comparing folded results and dropped overflow exits against `EvalPure` and a double-precision generic oracle built from `oct_base.bits`, `oct_exec.builtins.math`, and `std` `Mod`/`Floor`/`Ceil`/`RoundToZero`/`Sqrt`.

import helios_ir
import jsmath = oct_exec.builtins.math
import oct_base.bits
import oct_heap.word
import std.math
import std.testing

// Every op the folder folds (`LinEval`), checked ops included; never `Index32ToWord64`, whose operand is a reference
// (represented via `LinConstValue`).
const LinTFoldOps: [93]helios_ir.Op = [
    helios_ir.Op.Int32Add, helios_ir.Op.Int32Sub, helios_ir.Op.Int32Mul, helios_ir.Op.Int32Div, helios_ir.Op.Int32Mod,
    helios_ir.Op.Int32Neg, helios_ir.Op.Int32And, helios_ir.Op.Int32Or, helios_ir.Op.Int32Xor, helios_ir.Op.Int32Not,
    helios_ir.Op.Int32Shl, helios_ir.Op.Int32Sar, helios_ir.Op.Int32Shr, helios_ir.Op.Int32Min, helios_ir.Op.Int32Max,
    helios_ir.Op.Int32Clz, helios_ir.Op.Int32AddFits, helios_ir.Op.Int32SubFits, helios_ir.Op.Int32MulFits,
    helios_ir.Op.Int32NegFits, helios_ir.Op.Int32MulNotMinusZero, helios_ir.Op.Int32DivFits,
    helios_ir.Op.Int32DivNotMinusZero, helios_ir.Op.Int32ModFits, helios_ir.Op.Int32ModNotMinusZero,
    helios_ir.Op.Int32Eq, helios_ir.Op.Int32Ne, helios_ir.Op.Int32Lt, helios_ir.Op.Int32Le,
    helios_ir.Op.Int32AddChecked, helios_ir.Op.Int32SubChecked, helios_ir.Op.Int32MulChecked,
    helios_ir.Op.Int32NegChecked, helios_ir.Op.Int32DivChecked, helios_ir.Op.Int32ModChecked, helios_ir.Op.Uint32Eq,
    helios_ir.Op.Uint32Lt, helios_ir.Op.Uint32Le, helios_ir.Op.Uint32FitsInt32, helios_ir.Op.Float64Add,
    helios_ir.Op.Float64Sub, helios_ir.Op.Float64Mul, helios_ir.Op.Float64Div, helios_ir.Op.Float64Mod,
    helios_ir.Op.Float64Pow, helios_ir.Op.Float64Min, helios_ir.Op.Float64Max, helios_ir.Op.Float64Neg,
    helios_ir.Op.Float64Abs, helios_ir.Op.Float64Sqrt, helios_ir.Op.Float64Floor, helios_ir.Op.Float64Ceil,
    helios_ir.Op.Float64Trunc, helios_ir.Op.Float64Round, helios_ir.Op.Float64Fround, helios_ir.Op.Float64Eq,
    helios_ir.Op.Float64Ne, helios_ir.Op.Float64Lt, helios_ir.Op.Float64Le, helios_ir.Op.Float64IsInt32,
    helios_ir.Op.Float64IsNaN, helios_ir.Op.Word64Add, helios_ir.Op.Word64Sub, helios_ir.Op.Word64Mul,
    helios_ir.Op.Word64And, helios_ir.Op.Word64Or, helios_ir.Op.Word64Xor, helios_ir.Op.Word64Shl,
    helios_ir.Op.Word64Shr, helios_ir.Op.Word64Eq, helios_ir.Op.Word64Lt, helios_ir.Op.Word64Le, helios_ir.Op.BitNot,
    helios_ir.Op.BitAnd, helios_ir.Op.BitOr, helios_ir.Op.BitXor, helios_ir.Op.Int32ToFloat64,
    helios_ir.Op.Uint32ToFloat64, helios_ir.Op.Int32ToUint32, helios_ir.Op.Uint32ToInt32,
    helios_ir.Op.TruncateFloat64ToInt32, helios_ir.Op.Int32ToWord64, helios_ir.Op.Uint32ToWord64,
    helios_ir.Op.Word64ToInt32, helios_ir.Op.BitToInt32, helios_ir.Op.BoxInt32,
    helios_ir.Op.BoxUint32, helios_ir.Op.BoxFloat64, helios_ir.Op.BoxBit, helios_ir.Op.UnboxInt32,
    helios_ir.Op.UnboxFloat64, helios_ir.Op.UnboxBit, helios_ir.Op.TaggedEq,
]

// Operand value `v` cut to representation `r`: an int32 or uint32 in the low half, a bit 0 or 1, a tagged value an
// int32, a boolean or a double word (by the top two bits), any other the word itself.
LinTOperand(r: helios_ir.RepSpec, v: u64): u64 {
    return match r {
        .Int32 | .Uint32 | .Index32 { v & 0xFFFF_FFFF }
        .Bit { v & 1 }
        .Tagged {
            match v >> 62 {
                0 { word.BoxInt32(Trunc[i32](v)) }
                1 { word.BoxBool((v & 1) != 0) }
                _ { word.Box(f64.FromBits(v << 2)) }
            }
        }
        _ { v }
    }
}

// The number a folded value of representation `r` stands for, or none (a word, a non-number tagged value).
LinTNumber(r: helios_ir.RepSpec, v: u64): ?f64 {
    return match r {
        .Int32 { some(f64(Trunc[i32](v))) }
        .Uint32 { some(f64(Trunc[u32](v))) }
        .Bit { some(LinTB((v & 1) != 0)) }
        .Float64 { some(f64.FromBits(v)) }
        .Tagged {
            if word.IsInt32(v) {
                some(f64(word.UnboxInt32(v)))
            } else if word.IsDouble(v) {
                some(word.UnboxDouble(v))
            } else {
                none
            }
        }
        _ { none }
    }
}

LinTB(b: bool): f64 {
    return if b { 1.0 } else { 0.0 }
}

// The generic path's value for int32 op `op` on operands `a` and `b` (see the file comment), or none when the op has
// no JavaScript counterpart on these operands (a definition-only op, an overflowing checked op).
LinTGenericInt(op: helios_ir.Op, a: u64, b: u64): ?f64 {
    xi := Trunc[i32](a)
    yi := Trunc[i32](b)
    x := f64(xi)
    y := f64(yi)
    exact := match op {
        .Int32AddChecked { i64(xi) + i64(yi) }
        .Int32SubChecked { i64(xi) - i64(yi) }
        .Int32MulChecked { i64(xi) * i64(yi) }
        .Int32NegChecked { 0 - i64(xi) }
        _ { 0 }
    }
    fits := exact >= -2147483648 && exact <= 2147483647
    return match op {
        .Int32Add { some(f64(bits.ToInt32(x + y))) }
        .Int32Sub { some(f64(bits.ToInt32(x - y))) }
        .Int32Mul { some(jsmath.Imul(Trunc[u32](a), Trunc[u32](b))) }
        .Int32Neg { some(f64(bits.ToInt32(x * -1.0))) }
        .Int32AddChecked { if fits { some(x + y) } else { none } }
        .Int32SubChecked { if fits { some(x - y) } else { none } }
        .Int32MulChecked { if fits { some(x * y) } else { none } }
        .Int32NegChecked { if fits { some(x * -1.0) } else { none } }
        .Int32DivChecked {
            q := x / y
            if y != 0.0 && math.Floor(q) == q && q >= -2147483648.0 && q <= 2147483647.0 { some(q) } else { none }
        }
        .Int32ModChecked { if y != 0.0 { some(math.Mod(x, y)) } else { none } }
        .Int32And { some(f64(bits.ToInt32(x) & bits.ToInt32(y))) }
        .Int32Or { some(f64(bits.ToInt32(x) | bits.ToInt32(y))) }
        .Int32Xor { some(f64(bits.ToInt32(x) ^ bits.ToInt32(y))) }
        .Int32Not { some(f64(~bits.ToInt32(x))) }
        .Int32Shl { some(f64(Trunc[i32](bits.ToUint32(x) << (bits.ToUint32(y) & 31)))) }
        .Int32Sar { some(f64(bits.ToInt32(x) >> (bits.ToUint32(y) & 31))) }
        .Int32Shr { some(f64(bits.ToUint32(x) >> (bits.ToUint32(y) & 31))) }
        .Int32Min { some(jsmath.Min(x, y)) }
        .Int32Max { some(jsmath.Max(x, y)) }
        .Int32Clz { some(jsmath.Clz32(bits.ToUint32(x))) }
        .Int32Eq { some(LinTB(x == y)) }
        .Int32Ne { some(LinTB(x != y)) }
        .Int32Lt { some(LinTB(x < y)) }
        .Int32Le { some(LinTB(x <= y)) }
        .Uint32Eq { some(LinTB(f64(Trunc[u32](a)) == f64(Trunc[u32](b)))) }
        .Uint32Lt { some(LinTB(f64(Trunc[u32](a)) < f64(Trunc[u32](b)))) }
        .Uint32Le { some(LinTB(f64(Trunc[u32](a)) <= f64(Trunc[u32](b)))) }
        _ { none }
    }
}

// The generic path's value for double op or conversion `op`, or none (definition-only ops).
LinTGenericFloat(op: helios_ir.Op, a: u64, b: u64): ?f64 {
    x := f64.FromBits(a)
    y := f64.FromBits(b)
    return match op {
        .Float64Add { some(x + y) }
        .Float64Sub { some(x - y) }
        .Float64Mul { some(x * y) }
        .Float64Div { some(x / y) }
        .Float64Mod { some(math.Mod(x, y)) }
        .Float64Pow { some(jsmath.Pow(x, y)) }
        .Float64Min { some(jsmath.Min(x, y)) }
        .Float64Max { some(jsmath.Max(x, y)) }
        .Float64Neg { some(x * -1.0) }
        .Float64Abs { some(math.Abs(x)) }
        .Float64Sqrt { some(math.Sqrt(x)) }
        .Float64Floor { some(math.Floor(x)) }
        .Float64Ceil { some(math.Ceil(x)) }
        .Float64Trunc { some(math.RoundToZero(x)) }
        .Float64Round { some(jsmath.Round(x)) }
        .Float64Fround { some(jsmath.Fround(x)) }
        .Float64Eq { some(LinTB(x == y)) }
        .Float64Ne { some(LinTB(x != y)) }
        .Float64Lt { some(LinTB(x < y)) }
        .Float64Le { some(LinTB(x <= y)) }
        .Int32ToFloat64 | .BoxInt32 { some(f64(Trunc[i32](a))) }
        .Uint32ToFloat64 | .BoxUint32 { some(f64(Trunc[u32](a))) }
        .TruncateFloat64ToInt32 { some(f64(bits.ToInt32(x))) }
        .BoxFloat64 { some(x) }
        _ { none }
    }
}

// True when two numbers are the same: equal, or both NaN; a double result also keeps the sign of zero (SameValue).
LinTSameNumber(got: f64, want: f64, double: bool): bool {
    if got != got || want != want {
        return got != got && want != want
    }
    if double && got == 0.0 && want == 0.0 {
        return got.Bits() == want.Bits()
    }
    return got == want
}

// The interpreter's definition of `op` (a checked op's value is its wrapping op's).
LinTDefinition(op: helios_ir.Op, a: u64, b: u64): ?u64 {
    plain := match op {
        .Int32AddChecked { helios_ir.Op.Int32Add }
        .Int32SubChecked { helios_ir.Op.Int32Sub }
        .Int32MulChecked { helios_ir.Op.Int32Mul }
        .Int32NegChecked { helios_ir.Op.Int32Neg }
        .Int32DivChecked { helios_ir.Op.Int32Div }
        .Int32ModChecked { helios_ir.Op.Int32Mod }
        _ { op }
    }
    return EvalPure(plain, 0, a, b, 0)
}

// The folder's decision on a checked op (lin_fold.mk): it drops the exit when `LinCheckOf`'s predicate holds, which
// must be exactly when the generic path gives an int32 (no overflow, no zero divisor, an exact quotient).
LinTCheckDecision(op: helios_ir.Op, a: u64, b: u64) {
    pred := LinCheckOf(op) else { return }
    holds := (LinEval(pred, a, b) else { 0 }) != 0
    // INVARIANT LIN-ORACLE: a test oracle's assertion; reached only from the `fold` target and test blocks.
    Assert(holds == !LinTGenericInt(op, a, b).IsNone())
}

// Checks the folder on `op` and the raw operands `ra`, `rb`.
LinTFoldOne(op: helios_ir.Op, ra: u64, rb: u64) {
    info := helios_ir.Info(op)
    a := LinTOperand(info.ins[0], ra)
    b := LinTOperand(info.ins[1], rb)
    LinTCheckDecision(op, a, b)
    // Folding returns cleanly without panicking for every operand.
    r := LinEval(op, a, b) else {
        // Only an unboxing of a value of another type declines.
        // INVARIANT LIN-ORACLE: a test oracle's assertion; reached only from the `fold` target and test blocks.
        Assert(op == helios_ir.Op.UnboxInt32 || op == helios_ir.Op.UnboxFloat64 || op == helios_ir.Op.UnboxBit)
        return
    }
    out := info.out
    // A folded double is canonical when it is a NaN, unboxed or boxed.
    if out == helios_ir.RepSpec.Float64 {
        d := f64.FromBits(r)
        // INVARIANT LIN-ORACLE: a test oracle's assertion; reached only from the `fold` target and test blocks.
        Assert(d == d || r == word.CanonicalNaN)
    }
    if out == helios_ir.RepSpec.Tagged && word.IsDouble(r) {
        // INVARIANT LIN-ORACLE: a test oracle's assertion; reached only from the `fold` target and test blocks.
        Assert(word.IsValidBoxedDouble(r) && (word.UnboxDouble(r) == word.UnboxDouble(r) || r == word.CanonicalNaN))
    }
    // The interpreter's definition, NaN payloads aside.
    // INVARIANT LIN-ORACLE: a test oracle's assertion; reached only from the `fold` target and test blocks.
    def := LinTDefinition(op, a, b) else { Panic("the interpreter does not define an op the folder folds") }
    if out == helios_ir.RepSpec.Float64 {
        // INVARIANT LIN-ORACLE: a test oracle's assertion; reached only from the `fold` target and test blocks.
        Assert(LinTSameNumber(f64.FromBits(r), f64.FromBits(def), true))
    } else {
        // INVARIANT LIN-ORACLE: a test oracle's assertion; reached only from the `fold` target and test blocks.
        Assert(r == def)
    }
    // The generic path's value, where the op has one.
    want := LinTGenericInt(op, a, b) else {
        if w := LinTGenericFloat(op, a, b) {
            // INVARIANT LIN-ORACLE: a test oracle's assertion; reached only from the `fold` target and test blocks.
            got := LinTNumber(out, r) else { Panic("a folded number has no value") }
            // INVARIANT LIN-ORACLE: a test oracle's assertion; reached only from the `fold` target and test blocks.
            Assert(LinTSameNumber(got, w, out == helios_ir.RepSpec.Float64 || out == helios_ir.RepSpec.Tagged))
        }
        return
    }
    // INVARIANT LIN-ORACLE: a test oracle's assertion; reached only from the `fold` target and test blocks.
    got := LinTNumber(out, r) else { Panic("a folded int32 has no value") }
    // INVARIANT LIN-ORACLE: a test oracle's assertion; reached only from the `fold` target and test blocks.
    Assert(LinTSameNumber(got, want, false))
}

// The `fold` target: every 16 bytes are two operand words, and every folded op runs on them.
LinFuzzFold(data: []u8) {
    var off := 0
    for off + 16 <= data.Len() {
        ra := bits.ReadU64LE(data, off) else { return }
        rb := bits.ReadU64LE(data, off + 8) else { return }
        for op in LinTFoldOps {
            LinTFoldOne(op, ra, rb)
        }
        off += 16
    }
}

test "fold" {
    testing.Fuzz(LinFuzzFold)
}

test "L5-10 fold: every op the folder folds is listed, and no other op folds" {
    for i in 0..helios_ir.OpCount {
        op := helios_ir.OpTable[i].op
        var listed := false
        for x in LinTFoldOps {
            listed = listed || x == op
        }
        // An op folds on some operands when it folds on int32 1 and 1, on the int32 word 1 or on `true`.
        folds := !LinEval(op, 1, 1).IsNone() || !LinEval(op, word.BoxInt32(1), word.BoxInt32(1)).IsNone() || !LinEval(op, word.True, word.True).IsNone()
        Assert(listed == folds)
    }
}

// One literal expectation of ECMA-262 for a double op: `op(a, b)` is `want`, compared by SameValue.
struct LinTEcma {
    op: helios_ir.Op
    a: f64
    b: f64
    want: f64
}

// The folder, IR interpreter, and generic leg share std's `Mod`, `Floor`, `Ceil`, `RoundToZero` and `Sqrt`
// (Spectrum lowers `%` on doubles to `math.Mod`, oct_front.spectrum/gens/lower.mk:302-303), so those ops' legs agree
// by construction; these values are written from ECMA-262's definitions instead (6.1.6.1.6, 6.1.6.1.3, 21.3.2).
test "L5-10 fold: ECMA-262's edge values of the double ops, independent of the cores the folder calls" {
    inf := 1.0 / 0.0
    nan := inf - inf
    nz := f64.FromBits(0x8000_0000_0000_0000)
    cases := [
        LinTEcma(op: helios_ir.Op.Float64Mod, a: -1.0, b: 1.0, want: nz),
        LinTEcma(op: helios_ir.Op.Float64Mod, a: 5.0, b: inf, want: 5.0),
        LinTEcma(op: helios_ir.Op.Float64Mod, a: inf, b: 1.0, want: nan),
        LinTEcma(op: helios_ir.Op.Float64Mod, a: 5.0, b: 0.0, want: nan),
        LinTEcma(op: helios_ir.Op.Float64Mod, a: nz, b: 5.0, want: nz),
        LinTEcma(op: helios_ir.Op.Float64Mod, a: 5.5, b: 2.0, want: 1.5),
        LinTEcma(op: helios_ir.Op.Float64Mod, a: -5.5, b: 2.0, want: -1.5),
        LinTEcma(op: helios_ir.Op.Float64Mod, a: 5.5, b: -2.0, want: 1.5),
        LinTEcma(op: helios_ir.Op.Float64Floor, a: -0.5, b: 0.0, want: -1.0),
        LinTEcma(op: helios_ir.Op.Float64Floor, a: nz, b: 0.0, want: nz),
        LinTEcma(op: helios_ir.Op.Float64Ceil, a: -0.5, b: 0.0, want: nz),
        LinTEcma(op: helios_ir.Op.Float64Ceil, a: 0.5, b: 0.0, want: 1.0),
        LinTEcma(op: helios_ir.Op.Float64Trunc, a: -0.5, b: 0.0, want: nz),
        LinTEcma(op: helios_ir.Op.Float64Trunc, a: 2.7, b: 0.0, want: 2.0),
        LinTEcma(op: helios_ir.Op.Float64Sqrt, a: -1.0, b: 0.0, want: nan),
        LinTEcma(op: helios_ir.Op.Float64Sqrt, a: nz, b: 0.0, want: nz),
        LinTEcma(op: helios_ir.Op.Float64Sqrt, a: 4.0, b: 0.0, want: 2.0),
        LinTEcma(op: helios_ir.Op.Float64Pow, a: 1.0, b: inf, want: nan),
        LinTEcma(op: helios_ir.Op.Float64Pow, a: nan, b: 0.0, want: 1.0),
        LinTEcma(op: helios_ir.Op.Float64Pow, a: -8.0, b: 1.0 / 3.0, want: nan),
        LinTEcma(op: helios_ir.Op.Float64Round, a: -0.5, b: 0.0, want: nz),
        LinTEcma(op: helios_ir.Op.Float64Round, a: 2.5, b: 0.0, want: 3.0),
        LinTEcma(op: helios_ir.Op.Float64Round, a: -2.5, b: 0.0, want: -2.0),
        LinTEcma(op: helios_ir.Op.Float64Round, a: 0.49999999999999994, b: 0.0, want: 0.0),
        LinTEcma(op: helios_ir.Op.Float64Fround, a: 1e40, b: 0.0, want: inf),
        LinTEcma(op: helios_ir.Op.Float64Min, a: nz, b: 0.0, want: nz),
        LinTEcma(op: helios_ir.Op.Float64Max, a: nz, b: 0.0, want: 0.0),
    ]
    for c in cases {
        r := LinEval(c.op, c.a.Bits(), c.b.Bits()) else { Panic("a double op the folder folds declined") }
        Assert(LinTSameNumber(f64.FromBits(r), c.want, true))
    }
}

test "L5-10 fold: the boundary operands of 17 6.4" {
    vals: [15]u64 = [
        0, 1, 0xFFFF_FFFF, 0x7FFF_FFFF, 0x8000_0000, f64(-0.0).Bits(), 0x7FF8_DEAD_BEEF_0001, f64(1.0 / 0.0).Bits(),
        f64(-1.0 / 0.0).Bits(), f64(2147483648.0).Bits(), f64(4294967295.0).Bits(), f64(9007199254740992.0).Bits(),
        f64(0.5).Bits(), f64(-2.5).Bits(), 0x8000_0000_0000_0000,
    ]
    for a in vals {
        for b in vals {
            for op in LinTFoldOps {
                LinTFoldOne(op, a, b)
            }
        }
    }
}

test "V1 review [B2]: LinFoldTagTest never folds BoxFloat64(int32-valued const) to Int32 or Double" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    var g := helios_ir.Graph.New(a)
    b := try g.AddBlock()
    p0 := try g.AddImm(b, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    fs0 := try g.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [p0, p0, p0, p0][..])

    // Floating `BoxFloat64(3.0)`: `LinConstFold` visits `t_i32`/`t_dbl`/`chk_dbl` directly against `.BoxFloat64`
    // (int32-valued double must NOT fold `TagTest(Int32)` to `0`, `TagTest(Double)` to `1`, or remove `CheckTag(Double)`).
    c3 := try g.AddImm(helios_ir.NoBlock, helios_ir.Op.ConstFloat64, helios_ir.Rep.Float64, f64(3.0).Bits(), helios_ir.NoInputs)
    b3 := try g.Add(helios_ir.NoBlock, helios_ir.Op.BoxFloat64, helios_ir.Rep.Tagged, [c3][..])
    Assert(LinFoldTagTest(&g, b3, helios_ir.TagKind.Int32).IsNone())
    Assert(LinFoldTagTest(&g, b3, helios_ir.TagKind.Double).IsNone())
    Assert((LinFoldTagTest(&g, b3, helios_ir.TagKind.Number) else { false }))
    t_i32 := try g.AddImm(b, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Int32)), [b3][..])
    t_dbl := try g.AddImm(b, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Double)), [b3][..])
    t_num := try g.AddImm(b, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Number)), [b3][..])
    chk_dbl := try g.AddImm(b, helios_ir.Op.CheckTag, helios_ir.Rep.None, u64(u8(helios_ir.TagKind.Double)), [b3][..])
    try g.SetCheckKind(chk_dbl, helios_ir.CheckKind.Number)
    try g.SetFrameState(chk_dbl, fs0)

    // Non-int32 `1.5` and `-0.0` are unconditionally Double (never Int32).
    c_frac := try g.AddImm(helios_ir.NoBlock, helios_ir.Op.ConstFloat64, helios_ir.Rep.Float64, f64(1.5).Bits(), helios_ir.NoInputs)
    b_frac := try g.Add(helios_ir.NoBlock, helios_ir.Op.BoxFloat64, helios_ir.Rep.Tagged, [c_frac][..])
    f_i32 := try g.AddImm(b, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Int32)), [b_frac][..])
    f_dbl := try g.AddImm(b, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Double)), [b_frac][..])

    c_nz := try g.AddImm(helios_ir.NoBlock, helios_ir.Op.ConstFloat64, helios_ir.Rep.Float64, 0x8000_0000_0000_0000, helios_ir.NoInputs)
    b_nz := try g.Add(helios_ir.NoBlock, helios_ir.Op.BoxFloat64, helios_ir.Rep.Tagged, [c_nz][..])
    nz_i32 := try g.AddImm(b, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Int32)), [b_nz][..])
    nz_dbl := try g.AddImm(b, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Double)), [b_nz][..])

    _ = try g.SetReturn(b, b3)
    var pass := try LinConstFold.New(a, &g)
    _ = try RunStepped(mut pass, mut g, DefaultStepBudget)

    Assert(g.Op(t_i32) == helios_ir.Op.TagTest)
    Assert(g.Op(t_dbl) == helios_ir.Op.TagTest)
    Assert(g.Op(t_num) == helios_ir.Op.ConstBit && g.NodeAt(t_num).imm == 1)
    Assert(helios_ir.IsLiveNode(&g, chk_dbl) && g.Op(chk_dbl) == helios_ir.Op.CheckTag)
    Assert(g.Op(f_i32) == helios_ir.Op.ConstBit && g.NodeAt(f_i32).imm == 0)
    Assert(g.Op(f_dbl) == helios_ir.Op.ConstBit && g.NodeAt(f_dbl).imm == 1)
    Assert(g.Op(nz_i32) == helios_ir.Op.ConstBit && g.NodeAt(nz_i32).imm == 0)
    Assert(g.Op(nz_dbl) == helios_ir.Op.ConstBit && g.NodeAt(nz_dbl).imm == 1)
}
