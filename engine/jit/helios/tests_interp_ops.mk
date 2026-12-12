// Unit tests of every pure op on 17 6.4's boundary values (L7-31): int32 wrap (2^31 - 1 + 1), minus zero, NaN, the
// infinities, 2^31, 2^32 - 1 and 2^53. Each expected result is written from the op's definition (its `Op` variant
// line, and ECMA-262 for the JavaScript-defined ones), not from the interpreter's code. The ops the pure semantics
// does not evaluate (parameters, phis, memory, checks, calls, allocations, terminators, recipes) are exercised by
// tests_interp.mk's graphs; the last test here checks that every op of the table is one or the other.

import helios_ir
import oct_heap.word
import std.math

// One case: op, immediate, operands, and the expected result (`HtAnyNaN`: any NaN's bits).
struct HtCase {
    op: helios_ir.Op
    imm: u64
    a: u64
    b: u64
    c: u64
    want: u64
}

// Stands for "some NaN": Mk leaves an arithmetic NaN's payload unspecified (MKH-138), so a NaN result is checked
// by being a NaN.
const HtAnyNaN: u64 = 0x7FF8_DEAD_BEEF_0001

const HtMinI: i32 = -2147483648
const HtMaxI: i32 = 2147483647
const HtTwo31: f64 = 2147483648.0
const HtTwo32m1: f64 = 4294967295.0
const HtTwo53: f64 = 9007199254740992.0

HtI(x: i32): u64 {
    return u64(Trunc[u32](x))
}

HtF(x: f64): u64 {
    return x.Bits()
}

// A case with two operands.
HtC2(op: helios_ir.Op, a: u64, b: u64, want: u64): HtCase {
    return HtCase(op: op, imm: 0, a: a, b: b, c: 0, want: want)
}

// A case with one operand.
HtC1(op: helios_ir.Op, a: u64, want: u64): HtCase {
    return HtCase(op: op, imm: 0, a: a, b: 0, c: 0, want: want)
}

// A case with an immediate and one operand.
HtCI(op: helios_ir.Op, imm: u64, a: u64, want: u64): HtCase {
    return HtCase(op: op, imm: imm, a: a, b: 0, c: 0, want: want)
}

// True when `got` is what `want` asks for.
HtMatches(got: u64, want: u64): bool {
    if want == HtAnyNaN {
        x := f64.FromBits(got)
        return x != x
    }
    return got == want
}

// Runs `cases` through EvalPure; the index of the first case that fails, or -1.
HtFirstFailure(cases: []HtCase): int {
    for i, k in cases {
        got := EvalPure(k.op, k.imm, k.a, k.b, k.c) else { return i }
        if !HtMatches(got, k.want) {
            return i
        }
    }
    return -1
}

// The int32 cases.
HtInt32Cases(): [80]HtCase {
    return [
        HtC2(helios_ir.Op.Int32Add, HtI(HtMaxI), HtI(1), HtI(HtMinI)),
        HtC2(helios_ir.Op.Int32Add, HtI(-1), HtI(1), HtI(0)),
        HtC2(helios_ir.Op.Int32Add, HtI(HtMinI), HtI(HtMinI), HtI(0)),
        HtC2(helios_ir.Op.Int32Sub, HtI(HtMinI), HtI(1), HtI(HtMaxI)),
        HtC2(helios_ir.Op.Int32Sub, HtI(0), HtI(HtMinI), HtI(HtMinI)),
        HtC2(helios_ir.Op.Int32Mul, HtI(65536), HtI(65536), HtI(0)),
        HtC2(helios_ir.Op.Int32Mul, HtI(HtMaxI), HtI(2), HtI(-2)),
        HtC2(helios_ir.Op.Int32Mul, HtI(HtMinI), HtI(-1), HtI(HtMinI)),
        HtC2(helios_ir.Op.Int32Div, HtI(7), HtI(2), HtI(3)),
        HtC2(helios_ir.Op.Int32Div, HtI(-7), HtI(2), HtI(-3)),
        HtC2(helios_ir.Op.Int32Div, HtI(1), HtI(0), HtI(0)),
        HtC2(helios_ir.Op.Int32Div, HtI(HtMinI), HtI(-1), HtI(HtMinI)),
        HtC2(helios_ir.Op.Int32Mod, HtI(-7), HtI(2), HtI(-1)),
        HtC2(helios_ir.Op.Int32Mod, HtI(7), HtI(-2), HtI(1)),
        HtC2(helios_ir.Op.Int32Mod, HtI(5), HtI(0), HtI(0)),
        HtC2(helios_ir.Op.Int32Mod, HtI(HtMinI), HtI(-1), HtI(0)),
        HtC1(helios_ir.Op.Int32Neg, HtI(HtMinI), HtI(HtMinI)),
        HtC1(helios_ir.Op.Int32Neg, HtI(5), HtI(-5)),
        HtC2(helios_ir.Op.Int32And, HtI(-1), HtI(0x0F0F), HtI(0x0F0F)),
        HtC2(helios_ir.Op.Int32Or, HtI(0x0F00), HtI(0x00F0), HtI(0x0FF0)),
        HtC2(helios_ir.Op.Int32Xor, HtI(-1), HtI(HtMaxI), HtI(HtMinI)),
        HtC1(helios_ir.Op.Int32Not, HtI(0), HtI(-1)),
        HtC2(helios_ir.Op.Int32Shl, HtI(1), HtI(31), HtI(HtMinI)),
        HtC2(helios_ir.Op.Int32Shl, HtI(1), HtI(32), HtI(1)),
        HtC2(helios_ir.Op.Int32Shl, HtI(3), HtI(-1), HtI(HtMinI)),
        HtC2(helios_ir.Op.Int32Sar, HtI(HtMinI), HtI(31), HtI(-1)),
        HtC2(helios_ir.Op.Int32Sar, HtI(-8), HtI(33), HtI(-4)),
        HtC2(helios_ir.Op.Int32Shr, HtI(-1), HtI(0), 0xFFFF_FFFF),
        HtC2(helios_ir.Op.Int32Shr, HtI(-1), HtI(28), 15),
        HtC2(helios_ir.Op.Int32Shr, HtI(HtMinI), HtI(31), 1),
        HtC2(helios_ir.Op.Int32Min, HtI(HtMinI), HtI(HtMaxI), HtI(HtMinI)),
        HtC2(helios_ir.Op.Int32Max, HtI(HtMinI), HtI(HtMaxI), HtI(HtMaxI)),
        HtC1(helios_ir.Op.Int32Clz, HtI(0), 32),
        HtC1(helios_ir.Op.Int32Clz, HtI(1), 31),
        HtC1(helios_ir.Op.Int32Clz, HtI(-1), 0),
        HtC2(helios_ir.Op.Int32AddFits, HtI(HtMaxI), HtI(1), 0),
        HtC2(helios_ir.Op.Int32AddFits, HtI(HtMaxI), HtI(0), 1),
        HtC2(helios_ir.Op.Int32AddFits, HtI(HtMinI), HtI(-1), 0),
        HtC2(helios_ir.Op.Int32SubFits, HtI(HtMinI), HtI(1), 0),
        HtC2(helios_ir.Op.Int32SubFits, HtI(0), HtI(HtMinI), 0),
        HtC2(helios_ir.Op.Int32SubFits, HtI(-1), HtI(HtMinI), 1),
        HtC2(helios_ir.Op.Int32MulFits, HtI(65536), HtI(32768), 0),
        HtC2(helios_ir.Op.Int32MulFits, HtI(-65536), HtI(32768), 1),
        HtC2(helios_ir.Op.Int32MulFits, HtI(HtMinI), HtI(-1), 0),
        HtC1(helios_ir.Op.Int32NegFits, HtI(HtMinI), 0),
        HtC1(helios_ir.Op.Int32NegFits, HtI(HtMaxI), 1),
        HtC2(helios_ir.Op.Int32MulNotMinusZero, HtI(0), HtI(-5), 0),
        HtC2(helios_ir.Op.Int32MulNotMinusZero, HtI(-5), HtI(0), 0),
        HtC2(helios_ir.Op.Int32MulNotMinusZero, HtI(0), HtI(5), 1),
        HtC2(helios_ir.Op.Int32MulNotMinusZero, HtI(-1), HtI(-1), 1),
        HtC2(helios_ir.Op.Int32DivFits, HtI(6), HtI(3), 1),
        HtC2(helios_ir.Op.Int32DivFits, HtI(7), HtI(2), 0),
        HtC2(helios_ir.Op.Int32DivFits, HtI(1), HtI(0), 0),
        HtC2(helios_ir.Op.Int32DivFits, HtI(HtMinI), HtI(-1), 0),
        HtC2(helios_ir.Op.Int32DivFits, HtI(0), HtI(-1), 1),
        HtC2(helios_ir.Op.Int32DivNotMinusZero, HtI(0), HtI(-1), 0),
        HtC2(helios_ir.Op.Int32DivNotMinusZero, HtI(0), HtI(1), 1),
        HtC2(helios_ir.Op.Int32DivNotMinusZero, HtI(-1), HtI(1), 1),
        HtC2(helios_ir.Op.Int32ModFits, HtI(1), HtI(0), 0),
        HtC2(helios_ir.Op.Int32ModFits, HtI(1), HtI(-1), 1),
        HtC2(helios_ir.Op.Int32ModNotMinusZero, HtI(-4), HtI(2), 0),
        HtC2(helios_ir.Op.Int32ModNotMinusZero, HtI(HtMinI), HtI(-1), 0),
        HtC2(helios_ir.Op.Int32ModNotMinusZero, HtI(4), HtI(-2), 1),
        HtC2(helios_ir.Op.Int32ModNotMinusZero, HtI(-3), HtI(2), 1),
        HtC2(helios_ir.Op.Int32ModNotMinusZero, HtI(-1), HtI(0), 1),
        HtC2(helios_ir.Op.Int32Eq, HtI(0), HtI(0), 1),
        HtC2(helios_ir.Op.Int32Ne, HtI(-1), HtI(HtMaxI), 1),
        HtC2(helios_ir.Op.Int32Lt, HtI(HtMinI), HtI(HtMaxI), 1),
        HtC2(helios_ir.Op.Int32Lt, HtI(HtMaxI), HtI(HtMinI), 0),
        HtC2(helios_ir.Op.Int32Le, HtI(-1), HtI(-1), 1),
        HtC2(helios_ir.Op.Uint32Eq, 0xFFFF_FFFF, 0xFFFF_FFFF, 1),
        HtC2(helios_ir.Op.Uint32Lt, 0x8000_0000, 0x7FFF_FFFF, 0),
        HtC2(helios_ir.Op.Uint32Le, 0, 0xFFFF_FFFF, 1),
        HtC1(helios_ir.Op.Uint32FitsInt32, 0x8000_0000, 0),
        HtC1(helios_ir.Op.Uint32FitsInt32, 0x7FFF_FFFF, 1),
        HtC2(helios_ir.Op.Int32Lt, HtI(-1), HtI(0), 1),
        HtC2(helios_ir.Op.Int32Le, HtI(HtMaxI), HtI(HtMinI), 0),
        HtC2(helios_ir.Op.Int32Eq, HtI(HtMinI), HtI(HtMaxI), 0),
        HtC2(helios_ir.Op.Int32Ne, HtI(7), HtI(7), 0),
        HtC2(helios_ir.Op.Int32Neg, HtI(0), 0, HtI(0)),
    ]
}

// The double cases.
HtFloatCases(): [96]HtCase {
    inf := math.Inf
    nan := math.Nan
    return [
        HtC2(helios_ir.Op.Float64Add, HtF(0.1), HtF(0.2), HtF(0.30000000000000004)),
        HtC2(helios_ir.Op.Float64Add, HtF(-0.0), HtF(-0.0), HtF(-0.0)),
        HtC2(helios_ir.Op.Float64Add, HtF(-0.0), HtF(0.0), HtF(0.0)),
        HtC2(helios_ir.Op.Float64Add, HtF(inf), HtF(-inf), HtAnyNaN),
        HtC2(helios_ir.Op.Float64Add, HtF(HtTwo53), HtF(1.0), HtF(HtTwo53)),
        HtC2(helios_ir.Op.Float64Sub, HtF(0.0), HtF(0.0), HtF(0.0)),
        HtC2(helios_ir.Op.Float64Sub, HtF(-0.0), HtF(0.0), HtF(-0.0)),
        HtC2(helios_ir.Op.Float64Sub, HtF(inf), HtF(inf), HtAnyNaN),
        HtC2(helios_ir.Op.Float64Mul, HtF(-0.0), HtF(5.0), HtF(-0.0)),
        HtC2(helios_ir.Op.Float64Mul, HtF(inf), HtF(0.0), HtAnyNaN),
        HtC2(helios_ir.Op.Float64Mul, HtF(1e308), HtF(10.0), HtF(inf)),
        HtC2(helios_ir.Op.Float64Div, HtF(1.0), HtF(0.0), HtF(inf)),
        HtC2(helios_ir.Op.Float64Div, HtF(1.0), HtF(-0.0), HtF(-inf)),
        HtC2(helios_ir.Op.Float64Div, HtF(0.0), HtF(0.0), HtAnyNaN),
        HtC2(helios_ir.Op.Float64Div, HtF(-1.0), HtF(inf), HtF(-0.0)),
        HtC2(helios_ir.Op.Float64Mod, HtF(5.5), HtF(2.0), HtF(1.5)),
        HtC2(helios_ir.Op.Float64Mod, HtF(-5.5), HtF(2.0), HtF(-1.5)),
        HtC2(helios_ir.Op.Float64Mod, HtF(5.0), HtF(0.0), HtAnyNaN),
        HtC2(helios_ir.Op.Float64Mod, HtF(inf), HtF(1.0), HtAnyNaN),
        HtC2(helios_ir.Op.Float64Mod, HtF(5.0), HtF(inf), HtF(5.0)),
        HtC2(helios_ir.Op.Float64Mod, HtF(-0.0), HtF(1.0), HtF(-0.0)),
        HtC2(helios_ir.Op.Float64Pow, HtF(2.0), HtF(10.0), HtF(1024.0)),
        HtC2(helios_ir.Op.Float64Pow, HtF(nan), HtF(0.0), HtF(1.0)),
        HtC2(helios_ir.Op.Float64Pow, HtF(1.0), HtF(nan), HtAnyNaN),
        HtC2(helios_ir.Op.Float64Pow, HtF(1.0), HtF(inf), HtAnyNaN),
        HtC2(helios_ir.Op.Float64Pow, HtF(-1.0), HtF(-inf), HtAnyNaN),
        HtC2(helios_ir.Op.Float64Pow, HtF(0.0), HtF(-1.0), HtF(inf)),
        HtC2(helios_ir.Op.Float64Pow, HtF(-0.0), HtF(-1.0), HtF(-inf)),
        HtC2(helios_ir.Op.Float64Pow, HtF(4.0), HtF(0.5), HtF(2.0)),
        HtC2(helios_ir.Op.Float64Min, HtF(nan), HtF(1.0), HtAnyNaN),
        HtC2(helios_ir.Op.Float64Min, HtF(-0.0), HtF(0.0), HtF(-0.0)),
        HtC2(helios_ir.Op.Float64Min, HtF(0.0), HtF(-0.0), HtF(-0.0)),
        HtC2(helios_ir.Op.Float64Min, HtF(-inf), HtF(inf), HtF(-inf)),
        HtC2(helios_ir.Op.Float64Max, HtF(1.0), HtF(nan), HtAnyNaN),
        HtC2(helios_ir.Op.Float64Max, HtF(-0.0), HtF(0.0), HtF(0.0)),
        HtC2(helios_ir.Op.Float64Max, HtF(-0.0), HtF(-0.0), HtF(-0.0)),
        HtC2(helios_ir.Op.Float64Max, HtF(inf), HtF(2.0), HtF(inf)),
        HtC1(helios_ir.Op.Float64Neg, HtF(0.0), HtF(-0.0)),
        HtC1(helios_ir.Op.Float64Neg, HtF(nan), HtAnyNaN),
        HtC1(helios_ir.Op.Float64Neg, HtF(-inf), HtF(inf)),
        HtC1(helios_ir.Op.Float64Abs, HtF(-0.0), HtF(0.0)),
        HtC1(helios_ir.Op.Float64Abs, HtF(-inf), HtF(inf)),
        HtC1(helios_ir.Op.Float64Sqrt, HtF(4.0), HtF(2.0)),
        HtC1(helios_ir.Op.Float64Sqrt, HtF(-1.0), HtAnyNaN),
        HtC1(helios_ir.Op.Float64Sqrt, HtF(-0.0), HtF(-0.0)),
        HtC1(helios_ir.Op.Float64Sqrt, HtF(inf), HtF(inf)),
        HtC1(helios_ir.Op.Float64Floor, HtF(-0.5), HtF(-1.0)),
        HtC1(helios_ir.Op.Float64Floor, HtF(-0.0), HtF(-0.0)),
        HtC1(helios_ir.Op.Float64Floor, HtF(HtTwo53), HtF(HtTwo53)),
        HtC1(helios_ir.Op.Float64Floor, HtF(1.5), HtF(1.0)),
        HtC1(helios_ir.Op.Float64Ceil, HtF(-0.5), HtF(-0.0)),
        HtC1(helios_ir.Op.Float64Ceil, HtF(0.5), HtF(1.0)),
        HtC1(helios_ir.Op.Float64Ceil, HtF(-inf), HtF(-inf)),
        HtC1(helios_ir.Op.Float64Trunc, HtF(-1.5), HtF(-1.0)),
        HtC1(helios_ir.Op.Float64Trunc, HtF(-0.5), HtF(-0.0)),
        HtC1(helios_ir.Op.Float64Trunc, HtF(nan), HtAnyNaN),
        HtC1(helios_ir.Op.Float64Round, HtF(0.5), HtF(1.0)),
        HtC1(helios_ir.Op.Float64Round, HtF(-0.5), HtF(-0.0)),
        HtC1(helios_ir.Op.Float64Round, HtF(2.5), HtF(3.0)),
        HtC1(helios_ir.Op.Float64Round, HtF(-2.5), HtF(-2.0)),
        HtC1(helios_ir.Op.Float64Round, HtF(0.49999999999999994), HtF(0.0)),
        HtC1(helios_ir.Op.Float64Round, HtF(-0.4), HtF(-0.0)),
        HtC1(helios_ir.Op.Float64Round, HtF(nan), HtAnyNaN),
        HtC1(helios_ir.Op.Float64Round, HtF(HtTwo53), HtF(HtTwo53)),
        HtC1(helios_ir.Op.Float64Round, HtF(-inf), HtF(-inf)),
        HtC1(helios_ir.Op.Float64Fround, HtF(1.1), HtF(1.100000023841858)),
        HtC1(helios_ir.Op.Float64Fround, HtF(nan), HtAnyNaN),
        HtC1(helios_ir.Op.Float64Fround, HtF(340282356779733661637539395458142568448.0), HtF(inf)),
        HtC1(helios_ir.Op.Float64Fround, HtF(16777217.0), HtF(16777216.0)),
        HtC1(helios_ir.Op.Float64Fround, HtF(-0.0), HtF(-0.0)),
        HtC1(helios_ir.Op.Float64Fround, HtF(1e-46), HtF(0.0)),
        HtC2(helios_ir.Op.Float64Eq, HtF(nan), HtF(nan), 0),
        HtC2(helios_ir.Op.Float64Eq, HtF(-0.0), HtF(0.0), 1),
        HtC2(helios_ir.Op.Float64Ne, HtF(nan), HtF(nan), 1),
        HtC2(helios_ir.Op.Float64Ne, HtF(HtTwo31), HtF(HtTwo31), 0),
        HtC2(helios_ir.Op.Float64Lt, HtF(nan), HtF(1.0), 0),
        HtC2(helios_ir.Op.Float64Lt, HtF(-inf), HtF(inf), 1),
        HtC2(helios_ir.Op.Float64Le, HtF(-0.0), HtF(0.0), 1),
        HtC2(helios_ir.Op.Float64Le, HtF(1.0), HtF(nan), 0),
        HtC1(helios_ir.Op.Float64IsInt32, HtF(-0.0), 0),
        HtC1(helios_ir.Op.Float64IsInt32, HtF(2147483647.0), 1),
        HtC1(helios_ir.Op.Float64IsInt32, HtF(HtTwo31), 0),
        HtC1(helios_ir.Op.Float64IsInt32, HtF(-2147483648.0), 1),
        HtC1(helios_ir.Op.Float64IsInt32, HtF(1.5), 0),
        HtC1(helios_ir.Op.Float64IsInt32, HtF(nan), 0),
        HtC1(helios_ir.Op.Float64IsInt32, HtF(inf), 0),
        HtC1(helios_ir.Op.Float64IsNaN, HtF(nan), 1),
        HtC1(helios_ir.Op.Float64IsNaN, HtF(inf), 0),
        HtC1(helios_ir.Op.TruncateFloat64ToInt32, HtF(nan), HtI(0)),
        HtC1(helios_ir.Op.TruncateFloat64ToInt32, HtF(inf), HtI(0)),
        HtC1(helios_ir.Op.TruncateFloat64ToInt32, HtF(-0.0), HtI(0)),
        HtC1(helios_ir.Op.TruncateFloat64ToInt32, HtF(HtTwo31), HtI(HtMinI)),
        HtC1(helios_ir.Op.TruncateFloat64ToInt32, HtF(HtTwo32m1), HtI(-1)),
        HtC1(helios_ir.Op.TruncateFloat64ToInt32, HtF(HtTwo53), HtI(0)),
        HtC1(helios_ir.Op.TruncateFloat64ToInt32, HtF(-1.9), HtI(-1)),
        HtC1(helios_ir.Op.TruncateFloat64ToInt32, HtF(2147483648.7), HtI(HtMinI)),
    ]
}

// The word, bit, conversion, boxing, tag and address cases.
HtOtherCases(): [72]HtCase {
    max: u64 = 0xFFFF_FFFF_FFFF_FFFF
    obj9 := (u64(word.TagObject) << 48) | 9
    return [
        HtC2(helios_ir.Op.Word64Add, max, 1, 0),
        HtC2(helios_ir.Op.Word64Sub, 0, 1, max),
        HtC2(helios_ir.Op.Word64Mul, 0x1_0000_0000, 0x1_0000_0000, 0),
        HtC2(helios_ir.Op.Word64And, max, 0xF0, 0xF0),
        HtC2(helios_ir.Op.Word64Or, 0xF0, 0x0F, 0xFF),
        HtC2(helios_ir.Op.Word64Xor, max, 1, max - 1),
        HtC2(helios_ir.Op.Word64Shl, 1, 64, 1),
        HtC2(helios_ir.Op.Word64Shl, 1, 63, 0x8000_0000_0000_0000),
        HtC2(helios_ir.Op.Word64Shr, 0x8000_0000_0000_0000, 63, 1),
        HtC2(helios_ir.Op.Word64Eq, max, max, 1),
        HtC2(helios_ir.Op.Word64Lt, 0, max, 1),
        HtC2(helios_ir.Op.Word64Le, max, 0, 0),
        HtC1(helios_ir.Op.BitNot, 0, 1),
        HtC1(helios_ir.Op.BitNot, 1, 0),
        HtC2(helios_ir.Op.BitAnd, 1, 0, 0),
        HtC2(helios_ir.Op.BitOr, 0, 1, 1),
        HtC2(helios_ir.Op.BitXor, 1, 1, 0),
        HtCase(op: helios_ir.Op.Select, imm: 0, a: 1, b: 5, c: 6, want: 5),
        HtCase(op: helios_ir.Op.Select, imm: 0, a: 0, b: 5, c: 6, want: 6),
        HtC1(helios_ir.Op.Int32ToFloat64, HtI(HtMinI), HtF(-2147483648.0)),
        HtC1(helios_ir.Op.Uint32ToFloat64, 0xFFFF_FFFF, HtF(HtTwo32m1)),
        HtC1(helios_ir.Op.Int32ToUint32, HtI(-1), 0xFFFF_FFFF),
        HtC1(helios_ir.Op.Uint32ToInt32, 0x8000_0000, HtI(HtMinI)),
        HtC1(helios_ir.Op.Int32ToWord64, HtI(-1), max),
        HtC1(helios_ir.Op.Uint32ToWord64, 0xFFFF_FFFF, 0xFFFF_FFFF),
        HtC1(helios_ir.Op.Word64ToInt32, 0x1_0000_0005, HtI(5)),
        HtC1(helios_ir.Op.Index32ToWord64, 0xFFFF_FFFF, 0xFFFF_FFFF),
        HtC1(helios_ir.Op.BitToInt32, 1, HtI(1)),
        HtC1(helios_ir.Op.BoxInt32, HtI(-1), 0xFFF9_0000_FFFF_FFFF),
        HtC1(helios_ir.Op.BoxInt32, HtI(HtMinI), 0xFFF9_0000_8000_0000),
        HtC1(helios_ir.Op.BoxUint32, 0x8000_0000, HtF(HtTwo31)),
        HtC1(helios_ir.Op.BoxUint32, 0xFFFF_FFFF, HtF(HtTwo32m1)),
        HtC1(helios_ir.Op.BoxUint32, 5, 0xFFF9_0000_0000_0005),
        HtC1(helios_ir.Op.BoxFloat64, HtF(math.Nan), word.CanonicalNaN),
        HtC1(helios_ir.Op.BoxFloat64, HtF(-0.0), 0x8000_0000_0000_0000),
        HtC1(helios_ir.Op.BoxFloat64, HtF(HtTwo53), HtF(HtTwo53)),
        HtC1(helios_ir.Op.BoxBit, 1, word.True),
        HtC1(helios_ir.Op.BoxBit, 0, word.False),
        HtCI(helios_ir.Op.BoxIndex, u64(u8(helios_ir.TagKind.String)), 7, 0xFFFC_0000_0000_0007),
        HtCI(helios_ir.Op.BoxIndex, u64(u8(helios_ir.TagKind.Object)), 0, 0xFFFB_0000_0000_0000),
        HtC1(helios_ir.Op.UnboxInt32, 0xFFF9_0000_8000_0000, HtI(HtMinI)),
        HtC1(helios_ir.Op.UnboxFloat64, 0xFFF9_0000_FFFF_FFFF, HtF(-1.0)),
        HtC1(helios_ir.Op.UnboxFloat64, HtF(0.5), HtF(0.5)),
        HtC1(helios_ir.Op.UnboxBit, word.True, 1),
        HtC1(helios_ir.Op.UnboxBit, word.False, 0),
        HtC1(helios_ir.Op.UnboxIndex, obj9, 9),
        HtCI(helios_ir.Op.TagTest, u64(u8(helios_ir.TagKind.Int32)), 0xFFF9_0000_0000_0001, 1),
        HtCI(helios_ir.Op.TagTest, u64(u8(helios_ir.TagKind.Double)), 0xFFF9_0000_0000_0001, 0),
        HtCI(helios_ir.Op.TagTest, u64(u8(helios_ir.TagKind.Number)), HtF(-0.0), 1),
        HtCI(helios_ir.Op.TagTest, u64(u8(helios_ir.TagKind.String)), 0xFFFC_0000_0000_0003, 1),
        HtCI(helios_ir.Op.TagTest, u64(u8(helios_ir.TagKind.Symbol)), 0xFFFD_0000_0000_0003, 1),
        HtCI(helios_ir.Op.TagTest, u64(u8(helios_ir.TagKind.BigInt)), 0xFFFE_0000_0000_0003, 1),
        HtCI(helios_ir.Op.TagTest, u64(u8(helios_ir.TagKind.Object)), obj9, 1),
        HtCI(helios_ir.Op.TagTest, u64(u8(helios_ir.TagKind.Undefined)), word.Undefined, 1),
        HtCI(helios_ir.Op.TagTest, u64(u8(helios_ir.TagKind.Null)), word.Undefined, 0),
        HtCI(helios_ir.Op.TagTest, u64(u8(helios_ir.TagKind.Nullish)), word.Null, 1),
        HtCI(helios_ir.Op.TagTest, u64(u8(helios_ir.TagKind.Boolean)), word.True, 1),
        HtCI(helios_ir.Op.TagTest, u64(u8(helios_ir.TagKind.Hole)), word.Hole, 1),
        HtCI(helios_ir.Op.TagTest, u64(u8(helios_ir.TagKind.Sentinel)), word.Exc, 1),
        HtCI(helios_ir.Op.TagTest, u64(u8(helios_ir.TagKind.Term)), word.Exc, 0),
        HtCI(helios_ir.Op.TagTest, u64(u8(helios_ir.TagKind.Reference)), obj9, 1),
        HtCI(helios_ir.Op.TagTest, u64(u8(helios_ir.TagKind.Reference)), HtF(HtTwo31), 0),
        HtC2(helios_ir.Op.TaggedEq, 0xFFF9_0000_0000_0001, 0xFFF9_0000_0000_0001, 1),
        HtC2(helios_ir.Op.TaggedEq, HtF(0.0), HtF(-0.0), 0),
        HtC1(helios_ir.Op.DecodeIndex, 2, InterpCageBase + 16),
        HtC1(helios_ir.Op.DataAddr, 8, InterpDataBase + 8),
        HtC2(helios_ir.Op.AddrAdd, InterpCageBase, 8, InterpCageBase + 8),
        HtCI(helios_ir.Op.CageMask, 0xFF, 0x1234, 0x34),
        HtC2(helios_ir.Op.IndexClamp, 5, 3, 0),
        HtC2(helios_ir.Op.IndexClamp, 2, 3, 2),
        HtC1(helios_ir.Op.Copy, HtF(-0.0), HtF(-0.0)),
        HtCase(op: helios_ir.Op.Refine, imm: u64(u8(helios_ir.CmpCode.Lt)), a: HtI(3), b: HtI(9), c: 0, want: HtI(3)),
    ]
}

// The constant cases: each keeps its immediate, cut to its representation.
HtConstCases(): [7]HtCase {
    return [
        HtCI(helios_ir.Op.ConstInt32, 0xFFFF_FFFF_8000_0000, 0, 0x8000_0000),
        HtCI(helios_ir.Op.ConstUint32, 0x1_FFFF_FFFF, 0, 0xFFFF_FFFF),
        HtCI(helios_ir.Op.ConstFloat64, HtF(-0.0), 0, HtF(-0.0)),
        HtCI(helios_ir.Op.ConstBit, 3, 0, 1),
        HtCI(helios_ir.Op.ConstWord64, 0xFFFF_FFFF_FFFF_FFFF, 0, 0xFFFF_FFFF_FFFF_FFFF),
        HtCI(helios_ir.Op.ConstTagged, word.Hole, 0, word.Hole),
        HtCI(helios_ir.Op.ConstIndex32, 0x1_0000_0002, 0, 2),
    ]
}

// More boundary cases (review R27): ToInt32 of large and negative magnitudes (1e20 is 2^20 x 5^20, and 5^20 mod
// 2^12 is 1585, so its residue is 1585 x 2^20), remainders with negative divisors, powers of negative bases, and
// the largest uint32 that boxes as an int32.
HtMoreCases(): [16]HtCase {
    inf := math.Inf
    return [
        HtC1(helios_ir.Op.TruncateFloat64ToInt32, HtF(1e20), HtI(1661992960)),
        HtC1(helios_ir.Op.TruncateFloat64ToInt32, HtF(-inf), HtI(0)),
        HtC1(helios_ir.Op.TruncateFloat64ToInt32, HtF(-2147483648.5), HtI(HtMinI)),
        HtC1(helios_ir.Op.TruncateFloat64ToInt32, HtF(-2147483649.0), HtI(HtMaxI)),
        HtC1(helios_ir.Op.TruncateFloat64ToInt32, HtF(9223372036854775808.0), HtI(0)),
        HtC1(helios_ir.Op.TruncateFloat64ToInt32, HtF(4294967301.0), HtI(5)),
        HtC2(helios_ir.Op.Float64Mod, HtF(-5.5), HtF(-2.0), HtF(-1.5)),
        HtC2(helios_ir.Op.Float64Mod, HtF(5.5), HtF(-2.0), HtF(1.5)),
        HtC2(helios_ir.Op.Float64Mod, HtF(inf), HtF(inf), HtAnyNaN),
        HtC2(helios_ir.Op.Float64Pow, HtF(-8.0), HtF(1.0 / 3.0), HtAnyNaN),
        HtC2(helios_ir.Op.Float64Pow, HtF(-2.0), HtF(3.0), HtF(-8.0)),
        HtC2(helios_ir.Op.Float64Pow, HtF(-0.0), HtF(3.0), HtF(-0.0)),
        HtC2(helios_ir.Op.Float64Pow, HtF(-inf), HtF(-1.0), HtF(-0.0)),
        HtC2(helios_ir.Op.Float64Pow, HtF(-inf), HtF(3.0), HtF(-inf)),
        HtC1(helios_ir.Op.BoxUint32, 0x7FFF_FFFF, 0xFFF9_0000_7FFF_FFFF),
        HtC2(helios_ir.Op.Int32Sar, HtI(HtMinI), HtI(-1), HtI(-1)),
    ]
}

test "L7-31 interpreter: ToInt32 of large magnitudes, remainders and powers of negative operands" {
    cases := HtMoreCases()
    Assert(HtFirstFailure(&cases) == -1)
}

test "L7-31 interpreter: every int32 and uint32 op on its boundary values" {
    cases := HtInt32Cases()
    Assert(HtFirstFailure(&cases) == -1)
}

test "L7-31 interpreter: every double op on minus zero, NaN, the infinities, 2^31, 2^32 - 1 and 2^53" {
    cases := HtFloatCases()
    Assert(HtFirstFailure(&cases) == -1)
}

test "L7-31 interpreter: word, bit, conversion, boxing, tag and address ops on their boundary values" {
    cases := HtOtherCases()
    Assert(HtFirstFailure(&cases) == -1)
    consts := HtConstCases()
    Assert(HtFirstFailure(&consts) == -1)
}

// The ops tests_interp.mk's graphs run (the interpreter's skeleton and control semantics).
const HtGraphOps: [59]helios_ir.Op = [
    helios_ir.Op.Param, helios_ir.Op.OsrValue, helios_ir.Op.Phi, helios_ir.Op.Int32AddChecked,
    helios_ir.Op.Int32SubChecked, helios_ir.Op.Int32MulChecked, helios_ir.Op.Int32NegChecked,
    helios_ir.Op.Int32DivChecked, helios_ir.Op.Int32ModChecked, helios_ir.Op.ToBoolean, helios_ir.Op.TypeOf,
    helios_ir.Op.RematObject, helios_ir.Op.RematArguments, helios_ir.Op.LoadField, helios_ir.Op.StoreField,
    helios_ir.Op.LoadElement, helios_ir.Op.StoreElement, helios_ir.Op.LoadTypedArray, helios_ir.Op.StoreTypedArray,
    helios_ir.Op.LoadRaw, helios_ir.Op.StoreRaw, helios_ir.Op.LoadGlobal, helios_ir.Op.StoreGlobal,
    helios_ir.Op.LoadIntrinsic, helios_ir.Op.LoadShapePrototype, helios_ir.Op.StringLength, helios_ir.Op.StringCodeUnit, helios_ir.Op.Atomic,
    helios_ir.Op.AllocObject, helios_ir.Op.AllocArray, helios_ir.Op.AllocCell, helios_ir.Op.AllocArguments,
    helios_ir.Op.CallJs, helios_ir.Op.ConstructJs, helios_ir.Op.CallFast, helios_ir.Op.CallRuntime,
    helios_ir.Op.CallStub, helios_ir.Op.CallGeneric, helios_ir.Op.Poll, helios_ir.Op.Guard, helios_ir.Op.CheckTag,
    helios_ir.Op.CheckShape, helios_ir.Op.CheckElementsKind, helios_ir.Op.CheckBounds, helios_ir.Op.CheckNotHole,
    helios_ir.Op.CheckFunction, helios_ir.Op.CheckSameRealm, helios_ir.Op.CheckNotDetached,
    helios_ir.Op.CheckBrandRange, helios_ir.Op.LoadPropPoly, helios_ir.Op.LoadPropMega, helios_ir.Op.Jump,
    helios_ir.Op.Branch, helios_ir.Op.Switch, helios_ir.Op.Return, helios_ir.Op.ReturnSentinel, helios_ir.Op.Exit,
    helios_ir.Op.Copy, helios_ir.Op.ConstTagged,
]

// True when some case or graph test names `op`.
HtCovered(op: helios_ir.Op): bool {
    for k in HtInt32Cases() {
        if k.op == op {
            return true
        }
    }
    for k in HtFloatCases() {
        if k.op == op {
            return true
        }
    }
    for k in HtOtherCases() {
        if k.op == op {
            return true
        }
    }
    for k in HtConstCases() {
        if k.op == op {
            return true
        }
    }
    for g in HtGraphOps {
        if g == op {
            return true
        }
    }
    return false
}

test "L7-31 interpreter: every op of the table has a boundary case or a graph test, or is a vector op" {
    for i in 0..helios_ir.OpCount {
        op := helios_ir.OpTable[i].op
        // The vector ops, which the model leaves Unsupported, have a graph test of that outcome.
        Assert(HtCovered(op) || InterpIsVector(op))
        // EvalPure also evaluates Refine, whose only additional constraint is its placement.
        pure := (helios_ir.Info(op).pure || op == helios_ir.Op.Refine) && !InterpIsVector(op)
        evaluated := EvalPure(op, 0, 0, 0, 0).IsSome()
        Assert(pure == evaluated)
    }
}
