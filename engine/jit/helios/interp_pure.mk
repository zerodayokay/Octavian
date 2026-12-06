// Why: Evaluates pure Helios IR arithmetic, bitwise, floating-point, conversion, and value-tag operations in total panic-free Mk.
// What: `TagIs` and `EvalPure`, plus internal total math/conversion helpers (`InterpDivI32`, `InterpModI32`, `InterpPowF64`, `InterpRoundF64`, `InterpFroundF64`, `InterpNumberOf`).
// How: Represents values uniformly in 64 bits with wrapping integer math, masked shifts, guarded divisions, and exact ECMAScript `Math` semantics (`pow`, `round`, `min`, `max`, `fround`) so no input triggers a trap or panic.

import helios_ir
import oct_heap.word
import std.math

// The model's cage base and data-cage base: DecodeIndex and DataAddr add them, as the machine does.
const InterpCageBase: u64 = 0x0000_1000_0000_0000
const InterpDataBase: u64 = 0x0000_4000_0000_0000

// Int32 and Uint32 views of a value and back.
InterpAsI32(v: u64): i32 {
    return Trunc[i32](v)
}

InterpAsU32(v: u64): u32 {
    return Trunc[u32](v)
}

InterpOfI32(x: i32): u64 {
    return u64(Trunc[u32](x))
}

InterpOfU32(x: u32): u64 {
    return u64(x)
}

InterpOfBool(b: bool): u64 {
    return if b { 1 } else { 0 }
}

InterpAsF64(v: u64): f64 {
    return f64.FromBits(v)
}

InterpOfF64(x: f64): u64 {
    return x.Bits()
}

// The exact int64 result of an int32 operation, for the Fits predicates.
InterpFitsI32(x: i64): bool {
    return x >= -2147483648 && x <= 2147483647
}

// Int32Div's definition: truncated, 0 for a zero divisor, the dividend for -2^31 / -1.
InterpDivI32(a: i32, b: i32): i32 {
    if b == 0 {
        return 0
    }
    if a == -2147483648 && b == -1 {
        return a
    }
    return a / b
}

// Int32Mod's definition: the remainder with the dividend's sign, 0 for a zero divisor and for -2^31 % -1.
InterpModI32(a: i32, b: i32): i32 {
    if b == 0 || (a == -2147483648 && b == -1) {
        return 0
    }
    return a % b
}

// ECMA-262 Number::exponentiate (6.1.6.1.3): C99's pow differs for a NaN exponent and for |base| 1 to an infinity.
InterpPowF64(x: f64, y: f64): f64 {
    // Step 1: a NaN exponent gives NaN (C99 gives 1 for a base of 1).
    if y != y {
        return math.Nan
    }
    // Step 2: a zero exponent gives 1, NaN base included.
    if y == 0.0 {
        return 1.0
    }
    // Steps 7 and 8: |base| 1 to an infinite exponent is NaN (C99 gives 1).
    if (x == 1.0 || x == -1.0) && (y == math.Inf || y == -math.Inf) {
        return math.Nan
    }
    // The remaining steps agree with C99's pow.
    return math.Pow(x, y)
}

// Math.min(a, b) (ECMA-262 21.3.2.25): NaN wins, and -0 is below +0.
InterpMinF64(a: f64, b: f64): f64 {
    if a != a || b != b {
        return math.Nan
    }
    if a == 0.0 && b == 0.0 {
        return f64.FromBits(a.Bits() | b.Bits())
    }
    return if a < b { a } else { b }
}

// Math.max(a, b) (ECMA-262 21.3.2.24): NaN wins, and +0 is above -0.
InterpMaxF64(a: f64, b: f64): f64 {
    if a != a || b != b {
        return math.Nan
    }
    if a == 0.0 && b == 0.0 {
        return f64.FromBits(a.Bits() & b.Bits())
    }
    return if a > b { a } else { b }
}

// Math.round(x) (ECMA-262 21.3.2.28): the nearest integer, halves toward +infinity, -0 for x in [-0.5, -0].
InterpRoundF64(x: f64): f64 {
    // Steps 1 to 3: NaN, the infinities and the zeros are returned as they are; so are the integers (|x| >= 2^52).
    if x != x || x == math.Inf || x == -math.Inf || x == 0.0 || math.Abs(x) >= 4503599627370496.0 {
        return x
    }
    f := math.Floor(x)
    r := if x - f >= 0.5 { f + 1.0 } else { f }
    // Step 4: a result of zero from a negative x is -0.
    if r == 0.0 && x < 0.0 {
        return -0.0
    }
    return r
}

// Math.fround(x) (ECMA-262 21.3.2.17): x rounded to the nearest float (ties to even), as a double.
InterpFroundF64(x: f64): f64 {
    if x != x {
        return x
    }
    // At or past the midpoint between the largest float and 2^128 the float is an infinity.
    if math.Abs(x) >= 340282356779733661637539395458142568448.0 {
        return if x > 0.0 { math.Inf } else { -math.Inf }
    }
    return f64(Cast[f32](x))
}

// Float64IsInt32's definition.
InterpIsInt32F64(x: f64): bool {
    if x != x || x < -2147483648.0 || x > 2147483647.0 {
        return false
    }
    if x == 0.0 {
        return x.Bits() == 0
    }
    return math.Floor(x) == x
}

// The value word of reference kind `k` with cage index `idx`, built without assuming nonzero indices: the
// interpreter must not panic on a graph's zero index.
InterpRefWord(k: helios_ir.TagKind, idx: u32): u64 {
    tag := match k {
        .String { word.TagString }
        .Symbol { word.TagSymbol }
        .BigInt { word.TagBigInt }
        _ { word.TagObject }
    }
    return (u64(tag) << 48) | u64(idx)
}

/// True when value word `w` is of tag class `k`.
export TagIs(k: helios_ir.TagKind, w: u64): bool {
    return match k {
        .Int32 { word.IsInt32(w) }
        .Double { word.IsDouble(w) }
        .Number { word.IsNumber(w) }
        .String { word.IsString(w) }
        .Symbol { word.IsSymbol(w) }
        .BigInt { word.IsBigInt(w) }
        .Object { word.IsObject(w) }
        .Undefined { w == word.Undefined }
        .Null { w == word.Null }
        .Nullish { w == word.Undefined || w == word.Null }
        .Boolean { w == word.True || w == word.False }
        .Hole { w == word.Hole }
        .Sentinel { w == word.Exc || w == word.Term }
        .Term { w == word.Term }
        .Reference { word.IsReference(w) }
    }
}

// The tag kind immediate `imm` names, or none past the enum.
InterpTagOf(imm: u64): ?helios_ir.TagKind {
    if imm >= u64(Trunc[u32](helios_ir.TagKindCount)) {
        return none
    }
    return some(Cast[helios_ir.TagKind](Trunc[u8](imm)))
}

// The number a value word holds, as a double (UnboxFloat64's definition).
InterpNumberOf(w: u64): f64 {
    if word.IsInt32(w) {
        return f64(word.UnboxInt32(w))
    }
    return word.UnboxDouble(w)
}

// BoxUint32's definition.
InterpBoxU32(x: u32): u64 {
    if x < 0x8000_0000 {
        return word.BoxInt32(Trunc[i32](x))
    }
    return word.Box(f64(x))
}

/// The result of pure op `op` with immediate `imm` on operand values `a`, `b`, `c` (unused ones 0), or none when
/// `op` is not a pure op this function evaluates (memory, calls, checks, terminators, phis and parameters are the
/// interpreter's, vectors are not modelled). Total: no operand values make it panic.
export EvalPure(op: helios_ir.Op, imm: u64, a: u64, b: u64, c: u64): ?u64 {
    if r := InterpEvalInt(op, a, b) {
        return some(r)
    }
    if r := InterpEvalFloat(op, a, b) {
        return some(r)
    }
    return InterpEvalOther(op, imm, a, b, c)
}

// The Int32, Uint32 and Word64 ops, with their predicates.
InterpEvalInt(op: helios_ir.Op, a: u64, b: u64): ?u64 {
    x := InterpAsI32(a)
    y := InterpAsI32(b)
    r: u64 = match op {
        .Int32Add { InterpOfI32(x +% y) }
        .Int32Sub { InterpOfI32(x -% y) }
        .Int32Mul { InterpOfI32(x *% y) }
        .Int32Div { InterpOfI32(InterpDivI32(x, y)) }
        .Int32Mod { InterpOfI32(InterpModI32(x, y)) }
        .Int32Neg { InterpOfI32(0 -% x) }
        .Int32And { InterpOfI32(x & y) }
        .Int32Or { InterpOfI32(x | y) }
        .Int32Xor { InterpOfI32(x ^ y) }
        .Int32Not { InterpOfI32(~x) }
        .Int32Shl { InterpOfU32(InterpAsU32(a) << (InterpAsU32(b) & 31)) }
        .Int32Sar { InterpOfI32(x >> (InterpAsU32(b) & 31)) }
        .Int32Shr { InterpOfU32(InterpAsU32(a) >> (InterpAsU32(b) & 31)) }
        .Int32Min { InterpOfI32(if x < y { x } else { y }) }
        .Int32Max { InterpOfI32(if x > y { x } else { y }) }
        .Int32Clz { u64(Trunc[u32](math.LeadingZeros32(InterpAsU32(a)))) }
        .Int32AddFits { InterpOfBool(InterpFitsI32(i64(x) + i64(y))) }
        .Int32SubFits { InterpOfBool(InterpFitsI32(i64(x) - i64(y))) }
        .Int32MulFits { InterpOfBool(InterpFitsI32(i64(x) * i64(y))) }
        .Int32NegFits { InterpOfBool(x != -2147483648) }
        .Int32MulNotMinusZero { InterpOfBool(!((x == 0 || y == 0) && (x < 0 || y < 0))) }
        .Int32DivFits { InterpOfBool(y != 0 && !(x == -2147483648 && y == -1) && InterpModI32(x, y) == 0) }
        .Int32DivNotMinusZero { InterpOfBool(!(x == 0 && y < 0)) }
        .Int32ModFits { InterpOfBool(y != 0) }
        .Int32ModNotMinusZero { InterpOfBool(!(y != 0 && x < 0 && InterpModI32(x, y) == 0)) }
        .Int32Eq { InterpOfBool(x == y) }
        .Int32Ne { InterpOfBool(x != y) }
        .Int32Lt { InterpOfBool(x < y) }
        .Int32Le { InterpOfBool(x <= y) }
        .Uint32Eq { InterpOfBool(InterpAsU32(a) == InterpAsU32(b)) }
        .Uint32Lt { InterpOfBool(InterpAsU32(a) < InterpAsU32(b)) }
        .Uint32Le { InterpOfBool(InterpAsU32(a) <= InterpAsU32(b)) }
        .Uint32FitsInt32 { InterpOfBool(InterpAsU32(a) < 0x8000_0000) }
        .Word64Add { a +% b }
        .Word64Sub { a -% b }
        .Word64Mul { a *% b }
        .Word64And { a & b }
        .Word64Or { a | b }
        .Word64Xor { a ^ b }
        .Word64Shl { a << (b & 63) }
        .Word64Shr { a >> (b & 63) }
        .Word64Eq { InterpOfBool(a == b) }
        .Word64Lt { InterpOfBool(a < b) }
        .Word64Le { InterpOfBool(a <= b) }
        _ { return none }
    }
    return some(r)
}

// The Float64 ops.
InterpEvalFloat(op: helios_ir.Op, a: u64, b: u64): ?u64 {
    x := InterpAsF64(a)
    y := InterpAsF64(b)
    r: u64 = match op {
        .Float64Add { InterpOfF64(x + y) }
        .Float64Sub { InterpOfF64(x - y) }
        .Float64Mul { InterpOfF64(x * y) }
        .Float64Div { InterpOfF64(x / y) }
        .Float64Mod { InterpOfF64(math.Mod(x, y)) }
        .Float64Pow { InterpOfF64(InterpPowF64(x, y)) }
        .Float64Min { InterpOfF64(InterpMinF64(x, y)) }
        .Float64Max { InterpOfF64(InterpMaxF64(x, y)) }
        .Float64Neg { a ^ 0x8000_0000_0000_0000 }
        .Float64Abs { a & 0x7FFF_FFFF_FFFF_FFFF }
        .Float64Sqrt { InterpOfF64(math.Sqrt(x)) }
        .Float64Floor { InterpOfF64(math.Floor(x)) }
        .Float64Ceil { InterpOfF64(math.Ceil(x)) }
        .Float64Trunc { InterpOfF64(math.RoundToZero(x)) }
        .Float64Round { InterpOfF64(InterpRoundF64(x)) }
        .Float64Fround { InterpOfF64(InterpFroundF64(x)) }
        .Float64Eq { InterpOfBool(x == y) }
        .Float64Ne { InterpOfBool(!(x == y)) }
        .Float64Lt { InterpOfBool(x < y) }
        .Float64Le { InterpOfBool(x <= y) }
        .Float64IsInt32 { InterpOfBool(InterpIsInt32F64(x)) }
        .Float64IsNaN { InterpOfBool(x != x) }
        _ { return none }
    }
    return some(r)
}

// Bits, select, conversions, boxing, tags and addresses.
InterpEvalOther(op: helios_ir.Op, imm: u64, a: u64, b: u64, c: u64): ?u64 {
    r: u64 = match op {
        .Copy | .Refine { a }
        .BitNot { InterpOfBool(a == 0) }
        .BitAnd { InterpOfBool(a != 0 && b != 0) }
        .BitOr { InterpOfBool(a != 0 || b != 0) }
        .BitXor { InterpOfBool((a != 0) != (b != 0)) }
        .Select { if a != 0 { b } else { c } }
        .Int32ToFloat64 { InterpOfF64(f64(InterpAsI32(a))) }
        .Uint32ToFloat64 { InterpOfF64(f64(InterpAsU32(a))) }
        .Int32ToUint32 | .Uint32ToInt32 | .Word64ToInt32 | .Index32ToWord64 { u64(InterpAsU32(a)) }
        .TruncateFloat64ToInt32 { InterpOfI32(math.WrapI32(InterpAsF64(a))) }
        .Int32ToWord64 { Trunc[u64](i64(InterpAsI32(a))) }
        .Uint32ToWord64 { u64(InterpAsU32(a)) }
        .BitToInt32 { InterpOfBool(a != 0) }
        .BoxInt32 { word.BoxInt32(InterpAsI32(a)) }
        .BoxUint32 { InterpBoxU32(InterpAsU32(a)) }
        .BoxFloat64 { word.Box(InterpAsF64(a)) }
        .BoxBit { word.BoxBool(a != 0) }
        .BoxIndex { InterpRefWord(InterpTagOf(imm) else { helios_ir.TagKind.Object }, InterpAsU32(a)) }
        .UnboxInt32 | .UnboxIndex { u64(InterpAsU32(a)) }
        .UnboxFloat64 { InterpOfF64(InterpNumberOf(a)) }
        .UnboxBit { InterpOfBool(a == word.True) }
        .TagTest { InterpOfBool(TagIs(InterpTagOf(imm) else { return none }, a)) }
        .TaggedEq { InterpOfBool(a == b) }
        .DecodeIndex { InterpCageBase +% (u64(InterpAsU32(a)) << 3) }
        .DataAddr { InterpDataBase +% a }
        .AddrAdd { a +% b }
        .CageMask { a & imm }
        .IndexClamp { if a < b { a } else { 0 } }
        .ConstInt32 | .ConstUint32 | .ConstIndex32 { u64(Trunc[u32](imm)) }
        .ConstBit { imm & 1 }
        .ConstFloat64 | .ConstWord64 | .ConstTagged { imm }
        _ { return none }
    }
    return some(r)
}
