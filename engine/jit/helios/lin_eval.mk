// Why: Evaluates pure Helios IR operations on constant operands for constant folding in total, panic-free Mk arithmetic.
// What: Internal evaluation and constant-inspection helpers (`LinNaNBits`, `LinCanonF64`, `LinCanonBits`, `LinDiv`, `LinMod`, `LinEvalInt32`, `LinEvalWord`, `LinEvalFloat`, `LinEvalConv`, `LinEval`, `LinCheckOf`, `LinConstValue`, `LinConstOp`).
// How: Canonicalizes every folded `Float64` NaN to `word.CanonicalNaN`, matches builtin `Math` cores, masks shifts, guards divisions, leaves `ConstIndex32` unfolded so collector root tables stay valid, and serves as the dual to `interp_pure.mk`.

import helios_ir
import jsmath = oct_exec.builtins.math
import oct_heap.word
import std.math

// The canonical NaN (`word.CanonicalNaN`), the only NaN a folded double may hold.
const LinNaNBits: u64 = word.CanonicalNaN

// The bits of `x`, with any NaN made canonical.
LinCanonF64(x: f64): u64 {
    return if x != x { LinNaNBits } else { x.Bits() }
}

// The bits `v`, with any NaN made canonical: for bit-level float ops (negation, absolute value).
LinCanonBits(v: u64): u64 {
    return LinCanonF64(f64.FromBits(v))
}

LinI32(v: u64): i32 {
    return Trunc[i32](v)
}

LinU32(v: u64): u32 {
    return Trunc[u32](v)
}

LinF64(v: u64): f64 {
    return f64.FromBits(v)
}

LinOfI32(x: i32): u64 {
    return u64(Trunc[u32](x))
}

LinOfBool(b: bool): u64 {
    return if b { 1 } else { 0 }
}

// True when the exact result `x` of an int32 operation fits an int32.
LinFits(x: i64): bool {
    return x >= -2147483648 && x <= 2147483647
}

// Int32Div's definition: truncated; 0 for a zero divisor; the dividend for -2^31 / -1 (Mk's `/` would trap on both).
LinDiv(a: i32, b: i32): i32 {
    if b == 0 {
        return 0
    }
    if a == -2147483648 && b == -1 {
        return a
    }
    return a / b
}

// Int32Mod's definition: the remainder with the dividend's sign; 0 for a zero divisor and for -2^31 % -1.
LinMod(a: i32, b: i32): i32 {
    if b == 0 || (a == -2147483648 && b == -1) {
        return 0
    }
    return a % b
}

// Float64IsInt32's definition: an integer in [-2^31, 2^31) that is not -0.
LinIsInt32(x: f64): bool {
    if x != x || x < -2147483648.0 || x > 2147483647.0 {
        return false
    }
    if x == 0.0 {
        return x.Bits() == 0
    }
    return math.Floor(x) == x
}

// The int32 and uint32 ops and their predicates; none for any other op.
LinEvalInt32(op: helios_ir.Op, a: u64, b: u64): ?u64 {
    x := LinI32(a)
    y := LinI32(b)
    r: u64 = match op {
        .Int32Add | .Int32AddChecked { LinOfI32(x +% y) }
        .Int32Sub | .Int32SubChecked { LinOfI32(x -% y) }
        .Int32Mul | .Int32MulChecked { LinOfI32(x *% y) }
        .Int32Div | .Int32DivChecked { LinOfI32(LinDiv(x, y)) }
        .Int32Mod | .Int32ModChecked { LinOfI32(LinMod(x, y)) }
        .Int32Neg | .Int32NegChecked { LinOfI32(0 -% x) }
        .Int32And { LinOfI32(x & y) }
        .Int32Or { LinOfI32(x | y) }
        .Int32Xor { LinOfI32(x ^ y) }
        .Int32Not { LinOfI32(~x) }
        .Int32Shl { u64(LinU32(a) << (LinU32(b) & 31)) }
        .Int32Sar { LinOfI32(x >> (LinU32(b) & 31)) }
        .Int32Shr { u64(LinU32(a) >> (LinU32(b) & 31)) }
        .Int32Min { LinOfI32(if x < y { x } else { y }) }
        .Int32Max { LinOfI32(if x > y { x } else { y }) }
        .Int32Clz { u64(Trunc[u32](math.LeadingZeros32(LinU32(a)))) }
        .Int32AddFits { LinOfBool(LinFits(i64(x) + i64(y))) }
        .Int32SubFits { LinOfBool(LinFits(i64(x) - i64(y))) }
        .Int32MulFits { LinOfBool(LinFits(i64(x) * i64(y))) }
        .Int32NegFits { LinOfBool(x != -2147483648) }
        .Int32MulNotMinusZero { LinOfBool(!((x == 0 || y == 0) && (x < 0 || y < 0))) }
        .Int32DivFits { LinOfBool(y != 0 && !(x == -2147483648 && y == -1) && LinMod(x, y) == 0) }
        .Int32DivNotMinusZero { LinOfBool(!(x == 0 && y < 0)) }
        .Int32ModFits { LinOfBool(y != 0) }
        .Int32ModNotMinusZero { LinOfBool(!(y != 0 && x < 0 && LinMod(x, y) == 0)) }
        .Int32Eq { LinOfBool(x == y) }
        .Int32Ne { LinOfBool(x != y) }
        .Int32Lt { LinOfBool(x < y) }
        .Int32Le { LinOfBool(x <= y) }
        .Uint32Eq { LinOfBool(LinU32(a) == LinU32(b)) }
        .Uint32Lt { LinOfBool(LinU32(a) < LinU32(b)) }
        .Uint32Le { LinOfBool(LinU32(a) <= LinU32(b)) }
        .Uint32FitsInt32 { LinOfBool(LinU32(a) < 0x8000_0000) }
        _ { return none }
    }
    return some(r)
}

// The word and bit ops; none for any other op.
LinEvalWord(op: helios_ir.Op, a: u64, b: u64): ?u64 {
    r: u64 = match op {
        .Word64Add { a +% b }
        .Word64Sub { a -% b }
        .Word64Mul { a *% b }
        .Word64And { a & b }
        .Word64Or { a | b }
        .Word64Xor { a ^ b }
        .Word64Shl { a << (b & 63) }
        .Word64Shr { a >> (b & 63) }
        .Word64Eq { LinOfBool(a == b) }
        .Word64Lt { LinOfBool(a < b) }
        .Word64Le { LinOfBool(a <= b) }
        .BitNot { LinOfBool(a == 0) }
        .BitAnd { LinOfBool(a != 0 && b != 0) }
        .BitOr { LinOfBool(a != 0 || b != 0) }
        .BitXor { LinOfBool((a != 0) != (b != 0)) }
        _ { return none }
    }
    return some(r)
}

// The double ops, each double result canonicalized; none for any other op.
LinEvalFloat(op: helios_ir.Op, a: u64, b: u64): ?u64 {
    x := LinF64(a)
    y := LinF64(b)
    r: u64 = match op {
        .Float64Add { LinCanonF64(x + y) }
        .Float64Sub { LinCanonF64(x - y) }
        .Float64Mul { LinCanonF64(x * y) }
        .Float64Div { LinCanonF64(x / y) }
        // Spectrum's double remainder is std's Mod (oct_front.spectrum/gens/lower.mk), ECMA-262 Number::remainder.
        .Float64Mod { LinCanonF64(math.Mod(x, y)) }
        .Float64Pow { LinCanonF64(jsmath.Pow(x, y)) }
        .Float64Min { LinCanonF64(jsmath.Min(x, y)) }
        .Float64Max { LinCanonF64(jsmath.Max(x, y)) }
        .Float64Neg { LinCanonBits(a ^ 0x8000_0000_0000_0000) }
        .Float64Abs { LinCanonBits(a & 0x7FFF_FFFF_FFFF_FFFF) }
        .Float64Sqrt { LinCanonF64(math.Sqrt(x)) }
        .Float64Floor { LinCanonF64(math.Floor(x)) }
        .Float64Ceil { LinCanonF64(math.Ceil(x)) }
        .Float64Trunc { LinCanonF64(math.RoundToZero(x)) }
        .Float64Round { LinCanonF64(jsmath.Round(x)) }
        .Float64Fround { LinCanonF64(jsmath.Fround(x)) }
        .Float64Eq { LinOfBool(x == y) }
        .Float64Ne { LinOfBool(!(x == y)) }
        .Float64Lt { LinOfBool(x < y) }
        .Float64Le { LinOfBool(x <= y) }
        .Float64IsInt32 { LinOfBool(LinIsInt32(x)) }
        .Float64IsNaN { LinOfBool(x != x) }
        _ { return none }
    }
    return some(r)
}

// The conversions and the boxing of numbers and booleans; none for any other op, and none for an unboxing whose
// operand is not of the unboxed type (meaningful only behind a check, so a folded garbage value would only differ).
LinEvalConv(op: helios_ir.Op, a: u64): ?u64 {
    r: u64 = match op {
        .Int32ToFloat64 { f64(LinI32(a)).Bits() }
        .Uint32ToFloat64 { f64(LinU32(a)).Bits() }
        // No `Index32ToWord64`: its operand is a reference (see `LinConstValue`).
        .Int32ToUint32 | .Uint32ToInt32 | .Word64ToInt32 { u64(LinU32(a)) }
        .TruncateFloat64ToInt32 { LinOfI32(math.WrapI32(LinF64(a))) }
        .Int32ToWord64 { Trunc[u64](i64(LinI32(a))) }
        .Uint32ToWord64 { u64(LinU32(a)) }
        .BitToInt32 { LinOfBool(a != 0) }
        .BoxInt32 { word.BoxInt32(LinI32(a)) }
        .BoxUint32 {
            if LinU32(a) < 0x8000_0000 { word.BoxInt32(Trunc[i32](LinU32(a))) } else { word.Box(f64(LinU32(a))) }
        }
        // `word.Box` canonicalizes NaNs, so a folded boxed double is canonical.
        .BoxFloat64 { word.Box(LinF64(a)) }
        .BoxBit { word.BoxBool(a != 0) }
        .UnboxInt32 {
            if !word.IsInt32(a) {
                return none
            }
            LinOfI32(word.UnboxInt32(a))
        }
        .UnboxFloat64 {
            if word.IsInt32(a) {
                f64(word.UnboxInt32(a)).Bits()
            } else if word.IsNumber(a) {
                LinCanonF64(word.UnboxDouble(a))
            } else {
                return none
            }
        }
        .UnboxBit {
            if a != word.True && a != word.False {
                return none
            }
            LinOfBool(a == word.True)
        }
        _ { return none }
    }
    return some(r)
}

// The value pure op `op` folds to on constant operand values `a` and `b` (an unused one 0), or none when the folder
// does not fold `op` or these operands. Checked int32 ops fold to their wrapping op's value; the caller folds them
// only when their check holds. Total: no operands make it panic.
LinEval(op: helios_ir.Op, a: u64, b: u64): ?u64 {
    if r := LinEvalInt32(op, a, b) {
        return some(r)
    }
    if r := LinEvalFloat(op, a, b) {
        return some(r)
    }
    if r := LinEvalWord(op, a, b) {
        return some(r)
    }
    if op == helios_ir.Op.TaggedEq {
        return some(LinOfBool(a == b))
    }
    return LinEvalConv(op, a)
}

// The predicate a checked int32 op's check tests (its `*Fits`), or none for any other op.
LinCheckOf(op: helios_ir.Op): ?helios_ir.Op {
    return match op {
        .Int32AddChecked { some(helios_ir.Op.Int32AddFits) }
        .Int32SubChecked { some(helios_ir.Op.Int32SubFits) }
        .Int32MulChecked { some(helios_ir.Op.Int32MulFits) }
        .Int32NegChecked { some(helios_ir.Op.Int32NegFits) }
        .Int32DivChecked { some(helios_ir.Op.Int32DivFits) }
        .Int32ModChecked { some(helios_ir.Op.Int32ModFits) }
        _ { none }
    }
}

// The value of a constant node, or none when `n` is not one. A `ConstIndex32` gives none: it is a public cell's cage
// index, which generated code may embed only where the lowering lists it in the code object's `const_refs` for the
// public collector to trace, so no fold may turn it into a raw word that list would not name.
LinConstValue(g: &helios_ir.Graph, n: helios_ir.NodeId): ?u64 {
    if n == helios_ir.NoNode {
        return none
    }
    imm := g.NodeAt(n).imm
    return match g.Op(n) {
        .ConstInt32 | .ConstUint32 { some(imm & 0xFFFF_FFFF) }
        .ConstBit { some(imm & 1) }
        .ConstFloat64 | .ConstWord64 | .ConstTagged { some(imm) }
        _ { none }
    }
}

// The constant op of representation `r`, or none (an address, an index, a vector: the folder makes none of them).
LinConstOp(r: helios_ir.Rep): ?helios_ir.Op {
    return match r {
        .Int32 { some(helios_ir.Op.ConstInt32) }
        .Uint32 { some(helios_ir.Op.ConstUint32) }
        .Float64 { some(helios_ir.Op.ConstFloat64) }
        .Bit { some(helios_ir.Op.ConstBit) }
        .Word64 { some(helios_ir.Op.ConstWord64) }
        .Tagged { some(helios_ir.Op.ConstTagged) }
        _ { none }
    }
}
