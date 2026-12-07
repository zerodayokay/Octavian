// WebAssembly Core 2.0 scalar numeric, comparison, conversion, and sign-extension execution (`0x45..0xC4`, `0xFC 0..7`).
// Bit-exact IEEE-754 semantics: `-0.0` vs `+0.0`, NaN propagation, ties-to-even `nearest`, exact `trunc` / `trunc_sat`
// boundaries, `INT_MIN / -1` overflow traps, and `INT_MIN % -1 == 0`. 100% pure safe Mk, zero panics (G1).

import front_wasm = oct_front.wasm
import std.math

const I32MinVal: i32 = -2147483648
const I32MaxVal: i32 = 2147483647
const I64MinU64: u64 = 0x8000_0000_0000_0000
const I64MaxU64: u64 = 0x7FFF_FFFF_FFFF_FFFF
const I64MinVal: i64 = Trunc[i64](I64MinU64)
const I64MaxVal: i64 = Trunc[i64](I64MaxU64)
const U32MaxVal: u32 = 0xFFFF_FFFF
const U64MaxVal: u64 = 0xFFFF_FFFF_FFFF_FFFF

/// WebAssembly `f32.min` (Core 2.0 Section 4.3.3): propagates NaN as canonical NaN and orders `-0.0 < +0.0`.
export WasmF32Min(a_bits: u32, b_bits: u32): u32 {
    a := f32.FromBits(a_bits)
    b := f32.FromBits(b_bits)
    if math.IsNanF32(a) || math.IsNanF32(b) {
        return CanonNanF32Bits
    }
    if a == 0.0 && b == 0.0 {
        return a_bits | b_bits
    }
    return if a < b { a_bits } else { b_bits }
}

/// WebAssembly `f32.max` (Core 2.0 Section 4.3.3): propagates NaN as canonical NaN and orders `+0.0 > -0.0`.
export WasmF32Max(a_bits: u32, b_bits: u32): u32 {
    a := f32.FromBits(a_bits)
    b := f32.FromBits(b_bits)
    if math.IsNanF32(a) || math.IsNanF32(b) {
        return CanonNanF32Bits
    }
    if a == 0.0 && b == 0.0 {
        return a_bits & b_bits
    }
    return if a > b { a_bits } else { b_bits }
}

/// WebAssembly `f64.min` (Core 2.0 Section 4.3.3): propagates NaN as canonical NaN and orders `-0.0 < +0.0`.
export WasmF64Min(a_bits: u64, b_bits: u64): u64 {
    a := f64.FromBits(a_bits)
    b := f64.FromBits(b_bits)
    if math.IsNan(a) || math.IsNan(b) {
        return CanonNanF64Bits
    }
    if a == 0.0 && b == 0.0 {
        return a_bits | b_bits
    }
    return if a < b { a_bits } else { b_bits }
}

/// WebAssembly `f64.max` (Core 2.0 Section 4.3.3): propagates NaN as canonical NaN and orders `+0.0 > -0.0`.
export WasmF64Max(a_bits: u64, b_bits: u64): u64 {
    a := f64.FromBits(a_bits)
    b := f64.FromBits(b_bits)
    if math.IsNan(a) || math.IsNan(b) {
        return CanonNanF64Bits
    }
    if a == 0.0 && b == 0.0 {
        return a_bits & b_bits
    }
    return if a > b { a_bits } else { b_bits }
}

/// WebAssembly SIMD128 pseudo-min `f32` (`b < a ? b : a`, preserving `a` on NaN or equal zeros).
export WasmF32Pmin(a_bits: u32, b_bits: u32): u32 {
    a := f32.FromBits(a_bits)
    b := f32.FromBits(b_bits)
    return if b < a { b_bits } else { a_bits }
}

/// WebAssembly SIMD128 pseudo-max `f32` (`a < b ? b : a`, preserving `a` on NaN or equal zeros).
export WasmF32Pmax(a_bits: u32, b_bits: u32): u32 {
    a := f32.FromBits(a_bits)
    b := f32.FromBits(b_bits)
    return if a < b { b_bits } else { a_bits }
}

/// WebAssembly SIMD128 pseudo-min `f64` (`b < a ? b : a`, preserving `a` on NaN or equal zeros).
export WasmF64Pmin(a_bits: u64, b_bits: u64): u64 {
    a := f64.FromBits(a_bits)
    b := f64.FromBits(b_bits)
    return if b < a { b_bits } else { a_bits }
}

/// WebAssembly SIMD128 pseudo-max `f64` (`a < b ? b : a`, preserving `a` on NaN or equal zeros).
export WasmF64Pmax(a_bits: u64, b_bits: u64): u64 {
    a := f64.FromBits(a_bits)
    b := f64.FromBits(b_bits)
    return if a < b { b_bits } else { a_bits }
}

/// Canonicalizes a NaN `f32` result to `CanonNanF32Bits`, returning exact bits otherwise.
export CanonF32Bits(x: f32): u32 {
    return if math.IsNanF32(x) { CanonNanF32Bits } else { x.Bits() }
}

/// Canonicalizes a NaN `f64` result to `CanonNanF64Bits`, returning exact bits otherwise.
export CanonF64Bits(x: f64): u64 {
    return if math.IsNan(x) { CanonNanF64Bits } else { x.Bits() }
}

// Bit-exact `f64` -> `i64` truncation after `RoundToZero` (zero platform float-to-int UB on INT64_MIN / overflow).
TruncF64ToI64SExact(x: f64): WasmTrapError!i64 {
    if math.IsNan(x) {
        fail WasmTrapError(trap: WasmTrap.InvalidConversion)
    }
    t := math.RoundToZero(x)
    b := t.Bits()
    sign := (b >> 63) != 0
    exp := Trunc[int]((b >> 52) & 0x7FF) - 1023
    frac := b & 0x000F_FFFF_FFFF_FFFF
    if exp < 0 {
        return 0
    }
    if exp >= 63 {
        if sign && exp == 63 && frac == 0 {
            return I64MinVal
        }
        fail WasmTrapError(trap: WasmTrap.IntOverflow)
    }
    mant := frac | (u64(1) << 52)
    mag := if exp <= 52 { mant >> Cast[u64](52 - exp) } else { mant << Cast[u64](exp - 52) }
    return if sign { Trunc[i64](0 -% mag) } else { Trunc[i64](mag) }
}

// Bit-exact `f64` -> `u64` truncation after `RoundToZero` (handles full `[0, 2^64)` range cleanly).
TruncF64ToI64UExact(x: f64): WasmTrapError!u64 {
    if math.IsNan(x) {
        fail WasmTrapError(trap: WasmTrap.InvalidConversion)
    }
    t := math.RoundToZero(x)
    b := t.Bits()
    sign := (b >> 63) != 0
    exp := Trunc[int]((b >> 52) & 0x7FF) - 1023
    frac := b & 0x000F_FFFF_FFFF_FFFF
    if exp < 0 {
        return 0
    }
    if sign || exp >= 64 {
        fail WasmTrapError(trap: WasmTrap.IntOverflow)
    }
    mant := frac | (u64(1) << 52)
    return if exp <= 52 { mant >> Cast[u64](52 - exp) } else { mant << Cast[u64](exp - 52) }
}

/// Trapping `f64` -> `i32` signed truncation (`i32.trunc_f64_s`).
export TruncF64ToI32S(x: f64): WasmTrapError!i32 {
    if math.IsNan(x) {
        fail WasmTrapError(trap: WasmTrap.InvalidConversion)
    }
    v := try TruncF64ToI64SExact(x)
    if v < i64(I32MinVal) || v > i64(I32MaxVal) {
        fail WasmTrapError(trap: WasmTrap.IntOverflow)
    }
    return Trunc[i32](v)
}

/// Trapping `f64` -> `u32` unsigned truncation (`i32.trunc_f64_u`).
export TruncF64ToI32U(x: f64): WasmTrapError!u32 {
    if math.IsNan(x) {
        fail WasmTrapError(trap: WasmTrap.InvalidConversion)
    }
    v := try TruncF64ToI64UExact(x)
    if v > u64(U32MaxVal) {
        fail WasmTrapError(trap: WasmTrap.IntOverflow)
    }
    return Trunc[u32](v)
}

/// Saturating `f64` -> `i32` signed truncation (`i32.trunc_sat_f64_s`, `i32x4.trunc_sat_f64x2_s_zero`).
export TruncSatF64ToI32S(x: f64): i32 {
    if math.IsNan(x) {
        return 0
    }
    v := TruncF64ToI64SExact(x) else {
        return if (x.Bits() >> 63) != 0 { I32MinVal } else { I32MaxVal }
    }
    if v < i64(I32MinVal) {
        return I32MinVal
    }
    if v > i64(I32MaxVal) {
        return I32MaxVal
    }
    return Trunc[i32](v)
}

/// Saturating `f64` -> `u32` unsigned truncation (`i32.trunc_sat_f64_u`, `i32x4.trunc_sat_f64x2_u_zero`).
export TruncSatF64ToI32U(x: f64): u32 {
    if math.IsNan(x) {
        return 0
    }
    v := TruncF64ToI64UExact(x) else {
        return if (x.Bits() >> 63) != 0 { 0 } else { U32MaxVal }
    }
    if v > u64(U32MaxVal) {
        return U32MaxVal
    }
    return Trunc[u32](v)
}

/// Saturating `f32` -> `i32` signed truncation (`i32.trunc_sat_f32_s`, `i32x4.trunc_sat_f32x4_s`).
export TruncSatF32ToI32S(x: f32): i32 {
    if math.IsNanF32(x) {
        return 0
    }
    return TruncSatF64ToI32S(Cast[f64](x))
}

/// Saturating `f32` -> `u32` unsigned truncation (`i32.trunc_sat_f32_u`, `i32x4.trunc_sat_f32x4_u`).
export TruncSatF32ToI32U(x: f32): u32 {
    if math.IsNanF32(x) {
        return 0
    }
    return TruncSatF64ToI32U(Cast[f64](x))
}

/// Saturating `f64` -> `i64` signed truncation (`i64.trunc_sat_f64_s`).
export TruncSatF64ToI64S(x: f64): i64 {
    if math.IsNan(x) {
        return 0
    }
    return TruncF64ToI64SExact(x) else {
        return if (x.Bits() >> 63) != 0 { I64MinVal } else { I64MaxVal }
    }
}

/// Saturating `f64` -> `u64` unsigned truncation (`i64.trunc_sat_f64_u`).
export TruncSatF64ToI64U(x: f64): u64 {
    if math.IsNan(x) {
        return 0
    }
    return TruncF64ToI64UExact(x) else {
        return if (x.Bits() >> 63) != 0 { 0 } else { U64MaxVal }
    }
}

/// Saturating `f32` -> `i64` signed truncation (`i64.trunc_sat_f32_s`).
export TruncSatF32ToI64S(x: f32): i64 {
    if math.IsNanF32(x) {
        return 0
    }
    return TruncSatF64ToI64S(Cast[f64](x))
}

/// Saturating `f32` -> `u64` unsigned truncation (`i64.trunc_sat_f32_u`).
export TruncSatF32ToI64U(x: f32): u64 {
    if math.IsNanF32(x) {
        return 0
    }
    return TruncSatF64ToI64U(Cast[f64](x))
}

// Helper: pushes `WasmVal` onto operand stack, converting `OutOfMemory` to `WasmTrap.OutOfMemory`.
PushVal(alloc: &Alloc, stk: mut HeapList[WasmVal], v: WasmVal): ?WasmTrap {
    stk.Push(alloc, v) else {
        return some(WasmTrap.OutOfMemory)
    }
    return none
}

// Helper: pops top `WasmVal` from operand stack (validated bytecode guarantees non-empty stack).
PopVal(stk: mut HeapList[WasmVal]): WasmVal {
    return stk.Pop() else { WasmVal.I32(0) }
}

// Helper: pushes boolean comparison result as WebAssembly `i32` (`1` or `0`).
PushBool(alloc: &Alloc, stk: mut HeapList[WasmVal], cond: bool): ?WasmTrap {
    return PushVal(alloc, stk, WasmVal.I32(if cond { 1 } else { 0 }))
}

/// Executes all WebAssembly Core 2.0 scalar numeric, comparison, conversion, and sign-extension ops (`0x45..0xC4`).
ExecNumericOp(alloc: &Alloc, op: u8, stk: mut HeapList[WasmVal]): ?WasmTrap {
    // --- i32 comparisons (0x45..0x4F) ---
    if op == front_wasm.OpI32Eqz {
        a := PopVal(stk).AsU32()
        return PushBool(alloc, stk, a == 0)
    }
    if op >= front_wasm.OpI32Eq && op <= front_wasm.OpI32GeU {
        b := PopVal(stk)
        a := PopVal(stk)
        res := match op {
            front_wasm.OpI32Eq { a.AsU32() == b.AsU32() }
            front_wasm.OpI32Ne { a.AsU32() != b.AsU32() }
            front_wasm.OpI32LtS { a.AsI32() < b.AsI32() }
            front_wasm.OpI32LtU { a.AsU32() < b.AsU32() }
            front_wasm.OpI32GtS { a.AsI32() > b.AsI32() }
            front_wasm.OpI32GtU { a.AsU32() > b.AsU32() }
            front_wasm.OpI32LeS { a.AsI32() <= b.AsI32() }
            front_wasm.OpI32LeU { a.AsU32() <= b.AsU32() }
            front_wasm.OpI32GeS { a.AsI32() >= b.AsI32() }
            _ { a.AsU32() >= b.AsU32() }
        }
        return PushBool(alloc, stk, res)
    }

    // --- i64 comparisons (0x50..0x5A) ---
    if op == front_wasm.OpI64Eqz {
        a := PopVal(stk).AsU64()
        return PushBool(alloc, stk, a == 0)
    }
    if op >= front_wasm.OpI64Eq && op <= front_wasm.OpI64GeU {
        b := PopVal(stk)
        a := PopVal(stk)
        res := match op {
            front_wasm.OpI64Eq { a.AsU64() == b.AsU64() }
            front_wasm.OpI64Ne { a.AsU64() != b.AsU64() }
            front_wasm.OpI64LtS { a.AsI64() < b.AsI64() }
            front_wasm.OpI64LtU { a.AsU64() < b.AsU64() }
            front_wasm.OpI64GtS { a.AsI64() > b.AsI64() }
            front_wasm.OpI64GtU { a.AsU64() > b.AsU64() }
            front_wasm.OpI64LeS { a.AsI64() <= b.AsI64() }
            front_wasm.OpI64LeU { a.AsU64() <= b.AsU64() }
            front_wasm.OpI64GeS { a.AsI64() >= b.AsI64() }
            _ { a.AsU64() >= b.AsU64() }
        }
        return PushBool(alloc, stk, res)
    }

    // --- f32 comparisons (0x5B..0x60) ---
    if op >= front_wasm.OpF32Eq && op <= front_wasm.OpF32Ge {
        b := PopVal(stk).AsF32()
        a := PopVal(stk).AsF32()
        res := match op {
            front_wasm.OpF32Eq { a == b }
            front_wasm.OpF32Ne { a != b }
            front_wasm.OpF32Lt { a < b }
            front_wasm.OpF32Gt { a > b }
            front_wasm.OpF32Le { a <= b }
            _ { a >= b }
        }
        return PushBool(alloc, stk, res)
    }

    // --- f64 comparisons (0x61..0x66) ---
    if op >= front_wasm.OpF64Eq && op <= front_wasm.OpF64Ge {
        b := PopVal(stk).AsF64()
        a := PopVal(stk).AsF64()
        res := match op {
            front_wasm.OpF64Eq { a == b }
            front_wasm.OpF64Ne { a != b }
            front_wasm.OpF64Lt { a < b }
            front_wasm.OpF64Gt { a > b }
            front_wasm.OpF64Le { a <= b }
            _ { a >= b }
        }
        return PushBool(alloc, stk, res)
    }

    // --- i32 unary & binary ops (0x67..0x78) ---
    if op >= front_wasm.OpI32Clz && op <= front_wasm.OpI32Popcnt {
        a := PopVal(stk).AsU32()
        r: i32 = match op {
            front_wasm.OpI32Clz { Trunc[i32](math.LeadingZeros32(a)) }
            front_wasm.OpI32Ctz { Trunc[i32](math.TrailingZeros32(a)) }
            _ { Trunc[i32](math.OnesCount32(a)) }
        }
        return PushVal(alloc, stk, WasmVal.I32(r))
    }
    if op >= front_wasm.OpI32Add && op <= front_wasm.OpI32Rotr {
        b := PopVal(stk)
        a := PopVal(stk)
        au := a.AsU32()
        bu := b.AsU32()
        ai := a.AsI32()
        bi := b.AsI32()
        sh := bu & 31
        match op {
            front_wasm.OpI32Add { return PushVal(alloc, stk, WasmVal.U32(au +% bu)) }
            front_wasm.OpI32Sub { return PushVal(alloc, stk, WasmVal.U32(au -% bu)) }
            front_wasm.OpI32Mul { return PushVal(alloc, stk, WasmVal.U32(au *% bu)) }
            front_wasm.OpI32DivS {
                if bi == 0 {
                    return some(WasmTrap.IntDivByZero)
                }
                if ai == I32MinVal && bi == -1 {
                    return some(WasmTrap.IntOverflow)
                }
                return PushVal(alloc, stk, WasmVal.I32(ai / bi))
            }
            front_wasm.OpI32DivU {
                if bu == 0 {
                    return some(WasmTrap.IntDivByZero)
                }
                return PushVal(alloc, stk, WasmVal.U32(au / bu))
            }
            front_wasm.OpI32RemS {
                if bi == 0 {
                    return some(WasmTrap.IntDivByZero)
                }
                if ai == I32MinVal && bi == -1 {
                    return PushVal(alloc, stk, WasmVal.I32(0))
                }
                return PushVal(alloc, stk, WasmVal.I32(ai % bi))
            }
            front_wasm.OpI32RemU {
                if bu == 0 {
                    return some(WasmTrap.IntDivByZero)
                }
                return PushVal(alloc, stk, WasmVal.U32(au % bu))
            }
            front_wasm.OpI32And { return PushVal(alloc, stk, WasmVal.U32(au & bu)) }
            front_wasm.OpI32Or { return PushVal(alloc, stk, WasmVal.U32(au | bu)) }
            front_wasm.OpI32Xor { return PushVal(alloc, stk, WasmVal.U32(au ^ bu)) }
            front_wasm.OpI32Shl { return PushVal(alloc, stk, WasmVal.U32(au << sh)) }
            front_wasm.OpI32ShrS { return PushVal(alloc, stk, WasmVal.I32(ai >> sh)) }
            front_wasm.OpI32ShrU { return PushVal(alloc, stk, WasmVal.U32(au >> sh)) }
            front_wasm.OpI32Rotl { return PushVal(alloc, stk, WasmVal.U32(math.RotateLeft32(au, Cast[int](sh)))) }
            _ { return PushVal(alloc, stk, WasmVal.U32(math.RotateRight32(au, Cast[int](sh)))) }
        }
    }

    // --- i64 unary & binary ops (0x79..0x8A) ---
    if op >= front_wasm.OpI64Clz && op <= front_wasm.OpI64Popcnt {
        a := PopVal(stk).AsU64()
        r: i64 = match op {
            front_wasm.OpI64Clz { Cast[i64](math.LeadingZeros64(a)) }
            front_wasm.OpI64Ctz { Cast[i64](math.TrailingZeros64(a)) }
            _ { Cast[i64](math.OnesCount64(a)) }
        }
        return PushVal(alloc, stk, WasmVal.I64(r))
    }
    if op >= front_wasm.OpI64Add && op <= front_wasm.OpI64Rotr {
        b := PopVal(stk)
        a := PopVal(stk)
        au := a.AsU64()
        bu := b.AsU64()
        ai := a.AsI64()
        bi := b.AsI64()
        sh := bu & 63
        match op {
            front_wasm.OpI64Add { return PushVal(alloc, stk, WasmVal.U64(au +% bu)) }
            front_wasm.OpI64Sub { return PushVal(alloc, stk, WasmVal.U64(au -% bu)) }
            front_wasm.OpI64Mul { return PushVal(alloc, stk, WasmVal.U64(au *% bu)) }
            front_wasm.OpI64DivS {
                if bi == 0 {
                    return some(WasmTrap.IntDivByZero)
                }
                if ai == I64MinVal && bi == -1 {
                    return some(WasmTrap.IntOverflow)
                }
                return PushVal(alloc, stk, WasmVal.I64(ai / bi))
            }
            front_wasm.OpI64DivU {
                if bu == 0 {
                    return some(WasmTrap.IntDivByZero)
                }
                return PushVal(alloc, stk, WasmVal.U64(au / bu))
            }
            front_wasm.OpI64RemS {
                if bi == 0 {
                    return some(WasmTrap.IntDivByZero)
                }
                if ai == I64MinVal && bi == -1 {
                    return PushVal(alloc, stk, WasmVal.I64(0))
                }
                return PushVal(alloc, stk, WasmVal.I64(ai % bi))
            }
            front_wasm.OpI64RemU {
                if bu == 0 {
                    return some(WasmTrap.IntDivByZero)
                }
                return PushVal(alloc, stk, WasmVal.U64(au % bu))
            }
            front_wasm.OpI64And { return PushVal(alloc, stk, WasmVal.U64(au & bu)) }
            front_wasm.OpI64Or { return PushVal(alloc, stk, WasmVal.U64(au | bu)) }
            front_wasm.OpI64Xor { return PushVal(alloc, stk, WasmVal.U64(au ^ bu)) }
            front_wasm.OpI64Shl { return PushVal(alloc, stk, WasmVal.U64(au << sh)) }
            front_wasm.OpI64ShrS { return PushVal(alloc, stk, WasmVal.I64(ai >> sh)) }
            front_wasm.OpI64ShrU { return PushVal(alloc, stk, WasmVal.U64(au >> sh)) }
            front_wasm.OpI64Rotl { return PushVal(alloc, stk, WasmVal.U64(math.RotateLeft64(au, Cast[int](sh)))) }
            _ { return PushVal(alloc, stk, WasmVal.U64(math.RotateRight64(au, Cast[int](sh)))) }
        }
    }

    // --- f32 ops (0x8B..0x98) ---
    if op >= front_wasm.OpF32Abs && op <= front_wasm.OpF32Sqrt {
        bits := PopVal(stk).AsF32Bits()
        a := f32.FromBits(bits)
        out: u32 = match op {
            front_wasm.OpF32Abs { bits & 0x7FFF_FFFF }
            front_wasm.OpF32Neg { bits ^ 0x8000_0000 }
            front_wasm.OpF32Ceil { CanonF32Bits(math.CeilF32(a)) }
            front_wasm.OpF32Floor { CanonF32Bits(math.FloorF32(a)) }
            front_wasm.OpF32Trunc { CanonF32Bits(math.RoundToZeroF32(a)) }
            front_wasm.OpF32Nearest { CanonF32Bits(math.RoundEvenF32(a)) }
            _ { CanonF32Bits(math.SqrtF32(a)) }
        }
        return PushVal(alloc, stk, WasmVal.F32Bits(out))
    }
    if op >= front_wasm.OpF32Add && op <= front_wasm.OpF32Copysign {
        bb := PopVal(stk).AsF32Bits()
        ab := PopVal(stk).AsF32Bits()
        a := f32.FromBits(ab)
        b := f32.FromBits(bb)
        out: u32 = match op {
            front_wasm.OpF32Add { CanonF32Bits(a + b) }
            front_wasm.OpF32Sub { CanonF32Bits(a - b) }
            front_wasm.OpF32Mul { CanonF32Bits(a * b) }
            front_wasm.OpF32Div { CanonF32Bits(a / b) }
            front_wasm.OpF32Min { WasmF32Min(ab, bb) }
            front_wasm.OpF32Max { WasmF32Max(ab, bb) }
            _ { (ab & 0x7FFF_FFFF) | (bb & 0x8000_0000) }
        }
        return PushVal(alloc, stk, WasmVal.F32Bits(out))
    }

    // --- f64 ops (0x99..0xA6) ---
    if op >= front_wasm.OpF64Abs && op <= front_wasm.OpF64Sqrt {
        bits := PopVal(stk).AsF64Bits()
        a := f64.FromBits(bits)
        out: u64 = match op {
            front_wasm.OpF64Abs { bits & 0x7FFF_FFFF_FFFF_FFFF }
            front_wasm.OpF64Neg { bits ^ 0x8000_0000_0000_0000 }
            front_wasm.OpF64Ceil { CanonF64Bits(math.Ceil(a)) }
            front_wasm.OpF64Floor { CanonF64Bits(math.Floor(a)) }
            front_wasm.OpF64Trunc { CanonF64Bits(math.RoundToZero(a)) }
            front_wasm.OpF64Nearest { CanonF64Bits(math.RoundEven(a)) }
            _ { CanonF64Bits(math.Sqrt(a)) }
        }
        return PushVal(alloc, stk, WasmVal.F64Bits(out))
    }
    if op >= front_wasm.OpF64Add && op <= front_wasm.OpF64Copysign {
        bb := PopVal(stk).AsF64Bits()
        ab := PopVal(stk).AsF64Bits()
        a := f64.FromBits(ab)
        b := f64.FromBits(bb)
        out: u64 = match op {
            front_wasm.OpF64Add { CanonF64Bits(a + b) }
            front_wasm.OpF64Sub { CanonF64Bits(a - b) }
            front_wasm.OpF64Mul { CanonF64Bits(a * b) }
            front_wasm.OpF64Div { CanonF64Bits(a / b) }
            front_wasm.OpF64Min { WasmF64Min(ab, bb) }
            front_wasm.OpF64Max { WasmF64Max(ab, bb) }
            _ { (ab & 0x7FFF_FFFF_FFFF_FFFF) | (bb & 0x8000_0000_0000_0000) }
        }
        return PushVal(alloc, stk, WasmVal.F64Bits(out))
    }

    // --- Conversions, reinterprets, and sign-extensions (0xA7..0xC4) ---
    v := PopVal(stk)
    match op {
        front_wasm.OpI32WrapI64 { return PushVal(alloc, stk, WasmVal.U32(Trunc[u32](v.AsU64()))) }
        front_wasm.OpI32TruncF32S {
            x := v.AsF32()
            if math.IsNanF32(x) {
                return some(WasmTrap.InvalidConversion)
            }
            r := TruncF64ToI32S(Cast[f64](x)) else err {
                return some(err.trap)
            }
            return PushVal(alloc, stk, WasmVal.I32(r))
        }
        front_wasm.OpI32TruncF32U {
            x := v.AsF32()
            if math.IsNanF32(x) {
                return some(WasmTrap.InvalidConversion)
            }
            r := TruncF64ToI32U(Cast[f64](x)) else err {
                return some(err.trap)
            }
            return PushVal(alloc, stk, WasmVal.U32(r))
        }
        front_wasm.OpI32TruncF64S {
            r := TruncF64ToI32S(v.AsF64()) else err {
                return some(err.trap)
            }
            return PushVal(alloc, stk, WasmVal.I32(r))
        }
        front_wasm.OpI32TruncF64U {
            r := TruncF64ToI32U(v.AsF64()) else err {
                return some(err.trap)
            }
            return PushVal(alloc, stk, WasmVal.U32(r))
        }
        front_wasm.OpI64ExtendI32S { return PushVal(alloc, stk, WasmVal.I64(i64(v.AsI32()))) }
        front_wasm.OpI64ExtendI32U { return PushVal(alloc, stk, WasmVal.U64(u64(v.AsU32()))) }
        front_wasm.OpI64TruncF32S {
            x := v.AsF32()
            if math.IsNanF32(x) {
                return some(WasmTrap.InvalidConversion)
            }
            r := TruncF64ToI64SExact(Cast[f64](x)) else err {
                return some(err.trap)
            }
            return PushVal(alloc, stk, WasmVal.I64(r))
        }
        front_wasm.OpI64TruncF32U {
            x := v.AsF32()
            if math.IsNanF32(x) {
                return some(WasmTrap.InvalidConversion)
            }
            r := TruncF64ToI64UExact(Cast[f64](x)) else err {
                return some(err.trap)
            }
            return PushVal(alloc, stk, WasmVal.U64(r))
        }
        front_wasm.OpI64TruncF64S {
            r := TruncF64ToI64SExact(v.AsF64()) else err {
                return some(err.trap)
            }
            return PushVal(alloc, stk, WasmVal.I64(r))
        }
        front_wasm.OpI64TruncF64U {
            r := TruncF64ToI64UExact(v.AsF64()) else err {
                return some(err.trap)
            }
            return PushVal(alloc, stk, WasmVal.U64(r))
        }
        front_wasm.OpF32ConvertI32S { return PushVal(alloc, stk, WasmVal.F32(Cast[f32](v.AsI32()))) }
        front_wasm.OpF32ConvertI32U { return PushVal(alloc, stk, WasmVal.F32(Cast[f32](v.AsU32()))) }
        front_wasm.OpF32ConvertI64S { return PushVal(alloc, stk, WasmVal.F32(Cast[f32](v.AsI64()))) }
        front_wasm.OpF32ConvertI64U { return PushVal(alloc, stk, WasmVal.F32(Cast[f32](v.AsU64()))) }
        front_wasm.OpF32DemoteF64 {
            x := v.AsF64()
            return PushVal(alloc, stk, WasmVal.F32Bits(if math.IsNan(x) { CanonNanF32Bits } else { Cast[f32](x).Bits() }))
        }
        front_wasm.OpF64ConvertI32S { return PushVal(alloc, stk, WasmVal.F64(Cast[f64](v.AsI32()))) }
        front_wasm.OpF64ConvertI32U { return PushVal(alloc, stk, WasmVal.F64(Cast[f64](v.AsU32()))) }
        front_wasm.OpF64ConvertI64S { return PushVal(alloc, stk, WasmVal.F64(Cast[f64](v.AsI64()))) }
        front_wasm.OpF64ConvertI64U { return PushVal(alloc, stk, WasmVal.F64(Cast[f64](v.AsU64()))) }
        front_wasm.OpF64PromoteF32 {
            x := v.AsF32()
            return PushVal(alloc, stk, WasmVal.F64Bits(if math.IsNanF32(x) { CanonNanF64Bits } else { Cast[f64](x).Bits() }))
        }
        front_wasm.OpI32ReinterpretF32 { return PushVal(alloc, stk, WasmVal.U32(v.AsF32Bits())) }
        front_wasm.OpI64ReinterpretF64 { return PushVal(alloc, stk, WasmVal.U64(v.AsF64Bits())) }
        front_wasm.OpF32ReinterpretI32 { return PushVal(alloc, stk, WasmVal.F32Bits(v.AsU32())) }
        front_wasm.OpF64ReinterpretI64 { return PushVal(alloc, stk, WasmVal.F64Bits(v.AsU64())) }
        front_wasm.OpI32Extend8S { return PushVal(alloc, stk, WasmVal.I32(i32(Trunc[i8](v.AsI32())))) }
        front_wasm.OpI32Extend16S { return PushVal(alloc, stk, WasmVal.I32(i32(Trunc[i16](v.AsI32())))) }
        front_wasm.OpI64Extend8S { return PushVal(alloc, stk, WasmVal.I64(i64(Trunc[i8](v.AsI64())))) }
        front_wasm.OpI64Extend16S { return PushVal(alloc, stk, WasmVal.I64(i64(Trunc[i16](v.AsI64())))) }
        front_wasm.OpI64Extend32S { return PushVal(alloc, stk, WasmVal.I64(i64(Trunc[i32](v.AsI64())))) }
        _ { return some(WasmTrap.Unreachable) }
    }
}
