// Constant folding (100% Wasm-spec-exact, trap-preserving), algebraic simplification,
// Granlund-Montgomery magic-multiply unsigned division/remainder strength reduction,
// x86-64 `LeaScale` folding, and sound non-wrapping memory address-mode folding.

import std.math

const I32MinVal: i32 = Trunc[i32](u32(0x8000_0000))
const I64MinVal: i64 = Trunc[i64](u64(1) << 63)
const F32SignBit: u32 = 0x8000_0000
const F32CanonNan: u32 = 0x7FC0_0000
const F64SignBit: u64 = 0x8000_0000_0000_0000
const F64CanonNan: u64 = 0x7FF8_0000_0000_0000

/// Computes exact Granlund-Montgomery / Hacker's Delight magic multiplier parameters for
/// unsigned 32-bit division by constant `d >= 3` (non-power-of-two, `d <= 0x8000_0000`).
/// When `add_flag == false`: `x / d == mulhu(x, magic) >> shift`.
/// When `add_flag == true`: `t = mulhu(x, magic); x / d == (((x - t) >> 1) + t) >> (shift - 1)`.
export ComputeMagicDivU32(d: u32): (magic: u32, add_flag: bool, shift: u32) {
    if d <= 2 {
        return (magic: 0, add_flag: false, shift: 0)
    }
    du := u64(d)
    two32: u64 = u64(1) << 32
    rem32 := two32 % du
    // Largest x <= 2^32 - 1 congruent to d - 1 (mod d).
    nc := two32 - rem32 - 1

    for p in 32..65 {
        var q: u64 = 0
        var r: u64 = 0
        if p < 64 {
            res := math.DivWide(0, u64(1) << p, du)
            q = res.q
            r = res.r
        } else {
            res := math.DivWide(1, 0, du)
            q = res.q
            r = res.r
        }
        e := if r == 0 { u64(0) } else { du - r }
        m := if r == 0 { q } else { q + 1 }
        // Check `e * nc < 2^p` using 128-bit product `math.MulWide`.
        prod := math.MulWide(e, nc)
        fits := if p < 64 {
            prod.hi == 0 && prod.lo < (u64(1) << p)
        } else {
            prod.hi == 0
        }
        if fits {
            if m < two32 {
                return (magic: Trunc[u32](m), add_flag: false, shift: Trunc[u32](p - 32))
            }
            return (magic: Trunc[u32](m - two32), add_flag: true, shift: Trunc[u32](p - 32))
        }
    }
    return (magic: 0, add_flag: false, shift: 0)
}

// Helper: returns constant `f32` bit pattern if `v` is defined by a live `ConstF32`.
TryConstF32Bits(f: &Func, v: ValId): ?u32 {
    if v == NoVal || Cast[int](v) >= f.values.Len() {
        return none
    }
    di := f.values[Cast[int](v)].def_inst
    if di == NoInst {
        return none
    }
    inst := &f.insts[Cast[int](di)]
    if inst.op == IrOp.ConstF32 && (inst.flags & InstFlagDead) == 0 {
        return some(Trunc[u32](inst.imm))
    }
    return none
}

// Helper: returns constant `f64` bit pattern if `v` is defined by a live `ConstF64`.
TryConstF64Bits(f: &Func, v: ValId): ?u64 {
    if v == NoVal || Cast[int](v) >= f.values.Len() {
        return none
    }
    di := f.values[Cast[int](v)].def_inst
    if di == NoInst {
        return none
    }
    inst := &f.insts[Cast[int](di)]
    if inst.op == IrOp.ConstF64 && (inst.flags & InstFlagDead) == 0 {
        return some(inst.imm)
    }
    return none
}

// Rewrites instruction `id` in place into a constant of `op`/`ty`/`imm`.
RewriteToConst(f: mut Func, id: InstId, op: IrOp, ty: IrType, imm: u64) {
    ii := Cast[int](id)
    f.insts[ii].op = op
    f.insts[ii].ty = ty
    f.insts[ii].flags = InstFlagPure
    f.insts[ii].args_off = 0
    f.insts[ii].args_len = 0
    f.insts[ii].imm = imm
    f.insts[ii].imm2 = 0
}

// Rewrites instruction `id` in place to `(op, args, imm, imm2)` preserving its `result` ValId.
RewriteInstInPlace(
    f: mut Func,
    id: InstId,
    op: IrOp,
    flags: u16,
    args: []ValId,
    imm: u64,
    imm2: u32,
): WasmIrError!void {
    span := try f.PushArgs(args)
    ii := Cast[int](id)
    f.insts[ii].op = op
    f.insts[ii].flags = flags
    f.insts[ii].args_off = span.off
    f.insts[ii].args_len = span.len
    f.insts[ii].imm = imm
    f.insts[ii].imm2 = imm2
}

/// Computes a sound upper bound on the unsigned 32-bit value of `v` for non-wrapping address checks.
export KnownMaxU32(f: &Func, v: ValId): u64 {
    if v == NoVal || Cast[int](v) >= f.values.Len() {
        return 0xFFFF_FFFF
    }
    di := f.values[Cast[int](v)].def_inst
    if di == NoInst {
        return 0xFFFF_FFFF
    }
    inst := &f.insts[Cast[int](di)]
    if (inst.flags & InstFlagDead) != 0 {
        return 0xFFFF_FFFF
    }
    if inst.op == IrOp.ConstI32 {
        return u64(Trunc[u32](inst.imm))
    }
    if inst.op == IrOp.I32And {
        args := f.InstArgs(di)
        if args.Len() == 2 {
            var bound: u64 = 0xFFFF_FFFF
            if c0 := TryConstI32(f, args[0]) {
                if u64(c0) < bound {
                    bound = u64(c0)
                }
            }
            if c1 := TryConstI32(f, args[1]) {
                if u64(c1) < bound {
                    bound = u64(c1)
                }
            }
            return bound
        }
    }
    if inst.op == IrOp.I32ShrU {
        args := f.InstArgs(di)
        if args.Len() == 2 {
            if c1 := TryConstI32(f, args[1]) {
                sh := c1 & 31
                if sh > 0 {
                    return u64(u32(0xFFFF_FFFF) >> sh)
                }
            }
        }
    }
    if inst.op == IrOp.I32RemU {
        args := f.InstArgs(di)
        if args.Len() == 2 {
            if d := TryConstI32(f, args[1]) {
                if d > 0 {
                    return u64(d - 1)
                }
            }
        }
    }
    return match inst.op {
        .I32Load8U { 255 }
        .I32Load16U { 65_535 }
        .I32Clz | .I32Ctz | .I32Popcnt { 32 }
        .I32Eqz | .I32Eq | .I32Ne | .I32LtS | .I32LtU | .I32GtS | .I32GtU | .I32LeS | .I32LeU | .I32GeS | .I32GeU |
            .I64Eqz | .I64Eq | .I64Ne | .I64LtS | .I64LtU | .I64GtS | .I64GtU | .I64LeS | .I64LeU | .I64GeS | .I64GeU |
            .F32Eq | .F32Ne | .F32Lt | .F32Gt | .F32Le | .F32Ge |
            .F64Eq | .F64Ne | .F64Lt | .F64Gt | .F64Le | .F64Ge | .RefIsNull {
            1
        }
        _ { 0xFFFF_FFFF }
    }
}

// Exact Wasm `f32.min` (NaN -> canonical qNaN, min(-0.0, +0.0) = -0.0).
WasmF32MinBits(ab: u32, bb: u32): u32 {
    a := f32.FromBits(ab)
    b := f32.FromBits(bb)
    if math.IsNanF32(a) || math.IsNanF32(b) {
        return F32CanonNan
    }
    if a == 0.0 && b == 0.0 {
        return if ((ab | bb) & F32SignBit) != 0 { F32SignBit } else { 0 }
    }
    return if a < b { ab } else { bb }
}

// Exact Wasm `f32.max` (NaN -> canonical qNaN, max(-0.0, +0.0) = +0.0).
WasmF32MaxBits(ab: u32, bb: u32): u32 {
    a := f32.FromBits(ab)
    b := f32.FromBits(bb)
    if math.IsNanF32(a) || math.IsNanF32(b) {
        return F32CanonNan
    }
    if a == 0.0 && b == 0.0 {
        return if ((ab & bb) & F32SignBit) != 0 { F32SignBit } else { 0 }
    }
    return if a > b { ab } else { bb }
}

// Exact Wasm `f64.min` (NaN -> canonical qNaN, min(-0.0, +0.0) = -0.0).
WasmF64MinBits(ab: u64, bb: u64): u64 {
    a := f64.FromBits(ab)
    b := f64.FromBits(bb)
    if math.IsNan(a) || math.IsNan(b) {
        return F64CanonNan
    }
    if a == 0.0 && b == 0.0 {
        return if ((ab | bb) & F64SignBit) != 0 { F64SignBit } else { 0 }
    }
    return if a < b { ab } else { bb }
}

// Exact Wasm `f64.max` (NaN -> canonical qNaN, max(-0.0, +0.0) = +0.0).
WasmF64MaxBits(ab: u64, bb: u64): u64 {
    a := f64.FromBits(ab)
    b := f64.FromBits(bb)
    if math.IsNan(a) || math.IsNan(b) {
        return F64CanonNan
    }
    if a == 0.0 && b == 0.0 {
        return if ((ab & bb) & F64SignBit) != 0 { F64SignBit } else { 0 }
    }
    return if a > b { ab } else { bb }
}

// Attempts full constant folding on `id`. Returns true if folded in place.
TryConstantFold(f: mut Func, id: InstId): bool {
    inst := f.insts[Cast[int](id)]
    op := inst.op
    nargs := Cast[int](inst.args_len)
    aoff := Cast[int](inst.args_off)

    // 1. Unary constant folding.
    if nargs == 1 {
        a0 := f.args_pool[aoff]
        if c32 := TryConstI32(&*f, a0) {
            s32 := Trunc[i32](c32)
            match op {
                .I32Clz { RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, u64(Trunc[u32](math.LeadingZeros32(c32))))
                    return true }
                .I32Ctz { RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, u64(Trunc[u32](math.TrailingZeros32(c32))))
                    return true }
                .I32Popcnt { RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, u64(Trunc[u32](math.OnesCount32(c32))))
                    return true }
                .I32Eqz { RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, if c32 == 0 { 1 } else { 0 })
                    return true }
                .I32Extend8S {
                    b := Trunc[i8](c32)
                    RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, u64(Trunc[u32](i32(b))))
                    return true
                }
                .I32Extend16S {
                    h := Trunc[i16](c32)
                    RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, u64(Trunc[u32](i32(h))))
                    return true
                }
                .I64ExtendI32S {
                    RewriteToConst(f, id, IrOp.ConstI64, IrType.I64, Trunc[u64](i64(s32)))
                    return true
                }
                .I64ExtendI32U {
                    RewriteToConst(f, id, IrOp.ConstI64, IrType.I64, u64(c32))
                    return true
                }
                .F32ConvertI32S {
                    RewriteToConst(f, id, IrOp.ConstF32, IrType.F32, u64(Cast[f32](s32).Bits()))
                    return true
                }
                .F32ConvertI32U {
                    RewriteToConst(f, id, IrOp.ConstF32, IrType.F32, u64(Cast[f32](c32).Bits()))
                    return true
                }
                .F64ConvertI32S {
                    RewriteToConst(f, id, IrOp.ConstF64, IrType.F64, Cast[f64](s32).Bits())
                    return true
                }
                .F64ConvertI32U {
                    RewriteToConst(f, id, IrOp.ConstF64, IrType.F64, Cast[f64](c32).Bits())
                    return true
                }
                .F32ReinterpretI32 {
                    RewriteToConst(f, id, IrOp.ConstF32, IrType.F32, u64(c32))
                    return true
                }
                _ {}
            }
        }
        if c64 := TryConstI64(&*f, a0) {
            s64 := Trunc[i64](c64)
            match op {
                .I64Clz {
                    RewriteToConst(f, id, IrOp.ConstI64, IrType.I64, Trunc[u64](math.LeadingZeros64(c64)))
                    return true
                }
                .I64Ctz {
                    RewriteToConst(f, id, IrOp.ConstI64, IrType.I64, Trunc[u64](math.TrailingZeros64(c64)))
                    return true
                }
                .I64Popcnt {
                    RewriteToConst(f, id, IrOp.ConstI64, IrType.I64, Trunc[u64](math.OnesCount64(c64)))
                    return true
                }
                .I64Eqz { RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, if c64 == 0 { 1 } else { 0 })
                    return true }
                .I32WrapI64 { RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, u64(Trunc[u32](c64)))
                    return true }
                .I64Extend8S {
                    b := Trunc[i8](c64)
                    RewriteToConst(f, id, IrOp.ConstI64, IrType.I64, Trunc[u64](i64(b)))
                    return true
                }
                .I64Extend16S {
                    h := Trunc[i16](c64)
                    RewriteToConst(f, id, IrOp.ConstI64, IrType.I64, Trunc[u64](i64(h)))
                    return true
                }
                .I64Extend32S {
                    w := Trunc[i32](c64)
                    RewriteToConst(f, id, IrOp.ConstI64, IrType.I64, Trunc[u64](i64(w)))
                    return true
                }
                .F32ConvertI64S {
                    RewriteToConst(f, id, IrOp.ConstF32, IrType.F32, u64(Cast[f32](s64).Bits()))
                    return true
                }
                .F32ConvertI64U {
                    RewriteToConst(f, id, IrOp.ConstF32, IrType.F32, u64(Cast[f32](c64).Bits()))
                    return true
                }
                .F64ConvertI64S {
                    RewriteToConst(f, id, IrOp.ConstF64, IrType.F64, Cast[f64](s64).Bits())
                    return true
                }
                .F64ConvertI64U {
                    RewriteToConst(f, id, IrOp.ConstF64, IrType.F64, Cast[f64](c64).Bits())
                    return true
                }
                .F64ReinterpretI64 {
                    RewriteToConst(f, id, IrOp.ConstF64, IrType.F64, c64)
                    return true
                }
                _ {}
            }
        }
        if fb := TryConstF32Bits(&*f, a0) {
            x := f32.FromBits(fb)
            match op {
                .F32Abs { RewriteToConst(f, id, IrOp.ConstF32, IrType.F32, u64(fb & ~F32SignBit))
                    return true }
                .F32Neg { RewriteToConst(f, id, IrOp.ConstF32, IrType.F32, u64(fb ^ F32SignBit))
                    return true }
                .F32Ceil { RewriteToConst(f, id, IrOp.ConstF32, IrType.F32, u64(math.CeilF32(x).Bits()))
                    return true }
                .F32Floor { RewriteToConst(f, id, IrOp.ConstF32, IrType.F32, u64(math.FloorF32(x).Bits()))
                    return true }
                .F32Trunc { RewriteToConst(f, id, IrOp.ConstF32, IrType.F32, u64(math.RoundToZeroF32(x).Bits()))
                    return true }
                .F32Nearest { RewriteToConst(f, id, IrOp.ConstF32, IrType.F32, u64(math.RoundEvenF32(x).Bits()))
                    return true }
                .F32Sqrt {
                    r := Cast[f32](math.Sqrt(Cast[f64](x)))
                    rb := if math.IsNanF32(r) { F32CanonNan } else { r.Bits() }
                    RewriteToConst(f, id, IrOp.ConstF32, IrType.F32, u64(rb))
                    return true
                }
                .F64PromoteF32 {
                    r := Cast[f64](x)
                    rb := if math.IsNan(r) { F64CanonNan } else { r.Bits() }
                    RewriteToConst(f, id, IrOp.ConstF64, IrType.F64, rb)
                    return true
                }
                .I32ReinterpretF32 { RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, u64(fb))
                    return true }
                .I32TruncSatF32S {
                    RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, u64(Trunc[u32](math.CastSatF32[i32](x))))
                    return true
                }
                .I32TruncSatF32U {
                    RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, u64(math.CastSatF32[u32](x)))
                    return true
                }
                .I64TruncSatF32S {
                    RewriteToConst(f, id, IrOp.ConstI64, IrType.I64, Trunc[u64](math.CastSatF32[i64](x)))
                    return true
                }
                .I64TruncSatF32U {
                    RewriteToConst(f, id, IrOp.ConstI64, IrType.I64, math.CastSatF32[u64](x))
                    return true
                }
                // Trapping truncs: NEVER fold NaN, Inf, or out-of-range inputs!
                .I32TruncF32S {
                    if math.IsFiniteF32(x) && x >= -2147483648.0 && x < 2147483648.0 {
                        RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, u64(Trunc[u32](math.CastSatF32[i32](x))))
                        return true
                    }
                }
                .I32TruncF32U {
                    if math.IsFiniteF32(x) && x > -1.0 && x < 4294967296.0 {
                        RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, u64(math.CastSatF32[u32](x)))
                        return true
                    }
                }
                .I64TruncF32S {
                    if math.IsFiniteF32(x) && x >= -9223372036854775808.0 && x < 9223372036854775808.0 {
                        RewriteToConst(f, id, IrOp.ConstI64, IrType.I64, Trunc[u64](math.CastSatF32[i64](x)))
                        return true
                    }
                }
                .I64TruncF32U {
                    if math.IsFiniteF32(x) && x > -1.0 && x < 18446744073709551616.0 {
                        RewriteToConst(f, id, IrOp.ConstI64, IrType.I64, math.CastSatF32[u64](x))
                        return true
                    }
                }
                _ {}
            }
        }
        if db := TryConstF64Bits(&*f, a0) {
            x := f64.FromBits(db)
            match op {
                .F64Abs { RewriteToConst(f, id, IrOp.ConstF64, IrType.F64, db & ~F64SignBit)
                    return true }
                .F64Neg { RewriteToConst(f, id, IrOp.ConstF64, IrType.F64, db ^ F64SignBit)
                    return true }
                .F64Ceil { RewriteToConst(f, id, IrOp.ConstF64, IrType.F64, math.Ceil(x).Bits())
                    return true }
                .F64Floor { RewriteToConst(f, id, IrOp.ConstF64, IrType.F64, math.Floor(x).Bits())
                    return true }
                .F64Trunc { RewriteToConst(f, id, IrOp.ConstF64, IrType.F64, math.RoundToZero(x).Bits())
                    return true }
                .F64Nearest { RewriteToConst(f, id, IrOp.ConstF64, IrType.F64, math.RoundEven(x).Bits())
                    return true }
                .F64Sqrt { RewriteToConst(f, id, IrOp.ConstF64, IrType.F64, math.Sqrt(x).Bits())
                    return true }
                .F32DemoteF64 {
                    r := Cast[f32](x)
                    rb := if math.IsNanF32(r) { F32CanonNan } else { r.Bits() }
                    RewriteToConst(f, id, IrOp.ConstF32, IrType.F32, u64(rb))
                    return true
                }
                .I64ReinterpretF64 { RewriteToConst(f, id, IrOp.ConstI64, IrType.I64, db)
                    return true }
                .I32TruncSatF64S {
                    RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, u64(Trunc[u32](math.CastSat[i32](x))))
                    return true
                }
                .I32TruncSatF64U {
                    RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, u64(math.CastSat[u32](x)))
                    return true
                }
                .I64TruncSatF64S {
                    RewriteToConst(f, id, IrOp.ConstI64, IrType.I64, Trunc[u64](math.CastSat[i64](x)))
                    return true
                }
                .I64TruncSatF64U {
                    RewriteToConst(f, id, IrOp.ConstI64, IrType.I64, math.CastSat[u64](x))
                    return true
                }
                .I32TruncF64S {
                    if math.IsFinite(x) && x > -2147483649.0 && x < 2147483648.0 {
                        RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, u64(Trunc[u32](math.CastSat[i32](x))))
                        return true
                    }
                }
                .I32TruncF64U {
                    if math.IsFinite(x) && x > -1.0 && x < 4294967296.0 {
                        RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, u64(math.CastSat[u32](x)))
                        return true
                    }
                }
                .I64TruncF64S {
                    if math.IsFinite(x) && x >= -9223372036854775808.0 && x < 9223372036854775808.0 {
                        RewriteToConst(f, id, IrOp.ConstI64, IrType.I64, Trunc[u64](math.CastSat[i64](x)))
                        return true
                    }
                }
                .I64TruncF64U {
                    if math.IsFinite(x) && x > -1.0 && x < 18446744073709551616.0 {
                        RewriteToConst(f, id, IrOp.ConstI64, IrType.I64, math.CastSat[u64](x))
                        return true
                    }
                }
                _ {}
            }
        }
        return false
    }

    // 2. Binary constant folding.
    if nargs == 2 {
        a0 := f.args_pool[aoff]
        a1 := f.args_pool[aoff + 1]
        if u0 := TryConstI32(&*f, a0) {
            if u1 := TryConstI32(&*f, a1) {
                s0 := Trunc[i32](u0)
                s1 := Trunc[i32](u1)
                sh := u1 & 31
                match op {
                    .I32Add { RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, u64(u0 +% u1))
                        return true }
                    .I32Sub { RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, u64(u0 -% u1))
                        return true }
                    .I32Mul { RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, u64(u0 *% u1))
                        return true }
                    .I32DivS {
                        // Trap preservation: NEVER fold `/ 0` or `INT32_MIN / -1`!
                        if s1 != 0 && !(s0 == I32MinVal && s1 == -1) {
                            RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, u64(Trunc[u32](s0 / s1)))
                            return true
                        }
                    }
                    .I32DivU {
                        if u1 != 0 {
                            RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, u64(u0 / u1))
                            return true
                        }
                    }
                    .I32RemS {
                        if s1 != 0 {
                            res: i32 = if s0 == I32MinVal && s1 == -1 { 0 } else { s0 % s1 }
                            RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, u64(Trunc[u32](res)))
                            return true
                        }
                    }
                    .I32RemU {
                        if u1 != 0 {
                            RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, u64(u0 % u1))
                            return true
                        }
                    }
                    .I32And { RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, u64(u0 & u1))
                        return true }
                    .I32Or { RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, u64(u0 | u1))
                        return true }
                    .I32Xor { RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, u64(u0 ^ u1))
                        return true }
                    .I32Shl { RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, u64(u0 << sh))
                        return true }
                    .I32ShrS { RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, u64(Trunc[u32](s0 >> sh)))
                        return true }
                    .I32ShrU { RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, u64(u0 >> sh))
                        return true }
                    .I32Rotl { RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, u64(math.RotateLeft32(u0, Cast[int](sh))))
                        return true }
                    .I32Rotr { RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, u64(math.RotateRight32(u0, Cast[int](sh))))
                        return true }
                    .I32MulHiU {
                        hi := Trunc[u32]((u64(u0) *% u64(u1)) >> 32)
                        RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, u64(hi))
                        return true
                    }
                    .I32MulHiS {
                        hi := Trunc[u32](Trunc[u64]((i64(s0) *% i64(s1)) >> 32))
                        RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, u64(hi))
                        return true
                    }
                    .I32Andn {
                        RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, u64((~u0) & u1))
                        return true
                    }
                    .I32Eq | .I32Ne | .I32LtS | .I32LtU | .I32GtS | .I32GtU | .I32LeS | .I32LeU | .I32GeS | .I32GeU {
                        if cmp := OpToCmpCC(op) {
                            RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, if EvalCmpI32(cmp.cc, u0, u1) { 1 } else { 0 })
                            return true
                        }
                    }
                    _ {}
                }
            }
        }
        if u0 := TryConstI64(&*f, a0) {
            if u1 := TryConstI64(&*f, a1) {
                s0 := Trunc[i64](u0)
                s1 := Trunc[i64](u1)
                sh := Trunc[u32](u1 & 63)
                match op {
                    .I64Add { RewriteToConst(f, id, IrOp.ConstI64, IrType.I64, u0 +% u1)
                        return true }
                    .I64Sub { RewriteToConst(f, id, IrOp.ConstI64, IrType.I64, u0 -% u1)
                        return true }
                    .I64Mul { RewriteToConst(f, id, IrOp.ConstI64, IrType.I64, u0 *% u1)
                        return true }
                    .I64DivS {
                        if s1 != 0 && !(s0 == I64MinVal && s1 == -1) {
                            RewriteToConst(f, id, IrOp.ConstI64, IrType.I64, Trunc[u64](s0 / s1))
                            return true
                        }
                    }
                    .I64DivU {
                        if u1 != 0 {
                            RewriteToConst(f, id, IrOp.ConstI64, IrType.I64, u0 / u1)
                            return true
                        }
                    }
                    .I64RemS {
                        if s1 != 0 {
                            res: i64 = if s0 == I64MinVal && s1 == -1 { 0 } else { s0 % s1 }
                            RewriteToConst(f, id, IrOp.ConstI64, IrType.I64, Trunc[u64](res))
                            return true
                        }
                    }
                    .I64RemU {
                        if u1 != 0 {
                            RewriteToConst(f, id, IrOp.ConstI64, IrType.I64, u0 % u1)
                            return true
                        }
                    }
                    .I64And { RewriteToConst(f, id, IrOp.ConstI64, IrType.I64, u0 & u1)
                        return true }
                    .I64Or { RewriteToConst(f, id, IrOp.ConstI64, IrType.I64, u0 | u1)
                        return true }
                    .I64Xor { RewriteToConst(f, id, IrOp.ConstI64, IrType.I64, u0 ^ u1)
                        return true }
                    .I64Shl { RewriteToConst(f, id, IrOp.ConstI64, IrType.I64, u0 << sh)
                        return true }
                    .I64ShrS { RewriteToConst(f, id, IrOp.ConstI64, IrType.I64, Trunc[u64](s0 >> sh))
                        return true }
                    .I64ShrU { RewriteToConst(f, id, IrOp.ConstI64, IrType.I64, u0 >> sh)
                        return true }
                    .I64Rotl { RewriteToConst(f, id, IrOp.ConstI64, IrType.I64, math.RotateLeft64(u0, Cast[int](sh)))
                        return true }
                    .I64Rotr { RewriteToConst(f, id, IrOp.ConstI64, IrType.I64, math.RotateRight64(u0, Cast[int](sh)))
                        return true }
                    .I64MulHiU {
                        RewriteToConst(f, id, IrOp.ConstI64, IrType.I64, math.MulWide(u0, u1).hi)
                        return true
                    }
                    .I64Andn {
                        RewriteToConst(f, id, IrOp.ConstI64, IrType.I64, (~u0) & u1)
                        return true
                    }
                    .I64Eq | .I64Ne | .I64LtS | .I64LtU | .I64GtS | .I64GtU | .I64LeS | .I64LeU | .I64GeS | .I64GeU {
                        if cmp := OpToCmpCC(op) {
                            RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, if EvalCmpI64(cmp.cc, u0, u1) { 1 } else { 0 })
                            return true
                        }
                    }
                    _ {}
                }
            }
        }
        if fb0 := TryConstF32Bits(&*f, a0) {
            if fb1 := TryConstF32Bits(&*f, a1) {
                x := f32.FromBits(fb0)
                y := f32.FromBits(fb1)
                match op {
                    .F32Add { r := x + y
                        RewriteToConst(f, id, IrOp.ConstF32, IrType.F32, u64(if math.IsNanF32(r) { F32CanonNan } else { r.Bits() }))
                        return true }
                    .F32Sub { r := x - y
                        RewriteToConst(f, id, IrOp.ConstF32, IrType.F32, u64(if math.IsNanF32(r) { F32CanonNan } else { r.Bits() }))
                        return true }
                    .F32Mul { r := x * y
                        RewriteToConst(f, id, IrOp.ConstF32, IrType.F32, u64(if math.IsNanF32(r) { F32CanonNan } else { r.Bits() }))
                        return true }
                    .F32Div { r := x / y
                        RewriteToConst(f, id, IrOp.ConstF32, IrType.F32, u64(if math.IsNanF32(r) { F32CanonNan } else { r.Bits() }))
                        return true }
                    .F32Min { RewriteToConst(f, id, IrOp.ConstF32, IrType.F32, u64(WasmF32MinBits(fb0, fb1)))
                        return true }
                    .F32Max { RewriteToConst(f, id, IrOp.ConstF32, IrType.F32, u64(WasmF32MaxBits(fb0, fb1)))
                        return true }
                    .F32Copysign { RewriteToConst(f, id, IrOp.ConstF32, IrType.F32, u64((fb0 & ~F32SignBit) | (fb1 & F32SignBit)))
                        return true }
                    .F32Eq { RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, if x == y { 1 } else { 0 })
                        return true }
                    .F32Ne { RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, if x != y { 1 } else { 0 })
                        return true }
                    .F32Lt { RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, if x < y { 1 } else { 0 })
                        return true }
                    .F32Gt { RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, if x > y { 1 } else { 0 })
                        return true }
                    .F32Le { RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, if x <= y { 1 } else { 0 })
                        return true }
                    .F32Ge { RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, if x >= y { 1 } else { 0 })
                        return true }
                    _ {}
                }
            }
        }
        if db0 := TryConstF64Bits(&*f, a0) {
            if db1 := TryConstF64Bits(&*f, a1) {
                x := f64.FromBits(db0)
                y := f64.FromBits(db1)
                match op {
                    .F64Add { r := x + y
                        RewriteToConst(f, id, IrOp.ConstF64, IrType.F64, if math.IsNan(r) { F64CanonNan } else { r.Bits() })
                        return true }
                    .F64Sub { r := x - y
                        RewriteToConst(f, id, IrOp.ConstF64, IrType.F64, if math.IsNan(r) { F64CanonNan } else { r.Bits() })
                        return true }
                    .F64Mul { r := x * y
                        RewriteToConst(f, id, IrOp.ConstF64, IrType.F64, if math.IsNan(r) { F64CanonNan } else { r.Bits() })
                        return true }
                    .F64Div { r := x / y
                        RewriteToConst(f, id, IrOp.ConstF64, IrType.F64, if math.IsNan(r) { F64CanonNan } else { r.Bits() })
                        return true }
                    .F64Min { RewriteToConst(f, id, IrOp.ConstF64, IrType.F64, WasmF64MinBits(db0, db1))
                        return true }
                    .F64Max { RewriteToConst(f, id, IrOp.ConstF64, IrType.F64, WasmF64MaxBits(db0, db1))
                        return true }
                    .F64Copysign { RewriteToConst(f, id, IrOp.ConstF64, IrType.F64, (db0 & ~F64SignBit) | (db1 & F64SignBit))
                        return true }
                    .F64Eq { RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, if x == y { 1 } else { 0 })
                        return true }
                    .F64Ne { RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, if x != y { 1 } else { 0 })
                        return true }
                    .F64Lt { RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, if x < y { 1 } else { 0 })
                        return true }
                    .F64Gt { RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, if x > y { 1 } else { 0 })
                        return true }
                    .F64Le { RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, if x <= y { 1 } else { 0 })
                        return true }
                    .F64Ge { RewriteToConst(f, id, IrOp.ConstI32, IrType.I32, if x >= y { 1 } else { 0 })
                        return true }
                    _ {}
                }
            }
        }
    }
    return false
}
