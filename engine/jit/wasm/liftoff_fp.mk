// Tier 1 `Glint-Wasm` scalar floating-point (`f32`/`f64`) arithmetic, comparisons,
// exact Wasm `min`/`max`, SSE4.1 & SSE2 `ceil`/`floor`/`trunc`/`nearest`,
// trapping and saturating float-to-int truncations, int-to-float conversions, and bit reinterprets.

import masm_x64
import oct_front.wasm
import oct_platform.cpu

// IEEE 754 bit-pattern constants for pool loads.
const F32SignBit: u64 = 0x8000_0000
const F32AbsMask: u64 = 0x7FFF_FFFF
const F32CanonNaN: u64 = 0x7FC0_0000
const F32One: u64 = 0x3F80_0000
const F32NegOne: u64 = 0xBF80_0000
const F32Two23: u64 = 0x4B00_0000
const F32MinI32: u64 = 0xCF00_0000   // -2^31
const F32MaxI32P1: u64 = 0x4F00_0000 // 2^31
const F32MaxU32P1: u64 = 0x4F80_0000 // 2^32
const F32MinI64: u64 = 0xDF00_0000   // -2^63
const F32MaxI64P1: u64 = 0x5F00_0000 // 2^63
const F32MaxU64P1: u64 = 0x5F80_0000 // 2^64

const F64SignBit: u64 = 0x8000_0000_0000_0000
const F64AbsMask: u64 = 0x7FFF_FFFF_FFFF_FFFF
const F64CanonNaN: u64 = 0x7FF8_0000_0000_0000
const F64One: u64 = 0x3FF0_0000_0000_0000
const F64NegOne: u64 = 0xBFF0_0000_0000_0000
const F64Two52: u64 = 0x4330_0000_0000_0000
const F64MinI32M1: u64 = 0xC1E0_0000_0020_0000 // -2147483649.0 (-2^31 - 1)
const F64MinI32: u64 = 0xC1E0_0000_0000_0000   // -2147483648.0 (-2^31)
const F64MaxI32P1: u64 = 0x41E0_0000_0000_0000 // 2147483648.0 (2^31)
const F64MaxU32P1: u64 = 0x41F0_0000_0000_0000 // 4294967296.0 (2^32)
const F64MinI64: u64 = 0xC3E0_0000_0000_0000   // -2^63
const F64MaxI64P1: u64 = 0x43E0_0000_0000_0000 // 2^63
const F64MaxU64P1: u64 = 0x43F0_0000_0000_0000 // 2^64

// --- Constants ---

Liftoff.EmitF32Const(mut self, bits: u32): WasmCompileError!void {
    dst := self.AllocXmm()
    if bits == 0 {
        self.code.enc.SseRR(masm_x64.VecOp.Xorps, dst, dst)
    } else {
        lbl := self.code.enc.Const64(u64(bits))
        self.code.enc.SseLoad(masm_x64.VecMove.Movss, dst, masm_x64.Mem.Rip(lbl))
    }
    try self.PushXmm(wasm.ValType.F32, dst)
}

Liftoff.EmitF64Const(mut self, bits: u64): WasmCompileError!void {
    dst := self.AllocXmm()
    if bits == 0 {
        self.code.enc.SseRR(masm_x64.VecOp.Xorpd, dst, dst)
    } else {
        lbl := self.code.enc.Const64(bits)
        self.code.enc.SseLoad(masm_x64.VecMove.Movsd, dst, masm_x64.Mem.Rip(lbl))
    }
    try self.PushXmm(wasm.ValType.F64, dst)
}

// --- Floating-Point Comparisons (NaN-Exact) ---

Liftoff.EmitFpCmp(mut self, op: u8): WasmCompileError!void {
    is_f32 := op <= wasm.OpF32Ge
    rhs := try self.PopToXmmRead()
    lhs := try self.PopToXmmRead()
    dst := self.AllocGpr()
    // Swap operands for `lt`/`le` so we can use single-flag `seta`/`setae` (which are false on NaN!).
    is_lt := op == wasm.OpF32Lt || op == wasm.OpF64Lt
    is_le := op == wasm.OpF32Le || op == wasm.OpF64Le
    a := if is_lt || is_le { rhs } else { lhs }
    b := if is_lt || is_le { lhs } else { rhs }
    if is_f32 {
        self.code.enc.Ucomiss(a, b)
    } else {
        self.code.enc.SseUnRR(masm_x64.VecUn.Ucomisd, a, b)
    }
    if op == wasm.OpF32Eq || op == wasm.OpF64Eq {
        // Ordered equal: ZF=1 && PF=0.
        self.code.enc.SetccR(masm_x64.Cond.E, dst)
        self.code.enc.SetccR(masm_x64.Cond.Np, RegScratch)
        self.code.enc.AluRR(masm_x64.AluOp.And, masm_x64.Width.W8, dst, RegScratch)
    } else if op == wasm.OpF32Ne || op == wasm.OpF64Ne {
        // Unordered not-equal: ZF=0 || PF=1 (NaN != NaN is true).
        self.code.enc.SetccR(masm_x64.Cond.Ne, dst)
        self.code.enc.SetccR(masm_x64.Cond.P, RegScratch)
        self.code.enc.AluRR(masm_x64.AluOp.Or, masm_x64.Width.W8, dst, RegScratch)
    } else if is_lt || op == wasm.OpF32Gt || op == wasm.OpF64Gt {
        // CF=0 && ZF=0 (false on NaN).
        self.code.enc.SetccR(masm_x64.Cond.A, dst)
    } else {
        // `le` / `ge`: CF=0 (false on NaN).
        self.code.enc.SetccR(masm_x64.Cond.Ae, dst)
    }
    self.code.enc.MovzxRR(masm_x64.Width.W32, dst, masm_x64.Width.W8, dst)
    try self.PushGpr(wasm.ValType.I32, dst)
}

// --- Floating-Point Arithmetic & Conversions Dispatch ---

Liftoff.EmitFpOp(mut self, op: u8): WasmCompileError!void {
    match op {
        // f32 unary & binary (0x8B..0x98)
        wasm.OpF32Abs {
            x := try self.PopToXmmMut()
            lbl := self.code.enc.Const128(F32AbsMask, 0)
            self.code.enc.SseRM(masm_x64.VecOp.Andps, x, masm_x64.Mem.Rip(lbl))
            try self.PushXmm(wasm.ValType.F32, x)
        }
        wasm.OpF32Neg {
            x := try self.PopToXmmMut()
            lbl := self.code.enc.Const128(F32SignBit, 0)
            self.code.enc.SseRM(masm_x64.VecOp.Xorps, x, masm_x64.Mem.Rip(lbl))
            try self.PushXmm(wasm.ValType.F32, x)
        }
        wasm.OpF32Ceil { try self.EmitFpRound(true, masm_x64.RoundMode.Ceil) }
        wasm.OpF32Floor { try self.EmitFpRound(true, masm_x64.RoundMode.Floor) }
        wasm.OpF32Trunc { try self.EmitFpRound(true, masm_x64.RoundMode.Trunc) }
        wasm.OpF32Nearest { try self.EmitFpRound(true, masm_x64.RoundMode.Nearest) }
        wasm.OpF32Sqrt {
            x := try self.PopToXmmMut()
            self.code.enc.SseRR(masm_x64.VecOp.Sqrtss, x, x)
            try self.PushXmm(wasm.ValType.F32, x)
        }
        wasm.OpF32Add { try self.EmitFpBin(wasm.ValType.F32, masm_x64.VecOp.Addss) }
        wasm.OpF32Sub { try self.EmitFpBin(wasm.ValType.F32, masm_x64.VecOp.Subss) }
        wasm.OpF32Mul { try self.EmitFpBin(wasm.ValType.F32, masm_x64.VecOp.Mulss) }
        wasm.OpF32Div { try self.EmitFpBin(wasm.ValType.F32, masm_x64.VecOp.Divss) }
        wasm.OpF32Min { try self.EmitFpMinMax(true, true) }
        wasm.OpF32Max { try self.EmitFpMinMax(true, false) }
        wasm.OpF32Copysign { try self.EmitFpCopysign(true) }

        // f64 unary & binary (0x99..0xA6)
        wasm.OpF64Abs {
            x := try self.PopToXmmMut()
            lbl := self.code.enc.Const128(F64AbsMask, 0)
            self.code.enc.SseRM(masm_x64.VecOp.Andpd, x, masm_x64.Mem.Rip(lbl))
            try self.PushXmm(wasm.ValType.F64, x)
        }
        wasm.OpF64Neg {
            x := try self.PopToXmmMut()
            lbl := self.code.enc.Const128(F64SignBit, 0)
            self.code.enc.SseRM(masm_x64.VecOp.Xorpd, x, masm_x64.Mem.Rip(lbl))
            try self.PushXmm(wasm.ValType.F64, x)
        }
        wasm.OpF64Ceil { try self.EmitFpRound(false, masm_x64.RoundMode.Ceil) }
        wasm.OpF64Floor { try self.EmitFpRound(false, masm_x64.RoundMode.Floor) }
        wasm.OpF64Trunc { try self.EmitFpRound(false, masm_x64.RoundMode.Trunc) }
        wasm.OpF64Nearest { try self.EmitFpRound(false, masm_x64.RoundMode.Nearest) }
        wasm.OpF64Sqrt {
            x := try self.PopToXmmMut()
            self.code.enc.SseRR(masm_x64.VecOp.Sqrtsd, x, x)
            try self.PushXmm(wasm.ValType.F64, x)
        }
        wasm.OpF64Add { try self.EmitFpBin(wasm.ValType.F64, masm_x64.VecOp.Addsd) }
        wasm.OpF64Sub { try self.EmitFpBin(wasm.ValType.F64, masm_x64.VecOp.Subsd) }
        wasm.OpF64Mul { try self.EmitFpBin(wasm.ValType.F64, masm_x64.VecOp.Mulsd) }
        wasm.OpF64Div { try self.EmitFpBin(wasm.ValType.F64, masm_x64.VecOp.Divsd) }
        wasm.OpF64Min { try self.EmitFpMinMax(false, true) }
        wasm.OpF64Max { try self.EmitFpMinMax(false, false) }
        wasm.OpF64Copysign { try self.EmitFpCopysign(false) }

        // Trapping float-to-int truncations (0xA8..0xB1)
        wasm.OpI32TruncF32S { try self.EmitTruncF32ToI32(true) }
        wasm.OpI32TruncF32U { try self.EmitTruncF32ToI32(false) }
        wasm.OpI32TruncF64S { try self.EmitTruncF64ToI32(true) }
        wasm.OpI32TruncF64U { try self.EmitTruncF64ToI32(false) }
        wasm.OpI64TruncF32S { try self.EmitTruncF32ToI64(true) }
        wasm.OpI64TruncF32U { try self.EmitTruncF32ToI64(false) }
        wasm.OpI64TruncF64S { try self.EmitTruncF64ToI64(true) }
        wasm.OpI64TruncF64U { try self.EmitTruncF64ToI64(false) }

        // Int-to-float conversions & demote/promote (0xB2..0xBB)
        wasm.OpF32ConvertI32S {
            src := try self.PopToGprRead()
            dst := self.AllocXmm()
            self.code.enc.SseRR(masm_x64.VecOp.Xorps, dst, dst)
            self.code.enc.Cvtsi2ss(masm_x64.Width.W32, dst, src)
            try self.PushXmm(wasm.ValType.F32, dst)
        }
        wasm.OpF32ConvertI32U {
            src := try self.PopToGprRead()
            dst := self.AllocXmm()
            self.code.enc.MovRR(masm_x64.Width.W32, RegScratch, src)
            self.code.enc.SseRR(masm_x64.VecOp.Xorps, dst, dst)
            self.code.enc.Cvtsi2ss(masm_x64.Width.W64, dst, RegScratch)
            try self.PushXmm(wasm.ValType.F32, dst)
        }
        wasm.OpF32ConvertI64S {
            src := try self.PopToGprRead()
            dst := self.AllocXmm()
            self.code.enc.SseRR(masm_x64.VecOp.Xorps, dst, dst)
            self.code.enc.Cvtsi2ss(masm_x64.Width.W64, dst, src)
            try self.PushXmm(wasm.ValType.F32, dst)
        }
        wasm.OpF32ConvertI64U { try self.EmitConvertU64ToFp(true) }
        wasm.OpF32DemoteF64 {
            x := try self.PopToXmmMut()
            self.code.enc.SseRR(masm_x64.VecOp.Cvtsd2ss, x, x)
            try self.PushXmm(wasm.ValType.F32, x)
        }
        wasm.OpF64ConvertI32S {
            src := try self.PopToGprRead()
            dst := self.AllocXmm()
            self.code.enc.SseRR(masm_x64.VecOp.Xorpd, dst, dst)
            self.code.enc.Cvtsi2sdXR(masm_x64.Width.W32, dst, src)
            try self.PushXmm(wasm.ValType.F64, dst)
        }
        wasm.OpF64ConvertI32U {
            src := try self.PopToGprRead()
            dst := self.AllocXmm()
            self.code.enc.MovRR(masm_x64.Width.W32, RegScratch, src)
            self.code.enc.SseRR(masm_x64.VecOp.Xorpd, dst, dst)
            self.code.enc.Cvtsi2sdXR(masm_x64.Width.W64, dst, RegScratch)
            try self.PushXmm(wasm.ValType.F64, dst)
        }
        wasm.OpF64ConvertI64S {
            src := try self.PopToGprRead()
            dst := self.AllocXmm()
            self.code.enc.SseRR(masm_x64.VecOp.Xorpd, dst, dst)
            self.code.enc.Cvtsi2sdXR(masm_x64.Width.W64, dst, src)
            try self.PushXmm(wasm.ValType.F64, dst)
        }
        wasm.OpF64ConvertI64U { try self.EmitConvertU64ToFp(false) }
        wasm.OpF64PromoteF32 {
            x := try self.PopToXmmMut()
            self.code.enc.SseRR(masm_x64.VecOp.Cvtss2sd, x, x)
            try self.PushXmm(wasm.ValType.F64, x)
        }

        // Reinterprets (0xBC..0xBF)
        wasm.OpI32ReinterpretF32 {
            src := try self.PopToXmmRead()
            dst := self.AllocGpr()
            self.code.enc.MovdRX(masm_x64.Width.W32, dst, src)
            try self.PushGpr(wasm.ValType.I32, dst)
        }
        wasm.OpI64ReinterpretF64 {
            src := try self.PopToXmmRead()
            dst := self.AllocGpr()
            self.code.enc.MovdRX(masm_x64.Width.W64, dst, src)
            try self.PushGpr(wasm.ValType.I64, dst)
        }
        wasm.OpF32ReinterpretI32 {
            src := try self.PopToGprRead()
            dst := self.AllocXmm()
            self.code.enc.MovdXR(masm_x64.Width.W32, dst, src)
            try self.PushXmm(wasm.ValType.F32, dst)
        }
        wasm.OpF64ReinterpretI64 {
            src := try self.PopToGprRead()
            dst := self.AllocXmm()
            self.code.enc.MovdXR(masm_x64.Width.W64, dst, src)
            try self.PushXmm(wasm.ValType.F64, dst)
        }
        _ { fail WasmCompileError(kind: WasmCompileErrorKind.InvalidModule, message: "unknown scalar opcode") }
    }
}

Liftoff.EmitFpBin(mut self, vt: wasm.ValType, op: masm_x64.VecOp): WasmCompileError!void {
    rhs := try self.PopToXmmRead()
    lhs := try self.PopToXmmMut()
    self.code.enc.SseRR(op, lhs, rhs)
    try self.PushXmm(vt, lhs)
}

Liftoff.EmitFpCopysign(mut self, is_f32: bool): WasmCompileError!void {
    rhs := try self.PopToXmmRead()
    lhs := try self.PopToXmmMut()
    mask := self.code.enc.Const128(if is_f32 { F32SignBit } else { F64SignBit }, 0)
    self.code.enc.SseLoad(masm_x64.VecMove.Movdqa, XmmScratch, masm_x64.Mem.Rip(mask))
    // `lhs = lhs & ~sign_bit` (use `andnps` with sign mask first: `XmmScratch` = `~sign & lhs` -> no, preserve `rhs & sign`!).
    // Use `XmmScratch = rhs & sign_bit`, then `lhs = lhs & ~sign_bit`, then `lhs |= XmmScratch`!
    abs_mask := self.code.enc.Const128(if is_f32 { F32AbsMask } else { F64AbsMask }, 0)
    if is_f32 {
        self.code.enc.SseRR(masm_x64.VecOp.Andps, XmmScratch, rhs)
        self.code.enc.SseRM(masm_x64.VecOp.Andps, lhs, masm_x64.Mem.Rip(abs_mask))
        self.code.enc.SseRR(masm_x64.VecOp.Orps, lhs, XmmScratch)
    } else {
        self.code.enc.SseRR(masm_x64.VecOp.Andpd, XmmScratch, rhs)
        self.code.enc.SseRM(masm_x64.VecOp.Andpd, lhs, masm_x64.Mem.Rip(abs_mask))
        self.code.enc.SseRR(masm_x64.VecOp.Orpd, lhs, XmmScratch)
    }
    try self.PushXmm(if is_f32 { wasm.ValType.F32 } else { wasm.ValType.F64 }, lhs)
}

// Exact IEEE 754 / Wasm `f32`/`f64` `min`/`max`: propagates NaN as canonical NaN and distinguishes `-0.0` vs `+0.0`.
Liftoff.EmitFpMinMax(mut self, is_f32: bool, is_min: bool): WasmCompileError!void {
    rhs := try self.PopToXmmRead()
    lhs := try self.PopToXmmMut()
    is_nan := self.code.enc.NewLabel()
    is_eq := self.code.enc.NewLabel()
    done := self.code.enc.NewLabel()
    if is_f32 {
        self.code.enc.Ucomiss(lhs, rhs)
    } else {
        self.code.enc.SseUnRR(masm_x64.VecUn.Ucomisd, lhs, rhs)
    }
    self.code.enc.Jcc(masm_x64.Cond.P, is_nan)
    self.code.enc.Jcc(masm_x64.Cond.E, is_eq)
    op := if is_f32 {
        if is_min { masm_x64.VecOp.Minss } else { masm_x64.VecOp.Maxss }
    } else {
        if is_min { masm_x64.VecOp.Minsd } else { masm_x64.VecOp.Maxsd }
    }
    self.code.enc.SseRR(op, lhs, rhs)
    self.code.enc.Jmp(done)

    self.code.enc.Bind(is_eq)
    // Equal values (including `-0.0` and `+0.0`): `min` ORs sign bits (`-0.0`), `max` ANDs sign bits (`+0.0`).
    eq_op := if is_f32 {
        if is_min { masm_x64.VecOp.Orps } else { masm_x64.VecOp.Andps }
    } else {
        if is_min { masm_x64.VecOp.Orpd } else { masm_x64.VecOp.Andpd }
    }
    self.code.enc.SseRR(eq_op, lhs, rhs)
    self.code.enc.Jmp(done)

    self.code.enc.Bind(is_nan)
    nan_lbl := self.code.enc.Const64(if is_f32 { F32CanonNaN } else { F64CanonNaN })
    mv := if is_f32 { masm_x64.VecMove.Movss } else { masm_x64.VecMove.Movsd }
    self.code.enc.SseLoad(mv, lhs, masm_x64.Mem.Rip(nan_lbl))
    self.code.enc.Bind(done)
    try self.PushXmm(if is_f32 { wasm.ValType.F32 } else { wasm.ValType.F64 }, lhs)
}

// Emits `ceil`, `floor`, `trunc`, or `nearest` using SSE4.1 `roundss`/`roundsd` on V2+ and exact SSE2 fallback on Baseline.
Liftoff.EmitFpRound(mut self, is_f32: bool, mode: masm_x64.RoundMode): WasmCompileError!void {
    x := try self.PopToXmmMut()
    self.EmitFpRoundInPlace(x, is_f32, mode)
    try self.PushXmm(if is_f32 { wasm.ValType.F32 } else { wasm.ValType.F64 }, x)
}

// Reusable scalar rounding helper (also called by Baseline SSE2 SIMD128 `f32x4`/`f64x2` rounding).
Liftoff.EmitFpRoundInPlace(mut self, x: masm_x64.Xmm, is_f32: bool, mode: masm_x64.RoundMode) {
    if self.opts.features.Has(cpu.Feature.Sse41) {
        if is_f32 {
            self.code.enc.Roundss(mode, x, x)
        } else {
            self.code.enc.Roundsd(mode, x, x)
        }
        return
    }
    // Baseline SSE2 exact rounding (preserves `-0.0`, `±Inf`, quiets SNaN, ties-to-even for `Nearest`).
    done := self.code.enc.NewLabel()
    large_or_nan := self.code.enc.NewLabel()
    abs_mask := self.code.enc.Const128(if is_f32 { F32AbsMask } else { F64AbsMask }, 0)
    sign_mask := self.code.enc.Const128(if is_f32 { F32SignBit } else { F64SignBit }, 0)
    thresh := self.code.enc.Const64(if is_f32 { F32Two23 } else { F64Two52 })

    // `XmmScratch = |x|`; if `|x| >= 2^23 (f32) / 2^52 (f64)` or NaN, `x` is already integral/Inf/NaN.
    self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch, x)
    if is_f32 {
        self.code.enc.SseRM(masm_x64.VecOp.Andps, XmmScratch, masm_x64.Mem.Rip(abs_mask))
        self.code.enc.UcomissM(XmmScratch, masm_x64.Mem.Rip(thresh))
    } else {
        self.code.enc.SseRM(masm_x64.VecOp.Andpd, XmmScratch, masm_x64.Mem.Rip(abs_mask))
        self.code.enc.SseUnRM(masm_x64.VecUn.Ucomisd, XmmScratch, masm_x64.Mem.Rip(thresh))
    }
    self.code.enc.Jcc(masm_x64.Cond.P, large_or_nan)
    self.code.enc.Jcc(masm_x64.Cond.Ae, done)

    // Save sign bit of `x` in `[rbp + OffFrameTempA]` so `-0.0` is preserved cleanly.
    self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch, x)
    if is_f32 {
        self.code.enc.SseRM(masm_x64.VecOp.Andps, XmmScratch, masm_x64.Mem.Rip(sign_mask))
        self.code.enc.SseStore(masm_x64.VecMove.Movss, MemOff(RegFp, OffFrameTempA), XmmScratch)
    } else {
        self.code.enc.SseRM(masm_x64.VecOp.Andpd, XmmScratch, masm_x64.Mem.Rip(sign_mask))
        self.code.enc.SseStore(masm_x64.VecMove.Movsd, MemOff(RegFp, OffFrameTempA), XmmScratch)
    }

    if mode == masm_x64.RoundMode.Nearest {
        // Exact IEEE 754 round-to-nearest-even: `(x + copysign(2^23/2^52, x)) - copysign(2^23/2^52, x)`.
        if is_f32 {
            self.code.enc.SseLoad(masm_x64.VecMove.Movss, XmmScratch, masm_x64.Mem.Rip(thresh))
            self.code.enc.SseRM(masm_x64.VecOp.Orps, XmmScratch, MemOff(RegFp, OffFrameTempA))
            self.code.enc.SseRR(masm_x64.VecOp.Addss, x, XmmScratch)
            self.code.enc.SseRR(masm_x64.VecOp.Subss, x, XmmScratch)
            self.code.enc.SseRM(masm_x64.VecOp.Orps, x, MemOff(RegFp, OffFrameTempA))
        } else {
            self.code.enc.SseLoad(masm_x64.VecMove.Movsd, XmmScratch, masm_x64.Mem.Rip(thresh))
            self.code.enc.SseRM(masm_x64.VecOp.Orpd, XmmScratch, MemOff(RegFp, OffFrameTempA))
            self.code.enc.SseRR(masm_x64.VecOp.Addsd, x, XmmScratch)
            self.code.enc.SseRR(masm_x64.VecOp.Subsd, x, XmmScratch)
            self.code.enc.SseRM(masm_x64.VecOp.Orpd, x, MemOff(RegFp, OffFrameTempA))
        }
        self.code.enc.Jmp(done)
    } else {
        // Truncate via 64-bit integer conversion (`|x| < 2^52` always fits signed i64!).
        if is_f32 {
            self.code.enc.Cvttss2si(masm_x64.Width.W64, RegScratch, x)
            self.code.enc.SseRR(masm_x64.VecOp.Xorps, XmmScratch, XmmScratch)
            self.code.enc.Cvtsi2ss(masm_x64.Width.W64, XmmScratch, RegScratch)
        } else {
            self.code.enc.Cvttsd2siRX(masm_x64.Width.W64, RegScratch, x)
            self.code.enc.SseRR(masm_x64.VecOp.Xorpd, XmmScratch, XmmScratch)
            self.code.enc.Cvtsi2sdXR(masm_x64.Width.W64, XmmScratch, RegScratch)
        }
        if mode == masm_x64.RoundMode.Floor {
            skip_adj := self.code.enc.NewLabel()
            if is_f32 {
                self.code.enc.Ucomiss(XmmScratch, x)
            } else {
                self.code.enc.SseUnRR(masm_x64.VecUn.Ucomisd, XmmScratch, x)
            }
            self.code.enc.Jcc(masm_x64.Cond.Be, skip_adj)
            one := self.code.enc.Const64(if is_f32 { F32One } else { F64One })
            self.code.enc.SseRM(if is_f32 { masm_x64.VecOp.Subss } else { masm_x64.VecOp.Subsd }, XmmScratch, masm_x64.Mem.Rip(one))
            self.code.enc.Bind(skip_adj)
        } else if mode == masm_x64.RoundMode.Ceil {
            skip_adj := self.code.enc.NewLabel()
            if is_f32 {
                self.code.enc.Ucomiss(x, XmmScratch)
            } else {
                self.code.enc.SseUnRR(masm_x64.VecUn.Ucomisd, x, XmmScratch)
            }
            self.code.enc.Jcc(masm_x64.Cond.Be, skip_adj)
            one := self.code.enc.Const64(if is_f32 { F32One } else { F64One })
            self.code.enc.SseRM(if is_f32 { masm_x64.VecOp.Addss } else { masm_x64.VecOp.Addsd }, XmmScratch, masm_x64.Mem.Rip(one))
            self.code.enc.Bind(skip_adj)
        }
        // Restore sign bit (so `-0.5` -> `-0.0` under `trunc`/`ceil`) and move result to `x`.
        if is_f32 {
            self.code.enc.SseRM(masm_x64.VecOp.Orps, XmmScratch, MemOff(RegFp, OffFrameTempA))
            self.code.enc.MovssXX(x, XmmScratch)
        } else {
            self.code.enc.SseRM(masm_x64.VecOp.Orpd, XmmScratch, MemOff(RegFp, OffFrameTempA))
            self.code.enc.MovsdXX(x, XmmScratch)
        }
        self.code.enc.Jmp(done)
    }

    // NaN path: quiet SNaN cleanly by adding to itself (`addss/addsd x, x`).
    self.code.enc.Bind(large_or_nan)
    self.code.enc.SseRR(if is_f32 { masm_x64.VecOp.Addss } else { masm_x64.VecOp.Addsd }, x, x)
    self.code.enc.Bind(done)
}

// --- Unsigned u64 -> f32/f64 Conversion (Bit-Exact Round-to-Nearest-Even) ---

Liftoff.EmitConvertU64ToFp(mut self, is_f32: bool): WasmCompileError!void {
    src := try self.PopToGprMut()
    dst := self.AllocXmm()
    hi_bit := self.code.enc.NewLabel()
    done := self.code.enc.NewLabel()
    self.code.enc.SseRR(masm_x64.VecOp.Xorps, dst, dst)
    self.code.enc.TestRR(masm_x64.Width.W64, src, src)
    self.code.enc.Jcc(masm_x64.Cond.S, hi_bit)
    if is_f32 {
        self.code.enc.Cvtsi2ss(masm_x64.Width.W64, dst, src)
    } else {
        self.code.enc.Cvtsi2sdXR(masm_x64.Width.W64, dst, src)
    }
    self.code.enc.Jmp(done)

    self.code.enc.Bind(hi_bit)
    // Sticky bit preserves exact IEEE 754 round-to-nearest-even: `tmp = (src >> 1) | (src & 1)`.
    self.code.enc.MovRR(masm_x64.Width.W64, RegScratch, src)
    self.code.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W64, src, 1)
    self.code.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W64, RegScratch, 1)
    self.code.enc.AluRR(masm_x64.AluOp.Or, masm_x64.Width.W64, src, RegScratch)
    if is_f32 {
        self.code.enc.Cvtsi2ss(masm_x64.Width.W64, dst, src)
        self.code.enc.SseRR(masm_x64.VecOp.Addss, dst, dst)
    } else {
        self.code.enc.Cvtsi2sdXR(masm_x64.Width.W64, dst, src)
        self.code.enc.SseRR(masm_x64.VecOp.Addsd, dst, dst)
    }
    self.code.enc.Bind(done)
    try self.PushXmm(if is_f32 { wasm.ValType.F32 } else { wasm.ValType.F64 }, dst)
}

// --- Trapping Float -> Int Truncations (0xA8..0xB1) ---

Liftoff.EmitTruncF32ToI32(mut self, signed: bool): WasmCompileError!void {
    src := try self.PopToXmmRead()
    dst := self.AllocGpr()
    // NaN -> TrapInvalidConversion.
    self.code.enc.Ucomiss(src, src)
    self.code.enc.Jcc(masm_x64.Cond.P, self.UseTrap(TrapInvalidConversion))
    if signed {
        lo_lbl := self.code.enc.Const64(F32MinI32)
        hi_lbl := self.code.enc.Const64(F32MaxI32P1)
        self.code.enc.UcomissM(src, masm_x64.Mem.Rip(lo_lbl))
        self.code.enc.Jcc(masm_x64.Cond.B, self.UseTrap(TrapIntOverflow))
        self.code.enc.UcomissM(src, masm_x64.Mem.Rip(hi_lbl))
        self.code.enc.Jcc(masm_x64.Cond.Ae, self.UseTrap(TrapIntOverflow))
        self.code.enc.Cvttss2si(masm_x64.Width.W32, dst, src)
    } else {
        lo_lbl := self.code.enc.Const64(F32NegOne)
        hi_lbl := self.code.enc.Const64(F32MaxU32P1)
        self.code.enc.UcomissM(src, masm_x64.Mem.Rip(lo_lbl))
        self.code.enc.Jcc(masm_x64.Cond.Be, self.UseTrap(TrapIntOverflow))
        self.code.enc.UcomissM(src, masm_x64.Mem.Rip(hi_lbl))
        self.code.enc.Jcc(masm_x64.Cond.Ae, self.UseTrap(TrapIntOverflow))
        self.code.enc.Cvttss2si(masm_x64.Width.W64, dst, src)
    }
    try self.PushGpr(wasm.ValType.I32, dst)
}

Liftoff.EmitTruncF64ToI32(mut self, signed: bool): WasmCompileError!void {
    src := try self.PopToXmmRead()
    dst := self.AllocGpr()
    self.code.enc.SseUnRR(masm_x64.VecUn.Ucomisd, src, src)
    self.code.enc.Jcc(masm_x64.Cond.P, self.UseTrap(TrapInvalidConversion))
    if signed {
        lo_lbl := self.code.enc.Const64(F64MinI32M1)
        hi_lbl := self.code.enc.Const64(F64MaxI32P1)
        self.code.enc.SseUnRM(masm_x64.VecUn.Ucomisd, src, masm_x64.Mem.Rip(lo_lbl))
        self.code.enc.Jcc(masm_x64.Cond.Be, self.UseTrap(TrapIntOverflow))
        self.code.enc.SseUnRM(masm_x64.VecUn.Ucomisd, src, masm_x64.Mem.Rip(hi_lbl))
        self.code.enc.Jcc(masm_x64.Cond.Ae, self.UseTrap(TrapIntOverflow))
        self.code.enc.Cvttsd2siRX(masm_x64.Width.W32, dst, src)
    } else {
        lo_lbl := self.code.enc.Const64(F64NegOne)
        hi_lbl := self.code.enc.Const64(F64MaxU32P1)
        self.code.enc.SseUnRM(masm_x64.VecUn.Ucomisd, src, masm_x64.Mem.Rip(lo_lbl))
        self.code.enc.Jcc(masm_x64.Cond.Be, self.UseTrap(TrapIntOverflow))
        self.code.enc.SseUnRM(masm_x64.VecUn.Ucomisd, src, masm_x64.Mem.Rip(hi_lbl))
        self.code.enc.Jcc(masm_x64.Cond.Ae, self.UseTrap(TrapIntOverflow))
        self.code.enc.Cvttsd2siRX(masm_x64.Width.W64, dst, src)
    }
    try self.PushGpr(wasm.ValType.I32, dst)
}

Liftoff.EmitTruncF32ToI64(mut self, signed: bool): WasmCompileError!void {
    src := try self.PopToXmmRead()
    dst := self.AllocGpr()
    self.code.enc.Ucomiss(src, src)
    self.code.enc.Jcc(masm_x64.Cond.P, self.UseTrap(TrapInvalidConversion))
    if signed {
        lo_lbl := self.code.enc.Const64(F32MinI64)
        hi_lbl := self.code.enc.Const64(F32MaxI64P1)
        self.code.enc.UcomissM(src, masm_x64.Mem.Rip(lo_lbl))
        self.code.enc.Jcc(masm_x64.Cond.B, self.UseTrap(TrapIntOverflow))
        self.code.enc.UcomissM(src, masm_x64.Mem.Rip(hi_lbl))
        self.code.enc.Jcc(masm_x64.Cond.Ae, self.UseTrap(TrapIntOverflow))
        self.code.enc.Cvttss2si(masm_x64.Width.W64, dst, src)
    } else {
        lo_lbl := self.code.enc.Const64(F32NegOne)
        mid_lbl := self.code.enc.Const64(F32MaxI64P1)
        hi_lbl := self.code.enc.Const64(F32MaxU64P1)
        self.code.enc.UcomissM(src, masm_x64.Mem.Rip(lo_lbl))
        self.code.enc.Jcc(masm_x64.Cond.Be, self.UseTrap(TrapIntOverflow))
        self.code.enc.UcomissM(src, masm_x64.Mem.Rip(hi_lbl))
        self.code.enc.Jcc(masm_x64.Cond.Ae, self.UseTrap(TrapIntOverflow))
        hi_range := self.code.enc.NewLabel()
        done := self.code.enc.NewLabel()
        self.code.enc.UcomissM(src, masm_x64.Mem.Rip(mid_lbl))
        self.code.enc.Jcc(masm_x64.Cond.Ae, hi_range)
        self.code.enc.Cvttss2si(masm_x64.Width.W64, dst, src)
        self.code.enc.Jmp(done)
        self.code.enc.Bind(hi_range)
        self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch, src)
        self.code.enc.SseRM(masm_x64.VecOp.Subss, XmmScratch, masm_x64.Mem.Rip(mid_lbl))
        self.code.enc.Cvttss2si(masm_x64.Width.W64, dst, XmmScratch)
        self.code.enc.MovImm64(RegScratch, Trunc[i64](F64SignBit))
        self.code.enc.AluRR(masm_x64.AluOp.Xor, masm_x64.Width.W64, dst, RegScratch)
        self.code.enc.Bind(done)
    }
    try self.PushGpr(wasm.ValType.I64, dst)
}

Liftoff.EmitTruncF64ToI64(mut self, signed: bool): WasmCompileError!void {
    src := try self.PopToXmmRead()
    dst := self.AllocGpr()
    self.code.enc.SseUnRR(masm_x64.VecUn.Ucomisd, src, src)
    self.code.enc.Jcc(masm_x64.Cond.P, self.UseTrap(TrapInvalidConversion))
    if signed {
        lo_lbl := self.code.enc.Const64(F64MinI64)
        hi_lbl := self.code.enc.Const64(F64MaxI64P1)
        self.code.enc.SseUnRM(masm_x64.VecUn.Ucomisd, src, masm_x64.Mem.Rip(lo_lbl))
        self.code.enc.Jcc(masm_x64.Cond.B, self.UseTrap(TrapIntOverflow))
        self.code.enc.SseUnRM(masm_x64.VecUn.Ucomisd, src, masm_x64.Mem.Rip(hi_lbl))
        self.code.enc.Jcc(masm_x64.Cond.Ae, self.UseTrap(TrapIntOverflow))
        self.code.enc.Cvttsd2siRX(masm_x64.Width.W64, dst, src)
    } else {
        lo_lbl := self.code.enc.Const64(F64NegOne)
        mid_lbl := self.code.enc.Const64(F64MaxI64P1)
        hi_lbl := self.code.enc.Const64(F64MaxU64P1)
        self.code.enc.SseUnRM(masm_x64.VecUn.Ucomisd, src, masm_x64.Mem.Rip(lo_lbl))
        self.code.enc.Jcc(masm_x64.Cond.Be, self.UseTrap(TrapIntOverflow))
        self.code.enc.SseUnRM(masm_x64.VecUn.Ucomisd, src, masm_x64.Mem.Rip(hi_lbl))
        self.code.enc.Jcc(masm_x64.Cond.Ae, self.UseTrap(TrapIntOverflow))
        hi_range := self.code.enc.NewLabel()
        done := self.code.enc.NewLabel()
        self.code.enc.SseUnRM(masm_x64.VecUn.Ucomisd, src, masm_x64.Mem.Rip(mid_lbl))
        self.code.enc.Jcc(masm_x64.Cond.Ae, hi_range)
        self.code.enc.Cvttsd2siRX(masm_x64.Width.W64, dst, src)
        self.code.enc.Jmp(done)
        self.code.enc.Bind(hi_range)
        self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch, src)
        self.code.enc.SseRM(masm_x64.VecOp.Subsd, XmmScratch, masm_x64.Mem.Rip(mid_lbl))
        self.code.enc.Cvttsd2siRX(masm_x64.Width.W64, dst, XmmScratch)
        self.code.enc.MovImm64(RegScratch, Trunc[i64](F64SignBit))
        self.code.enc.AluRR(masm_x64.AluOp.Xor, masm_x64.Width.W64, dst, RegScratch)
        self.code.enc.Bind(done)
    }
    try self.PushGpr(wasm.ValType.I64, dst)
}

// --- Saturating Float -> Int Truncations (`0xFC 0..7`) ---

Liftoff.EmitTruncSatF32ToI32(mut self, signed: bool): WasmCompileError!void {
    src := try self.PopToXmmRead()
    dst := self.AllocGpr()
    is_nan := self.code.enc.NewLabel()
    sat_lo := self.code.enc.NewLabel()
    sat_hi := self.code.enc.NewLabel()
    done := self.code.enc.NewLabel()
    self.code.enc.Ucomiss(src, src)
    self.code.enc.Jcc(masm_x64.Cond.P, is_nan)
    if signed {
        lo_lbl := self.code.enc.Const64(F32MinI32)
        hi_lbl := self.code.enc.Const64(F32MaxI32P1)
        self.code.enc.UcomissM(src, masm_x64.Mem.Rip(lo_lbl))
        self.code.enc.Jcc(masm_x64.Cond.B, sat_lo)
        self.code.enc.UcomissM(src, masm_x64.Mem.Rip(hi_lbl))
        self.code.enc.Jcc(masm_x64.Cond.Ae, sat_hi)
        self.code.enc.Cvttss2si(masm_x64.Width.W32, dst, src)
        self.code.enc.Jmp(done)
        self.code.enc.Bind(sat_lo)
        self.code.enc.MovRI(masm_x64.Width.W32, dst, -0x7FFF_FFFF - 1)
        self.code.enc.Jmp(done)
        self.code.enc.Bind(sat_hi)
        self.code.enc.MovRI(masm_x64.Width.W32, dst, 0x7FFF_FFFF)
        self.code.enc.Jmp(done)
    } else {
        lo_lbl := self.code.enc.Const64(F32NegOne)
        hi_lbl := self.code.enc.Const64(F32MaxU32P1)
        self.code.enc.UcomissM(src, masm_x64.Mem.Rip(lo_lbl))
        self.code.enc.Jcc(masm_x64.Cond.Be, is_nan)
        self.code.enc.UcomissM(src, masm_x64.Mem.Rip(hi_lbl))
        self.code.enc.Jcc(masm_x64.Cond.Ae, sat_hi)
        self.code.enc.Cvttss2si(masm_x64.Width.W64, dst, src)
        self.code.enc.Jmp(done)
        self.code.enc.Bind(sat_hi)
        self.code.enc.MovRI(masm_x64.Width.W32, dst, -1)
        self.code.enc.Jmp(done)
    }
    self.code.enc.Bind(is_nan)
    self.code.enc.AluRR(masm_x64.AluOp.Xor, masm_x64.Width.W32, dst, dst)
    self.code.enc.Bind(done)
    try self.PushGpr(wasm.ValType.I32, dst)
}

Liftoff.EmitTruncSatF64ToI32(mut self, signed: bool): WasmCompileError!void {
    src := try self.PopToXmmRead()
    dst := self.AllocGpr()
    is_nan := self.code.enc.NewLabel()
    sat_lo := self.code.enc.NewLabel()
    sat_hi := self.code.enc.NewLabel()
    done := self.code.enc.NewLabel()
    self.code.enc.SseUnRR(masm_x64.VecUn.Ucomisd, src, src)
    self.code.enc.Jcc(masm_x64.Cond.P, is_nan)
    if signed {
        lo_lbl := self.code.enc.Const64(F64MinI32M1)
        hi_lbl := self.code.enc.Const64(F64MaxI32P1)
        self.code.enc.SseUnRM(masm_x64.VecUn.Ucomisd, src, masm_x64.Mem.Rip(lo_lbl))
        self.code.enc.Jcc(masm_x64.Cond.Be, sat_lo)
        self.code.enc.SseUnRM(masm_x64.VecUn.Ucomisd, src, masm_x64.Mem.Rip(hi_lbl))
        self.code.enc.Jcc(masm_x64.Cond.Ae, sat_hi)
        self.code.enc.Cvttsd2siRX(masm_x64.Width.W32, dst, src)
        self.code.enc.Jmp(done)
        self.code.enc.Bind(sat_lo)
        self.code.enc.MovRI(masm_x64.Width.W32, dst, -0x7FFF_FFFF - 1)
        self.code.enc.Jmp(done)
        self.code.enc.Bind(sat_hi)
        self.code.enc.MovRI(masm_x64.Width.W32, dst, 0x7FFF_FFFF)
        self.code.enc.Jmp(done)
    } else {
        lo_lbl := self.code.enc.Const64(F64NegOne)
        hi_lbl := self.code.enc.Const64(F64MaxU32P1)
        self.code.enc.SseUnRM(masm_x64.VecUn.Ucomisd, src, masm_x64.Mem.Rip(lo_lbl))
        self.code.enc.Jcc(masm_x64.Cond.Be, is_nan)
        self.code.enc.SseUnRM(masm_x64.VecUn.Ucomisd, src, masm_x64.Mem.Rip(hi_lbl))
        self.code.enc.Jcc(masm_x64.Cond.Ae, sat_hi)
        self.code.enc.Cvttsd2siRX(masm_x64.Width.W64, dst, src)
        self.code.enc.Jmp(done)
        self.code.enc.Bind(sat_hi)
        self.code.enc.MovRI(masm_x64.Width.W32, dst, -1)
        self.code.enc.Jmp(done)
    }
    self.code.enc.Bind(is_nan)
    self.code.enc.AluRR(masm_x64.AluOp.Xor, masm_x64.Width.W32, dst, dst)
    self.code.enc.Bind(done)
    try self.PushGpr(wasm.ValType.I32, dst)
}

Liftoff.EmitTruncSatF32ToI64(mut self, signed: bool): WasmCompileError!void {
    src := try self.PopToXmmRead()
    dst := self.AllocGpr()
    is_nan := self.code.enc.NewLabel()
    sat_lo := self.code.enc.NewLabel()
    sat_hi := self.code.enc.NewLabel()
    done := self.code.enc.NewLabel()
    self.code.enc.Ucomiss(src, src)
    self.code.enc.Jcc(masm_x64.Cond.P, is_nan)
    if signed {
        lo_lbl := self.code.enc.Const64(F32MinI64)
        hi_lbl := self.code.enc.Const64(F32MaxI64P1)
        self.code.enc.UcomissM(src, masm_x64.Mem.Rip(lo_lbl))
        self.code.enc.Jcc(masm_x64.Cond.B, sat_lo)
        self.code.enc.UcomissM(src, masm_x64.Mem.Rip(hi_lbl))
        self.code.enc.Jcc(masm_x64.Cond.Ae, sat_hi)
        self.code.enc.Cvttss2si(masm_x64.Width.W64, dst, src)
        self.code.enc.Jmp(done)
        self.code.enc.Bind(sat_lo)
        self.code.enc.MovImm64(dst, Trunc[i64](F64SignBit))
        self.code.enc.Jmp(done)
        self.code.enc.Bind(sat_hi)
        self.code.enc.MovImm64(dst, 0x7FFF_FFFF_FFFF_FFFF)
        self.code.enc.Jmp(done)
    } else {
        lo_lbl := self.code.enc.Const64(F32NegOne)
        mid_lbl := self.code.enc.Const64(F32MaxI64P1)
        hi_lbl := self.code.enc.Const64(F32MaxU64P1)
        hi_range := self.code.enc.NewLabel()
        self.code.enc.UcomissM(src, masm_x64.Mem.Rip(lo_lbl))
        self.code.enc.Jcc(masm_x64.Cond.Be, is_nan)
        self.code.enc.UcomissM(src, masm_x64.Mem.Rip(hi_lbl))
        self.code.enc.Jcc(masm_x64.Cond.Ae, sat_hi)
        self.code.enc.UcomissM(src, masm_x64.Mem.Rip(mid_lbl))
        self.code.enc.Jcc(masm_x64.Cond.Ae, hi_range)
        self.code.enc.Cvttss2si(masm_x64.Width.W64, dst, src)
        self.code.enc.Jmp(done)
        self.code.enc.Bind(hi_range)
        self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch, src)
        self.code.enc.SseRM(masm_x64.VecOp.Subss, XmmScratch, masm_x64.Mem.Rip(mid_lbl))
        self.code.enc.Cvttss2si(masm_x64.Width.W64, dst, XmmScratch)
        self.code.enc.MovImm64(RegScratch, Trunc[i64](F64SignBit))
        self.code.enc.AluRR(masm_x64.AluOp.Xor, masm_x64.Width.W64, dst, RegScratch)
        self.code.enc.Jmp(done)
        self.code.enc.Bind(sat_hi)
        self.code.enc.MovRI(masm_x64.Width.W64, dst, -1)
        self.code.enc.Jmp(done)
    }
    self.code.enc.Bind(is_nan)
    self.code.enc.AluRR(masm_x64.AluOp.Xor, masm_x64.Width.W32, dst, dst)
    self.code.enc.Bind(done)
    try self.PushGpr(wasm.ValType.I64, dst)
}

Liftoff.EmitTruncSatF64ToI64(mut self, signed: bool): WasmCompileError!void {
    src := try self.PopToXmmRead()
    dst := self.AllocGpr()
    is_nan := self.code.enc.NewLabel()
    sat_lo := self.code.enc.NewLabel()
    sat_hi := self.code.enc.NewLabel()
    done := self.code.enc.NewLabel()
    self.code.enc.SseUnRR(masm_x64.VecUn.Ucomisd, src, src)
    self.code.enc.Jcc(masm_x64.Cond.P, is_nan)
    if signed {
        lo_lbl := self.code.enc.Const64(F64MinI64)
        hi_lbl := self.code.enc.Const64(F64MaxI64P1)
        self.code.enc.SseUnRM(masm_x64.VecUn.Ucomisd, src, masm_x64.Mem.Rip(lo_lbl))
        self.code.enc.Jcc(masm_x64.Cond.B, sat_lo)
        self.code.enc.SseUnRM(masm_x64.VecUn.Ucomisd, src, masm_x64.Mem.Rip(hi_lbl))
        self.code.enc.Jcc(masm_x64.Cond.Ae, sat_hi)
        self.code.enc.Cvttsd2siRX(masm_x64.Width.W64, dst, src)
        self.code.enc.Jmp(done)
        self.code.enc.Bind(sat_lo)
        self.code.enc.MovImm64(dst, Trunc[i64](F64SignBit))
        self.code.enc.Jmp(done)
        self.code.enc.Bind(sat_hi)
        self.code.enc.MovImm64(dst, 0x7FFF_FFFF_FFFF_FFFF)
        self.code.enc.Jmp(done)
    } else {
        lo_lbl := self.code.enc.Const64(F64NegOne)
        mid_lbl := self.code.enc.Const64(F64MaxI64P1)
        hi_lbl := self.code.enc.Const64(F64MaxU64P1)
        hi_range := self.code.enc.NewLabel()
        self.code.enc.SseUnRM(masm_x64.VecUn.Ucomisd, src, masm_x64.Mem.Rip(lo_lbl))
        self.code.enc.Jcc(masm_x64.Cond.Be, is_nan)
        self.code.enc.SseUnRM(masm_x64.VecUn.Ucomisd, src, masm_x64.Mem.Rip(hi_lbl))
        self.code.enc.Jcc(masm_x64.Cond.Ae, sat_hi)
        self.code.enc.SseUnRM(masm_x64.VecUn.Ucomisd, src, masm_x64.Mem.Rip(mid_lbl))
        self.code.enc.Jcc(masm_x64.Cond.Ae, hi_range)
        self.code.enc.Cvttsd2siRX(masm_x64.Width.W64, dst, src)
        self.code.enc.Jmp(done)
        self.code.enc.Bind(hi_range)
        self.code.enc.SseMov(masm_x64.VecMove.Movaps, XmmScratch, src)
        self.code.enc.SseRM(masm_x64.VecOp.Subsd, XmmScratch, masm_x64.Mem.Rip(mid_lbl))
        self.code.enc.Cvttsd2siRX(masm_x64.Width.W64, dst, XmmScratch)
        self.code.enc.MovImm64(RegScratch, Trunc[i64](F64SignBit))
        self.code.enc.AluRR(masm_x64.AluOp.Xor, masm_x64.Width.W64, dst, RegScratch)
        self.code.enc.Jmp(done)
        self.code.enc.Bind(sat_hi)
        self.code.enc.MovRI(masm_x64.Width.W64, dst, -1)
        self.code.enc.Jmp(done)
    }
    self.code.enc.Bind(is_nan)
    self.code.enc.AluRR(masm_x64.AluOp.Xor, masm_x64.Width.W32, dst, dst)
    self.code.enc.Bind(done)
    try self.PushGpr(wasm.ValType.I64, dst)
}
