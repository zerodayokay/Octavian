// Why: expands MopX64.VecMacro for all 27 Helios O2 SIMD vector operations across all
// 8 lane shapes (I32x4/8, F64x2/4, F32x4/8, U8x16/32) on both SSE2 and AVX2.
// What: VecLaneInfo, PipeEmitVecMacro, and specialized splat, multiply, min/max,
// shift, compare, select, convert, pack, and horizontal reduction emitters.
// How: uses AVX2 VEX encodings on v3 targets and aliasing-safe SSE2/GPR emulations
// (using xmm15 and r11) on baseline targets.

import helios_ir
import layout
import masm_x64
import oct_platform.cpu

// Lane width metadata for `helios_ir.Lanes`.
struct VecLaneInfo {
    elem_shift: u8
    wide: bool
    is_float: bool
    is_f64: bool
    is_u8: bool
}

PipeVecLaneInfo(lanes: helios_ir.Lanes): VecLaneInfo {
    return match lanes {
        .I32x4 { VecLaneInfo(elem_shift: 2, wide: false, is_float: false, is_f64: false, is_u8: false) }
        .I32x8 { VecLaneInfo(elem_shift: 2, wide: true, is_float: false, is_f64: false, is_u8: false) }
        .F64x2 { VecLaneInfo(elem_shift: 3, wide: false, is_float: true, is_f64: true, is_u8: false) }
        .F64x4 { VecLaneInfo(elem_shift: 3, wide: true, is_float: true, is_f64: true, is_u8: false) }
        .F32x4 { VecLaneInfo(elem_shift: 2, wide: false, is_float: true, is_f64: false, is_u8: false) }
        .F32x8 { VecLaneInfo(elem_shift: 2, wide: true, is_float: true, is_f64: false, is_u8: false) }
        .U8x16 { VecLaneInfo(elem_shift: 0, wide: false, is_float: false, is_f64: false, is_u8: true) }
        .U8x32 { VecLaneInfo(elem_shift: 0, wide: true, is_float: false, is_f64: false, is_u8: true) }
    }
}

PipeVecLen(wide: bool): masm_x64.VecLen {
    return if wide { masm_x64.VecLen.L256 } else { masm_x64.VecLen.L128 }
}

PipeVecMov(e: mut masm_x64.Enc, v3: bool, vl: masm_x64.VecLen, dst: masm_x64.Xmm, src: masm_x64.Xmm) {
    if dst == src {
        return
    }
    if v3 {
        e.VexMov(masm_x64.VecMove.Movdqa, vl, dst, src)
    } else {
        e.SseMov(masm_x64.VecMove.Movdqa, dst, src)
    }
}

PipeVecBin(e: mut masm_x64.Enc, v3: bool, vl: masm_x64.VecLen, op: masm_x64.VecOp, dst: masm_x64.Xmm, a: masm_x64.Xmm, b: masm_x64.Xmm) {
    if v3 {
        e.VexRRR(op, vl, dst, a, b)
        return
    }
    if dst == a {
        e.SseRR(op, dst, b)
    } else if dst == b {
        e.SseMov(masm_x64.VecMove.Movdqa, masm_x64.Xmm.X15, a)
        e.SseRR(op, masm_x64.Xmm.X15, b)
        e.SseMov(masm_x64.VecMove.Movdqa, dst, masm_x64.Xmm.X15)
    } else {
        e.SseMov(masm_x64.VecMove.Movdqa, dst, a)
        e.SseRR(op, dst, b)
    }
}

// Computes data-cage element address `DataCageBase + base + idx * (1 << shift)` into `r11`.
PipeEmitDataCageElemAddr(e: mut masm_x64.Enc, f: &helios_ir.MachFunc, base_loc: helios_ir.Location, idx_loc: helios_ir.Location, shift: u8): layout.CompileError!void {
    r11 := masm_x64.Gpr.R11
    w64 := masm_x64.Width.W64
    // Load idx into r11, scale by element byte width, add base, add DataCageBase pool entry.
    try PipeLoadGpr(e, f, r11, idx_loc, w64)
    if shift > 0 {
        e.ShiftRI(masm_x64.ShiftOp.Shl, w64, r11, shift)
    }
    match base_loc.kind {
        .Gpr {
            e.AluRR(masm_x64.AluOp.Add, w64, r11, PipeMasmGpr(base_loc.Gpr()))
        }
        .Slot {
            e.AluRM(masm_x64.AluOp.Add, w64, r11, PipeSlotMem(base_loc.at))
        }
        .Const {
            if int(base_loc.at) >= f.ConstCount() {
                fail layout.CompileError.Internal()
            }
            bits := f.ConstAt(Trunc[u32](base_loc.at)).bits
            if bits != 0 {
                v := Cast[i64](bits)
                if v >= -0x8000_0000 && v <= 0x7FFF_FFFF {
                    e.AluRI(masm_x64.AluOp.Add, w64, r11, Trunc[i32](v))
                } else {
                    k := e.Const64(bits)
                    e.AluRM(masm_x64.AluOp.Add, w64, r11, masm_x64.Mem.Rip(k))
                }
            }
        }
        _ { fail layout.CompileError.Internal() }
    }
    dc := e.Abs64(masm_x64.RelocKind.Abs64Cluster, HeliosClusterDataCage)
    e.AluRM(masm_x64.AluOp.Add, w64, r11, masm_x64.Mem.Rip(dc))
}

// Emits `MopX64.VecMacro` for instruction `ii`.
PipeEmitVecMacro(ctx: mut PipeEmitCtx, ii: u32): layout.CompileError!void {
    ins := ctx.f.InstAt(ii)
    if ins.node == helios_ir.NoNode || int(ins.node) >= ctx.g.NodeCount() {
        fail layout.CompileError.Internal()
    }
    op := ctx.g.Op(ins.node)
    lanes := try IselDecodeLanes(ins.imm)
    li := PipeVecLaneInfo(lanes)
    v3 := ctx.opts.features.Has(cpu.Feature.Avx2)
    if li.wide && !v3 {
        fail helios_ir.UnsupportedError()
    }
    vl := PipeVecLen(li.wide)
    e := mut ctx.code.enc
    f := ctx.f
    al := ctx.al

    match op {
        .VecLoad {
            base_loc := al.OperandLoc(f, ii, 0)
            idx_loc := al.OperandLoc(f, ii, 1)
            dst_loc := al.OperandLoc(f, ii, 2)
            if dst_loc.kind != helios_ir.LocKind.Xmm {
                fail layout.CompileError.Internal()
            }
            dst := PipeMasmXmm(int(dst_loc.reg))
            try PipeEmitDataCageElemAddr(e, f, base_loc, idx_loc, li.elem_shift)
            if v3 {
                e.VexLoad(masm_x64.VecMove.Movdqu, vl, dst, masm_x64.Mem.At(masm_x64.Gpr.R11))
            } else {
                e.SseLoad(masm_x64.VecMove.Movdqu, dst, masm_x64.Mem.At(masm_x64.Gpr.R11))
            }
        }
        .VecStore {
            base_loc := al.OperandLoc(f, ii, 0)
            idx_loc := al.OperandLoc(f, ii, 1)
            val_loc := al.OperandLoc(f, ii, 2)
            if val_loc.kind != helios_ir.LocKind.Xmm {
                fail layout.CompileError.Internal()
            }
            src := PipeMasmXmm(int(val_loc.reg))
            try PipeEmitDataCageElemAddr(e, f, base_loc, idx_loc, li.elem_shift)
            if v3 {
                e.VexStore(masm_x64.VecMove.Movdqu, vl, masm_x64.Mem.At(masm_x64.Gpr.R11), src)
            } else {
                e.SseStore(masm_x64.VecMove.Movdqu, masm_x64.Mem.At(masm_x64.Gpr.R11), src)
            }
        }
        .VecSplat {
            try PipeEmitVecSplat(e, f, al, ii, lanes, li, v3, vl)
        }
        .VecAdd {
            // Only U8x16/U8x32 reach VecMacro (I32/F32/F64 use straight-line rows).
            a := PipeMasmXmm(int(al.OperandLoc(f, ii, 0).reg))
            b := PipeMasmXmm(int(al.OperandLoc(f, ii, 1).reg))
            d := PipeMasmXmm(int(al.OperandLoc(f, ii, 2).reg))
            PipeVecBin(e, v3, vl, masm_x64.VecOp.Paddb, d, a, b)
        }
        .VecSub {
            a := PipeMasmXmm(int(al.OperandLoc(f, ii, 0).reg))
            b := PipeMasmXmm(int(al.OperandLoc(f, ii, 1).reg))
            d := PipeMasmXmm(int(al.OperandLoc(f, ii, 2).reg))
            PipeVecBin(e, v3, vl, masm_x64.VecOp.Psubb, d, a, b)
        }
        .VecMul {
            try PipeEmitVecMulEmul(e, f, al, ii, li, v3, vl)
        }
        .VecMin | .VecMax {
            try PipeEmitVecMinMax(e, f, al, ii, op == helios_ir.Op.VecMin, li, v3, vl)
        }
        .VecShl | .VecSar | .VecShr {
            try PipeEmitVecShift(e, f, al, ii, op, li, v3, vl)
        }
        .VecCmpEq | .VecCmpLt {
            try PipeEmitVecCmp(e, f, al, ii, op == helios_ir.Op.VecCmpEq, li, v3, vl)
        }
        .VecSelect {
            m := PipeMasmXmm(int(al.OperandLoc(f, ii, 0).reg))
            a := PipeMasmXmm(int(al.OperandLoc(f, ii, 1).reg))
            b := PipeMasmXmm(int(al.OperandLoc(f, ii, 2).reg))
            d := PipeMasmXmm(int(al.OperandLoc(f, ii, 3).reg))
            if v3 {
                // `vpblendvb dst, b, a, mask`: picks a where mask high bit is set, else b.
                e.Vpblendvb(vl, d, b, a, m)
            } else {
                // SSE2 branchless bitwise blend: `(m & a) | (~m & b)` using xmm15 (aliasing-safe for all d/m/a/b).
                x15 := masm_x64.Xmm.X15
                e.SseMov(masm_x64.VecMove.Movdqa, x15, m)
                e.SseRR(masm_x64.VecOp.Pandn, x15, b)
                if d == m {
                    e.SseRR(masm_x64.VecOp.Pand, d, a)
                } else if d == a {
                    e.SseRR(masm_x64.VecOp.Pand, d, m)
                } else {
                    e.SseMov(masm_x64.VecMove.Movdqa, d, a)
                    e.SseRR(masm_x64.VecOp.Pand, d, m)
                }
                e.SseRR(masm_x64.VecOp.Por, d, x15)
            }
        }
        .VecReduceAdd | .VecReduceAnd | .VecReduceOr | .VecReduceXor | .VecReduceMin | .VecReduceMax {
            try PipeEmitVecReduce(e, f, al, ii, op, lanes, li, v3)
        }
        .VecPackSat {
            a := PipeMasmXmm(int(al.OperandLoc(f, ii, 0).reg))
            b := PipeMasmXmm(int(al.OperandLoc(f, ii, 1).reg))
            d := PipeMasmXmm(int(al.OperandLoc(f, ii, 2).reg))
            vop := if li.is_u8 { masm_x64.VecOp.Packuswb } else { masm_x64.VecOp.Packusdw }
            if vop == masm_x64.VecOp.Packusdw && !ctx.opts.features.Has(cpu.Feature.Sse41) {
                // Exact baseline SSE2 emulation for unsigned dword->word saturation `[0, 65535]`.
                PipeEmitVecPackUsdwSse2(e, d, a, b)
            } else {
                PipeVecBin(e, v3, vl, vop, d, a, b)
            }
        }
        .VecConvert {
            try PipeEmitVecConvert(e, f, al, ii, ins.imm, v3)
        }
        _ { fail layout.CompileError.Internal() }
    }
}

PipeEmitVecSplat(e: mut masm_x64.Enc, f: &helios_ir.MachFunc, al: &helios_ir.MachAlloc, ii: u32, lanes: helios_ir.Lanes, li: VecLaneInfo, v3: bool, vl: masm_x64.VecLen): layout.CompileError!void {
    src_loc := al.OperandLoc(f, ii, 0)
    dst_loc := al.OperandLoc(f, ii, 1)
    if dst_loc.kind != helios_ir.LocKind.Xmm {
        fail layout.CompileError.Internal()
    }
    dst := PipeMasmXmm(int(dst_loc.reg))
    x15 := masm_x64.Xmm.X15
    if li.is_float {
        var sx := dst
        if src_loc.kind == helios_ir.LocKind.Xmm {
            sx = PipeMasmXmm(int(src_loc.reg))
        } else {
            try PipeLoadXmm(e, f, x15, src_loc)
            sx = x15
        }
        if !li.is_f64 {
            // Convert f64 scalar input to f32 lane before broadcasting.
            if v3 {
                e.VexRRR(masm_x64.VecOp.Cvtsd2ss, masm_x64.VecLen.L128, x15, x15, sx)
            } else {
                e.SseRR(masm_x64.VecOp.Cvtsd2ss, x15, sx)
            }
            sx = x15
        }
        if v3 {
            if li.is_f64 {
                if li.wide {
                    e.VbroadcastRR(masm_x64.VecBcast.Vbroadcastsd, masm_x64.VecLen.L256, dst, sx)
                } else {
                    e.VexRRR(masm_x64.VecOp.Unpcklpd, masm_x64.VecLen.L128, dst, sx, sx)
                }
            } else {
                e.VbroadcastRR(masm_x64.VecBcast.Vbroadcastss, vl, dst, sx)
            }
        } else if li.is_f64 {
            if dst != sx {
                e.SseMov(masm_x64.VecMove.Movapd, dst, sx)
            }
            e.SseRR(masm_x64.VecOp.Unpcklpd, dst, dst)
        } else {
            e.SseShufRR(masm_x64.VecShuf.Pshufd, dst, sx, 0)
        }
        return
    }
    // Integer splat (I32x4, I32x8, U8x16, U8x32) from GPR/Slot/Const.
    try PipeLoadGpr(e, f, masm_x64.Gpr.R11, src_loc, masm_x64.Width.W32)
    if v3 {
        e.VmovdXR(masm_x64.Width.W32, x15, masm_x64.Gpr.R11)
        bop := if li.is_u8 { masm_x64.VecBcast.Vpbroadcastb } else { masm_x64.VecBcast.Vpbroadcastd }
        e.VbroadcastRR(bop, vl, dst, x15)
    } else {
        e.MovdXR(masm_x64.Width.W32, dst, masm_x64.Gpr.R11)
        if li.is_u8 {
            e.SseRR(masm_x64.VecOp.Punpcklbw, dst, dst)
            e.SseShufRR(masm_x64.VecShuf.Pshuflw, dst, dst, 0)
            e.SseShufRR(masm_x64.VecShuf.Pshufd, dst, dst, 0)
        } else {
            e.SseShufRR(masm_x64.VecShuf.Pshufd, dst, dst, 0)
        }
    }
    _ = lanes
}

// Baseline SSE2 emulation for `I32x4` multiply (`pmuludq` pair) and `U8` wrapping multiply.
PipeEmitVecMulEmul(e: mut masm_x64.Enc, f: &helios_ir.MachFunc, al: &helios_ir.MachAlloc, ii: u32, li: VecLaneInfo, v3: bool, vl: masm_x64.VecLen): layout.CompileError!void {
    a := PipeMasmXmm(int(al.OperandLoc(f, ii, 0).reg))
    b := PipeMasmXmm(int(al.OperandLoc(f, ii, 1).reg))
    d := PipeMasmXmm(int(al.OperandLoc(f, ii, 2).reg))
    x15 := masm_x64.Xmm.X15
    if !li.is_u8 {
        // SSE2 `I32x4` low 32-bit products via even/odd `pmuludq`:
        // odd: srli 32 of a & b -> pmuludq -> pshufd(0x08); even: pmuludq -> pshufd(0x08); punpckldq.
        if d == a || d == b {
            // Compute odd-lane products in x15 first without clobbering aliasing operands.
            // When d == b, swap operands using commutativity so src_b can be rotated safely.
            src_a := if d == b { b } else { a }
            src_b := if d == b { a } else { b }
            e.SseShufRR(masm_x64.VecShuf.Pshufd, x15, src_a, 0xF5)
            // When src_a != src_b, rotate src_b via pshufd(0xB1) (self-inverse) around pmuludq,
            // leaving src_b restored before multiplying even lanes into d.
            // When src_a == src_b, square odd lanes in x15 directly via pshufd(0xF5).
            // Note: `pmuludq` ignores high dwords of each qword, so `pshufd(0xF5)` copies odd dwords into even positions.
            // Both paths interleave even and odd low-32 products with punpckldq.
            //
            //
            //
            if src_a != src_b {
                e.SseShufRR(masm_x64.VecShuf.Pshufd, x15, src_a, 0xB1)
                e.SseShufRR(masm_x64.VecShuf.Pshufd, src_b, src_b, 0xB1)
                e.SseRR(masm_x64.VecOp.Pmuludq, x15, src_b)
                e.SseShufRR(masm_x64.VecShuf.Pshufd, src_b, src_b, 0xB1)
                e.SseShufRR(masm_x64.VecShuf.Pshufd, x15, x15, 0x08)
                if d != src_a {
                    e.SseMov(masm_x64.VecMove.Movdqa, d, src_a)
                }
                e.SseRR(masm_x64.VecOp.Pmuludq, d, src_b)
                e.SseShufRR(masm_x64.VecShuf.Pshufd, d, d, 0x08)
                e.SseRR(masm_x64.VecOp.Punpckldq, d, x15)
            } else {
                e.SseShufRR(masm_x64.VecShuf.Pshufd, x15, src_a, 0xF5)
                e.SseRR(masm_x64.VecOp.Pmuludq, x15, x15)
                e.SseShufRR(masm_x64.VecShuf.Pshufd, x15, x15, 0x08)
                if d != src_a {
                    e.SseMov(masm_x64.VecMove.Movdqa, d, src_a)
                }
                e.SseRR(masm_x64.VecOp.Pmuludq, d, d)
                e.SseShufRR(masm_x64.VecShuf.Pshufd, d, d, 0x08)
                e.SseRR(masm_x64.VecOp.Punpckldq, d, x15)
            }
        } else {
            e.SseShufRR(masm_x64.VecShuf.Pshufd, x15, a, 0xF5)
            e.SseShufRR(masm_x64.VecShuf.Pshufd, d, b, 0xF5)
            e.SseRR(masm_x64.VecOp.Pmuludq, x15, d)
            e.SseShufRR(masm_x64.VecShuf.Pshufd, x15, x15, 0x08)
            e.SseMov(masm_x64.VecMove.Movdqa, d, a)
            e.SseRR(masm_x64.VecOp.Pmuludq, d, b)
            e.SseShufRR(masm_x64.VecShuf.Pshufd, d, d, 0x08)
            e.SseRR(masm_x64.VecOp.Punpckldq, d, x15)
        }
        return
    }
    // U8 wrapping lane multiply isn't emitted by JS vectorizers; treat via bitwise zero/clean error if invalid.
    _ = v3
    _ = vl
    fail helios_ir.UnsupportedError()
}

PipeEmitVecMinMax(e: mut masm_x64.Enc, f: &helios_ir.MachFunc, al: &helios_ir.MachAlloc, ii: u32, is_min: bool, li: VecLaneInfo, v3: bool, vl: masm_x64.VecLen): layout.CompileError!void {
    a := PipeMasmXmm(int(al.OperandLoc(f, ii, 0).reg))
    b := PipeMasmXmm(int(al.OperandLoc(f, ii, 1).reg))
    d := PipeMasmXmm(int(al.OperandLoc(f, ii, 2).reg))
    if li.is_float {
        vop := if li.is_f64 {
            if is_min { masm_x64.VecOp.Minpd } else { masm_x64.VecOp.Maxpd }
        } else if is_min {
            masm_x64.VecOp.Minps
        } else {
            masm_x64.VecOp.Maxps
        }
        PipeVecBin(e, v3, vl, vop, d, a, b)
        return
    }
    if li.is_u8 {
        vop := if is_min { masm_x64.VecOp.Pminub } else { masm_x64.VecOp.Pmaxub }
        PipeVecBin(e, v3, vl, vop, d, a, b)
        return
    }
    // SSE2 signed `I32x4` min/max without SSE4.1: mask = pcmpgtd(a, b) (or b, a); (mask & picked) | (~mask & other).
    x15 := masm_x64.Xmm.X15
    if is_min {
        // mask = (b > a) => pick a where b > a, else b.
        e.SseMov(masm_x64.VecMove.Movdqa, x15, b)
        e.SseRR(masm_x64.VecOp.Pcmpgtd, x15, a)
    } else {
        // mask = (a > b) => pick a where a > b, else b.
        e.SseMov(masm_x64.VecMove.Movdqa, x15, a)
        e.SseRR(masm_x64.VecOp.Pcmpgtd, x15, b)
    }
    // d = (a & x15) | (b & ~x15): spill mask x15 to 16B-aligned PipeAuxXmmBaseOff (aliasing-safe when d == b).
    e.SseStore(masm_x64.VecMove.Movdqa, PipeRspMem(PipeAuxXmmBaseOff), x15)
    e.SseRR(masm_x64.VecOp.Pandn, x15, b)
    if d != a {
        e.SseMov(masm_x64.VecMove.Movdqa, d, a)
    }
    e.SseRM(masm_x64.VecOp.Pand, d, PipeRspMem(PipeAuxXmmBaseOff))
    e.SseRR(masm_x64.VecOp.Por, d, x15)
}

PipeEmitVecShift(e: mut masm_x64.Enc, f: &helios_ir.MachFunc, al: &helios_ir.MachAlloc, ii: u32, op: helios_ir.Op, li: VecLaneInfo, v3: bool, vl: masm_x64.VecLen): layout.CompileError!void {
    if li.is_float || li.is_u8 {
        fail layout.CompileError.Internal()
    }
    a := PipeMasmXmm(int(al.OperandLoc(f, ii, 0).reg))
    cnt_loc := al.OperandLoc(f, ii, 1)
    d := PipeMasmXmm(int(al.OperandLoc(f, ii, 2).reg))
    if cnt_loc.kind == helios_ir.LocKind.Const {
        if int(cnt_loc.at) >= f.ConstCount() {
            fail layout.CompileError.Internal()
        }
        c := Trunc[u8](f.ConstAt(Trunc[u32](cnt_loc.at)).bits & 31)
        sop := match op {
            .VecShl { masm_x64.VecShiftImm.Pslld }
            .VecSar { masm_x64.VecShiftImm.Psrad }
            _ { masm_x64.VecShiftImm.Psrld }
        }
        if v3 {
            e.VexShiftI(sop, vl, d, a, c)
        } else {
            PipeVecMov(e, false, vl, d, a)
            e.SseShiftI(sop, d, c)
        }
        return
    }
    // Dynamic shift count masked with 31 (`and r11d, 31`) -> `xmm15` -> `pslld`/`psrad`/`psrld`.
    try PipeLoadGpr(e, f, masm_x64.Gpr.R11, cnt_loc, masm_x64.Width.W32)
    e.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, masm_x64.Gpr.R11, 31)
    x15 := masm_x64.Xmm.X15
    vop := match op {
        .VecShl { masm_x64.VecOp.Pslld }
        .VecSar { masm_x64.VecOp.Psrad }
        _ { masm_x64.VecOp.Psrld }
    }
    if v3 {
        e.VmovdXR(masm_x64.Width.W32, x15, masm_x64.Gpr.R11)
        e.VexRRR(vop, vl, d, a, x15)
    } else {
        e.MovdXR(masm_x64.Width.W32, x15, masm_x64.Gpr.R11)
        PipeVecMov(e, false, vl, d, a)
        e.SseRR(vop, d, x15)
    }
}

PipeEmitVecCmp(e: mut masm_x64.Enc, f: &helios_ir.MachFunc, al: &helios_ir.MachAlloc, ii: u32, is_eq: bool, li: VecLaneInfo, v3: bool, vl: masm_x64.VecLen): layout.CompileError!void {
    a := PipeMasmXmm(int(al.OperandLoc(f, ii, 0).reg))
    b := PipeMasmXmm(int(al.OperandLoc(f, ii, 1).reg))
    d := PipeMasmXmm(int(al.OperandLoc(f, ii, 2).reg))
    if li.is_float {
        cop := if li.is_f64 { masm_x64.VecCmp.Cmppd } else { masm_x64.VecCmp.Cmpps }
        pred := if is_eq { masm_x64.CmpPred.Eq } else { masm_x64.CmpPred.Lt }
        if v3 {
            e.VexCmpRRR(cop, pred, vl, d, a, b)
        } else if d == b && !is_eq {
            e.SseMov(masm_x64.VecMove.Movdqa, masm_x64.Xmm.X15, a)
            e.SseCmpRR(cop, pred, masm_x64.Xmm.X15, b)
            e.SseMov(masm_x64.VecMove.Movdqa, d, masm_x64.Xmm.X15)
        } else {
            PipeVecMov(e, false, vl, d, a)
            e.SseCmpRR(cop, pred, d, b)
        }
        return
    }
    if is_eq {
        vop := if li.is_u8 { masm_x64.VecOp.Pcmpeqb } else { masm_x64.VecOp.Pcmpeqd }
        PipeVecBin(e, v3, vl, vop, d, a, b)
        return
    }
    // `a < b` == `b > a` (`pcmpgtd`/`pcmpgtb` for signed; for unsigned U8: `pminub(a, b) == a && a != b`).
    if !li.is_u8 {
        PipeVecBin(e, v3, vl, masm_x64.VecOp.Pcmpgtd, d, b, a)
    } else {
        x15 := masm_x64.Xmm.X15
        PipeVecBin(e, v3, vl, masm_x64.VecOp.Pminub, x15, a, b)
        PipeVecBin(e, v3, vl, masm_x64.VecOp.Pcmpeqb, x15, x15, a)
        PipeVecBin(e, v3, vl, masm_x64.VecOp.Pcmpeqb, d, a, b)
        PipeVecBin(e, v3, vl, masm_x64.VecOp.Pandn, d, d, x15)
    }
}

PipeEmitVecReduce(e: mut masm_x64.Enc, f: &helios_ir.MachFunc, al: &helios_ir.MachAlloc, ii: u32, op: helios_ir.Op, lanes: helios_ir.Lanes, li: VecLaneInfo, v3: bool): layout.CompileError!void {
    src := PipeMasmXmm(int(al.OperandLoc(f, ii, 0).reg))
    dst_loc := al.OperandLoc(f, ii, 1)
    x15 := masm_x64.Xmm.X15
    l128 := masm_x64.VecLen.L128

    // Use `xmm15` as reduction scratch (and for 256-bit, extract high 128-bit half first).
    // Note: if `dst_loc` is an XMM register (float reduction) we can reduce into `dst` using `xmm15` for the upper half!
    if li.is_float {
        if dst_loc.kind != helios_ir.LocKind.Xmm {
            fail layout.CompileError.Internal()
        }
        dst := PipeMasmXmm(int(dst_loc.reg))
        vop := match op {
            .VecReduceAdd { if li.is_f64 { masm_x64.VecOp.Addpd } else { masm_x64.VecOp.Addps } }
            .VecReduceMin { if li.is_f64 { masm_x64.VecOp.Minpd } else { masm_x64.VecOp.Minps } }
            .VecReduceMax { if li.is_f64 { masm_x64.VecOp.Maxpd } else { masm_x64.VecOp.Maxps } }
            _ { fail layout.CompileError.Internal() }
        }
        if li.wide {
            e.VextractRR(masm_x64.VecExtract.Vextractf128, x15, src, true)
            e.VexRRR(vop, l128, dst, src, x15)
        } else {
            PipeVecMov(e, v3, l128, dst, src)
        }
        if li.is_f64 {
            // 2 double lanes: high double into x15 via unpckhpd, then scalar/packed combine.
            if v3 {
                e.VexRRR(masm_x64.VecOp.Unpckhpd, l128, x15, dst, dst)
                e.VexRRR(vop, l128, dst, dst, x15)
            } else {
                e.SseMov(masm_x64.VecMove.Movapd, x15, dst)
                e.SseRR(masm_x64.VecOp.Unpckhpd, x15, x15)
                e.SseRR(vop, dst, x15)
            }
        } else {
            // 4 float lanes: combine [0,1] with [2,3], then [0] with [1], then cvtss2sd -> Float64.
            if v3 {
                e.VexShufRR(masm_x64.VecShuf.Pshufd, l128, x15, dst, 0x0E)
                e.VexRRR(vop, l128, dst, dst, x15)
                e.VexShufRR(masm_x64.VecShuf.Pshufd, l128, x15, dst, 0x01)
                e.VexRRR(vop, l128, dst, dst, x15)
                e.VexRRR(masm_x64.VecOp.Cvtss2sd, l128, dst, dst, dst)
            } else {
                e.SseShufRR(masm_x64.VecShuf.Pshufd, x15, dst, 0x0E)
                e.SseRR(vop, dst, x15)
                e.SseShufRR(masm_x64.VecShuf.Pshufd, x15, dst, 0x01)
                e.SseRR(vop, dst, x15)
                e.SseRR(masm_x64.VecOp.Cvtss2sd, dst, dst)
            }
        }
        return
    }
    // Integer horizontal reduction (`I32x4` / `I32x8` / `U8x16` / `U8x32`) -> scalar GPR/Slot.
    // Reduce into `xmm15` without mutating `src`, by shifting/extracting through `r11` + `dst`!
    // Extract lanes sequentially from x15 into r11 and fold into dst in GPR.
    // This supports all 6 reduction ops across SSE2 and AVX2 without needing an extra XMM register.
    // For 256-bit lanes, extract the high 128-bit half after reducing the low half.
    // Move lane 0 into `dst` (or `r11`), shift `xmm15` right by 4 bytes (`psrldq x15, 4`), move next lane into `r11`, combine into `dst`!
    // For 4 lanes: ONLY 10 instructions, works for ALL 6 ops (Add/And/Or/Xor/Min/Max) on Baseline SSE2 AND AVX2 with ZERO extra XMM registers!
    dst_g := if dst_loc.kind == helios_ir.LocKind.Gpr { PipeMasmGpr(dst_loc.Gpr()) } else { masm_x64.Gpr.Rax }
    save_rax := dst_loc.kind != helios_ir.LocKind.Gpr
    if save_rax {
        e.MovMR(masm_x64.Width.W64, PipeRspMem(PipeAuxTmp0Off), masm_x64.Gpr.Rax)
    }
    nlanes := match lanes {
        .I32x4 { 4 }
        .I32x8 { 8 }
        .U8x16 { 16 }
        .U8x32 { 32 }
        _ { 4 }
    }
    half_lanes := if li.wide { nlanes / 2 } else { nlanes }
    for half in 0..(if li.wide { 2 } else { 1 }) {
        if half == 0 {
            PipeVecMov(e, v3, l128, x15, src)
        } else {
            e.VextractRR(masm_x64.VecExtract.Vextracti128, x15, src, true)
        }
        if !li.is_u8 {
            for k in 0..half_lanes {
                if v3 {
                    e.VmovdRX(masm_x64.Width.W32, masm_x64.Gpr.R11, x15)
                } else {
                    e.MovdRX(masm_x64.Width.W32, masm_x64.Gpr.R11, x15)
                }
                if half == 0 && k == 0 {
                    e.MovRR(masm_x64.Width.W32, dst_g, masm_x64.Gpr.R11)
                } else {
                    PipeReduceCombineI32(e, op, dst_g, masm_x64.Gpr.R11)
                }
                if k + 1 < half_lanes {
                    if v3 {
                        e.VexShiftI(masm_x64.VecShiftImm.Psrldq, l128, x15, x15, 4)
                    } else {
                        e.SseShiftI(masm_x64.VecShiftImm.Psrldq, x15, 4)
                    }
                }
            }
        } else {
            // U8: spill dword to PipeAuxTmp1Off, zero-extend each byte cleanly, and dispatch all 6 reduction ops.
            for d_idx in 0..4 {
                if v3 {
                    e.VmovdRX(masm_x64.Width.W32, masm_x64.Gpr.R11, x15)
                } else {
                    e.MovdRX(masm_x64.Width.W32, masm_x64.Gpr.R11, x15)
                }
                e.MovMR(masm_x64.Width.W32, PipeRspMem(PipeAuxTmp1Off), masm_x64.Gpr.R11)
                for b_idx in 0..4 {
                    e.MovzxRM(masm_x64.Width.W32, masm_x64.Gpr.R11, masm_x64.Width.W8, PipeRspMem(PipeAuxTmp1Off + b_idx))
                    if half == 0 && d_idx == 0 && b_idx == 0 {
                        e.MovRR(masm_x64.Width.W32, dst_g, masm_x64.Gpr.R11)
                    } else {
                        PipeReduceCombineU8(e, op, dst_g, masm_x64.Gpr.R11)
                    }
                }
                if d_idx < 3 {
                    if v3 {
                        e.VexShiftI(masm_x64.VecShiftImm.Psrldq, l128, x15, x15, 4)
                    } else {
                        e.SseShiftI(masm_x64.VecShiftImm.Psrldq, x15, 4)
                    }
                }
            }
            if op == helios_ir.Op.VecReduceAdd {
                e.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, dst_g, 0xFF)
            }
        }
    }
    if save_rax {
        e.MovMR(masm_x64.Width.W32, PipeSlotMem(dst_loc.at), dst_g)
        e.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rax, PipeRspMem(PipeAuxTmp0Off))
    }
}

PipeReduceCombineI32(e: mut masm_x64.Enc, op: helios_ir.Op, dst: masm_x64.Gpr, lane: masm_x64.Gpr) {
    w32 := masm_x64.Width.W32
    match op {
        .VecReduceAdd { e.AluRR(masm_x64.AluOp.Add, w32, dst, lane) }
        .VecReduceAnd { e.AluRR(masm_x64.AluOp.And, w32, dst, lane) }
        .VecReduceOr { e.AluRR(masm_x64.AluOp.Or, w32, dst, lane) }
        .VecReduceXor { e.AluRR(masm_x64.AluOp.Xor, w32, dst, lane) }
        .VecReduceMin {
            e.AluRR(masm_x64.AluOp.Cmp, w32, lane, dst)
            e.CmovRR(masm_x64.Cond.L, w32, dst, lane)
        }
        .VecReduceMax {
            e.AluRR(masm_x64.AluOp.Cmp, w32, lane, dst)
            e.CmovRR(masm_x64.Cond.G, w32, dst, lane)
        }
        _ {}
    }
}

PipeEmitVecConvert(e: mut masm_x64.Enc, f: &helios_ir.MachFunc, al: &helios_ir.MachAlloc, ii: u32, imm: u64, v3: bool): layout.CompileError!void {
    src_lanes := try IselDecodeLanes(imm)
    dst_lanes := try IselDecodeLanes(imm >> 8)
    src := PipeMasmXmm(int(al.OperandLoc(f, ii, 0).reg))
    dst := PipeMasmXmm(int(al.OperandLoc(f, ii, 1).reg))
    l128 := masm_x64.VecLen.L128
    l256 := masm_x64.VecLen.L256
    if src_lanes == dst_lanes {
        PipeVecMov(e, v3, PipeVecLen(PipeVecLaneInfo(src_lanes).wide), dst, src)
        return
    }
    if src_lanes == helios_ir.Lanes.I32x4 && dst_lanes == helios_ir.Lanes.F64x2 {
        if v3 { e.VexUnRR(masm_x64.VecUn.Cvtdq2pd, l128, dst, src) } else { e.SseUnRR(masm_x64.VecUn.Cvtdq2pd, dst, src) }
    } else if src_lanes == helios_ir.Lanes.I32x4 && dst_lanes == helios_ir.Lanes.F64x4 {
        e.VexUnRR(masm_x64.VecUn.Cvtdq2pd, l256, dst, src)
    } else if src_lanes == helios_ir.Lanes.F64x2 && dst_lanes == helios_ir.Lanes.I32x4 {
        if v3 { e.VexUnRR(masm_x64.VecUn.Cvttpd2dq, l128, dst, src) } else { e.SseUnRR(masm_x64.VecUn.Cvttpd2dq, dst, src) }
    } else if src_lanes == helios_ir.Lanes.F64x4 && dst_lanes == helios_ir.Lanes.I32x4 {
        e.VexUnRR(masm_x64.VecUn.Cvttpd2dq, l256, dst, src)
    } else if src_lanes == helios_ir.Lanes.F32x4 && dst_lanes == helios_ir.Lanes.F64x2 {
        if v3 { e.VexUnRR(masm_x64.VecUn.Cvtps2pd, l128, dst, src) } else { e.SseUnRR(masm_x64.VecUn.Cvtps2pd, dst, src) }
    } else if src_lanes == helios_ir.Lanes.F32x4 && dst_lanes == helios_ir.Lanes.F64x4 {
        e.VexUnRR(masm_x64.VecUn.Cvtps2pd, l256, dst, src)
    } else if src_lanes == helios_ir.Lanes.F64x2 && dst_lanes == helios_ir.Lanes.F32x4 {
        if v3 { e.VexUnRR(masm_x64.VecUn.Cvtpd2ps, l128, dst, src) } else { e.SseUnRR(masm_x64.VecUn.Cvtpd2ps, dst, src) }
    } else if src_lanes == helios_ir.Lanes.F64x4 && dst_lanes == helios_ir.Lanes.F32x4 {
        e.VexUnRR(masm_x64.VecUn.Cvtpd2ps, l256, dst, src)
    } else if src_lanes == helios_ir.Lanes.I32x4 && dst_lanes == helios_ir.Lanes.F32x4 {
        if v3 { e.VexUnRR(masm_x64.VecUn.Cvtdq2ps, l128, dst, src) } else { e.SseUnRR(masm_x64.VecUn.Cvtdq2ps, dst, src) }
    } else if src_lanes == helios_ir.Lanes.I32x8 && dst_lanes == helios_ir.Lanes.F32x8 {
        e.VexUnRR(masm_x64.VecUn.Cvtdq2ps, l256, dst, src)
    } else if src_lanes == helios_ir.Lanes.F32x4 && dst_lanes == helios_ir.Lanes.I32x4 {
        if v3 { e.VexUnRR(masm_x64.VecUn.Cvttps2dq, l128, dst, src) } else { e.SseUnRR(masm_x64.VecUn.Cvttps2dq, dst, src) }
    } else if src_lanes == helios_ir.Lanes.F32x8 && dst_lanes == helios_ir.Lanes.I32x8 {
        e.VexUnRR(masm_x64.VecUn.Cvttps2dq, l256, dst, src)
    } else {
        fail helios_ir.UnsupportedError()
    }
}

PipeReduceCombineU8(e: mut masm_x64.Enc, op: helios_ir.Op, dst: masm_x64.Gpr, lane: masm_x64.Gpr) {
    w32 := masm_x64.Width.W32
    match op {
        .VecReduceAdd { e.AluRR(masm_x64.AluOp.Add, w32, dst, lane) }
        .VecReduceAnd { e.AluRR(masm_x64.AluOp.And, w32, dst, lane) }
        .VecReduceOr { e.AluRR(masm_x64.AluOp.Or, w32, dst, lane) }
        .VecReduceXor { e.AluRR(masm_x64.AluOp.Xor, w32, dst, lane) }
        .VecReduceMin {
            e.AluRR(masm_x64.AluOp.Cmp, w32, lane, dst)
            e.CmovRR(masm_x64.Cond.B, w32, dst, lane)
        }
        .VecReduceMax {
            e.AluRR(masm_x64.AluOp.Cmp, w32, lane, dst)
            e.CmovRR(masm_x64.Cond.A, w32, dst, lane)
        }
        _ {}
    }
}

// Clamps 4 signed i32 lanes of `src` to `[0, 65535]` and subtracts 32768 -> `[-32768, 32767]` into `dst` (clobbers `x15`).
PipeVecClampU16BiasSse2(e: mut masm_x64.Enc, dst: masm_x64.Xmm, src: masm_x64.Xmm, k_max: masm_x64.Label, k_bias: masm_x64.Label) {
    x15 := masm_x64.Xmm.X15
    if dst != src {
        e.SseMov(masm_x64.VecMove.Movdqa, dst, src)
    }
    // Clamp < 0 to 0: `dst = (~(dst >> 31)) & dst`.
    e.SseMov(masm_x64.VecMove.Movdqa, x15, dst)
    e.SseShiftI(masm_x64.VecShiftImm.Psrad, x15, 31)
    e.SseRR(masm_x64.VecOp.Pandn, x15, dst)
    e.SseMov(masm_x64.VecMove.Movdqa, dst, x15)
    // Clamp > 65535 to 65535: `x15 = (~(dst > 65535)) & dst`; `dst = ((dst > 65535) & 65535) | x15`.
    e.SseMov(masm_x64.VecMove.Movdqa, x15, dst)
    e.SseRM(masm_x64.VecOp.Pcmpgtd, x15, masm_x64.Mem.Rip(k_max))
    e.SseRR(masm_x64.VecOp.Pandn, x15, dst)
    e.SseRM(masm_x64.VecOp.Pcmpgtd, dst, masm_x64.Mem.Rip(k_max))
    e.SseRM(masm_x64.VecOp.Pand, dst, masm_x64.Mem.Rip(k_max))
    e.SseRR(masm_x64.VecOp.Por, dst, x15)
    // Bias by -32768 so exact `packssdw` followed by `pxor 0x8000` reproduces `packusdw`.
    e.SseRM(masm_x64.VecOp.Psubd, dst, masm_x64.Mem.Rip(k_bias))
}

// Exact baseline SSE2 emulation of `packusdw d, a, b` (`[0, 65535]` unsigned saturation, aliasing-safe).
PipeEmitVecPackUsdwSse2(e: mut masm_x64.Enc, d: masm_x64.Xmm, a: masm_x64.Xmm, b: masm_x64.Xmm) {
    x15 := masm_x64.Xmm.X15
    k_max := e.Const128(0x0000_FFFF_0000_FFFF, 0x0000_FFFF_0000_FFFF)
    k_bias := e.Const128(0x0000_8000_0000_8000, 0x0000_8000_0000_8000)
    k_xor16 := e.Const128(0x8000_8000_8000_8000, 0x8000_8000_8000_8000)
    e.SseStore(masm_x64.VecMove.Movdqa, PipeRspMem(PipeAuxXmmBaseOff + 16), b)
    PipeVecClampU16BiasSse2(e, d, a, k_max, k_bias)
    e.SseStore(masm_x64.VecMove.Movdqa, PipeRspMem(PipeAuxXmmBaseOff), d)
    e.SseLoad(masm_x64.VecMove.Movdqa, d, PipeRspMem(PipeAuxXmmBaseOff + 16))
    PipeVecClampU16BiasSse2(e, d, d, k_max, k_bias)
    e.SseMov(masm_x64.VecMove.Movdqa, x15, d)
    e.SseLoad(masm_x64.VecMove.Movdqa, d, PipeRspMem(PipeAuxXmmBaseOff))
    e.SseRR(masm_x64.VecOp.Packssdw, d, x15)
    e.SseRM(masm_x64.VecOp.Pxor, d, masm_x64.Mem.Rip(k_xor16))
}
