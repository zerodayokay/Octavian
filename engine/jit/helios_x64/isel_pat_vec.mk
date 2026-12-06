// Why: lowers all 27 Helios O2 SIMD Op.Vec* ops across all 8 lane shapes to either
// direct SSE/AVX2 MopX64 rows or MopX64.VecMacro.
// What: IselSelectVec and lane/feature-gating helpers.
// How: emits 1-to-1 straight-line vector rows when operands and CPU features match
// natively, and routes complex, 256-bit-emulated, or memory-lane ops to VecMacro.

import helios_ir
import layout
import oct_platform.cpu

// True when lane shape `lanes` is 256-bit (requires AVX2 / `v3`).
IselLanesWide(lanes: helios_ir.Lanes): bool {
    return match lanes {
        .I32x8 | .F64x4 | .F32x8 | .U8x32 { true }
        _ { false }
    }
}

// Decodes a `Lanes` enum tag from an IR node immediate's low byte.
IselDecodeLanes(imm: u64): layout.CompileError!helios_ir.Lanes {
    tag := imm & 0xFF
    if tag > u64(u8(helios_ir.Lanes.U8x32)) {
        fail IselBad()
    }
    return Cast[helios_ir.Lanes](Trunc[u8](tag))
}

// Emits a straight-line binary vector row `mop` when both inputs are in XMM/YMM registers.
IselEmitVecBin(st: mut IselSel, mop: MopX64): layout.CompileError!void {
    d := st.Out()
    a := st.In(0)
    b := st.In(1)
    if !d.loc.IsReg() || !a.loc.IsReg() || !b.loc.IsReg() {
        try IselMacro(st, MopX64.VecMacro, st.g.NodeAt(st.node).imm)
        return
    }
    _ = try st.Emit(mop, 0, false)
    try st.Def(d)
    try st.Use(a)
    try st.Use(b)
}

// Emits a straight-line unary vector row `mop` when input and def are in XMM/YMM registers.
IselEmitVecUn(st: mut IselSel, mop: MopX64): layout.CompileError!void {
    d := st.Out()
    a := st.In(0)
    if !d.loc.IsReg() || !a.loc.IsReg() {
        try IselMacro(st, MopX64.VecMacro, st.g.NodeAt(st.node).imm)
        return
    }
    _ = try st.Emit(mop, 0, false)
    try st.Def(d)
    try st.Use(a)
}

// Direct straight-line `MopX64` for binary `Vec*` op when hardware supports it directly, else none -> `VecMacro`.
IselVecDirectBin(op: helios_ir.Op, lanes: helios_ir.Lanes, set: cpu.FeatureSet): ?MopX64 {
    v3 := set.Has(cpu.Feature.Avx2)
    sse41 := set.Has(cpu.Feature.Sse41)
    return match op {
        .VecAdd {
            match lanes {
                .I32x4 { some(MopX64.Paddd) }
                .I32x8 { if v3 { some(MopX64.VPaddd) } else { none } }
                .F64x2 { some(MopX64.Addpd) }
                .F64x4 { if v3 { some(MopX64.VAddpd) } else { none } }
                .F32x4 { some(MopX64.Addps) }
                .F32x8 { if v3 { some(MopX64.VAddps) } else { none } }
                _ { none }
            }
        }
        .VecSub {
            match lanes {
                .I32x4 { some(MopX64.Psubd) }
                .I32x8 { if v3 { some(MopX64.VPsubd) } else { none } }
                .F64x2 { some(MopX64.Subpd) }
                .F64x4 { if v3 { some(MopX64.VSubpd) } else { none } }
                .F32x4 { some(MopX64.Subps) }
                .F32x8 { if v3 { some(MopX64.VSubps) } else { none } }
                _ { none }
            }
        }
        .VecMul {
            match lanes {
                .I32x4 { if sse41 { some(MopX64.Pmulld) } else { none } }
                .I32x8 { if v3 { some(MopX64.VPmulld) } else { none } }
                .F64x2 { some(MopX64.Mulpd) }
                .F64x4 { if v3 { some(MopX64.VMulpd) } else { none } }
                .F32x4 { some(MopX64.Mulps) }
                .F32x8 { if v3 { some(MopX64.VMulps) } else { none } }
                _ { none }
            }
        }
        .VecDiv {
            match lanes {
                .F64x2 { some(MopX64.Divpd) }
                .F64x4 { if v3 { some(MopX64.VDivpd) } else { none } }
                .F32x4 { some(MopX64.Divps) }
                .F32x8 { if v3 { some(MopX64.VDivps) } else { none } }
                _ { none }
            }
        }
        .VecAnd {
            if IselLanesWide(lanes) {
                if v3 { some(MopX64.VPand) } else { none }
            } else {
                some(MopX64.Pand)
            }
        }
        .VecOr {
            if IselLanesWide(lanes) {
                if v3 { some(MopX64.VPor) } else { none }
            } else {
                some(MopX64.Por)
            }
        }
        .VecXor {
            if IselLanesWide(lanes) {
                if v3 { some(MopX64.VPxor) } else { none }
            } else {
                some(MopX64.Pxor)
            }
        }
        .VecMin {
            match lanes {
                .I32x4 { if sse41 { some(MopX64.Pminsd) } else { none } }
                .I32x8 { if v3 { some(MopX64.VPminsd) } else { none } }
                _ { none }
            }
        }
        .VecMax {
            match lanes {
                .I32x4 { if sse41 { some(MopX64.Pmaxsd) } else { none } }
                .I32x8 { if v3 { some(MopX64.VPmaxsd) } else { none } }
                _ { none }
            }
        }
        _ { none }
    }
}

// Selects any of the 27 `Op.Vec*` ops.
IselSelectVec(st: mut IselSel, op: helios_ir.Op): layout.CompileError!void {
    if u16(op) < u16(helios_ir.Op.VecLoad) {
        fail IselUnsupported()
    }
    imm := st.g.NodeAt(st.node).imm
    lanes := try IselDecodeLanes(imm)
    if IselLanesWide(lanes) && !st.set.Has(cpu.Feature.Avx2) {
        // 256-bit YMM lanes require AVX2 (`v3`).
        fail IselUnsupported()
    }
    if op == helios_ir.Op.VecConvert {
        dst_lanes := try IselDecodeLanes(imm >> 8)
        if IselLanesWide(dst_lanes) && !st.set.Has(cpu.Feature.Avx2) {
            fail IselUnsupported()
        }
        try IselMacro(st, MopX64.VecMacro, imm)
        return
    }
    if op == helios_ir.Op.VecSqrt {
        v3 := st.set.Has(cpu.Feature.Avx2)
        mop: ?MopX64 = match lanes {
            .F64x2 { some(MopX64.Sqrtpd) }
            .F64x4 { if v3 { some(MopX64.VSqrtpd) } else { none } }
            .F32x4 { some(MopX64.Sqrtps) }
            .F32x8 { if v3 { some(MopX64.VSqrtps) } else { none } }
            _ { none }
        }
        if m := mop {
            try IselEmitVecUn(st, m)
            return
        }
        fail IselBad()
    }
    if direct := IselVecDirectBin(op, lanes, st.set) {
        try IselEmitVecBin(st, direct)
        return
    }
    try IselMacro(st, MopX64.VecMacro, imm)
}
