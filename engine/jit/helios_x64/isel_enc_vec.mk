// Why: encodes scalar double, GPR/XMM transfer, and 128/256-bit SIMD rows of MopX64
// cleanly for both baseline SSE2 and AVX2 (v3) code objects.
// What: IselEncXmm and internal XMM/VEX encoding helpers called by IselEncode.
// How: uses three-operand VEX forms across all XMM rows on v3 targets (avoiding dirty
// upper YMM transitions and extra copies) and two-address SSE2 via xmm15 on baseline.

import helios_ir
import layout
import masm_x64

// The XMM register of `l`, which must be one.
IselX(l: helios_ir.Location): layout.CompileError!masm_x64.Xmm {
    if l.kind != helios_ir.LocKind.Xmm {
        fail IselBad()
    }
    return Cast[masm_x64.Xmm](l.reg & 15)
}

// The binary vector operation of a `DUU` row, or none.
IselVecOp(op: MopX64): ?masm_x64.VecOp {
    return match op {
        .Addsd { some(masm_x64.VecOp.Addsd) }
        .Subsd { some(masm_x64.VecOp.Subsd) }
        .Mulsd { some(masm_x64.VecOp.Mulsd) }
        .Divsd { some(masm_x64.VecOp.Divsd) }
        .Minsd { some(masm_x64.VecOp.Minsd) }
        .Maxsd { some(masm_x64.VecOp.Maxsd) }
        .Andpd { some(masm_x64.VecOp.Andpd) }
        .Andnpd { some(masm_x64.VecOp.Andnpd) }
        .Orpd { some(masm_x64.VecOp.Orpd) }
        .Xorpd { some(masm_x64.VecOp.Xorpd) }
        .Paddd | .VPaddd { some(masm_x64.VecOp.Paddd) }
        .Psubd | .VPsubd { some(masm_x64.VecOp.Psubd) }
        .Pmulld | .VPmulld { some(masm_x64.VecOp.Pmulld) }
        .Pand | .VPand { some(masm_x64.VecOp.Pand) }
        .Pandn | .VPandn { some(masm_x64.VecOp.Pandn) }
        .Por | .VPor { some(masm_x64.VecOp.Por) }
        .Pxor | .VPxor { some(masm_x64.VecOp.Pxor) }
        .Pslld | .VPslld { some(masm_x64.VecOp.Pslld) }
        .Psrad | .VPsrad { some(masm_x64.VecOp.Psrad) }
        .Psrld | .VPsrld { some(masm_x64.VecOp.Psrld) }
        .Pcmpeqd | .VPcmpeqd { some(masm_x64.VecOp.Pcmpeqd) }
        .Pcmpgtd | .VPcmpgtd { some(masm_x64.VecOp.Pcmpgtd) }
        .Pminsd | .VPminsd { some(masm_x64.VecOp.Pminsd) }
        .Pmaxsd | .VPmaxsd { some(masm_x64.VecOp.Pmaxsd) }
        .Packusdw | .VPackusdw { some(masm_x64.VecOp.Packusdw) }
        .Packuswb | .VPackuswb { some(masm_x64.VecOp.Packuswb) }
        .Packssdw { some(masm_x64.VecOp.Packssdw) }
        .Addpd | .VAddpd { some(masm_x64.VecOp.Addpd) }
        .Subpd | .VSubpd { some(masm_x64.VecOp.Subpd) }
        .Mulpd | .VMulpd { some(masm_x64.VecOp.Mulpd) }
        .Divpd | .VDivpd { some(masm_x64.VecOp.Divpd) }
        .Addps | .VAddps { some(masm_x64.VecOp.Addps) }
        .Subps | .VSubps { some(masm_x64.VecOp.Subps) }
        .Mulps | .VMulps { some(masm_x64.VecOp.Mulps) }
        .Divps | .VDivps { some(masm_x64.VecOp.Divps) }
        _ { none }
    }
}

// The one-source vector operation of a `DU` row, or none.
IselVecUn(op: MopX64): ?masm_x64.VecUn {
    return match op {
        .Sqrtpd | .VSqrtpd { some(masm_x64.VecUn.Sqrtpd) }
        .Sqrtps | .VSqrtps { some(masm_x64.VecUn.Sqrtps) }
        .Cvtdq2pd | .VCvtdq2pd { some(masm_x64.VecUn.Cvtdq2pd) }
        .Cvttpd2dq | .VCvttpd2dq { some(masm_x64.VecUn.Cvttpd2dq) }
        .Cvtps2pd | .VCvtps2pd { some(masm_x64.VecUn.Cvtps2pd) }
        .Cvtpd2ps | .VCvtpd2ps { some(masm_x64.VecUn.Cvtpd2ps) }
        .Cvtdq2ps { some(masm_x64.VecUn.Cvtdq2ps) }
        .Cvttps2dq { some(masm_x64.VecUn.Cvttps2dq) }
        _ { none }
    }
}

// True when the binary operation commutes (so a def in use 1's register needs no scratch).
IselVecCommutes(op: masm_x64.VecOp): bool {
    return match op {
        .Addsd | .Mulsd | .Andpd | .Orpd | .Xorpd | .Paddd | .Pmulld | .Pand | .Por | .Pxor | .Pcmpeqd | .Pminsd | .Pmaxsd |
            .Addpd | .Mulpd | .Addps | .Mulps { true }
        _ { false }
    }
}

// The vector length of a row: 256 bits for a `wide` row.
IselLen(op: MopX64): masm_x64.VecLen {
    return if MopInfoOf(op).wide { masm_x64.VecLen.L256 } else { masm_x64.VecLen.L128 }
}

// A whole-register copy `dst = src` (movaps; movdqa for 256 bits needs VEX), nothing onto itself.
IselXCopy(e: mut masm_x64.Enc, l: masm_x64.VecLen, dst: masm_x64.Xmm, src: masm_x64.Xmm) {
    if dst == src {
        return
    }
    if IselVex(e.Features()) || l == masm_x64.VecLen.L256 {
        e.VexMov(masm_x64.VecMove.Movaps, l, dst, src)
    } else {
        e.SseMov(masm_x64.VecMove.Movaps, dst, src)
    }
}

// `dst = src` for a scalar double from a register or a slot.
IselXIn(e: mut masm_x64.Enc, dst: masm_x64.Xmm, src: helios_ir.Location): layout.CompileError!void {
    if src.kind == helios_ir.LocKind.Slot {
        if IselVex(e.Features()) {
            e.VexLoad(masm_x64.VecMove.Movsd, masm_x64.VecLen.L128, dst, IselSlotMem(src))
        } else {
            e.SseLoad(masm_x64.VecMove.Movsd, dst, IselSlotMem(src))
        }
        return
    }
    IselXCopy(e, masm_x64.VecLen.L128, dst, try IselX(src))
}

// `def = a op b` for a binary XMM row: VEX three-operand, or the two-address rule (isel_enc.mk's file comment).
IselXBin(e: mut masm_x64.Enc, op: masm_x64.VecOp, l: masm_x64.VecLen, ops: []helios_ir.MachOperand): layout.CompileError!void {
    try IselArity(ops, 3)
    dst := try IselX(ops[0].loc)
    a := try IselX(ops[1].loc)
    b := ops[2].loc
    if IselVex(e.Features()) || l == masm_x64.VecLen.L256 {
        if b.kind == helios_ir.LocKind.Slot {
            e.VexRRM(op, l, dst, a, IselSlotMem(b))
        } else {
            e.VexRRR(op, l, dst, a, try IselX(b))
        }
        return
    }
    var work := dst
    var src := b
    if b.Same(ops[0].loc) && !ops[1].loc.Same(ops[0].loc) {
        if IselVecCommutes(op) {
            src = ops[1].loc
        } else {
            work = IselScratchX
            IselXCopy(e, l, work, a)
        }
    } else {
        IselXCopy(e, l, work, a)
    }
    if src.kind == helios_ir.LocKind.Slot {
        e.SseRM(op, work, IselSlotMem(src))
    } else {
        e.SseRR(op, work, try IselX(src))
    }
    IselXCopy(e, l, dst, work)
}

// A scalar operation that writes the low lane from one source (`sqrtsd`, `cvtsd2ss`, `cvtss2sd`): VEX takes the
// source as both inputs, so the def's old value is not read.
IselXScalar(e: mut masm_x64.Enc, op: masm_x64.VecOp, ops: []helios_ir.MachOperand): layout.CompileError!void {
    try IselArity(ops, 2)
    dst := try IselX(ops[0].loc)
    src := ops[1].loc
    if IselVex(e.Features()) {
        s := try IselX(src)
        e.VexRRR(op, masm_x64.VecLen.L128, dst, s, s)
    } else if src.kind == helios_ir.LocKind.Slot {
        e.SseRM(op, dst, IselSlotMem(src))
    } else {
        e.SseRR(op, dst, try IselX(src))
    }
}

/// Encodes one XMM row (isel_enc.mk's `IselEncode` dispatches here).
IselEncXmm(e: mut masm_x64.Enc, op: MopX64, ops: []helios_ir.MachOperand, imm: u64): layout.CompileError!void {
    if vo := IselVecOp(op) {
        try IselXBin(e, vo, IselLen(op), ops)
        return
    }
    if vu := IselVecUn(op) {
        try IselArity(ops, 2)
        dst := try IselX(ops[0].loc)
        l := IselLen(op)
        if IselVex(e.Features()) || l == masm_x64.VecLen.L256 {
            e.VexUnRR(vu, l, dst, try IselX(ops[1].loc))
        } else {
            e.SseUnRR(vu, dst, try IselX(ops[1].loc))
        }
        return
    }
    match op {
        .Sqrtsd { try IselXScalar(e, masm_x64.VecOp.Sqrtsd, ops) }
        .Cvtsd2ss { try IselXScalar(e, masm_x64.VecOp.Cvtsd2ss, ops) }
        .Cvtss2sd { try IselXScalar(e, masm_x64.VecOp.Cvtss2sd, ops) }
        .Movsd {
            try IselArity(ops, 2)
            if ops[0].loc.kind == helios_ir.LocKind.Slot {
                try IselXStore(e, masm_x64.VecMove.Movsd, masm_x64.VecLen.L128, IselSlotMem(ops[0].loc), ops[1].loc)
            } else {
                try IselXIn(e, try IselX(ops[0].loc), ops[1].loc)
            }
        }
        .MovsdLoad | .MovssLoad | .MovdquLoad | .VMovdquLoad {
            mv := IselMoveOf(op)
            m := try IselAddr(ops, 1, imm)
            dst := try IselX(ops[0].loc)
            l := IselLen(op)
            if IselVex(e.Features()) || l == masm_x64.VecLen.L256 {
                e.VexLoad(mv, l, dst, m)
            } else {
                e.SseLoad(mv, dst, m)
            }
        }
        .MovsdStore | .MovssStore | .MovdquStore | .VMovdquStore {
            m := try IselAddr(ops, 1, imm)
            try IselXStore(e, IselMoveOf(op), IselLen(op), m, ops[0].loc)
        }
        .Movdqa | .VMovdqa {
            try IselArity(ops, 2)
            dst := try IselX(ops[0].loc)
            src := try IselX(ops[1].loc)
            l := IselLen(op)
            if IselVex(e.Features()) || l == masm_x64.VecLen.L256 {
                e.VexMov(masm_x64.VecMove.Movdqa, l, dst, src)
            } else {
                e.SseMov(masm_x64.VecMove.Movdqa, dst, src)
            }
        }
        _ { try IselEncXmmMisc(e, op, ops, imm) }
    }
}

// The move of a load or store row.
IselMoveOf(op: MopX64): masm_x64.VecMove {
    return match op {
        .MovsdLoad | .MovsdStore { masm_x64.VecMove.Movsd }
        .MovssLoad | .MovssStore { masm_x64.VecMove.Movss }
        _ { masm_x64.VecMove.Movdqu }
    }
}

// `[m] = src` by move `mv` of length l.
IselXStore(e: mut masm_x64.Enc, mv: masm_x64.VecMove, l: masm_x64.VecLen, m: masm_x64.Mem, src: helios_ir.Location): layout.CompileError!void {
    s := try IselX(src)
    if IselVex(e.Features()) || l == masm_x64.VecLen.L256 {
        e.VexStore(mv, l, m, s)
    } else {
        e.SseStore(mv, m, s)
    }
}

// The transfers, conversions, compares, shifts by an immediate, shuffles, blends, broadcasts and `vzeroupper`.
IselEncXmmMisc(e: mut masm_x64.Enc, op: MopX64, ops: []helios_ir.MachOperand, imm: u64): layout.CompileError!void {
    vex := IselVex(e.Features())
    match op {
        .MovqToXmm | .MovdToXmm {
            try IselArity(ops, 2)
            w := if op == MopX64.MovqToXmm { masm_x64.Width.W64 } else { masm_x64.Width.W32 }
            dst := try IselX(ops[0].loc)
            src := try IselG(ops[1].loc)
            if vex { e.VmovdXR(w, dst, src) } else { e.MovdXR(w, dst, src) }
        }
        .MovqFromXmm | .MovdFromXmm {
            try IselArity(ops, 2)
            w := if op == MopX64.MovqFromXmm { masm_x64.Width.W64 } else { masm_x64.Width.W32 }
            dst := try IselG(ops[0].loc)
            src := try IselX(ops[1].loc)
            if vex { e.VmovdRX(w, dst, src) } else { e.MovdRX(w, dst, src) }
        }
        .Ucomisd {
            try IselArity(ops, 2)
            a := try IselX(ops[0].loc)
            b := try IselX(ops[1].loc)
            if vex { e.VexUnRR(masm_x64.VecUn.Ucomisd, masm_x64.VecLen.L128, a, b) } else { e.SseUnRR(masm_x64.VecUn.Ucomisd, a, b) }
        }
        .Cvtsi2sd32 | .Cvtsi2sd64 {
            try IselArity(ops, 2)
            w := if op == MopX64.Cvtsi2sd64 { masm_x64.Width.W64 } else { masm_x64.Width.W32 }
            dst := try IselX(ops[0].loc)
            src := try IselG(ops[1].loc)
            // The conversion writes the low lane and keeps the rest of `dst`, so it would wait on whatever last wrote
            // `dst`; the zero idiom first breaks that false dependency (no uop on current cores; flags untouched).
            if vex {
                e.VexRRR(masm_x64.VecOp.Xorps, masm_x64.VecLen.L128, dst, dst, dst)
                e.Vcvtsi2sdXR(w, dst, dst, src)
            } else {
                e.SseRR(masm_x64.VecOp.Xorps, dst, dst)
                e.Cvtsi2sdXR(w, dst, src)
            }
        }
        .Cvttsd2si32 | .Cvttsd2si64 {
            try IselArity(ops, 2)
            w := if op == MopX64.Cvttsd2si64 { masm_x64.Width.W64 } else { masm_x64.Width.W32 }
            dst := try IselG(ops[0].loc)
            src := try IselX(ops[1].loc)
            if vex { e.Vcvttsd2siRX(w, dst, src) } else { e.Cvttsd2siRX(w, dst, src) }
        }
        .Roundsd {
            // imm 8 + mode: 9 floor, 10 ceil, 11 trunc (the row); the low two bits are `RoundMode`'s tag.
            try IselArity(ops, 2)
            mode := Cast[masm_x64.RoundMode](Trunc[u8](imm) & 3)
            dst := try IselX(ops[0].loc)
            src := try IselX(ops[1].loc)
            if vex { e.Vroundsd(mode, dst, src, src) } else { e.Roundsd(mode, dst, src) }
        }
        _ { try IselEncXmmLanes(e, op, ops, imm) }
    }
}

// The lane rows: shifts by an immediate, `pshufd`, the blends, the broadcasts, the extract and `vzeroupper`.
IselEncXmmLanes(e: mut masm_x64.Enc, op: MopX64, ops: []helios_ir.MachOperand, imm: u64): layout.CompileError!void {
    vex := IselVex(e.Features())
    match op {
        .PslldI | .PsradI | .PsrldI {
            try IselArity(ops, 2)
            sh := match op {
                .PslldI { masm_x64.VecShiftImm.Pslld }
                .PsradI { masm_x64.VecShiftImm.Psrad }
                _ { masm_x64.VecShiftImm.Psrld }
            }
            dst := try IselX(ops[0].loc)
            src := try IselX(ops[1].loc)
            if vex {
                e.VexShiftI(sh, masm_x64.VecLen.L128, dst, src, Trunc[u8](imm))
            } else {
                IselXCopy(e, masm_x64.VecLen.L128, dst, src)
                e.SseShiftI(sh, dst, Trunc[u8](imm))
            }
        }
        .Pshufd {
            try IselArity(ops, 2)
            dst := try IselX(ops[0].loc)
            src := try IselX(ops[1].loc)
            if vex {
                e.VexShufRR(masm_x64.VecShuf.Pshufd, masm_x64.VecLen.L128, dst, src, Trunc[u8](imm))
            } else {
                e.SseShufRR(masm_x64.VecShuf.Pshufd, dst, src, Trunc[u8](imm))
            }
        }
        .Pblendvb | .VPblendvb {
            // def, a, b, mask (xmm0 for the legacy form).
            try IselArity(ops, 4)
            dst := try IselX(ops[0].loc)
            a := try IselX(ops[1].loc)
            b := try IselX(ops[2].loc)
            mask := try IselX(ops[3].loc)
            l := IselLen(op)
            if vex || l == masm_x64.VecLen.L256 {
                e.Vpblendvb(l, dst, a, b, mask)
                return
            }
            if mask != masm_x64.Xmm.X0 {
                fail IselBad()
            }
            // The legacy form reads xmm0 and writes its first operand: a def in b's register or in xmm0 is
            // computed in the scratch.
            work := if dst == b || dst == masm_x64.Xmm.X0 { IselScratchX } else { dst }
            IselXCopy(e, l, work, a)
            e.Pblendvb(work, b)
            IselXCopy(e, l, dst, work)
        }
        .VPbroadcastd | .VBroadcastsd {
            try IselArity(ops, 2)
            bc := if op == MopX64.VPbroadcastd { masm_x64.VecBcast.Vpbroadcastd } else { masm_x64.VecBcast.Vbroadcastsd }
            e.VbroadcastRR(bc, masm_x64.VecLen.L256, try IselX(ops[0].loc), try IselX(ops[1].loc))
        }
        .VExtracti128 {
            try IselArity(ops, 2)
            e.VextractRR(masm_x64.VecExtract.Vextracti128, try IselX(ops[0].loc), try IselX(ops[1].loc), imm != 0)
        }
        .Vzeroupper { e.Vzeroupper() }
        _ { fail IselBad() }
    }
}

// Encodes an XMM move of an allocation result: register to register, register and slot, and a constant through
// `r11` (`mov r11, bits; movq xmm, r11`), or a slot to a slot through `xmm15`; and a general value's 8 bytes between
// a slot and `xmm15` (the resolver's slot-to-slot route while `r11` is busy). Every one moves 64 bits.
IselEncMoveXmm(e: mut masm_x64.Enc, f: &helios_ir.MachFunc, m: helios_ir.MachMove): layout.CompileError!void {
    if m.rep == helios_ir.Rep.Vec {
        // O2 vector moves live exclusively in XMM/YMM registers (`bta`/`lsra` never spill `Rep.Vec` to 8B slots).
        if m.src.kind != helios_ir.LocKind.Xmm || m.dst.kind != helios_ir.LocKind.Xmm {
            fail IselBad()
        }
        src := try IselX(m.src)
        dst := try IselX(m.dst)
        if dst == src {
            return
        }
        if IselVex(e.Features()) {
            e.VexMov(masm_x64.VecMove.Movdqa, masm_x64.VecLen.L256, dst, src)
        } else {
            e.SseMov(masm_x64.VecMove.Movdqa, dst, src)
        }
        return
    }
    if m.rep.Class() != helios_ir.RegClass.Xmm && !(m.src.kind == helios_ir.LocKind.Slot || m.dst.kind == helios_ir.LocKind.Slot) {
        fail IselBad()
    }
    mv := masm_x64.VecMove.Movsd
    match m.src.kind {
        .Const {
            if int(m.src.at) < 0 || int(m.src.at) >= f.ConstCount() {
                fail IselBad()
            }
            e.MovImm64(IselScratch, Trunc[i64](f.ConstAt(Trunc[u32](i64(m.src.at))).bits))
            if m.dst.kind == helios_ir.LocKind.Slot {
                e.MovMR(masm_x64.Width.W64, IselSlotMem(m.dst), IselScratch)
            } else if IselVex(e.Features()) {
                e.VmovdXR(masm_x64.Width.W64, try IselX(m.dst), IselScratch)
            } else {
                e.MovdXR(masm_x64.Width.W64, try IselX(m.dst), IselScratch)
            }
        }
        .Slot {
            var dst := IselScratchX
            if m.dst.kind != helios_ir.LocKind.Slot {
                dst = try IselX(m.dst)
            }
            if IselVex(e.Features()) { e.VexLoad(mv, masm_x64.VecLen.L128, dst, IselSlotMem(m.src)) } else { e.SseLoad(mv, dst, IselSlotMem(m.src)) }
            if m.dst.kind == helios_ir.LocKind.Slot {
                try IselXStore(e, mv, masm_x64.VecLen.L128, IselSlotMem(m.dst), helios_ir.Location.InXmm(helios_ir.XmmScratch))
            }
        }
        .Xmm {
            if m.dst.kind == helios_ir.LocKind.Slot {
                try IselXStore(e, mv, masm_x64.VecLen.L128, IselSlotMem(m.dst), m.src)
            } else {
                IselXCopy(e, masm_x64.VecLen.L128, try IselX(m.dst), try IselX(m.src))
            }
        }
        _ { fail IselBad() }
    }
}
