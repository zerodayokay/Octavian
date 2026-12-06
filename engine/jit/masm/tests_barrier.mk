// Why: Verifies write-barrier codegen (`StoreWithBarrier`, `EmitBarrierSlow`) logs overwritten references during marking, handles SATB flushes, preserves live Win64 volatiles, and checks outgoing space.
// What: Tests for non-reference stores, SATB logging/flush ordering, generational barrier calls, shortest encodings, and Win64 outgoing-area refusal.
// How: Runs emitted barrier sequences in `CallMach` over synthetic heap and SATB memory with XMM spill checks, and verifies disassembly via `llvm-objdump` and `llvm-mc`.

import layout
import oct_heap.barrier
import oct_heap.cage
import oct_heap.word
import oct_platform.cpu
import masm_x64

const BarCx: u64 = CallMemBase + 0x100
const BarCage: u64 = CallMemBase + 0x800
const BarSatb: u64 = CallMemBase + 0x1000
const BarStack: u64 = CallMemBase + 0x3000
const BarVectors: u64 = CallMemBase + 0x4000
const BarStores: u64 = CallMemBase + 0x5000
const BarFrameSize: int = 216
const BarRegister: u64 = 0xDEAD_F00D_0000_0000
const BarObj: u32 = 13
const BarVal: u32 = 29
const BarSize: u64 = 32
const BarDisp: i32 = Trunc[i32](layout.ObjectHeaderBytes)
const BarTarget: u64 = BarCage + u64(BarObj) * 8
const BarField: u64 = BarTarget + Trunc[u64](BarDisp)

struct BarProgram {
    code: []u8
    start: int
    end: int
    unavailable: int
    args: BarrierStore
}

BarArgs(ref32: bool, unavailable: Label): BarrierStore {
    var args := BarrierStore(
        obj: if ref32 { Gpr.R9 } else { Gpr.Rax },
        value: Gpr.Rdx, bytes: BarSize, disp: BarDisp,
        ref32: ref32, live_gprs: BarGprMask, live_xmms: BarXmmMask,
        outgoing_bytes: 0, satb_unavailable: unavailable,
    )
    args.outgoing_bytes = args.RequiredOutgoingBytes()
    return args
}

BarEmit(a: &Arena, ref32: bool, save_all: bool, set: cpu.FeatureSet): Failed!BarProgram from a {
    var asm_code := masm_x64.Asm.NewFor(a, set)
    var f := Frame.New(layout.FrameKindHelios)
    f.Prologue(mut asm_code, 1, BarFrameSize)
    entry := asm_code.enc.NewLabel()
    end := asm_code.enc.NewLabel()
    unavailable := asm_code.enc.NewLabel()
    var args := BarArgs(ref32, unavailable)
    if !save_all {
        args.obj = Gpr.Rsi
        args.value = Gpr.Rdi
        args.live_gprs = 0
        args.live_xmms = 0
        args.outgoing_bytes = args.RequiredOutgoingBytes()
    }
    asm_code.enc.Bind(entry)
    slow := f.StoreWithBarrier(mut asm_code, &args)
    asm_code.enc.Bind(end)
    asm_code.enc.Ret()
    f.EmitBarrierSlow(mut asm_code, &slow)
    asm_code.enc.Bind(unavailable)
    asm_code.enc.Ud2()
    last := asm_code.enc.NewLabel()
    asm_code.enc.Bind(last)
    f.Tail(mut asm_code)
    asm_code.enc.Finish() else { fail HarnessError(step: Step.Emitter) }

    start := asm_code.enc.LabelOffset(entry) else { fail HarnessError(step: Step.Emitter) }
    finish := asm_code.enc.LabelOffset(last) else { fail HarnessError(step: Step.Emitter) }
    stop := asm_code.enc.LabelOffset(end) else { fail HarnessError(step: Step.Emitter) }
    rejected := asm_code.enc.LabelOffset(unavailable) else { fail HarnessError(step: Step.Emitter) }
    code := try CallBytes(a, asm_code.enc.Bytes()[start..finish])
    var calls := 0
    for r in asm_code.enc.Relocs() {
        if Cast[int](r.at) >= start && Cast[int](r.at) < finish {
            if r.kind != masm_x64.RelocKind.ShimSlot || r.arg != ShimId.BarrierSlow.Slot() {
                fail HarnessError(step: Step.Emitter)
            }
            calls += 1
        }
    }
    if calls != 2 {
        fail HarnessError(step: Step.Emitter)
    }
    return BarProgram(code: code, start: 0, end: stop - start, unavailable: rejected - start, args: args)
}

BarInit(a: &Arena, p: &BarProgram, marking: u32, flagged: bool, old: u64, value: u64, cursor: u64, limit: u64): OutOfMemory!CallMach from a {
    var m := try CallMachNew(a)
    m.cpu.r[Cast[int](u8(Gpr.R14))] = BarCage
    m.cpu.r[Cast[int](u8(Gpr.R15))] = BarCx
    m.cpu.r[Cast[int](u8(Gpr.Rsp))] = BarStack
    for r in BarGprs {
        m.cpu.r[Cast[int](u8(r))] = BarRegister + u64(u8(r))
    }
    m.cpu.r[Cast[int](u8(p.args.obj))] = u64(BarObj)
    m.cpu.r[Cast[int](u8(p.args.value))] = value
    for i in 0..12 {
        m.Put(BarVectors + Cast[u64](i * 8), BarRegister + Cast[u64](i))
    }
    m.Put(BarStack + Cast[u64](p.args.outgoing_bytes), BarRegister)
    m.Store(BarCx + Cast[u64](layout.CxBarrierState), u64(marking), 4)
    m.Store(BarTarget + Cast[u64](layout.ObjGc), if flagged { u64(cage.GcBarrier) } else { 0 }, 1)
    m.Put(BarField, old)
    m.Put(BarCx + Cast[u64](layout.CxSatbCursor), cursor)
    m.Put(BarCx + Cast[u64](layout.CxSatbLimit), limit)
    m.Put(BarCx + Cast[u64](layout.CxExitFp), 0x1234)
    m.Put(BarCx + Cast[u64](layout.CxExitPc), 0x4321)
    return m
}

// Add the byte test and the Win64 vector spill/reload to the integer emulator. The test keeps its XMM words
// in a separate part of model memory. No generated code is run.
BarRun(m: mut CallMach, p: &BarProgram, from: int) {
    var pc := from
    for _ in 0..200 {
        if pc == p.end || pc == p.unavailable {
            m.stop = CallStop.Stop
            m.at = pc
            return
        }
        first := p.code[pc]
        if first == 0xC5 && p.code[pc + 1] == 0xF8 && p.code[pc + 2] == 0x77 {
            pc += 3
            continue
        }
        if first == 0xF3 || first == 0xC5 {
            op := p.code[pc + 2]
            o := m.Operand(p.code, pc + 3, 0, 0)
            lead: u8 = if first == 0xF3 { 0x0F } else { 0xFA }
            if p.code[pc + 1] != lead || (op != 0x6F && op != 0x7F) ||
                o.reg >= 6 || !o.is_mem || !m.Ok(o.addr, 16) {
                m.stop = CallStop.Bad
                return
            }
            xmm := BarVectors + Cast[u64](o.reg * 16)
            src := if op == 0x6F { o.addr } else { xmm }
            dst := if op == 0x6F { xmm } else { o.addr }
            m.Put(dst, m.Word(src))
            m.Put(dst + 8, m.Word(src + 8))
            pc = o.pc
            continue
        }
        rex := if first >= 0x40 && first <= 0x4F { first } else { 0 }
        at := pc + (if rex != 0 { 1 } else { 0 })
        op := p.code[at]
        if op == 0x89 {
            dst := m.Operand(p.code, at + 1, rex, 0)
            if dst.is_mem && dst.addr == BarField {
                m.Put(BarStores, m.Word(BarStores) + 1)
            }
        }
        if op == 0xF6 {
            o := m.Operand(p.code, at + 1, rex, 1)
            if (o.reg & 7) != 0 || !o.is_mem || !m.Ok(o.addr, 1) {
                m.stop = CallStop.Bad
                return
            }
            _ = m.cpu.Alu(4, m.Load(o.addr, 1), u64(p.code[o.pc]), false)
            pc = o.pc + 1
        } else if !m.Step(p.code, mut pc) {
            m.at = pc
            return
        }
    }
    m.stop = CallStop.Bad
}

BarLive(m: &CallMach, p: &BarProgram, value: u64): bool {
    if Reg(&m.cpu, p.args.obj) != u64(BarObj) || Reg(&m.cpu, p.args.value) != value {
        return false
    }
    for r in BarGprs {
        if (p.args.BarLiveGprs() & BarGprBit(r)) == 0 {
            continue
        }
        want := if r == p.args.obj { u64(BarObj) } else if r == p.args.value { value } else { BarRegister + u64(u8(r)) }
        if Reg(&m.cpu, r) != want {
            return false
        }
    }
    for i in 0..12 {
        if (p.args.live_xmms & (1 << Trunc[u8](i / 2))) != 0 &&
            m.Word(BarVectors + Cast[u64](i * 8)) != BarRegister + Cast[u64](i) {
            return false
        }
    }
    return m.Word(BarStack + Cast[u64](p.args.outgoing_bytes)) == BarRegister
}

// Check the full-width Win64 arguments, then clobber volatiles as a native shim may.
BarCheckCall(m: mut CallMach, val: u32, flags: u64): bool {
    ok := m.stop == CallStop.Call && Reg(&m.cpu, Gpr.Rsp) == BarStack && (BarStack % 16) == 0 &&
        Reg(&m.cpu, Gpr.Rcx) == BarCx && Reg(&m.cpu, Gpr.Rdx) == u64(BarObj) &&
        Reg(&m.cpu, Gpr.R8) == BarSize && Reg(&m.cpu, Gpr.R9) == u64(val) &&
        m.Word(BarStack + Cast[u64](ShimShadowBytes)) == (Trunc[u64](BarDisp) | flags) &&
        m.Word(BarCx + Cast[u64](layout.CxExitFp)) == 0x1234 && m.Word(BarCx + Cast[u64](layout.CxExitPc)) == 0x4321
    for r in [Gpr.Rax, Gpr.Rcx, Gpr.Rdx, Gpr.R8, Gpr.R9, Gpr.R10, Gpr.R11] {
        m.cpu.r[Cast[int](u8(r))] = 0xFFFF_FFFF_FFFF_FFFF
    }
    for i in 0..4 {
        m.Put(BarStack + Cast[u64](i * 8), 0xFFFF_FFFF_FFFF_FFFF)
    }
    for i in 0..12 {
        m.Put(BarVectors + Cast[u64](i * 8), 0xFFFF_FFFF_FFFF_FFFF)
    }
    return ok
}

test "masm CT6.2 barrier logs before a non-reference store and orders the flush before remembering" (sys: &System) {
    a := sys.arena
    for ref32 in [false, true] {
        set := if ref32 { cpu.FeatureSet.V3 } else { cpu.FeatureSet.Baseline }
        p := try BarEmit(a, ref32, true, set)
        old := if ref32 { 0xAABB_CCDD_0000_0042 } else { word.EncodeObjectUnchecked(0x42) }
        incoming := if ref32 { u64(BarVal) } else { word.EncodeStringUnchecked(BarVal) }
        empty := if ref32 { u64(0) } else { word.BoxInt32(33) }
        mask: u64 = if ref32 { 0xFFFF_FFFF } else { 0xFFFF_FFFF_FFFF_FFFF }
        ref_flag := if ref32 { barrier.BarrierFlagRef32 } else { 0 }

        // Non-reference store neither reads the header for its flag nor enters the shim.
        var m := try BarInit(a, &p, 0, true, old, empty, 0, 0)
        BarRun(mut m, &p, p.start)
        Assert(m.stop == CallStop.Stop && m.at == p.end && m.Word(BarField) == ((old & ~mask) | empty))
        Assert(m.Word(BarStores) == 1)
        Assert(BarLive(&m, &p, empty))

        // Even during evacuation, without a marking bit the unflagged reference store does no SATB work.
        m = try BarInit(a, &p, barrier.BarrierStateEvacuating, false, old, incoming, 0, 0)
        BarRun(mut m, &p, p.start)
        Assert(m.stop == CallStop.Stop && m.at == p.end && m.Word(BarField) == ((old & ~mask) | incoming))
        Assert(BarLive(&m, &p, incoming))

        // The synthetic old-to-young case reaches the generational shim with the store still pending.
        m = try BarInit(a, &p, 0, true, old, incoming, 0, 0)
        BarRun(mut m, &p, p.start)
        Assert(BarCheckCall(mut m, BarVal, ref_flag))
        Assert(m.Word(BarField) == old && m.Word(BarStores) == 0)
        BarRun(mut m, &p, m.at)
        Assert(m.stop == CallStop.Stop && m.at == p.end && m.Word(BarField) == ((old & ~mask) | incoming))
        Assert(m.Word(BarStores) == 1)
        Assert(BarLive(&m, &p, incoming))

        // Marking must log the deleted edge even when overwriting with a non-reference.
        m = try BarInit(a, &p, barrier.BarrierStatePrivateMark, true, old, empty, BarSatb, BarSatb + 8)
        BarRun(mut m, &p, p.start)
        Assert(m.stop == CallStop.Stop && m.at == p.end)
        Assert(m.Word(BarField) == ((old & ~mask) | empty) && m.Load(BarSatb, 4) == 0x42)
        Assert(m.Word(BarCx + Cast[u64](layout.CxSatbCursor)) == BarSatb + 4)
        Assert(BarLive(&m, &p, empty))

        // A non-reference old field must avoid the full SATB range and still enter the barrier shim for a flagged reference.
        m = try BarInit(a, &p, barrier.BarrierStatePublicMark, true, empty, incoming, BarSatb, BarSatb)
        BarRun(mut m, &p, p.start)
        Assert(BarCheckCall(mut m, BarVal, ref_flag))
        Assert(m.Load(BarSatb, 4) == 0 && m.Word(BarField) == empty)
        BarRun(mut m, &p, m.at)
        Assert(m.stop == CallStop.Stop && m.at == p.end && m.Word(BarField) == incoming)
        Assert(BarLive(&m, &p, incoming))

        // The last available slot is used, then flushed, then the barrier shim runs on the incoming reference.
        m = try BarInit(a, &p, barrier.BarrierStatePublicMark, true, old, incoming, BarSatb, BarSatb + 4)
        BarRun(mut m, &p, p.start)
        Assert(BarCheckCall(mut m, 0, ref_flag | barrier.BarrierFlagFlush))
        Assert(m.Word(BarField) == old && m.Load(BarSatb, 4) == 0x42)
        Assert(m.Word(BarCx + Cast[u64](layout.CxSatbCursor)) == BarSatb + 4)
        BarRun(mut m, &p, m.at)
        Assert(BarCheckCall(mut m, BarVal, ref_flag))
        Assert(m.Word(BarField) == old && m.Word(BarStores) == 0)
        BarRun(mut m, &p, m.at)
        Assert(m.stop == CallStop.Stop && m.at == p.end && m.Word(BarField) == ((old & ~mask) | incoming))
        Assert(m.Word(BarStores) == 1)
        Assert(BarLive(&m, &p, incoming))

        // A pre-full cursor cannot write past the limit. Refill returns a new range and the old edge is logged once.
        m = try BarInit(a, &p, barrier.BarrierStateMarkingMask, false, old, empty, BarSatb, BarSatb)
        BarRun(mut m, &p, p.start)
        Assert(BarCheckCall(mut m, 0, ref_flag | barrier.BarrierFlagFlush))
        Assert(m.Word(BarField) == old && m.Load(BarSatb, 4) == 0)
        saved := m.at
        BarRun(mut m, &p, saved)
        Assert(m.at == p.unavailable && m.Word(BarField) == old && m.Load(BarSatb, 4) == 0)
        Assert(m.Word(BarStores) == 0)
        Assert(BarLive(&m, &p, empty))
        // A different writer may change a shared slot while the shim runs. Keep the original logged referent.
        m.Put(BarField, (old & ~mask) | incoming)
        m.Put(BarCx + Cast[u64](layout.CxSatbCursor), BarSatb + 8)
        m.Put(BarCx + Cast[u64](layout.CxSatbLimit), BarSatb + 16)
        BarRun(mut m, &p, saved)
        Assert(m.at == p.end && m.Word(BarField) == ((old & ~mask) | empty))
        Assert(m.Load(BarSatb, 4) == 0 && m.Load(BarSatb + 8, 4) == 0x42)
        Assert(BarLive(&m, &p, empty))

        // The minimum outgoing area also handles a one-slot refill, then an SATB flush of its appended edge.
        q := try BarEmit(a, ref32, false, set)
        Assert(q.args.outgoing_bytes == BarrierOutgoingBytes)
        m = try BarInit(a, &q, barrier.BarrierStatePrivateMark, true, old, incoming, BarSatb, BarSatb)
        BarRun(mut m, &q, q.start)
        Assert(BarCheckCall(mut m, 0, ref_flag | barrier.BarrierFlagFlush))
        m.Put(BarCx + Cast[u64](layout.CxSatbCursor), BarSatb + 8)
        m.Put(BarCx + Cast[u64](layout.CxSatbLimit), BarSatb + 12)
        BarRun(mut m, &q, m.at)
        Assert(BarCheckCall(mut m, 0, ref_flag | barrier.BarrierFlagFlush))
        Assert(m.Word(BarStores) == 0 && m.Load(BarSatb + 8, 4) == 0x42)
        Assert(m.Word(BarCx + Cast[u64](layout.CxSatbCursor)) == BarSatb + 12)
        BarRun(mut m, &q, m.at)
        Assert(BarCheckCall(mut m, BarVal, ref_flag))
        Assert(m.Word(BarStores) == 0)
        BarRun(mut m, &q, m.at)
        Assert(m.stop == CallStop.Stop && m.at == q.end && m.Word(BarField) == ((old & ~mask) | incoming))
        Assert(m.Word(BarStores) == 1 && BarLive(&m, &q, incoming))
    }
}

test "masm CT6 barrier shortest encodings and Win64 outgoing-area refusal" (sys: &System) {
    a := sys.arena
    for save_all in [false, true] {
        for ref32 in [false, true] {
            p := try BarEmit(a, ref32, save_all, cpu.FeatureSet.Baseline)
            if got := try CallListing(sys, p.code, p.start, p.code.Len()) {
                Assert(try McSame(sys, p.code, got.Items()))
            }
            sys.Print("CT6 ref32={r}, full live-save set={s}: {h} hot bytes, {b} total barrier bytes, {o} outgoing bytes\n",
                (r: ref32, s: save_all, h: p.end, b: p.code.Len() - 3, o: p.args.outgoing_bytes)) else {}
        }
    }
    p := try BarEmit(a, true, true, cpu.FeatureSet.V3)
    if got := try CallListing(sys, p.code, p.start, p.code.Len()) {
        Assert(try McSame(sys, p.code, got.Items()))
        var wide_calls := 0
        rows := got.Items()
        for i in 0..rows.Len() - 2 {
            if rows[i] == "vzeroupper" && rows[i + 1] == "mov\trcx, r15" && rows[i + 2] == "call\tqword ptr [rip]" {
                wide_calls += 1
            }
        }
        Assert(wide_calls == 2)
    }
    for bad in 0..8 {
        var g := Glint.New(a)
        g.Prologue(1, BarFrameSize + 32)
        unavailable := g.NewLabel()
        var args := BarArgs(false, unavailable)
        match bad {
            0 { args.outgoing_bytes -= 1 }
            1 { args.outgoing_bytes = BarFrameSize + 32 }
            2 { args.disp = -1 }
            3 { args.disp += 1 }
            4 { args.disp = Trunc[i32](BarSize) }
            5 { args.live_gprs |= BarGprBit(Gpr.R11) }
            6 { args.live_xmms |= 0x80 }
            _ { args.value = Gpr.R11 }
        }
        at := g.Offset()
        _ = g.StoreWithBarrier(&args)
        Assert(g.Failure() == Fault.BadForm && g.Offset() == at)
    }
}
