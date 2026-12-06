// Why: Verifies `Frame.EntryRoute` saves and restores Win64 non-volatile GPR and XMM registers, aligns the compiled call, and pairs `EntryRecord`/`NativeMarker` across normal, `EXC`, and `TERM` returns.
// What: Tests checking `EntryRoute` `llvm-objdump`/`llvm-mc` disassembly and `CallMach` execution for nested activations and sentinel propagation.
// How: Runs the entry stub in `CallMach` with clobbered callee-saved registers and verifies `cx` pointers, stack alignment, and saved registers are restored on every return path.

import layout
import oct_heap.word
import masm_x64

test "entry route saves the full Win64 register set and aligns the compiled call (CT2.5)" (sys: &System) {
    var code := masm_x64.Asm.New(sys.arena)
    Frame.EntryRoute(mut code, true)
    try code.enc.Finish()

    got := try Disasm(sys, code.enc.Bytes()) else {
        return
    }
    lines := got.Items()
    Assert(try McSame(sys, code.enc.Bytes(), lines))
    Assert(lines[0] == "sub\trsp, 0x148")
    gprs: [8]str = ["rbx", "rbp", "rdi", "rsi", "r12", "r13", "r14", "r15"]
    for i in 0..gprs.Len() {
        reg := gprs[i]
        mem := try Disp(sys.arena, "rsp", ShimShadowBytes + layout.EntryWin64Rbx + i * layout.FrameWordBytes)
        Assert(lines[1 + i] == (try sys.arena.Fmt("mov\tqword ptr {mem}, {reg}", (mem, reg))))
        Assert(lines[57 + i] == (try sys.arena.Fmt("mov\t{reg}, qword ptr {mem}", (mem, reg))))
    }
    for i in 0..10 {
        reg := try sys.arena.Fmt("xmm{n}", (n: 6 + i))
        mem := try Disp(sys.arena, "rsp", ShimShadowBytes + layout.EntryWin64Xmm6 + i * layout.EntryXmmBytes)
        Assert(lines[9 + i] == (try sys.arena.Fmt("movdqa\txmmword ptr {mem}, {reg}", (mem, reg))))
        Assert(lines[47 + i] == (try sys.arena.Fmt("movdqa\t{reg}, xmmword ptr {mem}", (mem, reg))))
    }
    Assert(lines[19] == "mov\tr15, rcx")
    Assert(lines[22] == "add\trbx, r9")
    Assert(lines[23] == "lea\trbp, [rsp + 0x20]")
    Assert(lines[24] == "mov\tqword ptr [rbp + 0x28], rbp")
    Assert(lines[25] == "mov\tqword ptr [rbp + 0x30], rdx")
    Assert(lines[36] == "mov\tqword ptr [rbx - 0x8], rbp")
    Assert(lines[37] == "mov\tqword ptr [r15 + 0x90], rbp")
    Assert(lines[38] == "call\tr8")
    Assert(lines[65] == "add\trsp, 0x148")
    Assert(lines[66] == "ret")
}

const EntryFixtureCx: u64 = CallMemBase + 0x100
const EntryFixtureSp: u64 = CallMemBase + 0x4008
const EntryFixtureVm: u64 = CallMemBase + 0x2000
const EntryFixtureFp: u64 = 0x60

EntryFixtureAt(base: u64, offset: int): u64 {
    return base + Cast[u64](offset)
}

test "entry route links and restores records on a value, EXC and TERM (CT1.4, CT9.5)" (sys: &System) {
    var code := masm_x64.Asm.New(sys.arena)
    Frame.EntryRoute(mut code, false)
    try code.enc.Finish()
    bytes := code.enc.Bytes()
    if got := try Disasm(sys, bytes) {
        lines := got.Items()
        Assert(lines[24] == "mov\tqword ptr [rbx - 0x8], rbp")
        Assert(lines[25] == "mov\tqword ptr [r15 + 0x90], rbp")
        Assert(lines[26] == "call\trdx")
    }
    known := [0x101, 0x102, 0x103, 0x104, 0x105, 0x106]
    regs: [6]int = [3, 5, 12, 13, 14, 15]
    cx_off: [5]int = [layout.CxVmSp, layout.CxEntryTop, layout.CxExitFp, layout.CxExitPc, layout.CxRealm]
    record_off: [5]int = [layout.EntryCallerVmSp, layout.EntryPrevEntryTop, layout.EntryPrevExitFp,
        layout.EntryPrevExitPc, layout.EntryCallerRealm]

    for result in [word.BoxInt32(17), word.Exc, word.Term] {
        var m := try CallMachNew(sys.arena)
        for i in 0..regs.Len() {
            m.cpu.r[regs[i]] = Cast[u64](known[i])
        }
        for i in 0..cx_off.Len() {
            m.Put(EntryFixtureAt(EntryFixtureCx, cx_off[i]), 0x400 + Cast[u64](i))
        }
        m.Put(EntryFixtureAt(EntryFixtureCx, layout.CxCageBase), 0x20000)
        m.Put(EntryFixtureAt(EntryFixtureCx, layout.CxVmBase), EntryFixtureVm)
        marker_cell := EntryFixtureVm + EntryFixtureFp - Cast[u64](-layout.NativeMarkerReturnFromLumen)
        // An enclosing activation is still linked through its own, earlier marker.
        m.Put(EntryFixtureVm + 0x10, 0x401)
        m.Put(marker_cell, 0)
        m.cpu.r[4] = EntryFixtureSp
        m.cpu.r[7] = EntryFixtureCx
        m.cpu.r[6] = 0x30000
        m.cpu.r[2] = 0x50000
        m.cpu.r[1] = EntryFixtureFp

        m.Run(bytes, 0, -1)
        Assert(m.stop == CallStop.Call && m.target == 0x50000)
        rec := m.cpu.r[5]
        Assert(rec == EntryFixtureSp - Cast[u64](layout.EntrySysVBytes + FrameResidue))
        Assert((rec & 15) == 0 && m.cpu.r[4] == rec)
        Assert(m.Word(EntryFixtureAt(EntryFixtureCx, layout.CxEntryTop)) == rec)
        Assert(m.Word(marker_cell) == rec && m.Word(EntryFixtureVm + 0x10) == 0x401)
        Assert(m.Word(EntryFixtureAt(rec, layout.EntryStartRbp)) == rec)
        Assert(m.Word(EntryFixtureAt(rec, layout.EntryEnv)) == 0x30000)
        Assert(m.cpu.r[15] == EntryFixtureCx && m.cpu.r[14] == 0x20000 && m.cpu.r[3] == EntryFixtureVm + EntryFixtureFp)
        for i in 0..record_off.Len() {
            Assert(m.Word(EntryFixtureAt(rec, record_off[i])) == 0x400 + Cast[u64](i))
            m.Put(EntryFixtureAt(EntryFixtureCx, cx_off[i]), 0x500 + Cast[u64](i))
        }
        // Simulate generated code's return and clobbers. Its pinned Cx and native stack survive the call.
        for i in 0..regs.Len() - 1 {
            m.cpu.r[regs[i]] = 0
        }
        m.cpu.r[0] = result
        after := m.at
        m.Run(bytes, after, -1)
        Assert(m.stop == CallStop.Cpu && m.cpu.halt == Halt.Ret)
        Assert(m.cpu.r[0] == result && m.cpu.r[4] == EntryFixtureSp)
        for i in 0..regs.Len() {
            Assert(m.cpu.r[regs[i]] == Cast[u64](known[i]))
        }
        for i in 0..cx_off.Len() {
            vm_or_realm := i == 0 || i == 4
            expected := if !word.IsSentinel(result) && vm_or_realm { 0x500 } else { 0x400 }
            Assert(m.Word(EntryFixtureAt(EntryFixtureCx, cx_off[i])) == Cast[u64](expected + i))
        }
    }
}
