// Why: Verifies Glint's prologue (`EmitGlintPrologueBody`, `EmitGlintPrologueSlow`) initializes all scanned Lumen registers and clears `LumenArgsOnlyBit` before any safepoint.
// What: `DrvGlintFixtureMismatch`, `DrvCheckGlintExecution`, `DrvCheckGlintExecutionFor`, `CallMach.DrvRunGlint`, and tests for `btr`/`cld`/`rep stosq` encodings and argument repair paths.
// How: Extends `CallMach` with `btr`, `cld`, `rep stosq`, and RIP-relative pool loads to check Lumen cell initialization before and after `LumenArgsOnlyBit` clears.

import layout
import oct_heap.word
import masm_x64

// The prologue's emulator uses CallMach/Cpu plus the RIP-relative pool load, btr, cld and rep stosq.
CallMach.DrvRunGlint(mut self, code: []u8, start: int, before_clear: bool, df: mut bool) {
    var pc := start
    for _ in 0..10_000 {
        self.at = pc
        if pc < 0 || pc >= code.Len() {
            self.stop = CallStop.Bad
            return
        }
        if HasBytes(code, pc, b"\x48\x0F\xBA") {
            if before_clear {
                self.stop = CallStop.Stop
                return
            }
            op := self.Operand(code, pc + 3, 0x48, 1)
            if !(op.is_mem && (op.reg & 7) == 6 && self.Ok(op.addr, layout.LumenCellBytes)) {
                self.stop = CallStop.Bad
                return
            }
            if op.pc < 0 || op.pc >= code.Len() {
                self.stop = CallStop.Bad
                return
            }
            bit := u64(code[op.pc])
            if !(bit < 64) {
                self.stop = CallStop.Bad
                return
            }
            old := self.Word(op.addr)
            mask := u64(1) << bit
            self.cpu.cf = (old & mask) != 0
            self.Put(op.addr, old & (0xFFFF_FFFF_FFFF_FFFF ^ mask))
            pc = op.pc + 1
        } else if code[pc] == 0xFC {
            *df = false
            pc += 1
        } else if HasBytes(code, pc, b"\xF3\x48\xAB") {
            count := self.cpu.r[int(u8(Gpr.Rcx))]
            dst := int(u8(Gpr.Rdi))
            if !(count < 1000) {
                self.stop = CallStop.Bad
                return
            }
            for _ in 0..Trunc[int](count) {
                addr := self.cpu.r[dst]
                if !(self.Ok(addr, layout.LumenCellBytes)) {
                    self.stop = CallStop.Bad
                    return
                }
                self.Put(addr, Reg(&self.cpu, Gpr.Rax))
                self.cpu.r[dst] = if *df { addr - u64(layout.LumenCellBytes) } else { addr + u64(layout.LumenCellBytes) }
            }
            self.cpu.r[int(u8(Gpr.Rcx))] = 0
            pc += 3
        } else if HasBytes(code, pc, b"\x48\x8B") && pc + 2 < code.Len() && (code[pc + 2] & 0xC7) == 5 {
            op := self.Operand(code, pc + 2, 0x48, 0)
            at := Trunc[int](op.addr)
            if !(at >= 0 && at <= code.Len() - 8) {
                self.stop = CallStop.Bad
                return
            }
            var bits: u64 = 0
            for i in 0..8 {
                bits |= u64(code[at + i]) << Trunc[u64](i * 8)
            }
            self.cpu.Set(op.reg, bits, true)
            pc = op.pc
        } else if !self.Step(code, mut pc) {
            self.at = pc
            return
        }
    }
    self.stop = CallStop.Bad
}

// VM frame, budget table and synthetic IC table in separate parts of CallMach's data window.
const DrvVmBase: u64 = CallMemBase + 0x2000
const DrvVmOffset: u64 = 0x1000
const DrvVmFrame: u64 = DrvVmBase + DrvVmOffset
const DrvBudgetBase: u64 = CallMemBase + 0x4000
const DrvIcBase: u64 = CallMemBase + 0x5000
const DrvShims: u64 = CallMemBase + 0x6000
const DrvTierShim: u64 = 0x1234
const DrvFn: u32 = 5
const DrvRelocatedFn: u32 = 35
const DrvRelocatedObject: u32 = 19
const DrvIc: u32 = 2
const DrvUnwritten: u64 = 0x1111_1111_1111_1111

DrvGlintArg(i: int): u64 {
    return word.BoxInt32(Trunc[i32](100 + i))
}

DrvGlintCell(i: int): u64 {
    return CallAt(DrvVmFrame, layout.LumenArgs + i * layout.LumenCellBytes)
}

export error DrvGlintFixtureMismatch

/// Test-only staged execution of a finalized Glint object's prologue, first bytecode and tail.
export DrvCheckGlintExecution(
    a: &Arena, bytes: []u8, relocs: []Reloc, frame_size: int, params: int, regs: int, argc: int, budget: i32,
    result: u64,
): (OutOfMemory | DrvGlintFixtureMismatch)!void {
    try DrvCheckGlintExecutionFor(a, bytes, relocs, frame_size, params, regs, argc, budget, 0, result, [DrvIc, 3, DrvFn])
}

/// The same emulator check with the expected live indexes and an explicit TierCheck reply.
export DrvCheckGlintExecutionFor(
    a: &Arena, bytes: []u8, relocs: []Reloc, frame_size: int, params: int, regs: int, argc: int, budget: i32,
    tier_reply: u64, result: u64, indices: [3]u32,
): (OutOfMemory | DrvGlintFixtureMismatch)!void {
    code := try a.Slice[u8](bytes.Len())
    (mut code[..]).CopyFrom(bytes)
    targets := try a.Slice[u64](relocs.Len())
    var ic := 0
    var fn_sites := 0
    var descriptors := 0
    var tier_ret := -1
    for i in 0..relocs.Len() {
        r := relocs[i]
        targets[i] = match r.kind {
            .Abs64Record {
                if r.arg != indices[0] {
                    fail DrvGlintFixtureMismatch
                }
                ic += 1
                DrvIcBase
            }
            .Imm32CodeObject {
                if r.arg != indices[1] {
                    fail DrvGlintFixtureMismatch
                }
                descriptors += 1
                u64(DrvRelocatedObject)
            }
            .Imm32Function {
                if r.arg != indices[2] {
                    fail DrvGlintFixtureMismatch
                }
                fn_sites += 1
                u64(DrvRelocatedFn)
            }
            .ShimSlot {
                if r.arg == ShimId.TierCheck.Slot() {
                    tier_ret = int(r.at) + r.kind.Width()
                }
                DrvShims + u64(r.arg) * u64(layout.FrameWordBytes)
            }
            _ { u64(r.arg) }
        }
    }
    if !(ic == 1 && fn_sites == 1 && descriptors == 1 && tier_ret >= 0) {
        fail DrvGlintFixtureMismatch
    }
    reach := masm_x64.Reach(chunk: 0, chunk_len: Trunc[u64](code.Len()), far: false)
    masm_x64.Relocate(mut code[..], 0, relocs, targets[..], &reach) else { fail DrvGlintFixtureMismatch }

    var m := try CallMachNew(a)
    m.cpu.r[int(u8(Gpr.Rsp))] = CallRbp + u64(layout.FrameWordBytes)
    m.cpu.r[int(u8(Gpr.Rbp))] = CallCallerRbp
    m.cpu.r[int(u8(Gpr.Rbx))] = DrvVmFrame
    m.cpu.r[int(u8(Gpr.R15))] = CallCx
    m.Put(CallAt(CallCx, layout.CxLumenFp), DrvVmOffset)
    m.Put(CallAt(CallCx, layout.CxTierBudget), DrvBudgetBase)
    m.Put(CallAt(CallCx, layout.CxJsDepthLimit), 100)
    m.Put(DrvShims + u64(ShimId.TierCheck.Slot()) * u64(layout.FrameWordBytes), DrvTierShim)
    tag := u64(1) << u64(layout.LumenArgsOnlyBit)
    m.Put(CallAt(DrvVmFrame, layout.LumenCodeRecord), tag | u64(DrvRelocatedFn))
    m.Put(CallAt(DrvVmFrame, layout.LumenArgc), Trunc[u64](argc))
    m.Put(CallAt(DrvVmFrame, layout.LumenThis), DrvUnwritten)
    last := if argc > params { argc + regs } else { params + regs }
    for i in 0..last + 1 {
        m.Put(DrvGlintCell(i), if i < argc { DrvGlintArg(i) } else { DrvUnwritten })
    }
    budget_addr := CallAt(DrvBudgetBase, int(DrvRelocatedFn) * layout.BudgetEntryBytes + layout.BudgetValue)
    adjacent := CallAt(budget_addr, layout.BudgetEntryBytes)
    budget_guard: u64 = 0xACDC_0137_0000_0000
    m.Put(budget_addr, budget_guard | u64(Trunc[u32](budget)))
    m.Put(adjacent, DrvUnwritten)
    var df := regs > DrvUnrolledFill
    m.DrvRunGlint(code[..], 0, true, mut df)
    // The next instruction is btr. The whole frame must already be precise while the old bit is still set.
    if !(m.stop == CallStop.Stop && !df && m.Word(CallAt(DrvVmFrame, layout.LumenCodeRecord)) == tag | u64(DrvRelocatedFn)) {
        fail DrvGlintFixtureMismatch
    }
    if !(m.Word(CallAt(CallRbp, layout.GlintLumenOffset)) == DrvVmOffset) {
        fail DrvGlintFixtureMismatch
    }
    if !(m.Word(CallAt(CallRbp, layout.GlintIcTable)) == DrvIcBase) {
        fail DrvGlintFixtureMismatch
    }
    descriptor := Descriptor(layout.FrameKindGlint, DrvRelocatedObject) else { 0 }
    if !(descriptor != 0 && m.Word(CallAt(CallRbp, layout.FrameDescriptor)) == u64(descriptor)) {
        fail DrvGlintFixtureMismatch
    }
    if !(Reg(&m.cpu, Gpr.Rsp) == CallAt(CallRbp, layout.FrameDescriptor - frame_size)) {
        fail DrvGlintFixtureMismatch
    }
    if !(m.Word(CallAt(DrvVmFrame, layout.LumenThis)) == DrvUnwritten) {
        fail DrvGlintFixtureMismatch
    }
    for i in 0..last + 1 {
        want := if i == last {
            DrvUnwritten
        } else if i < params && i < argc {
            DrvGlintArg(i)
        } else if i >= params + regs {
            DrvGlintArg(i - regs)
        } else {
            word.Undefined
        }
        if !(m.Word(DrvGlintCell(i)) == want) {
            fail DrvGlintFixtureMismatch
        }
    }
    m.DrvRunGlint(code[..], m.at, false, mut df)
    if !(m.Word(CallAt(DrvVmFrame, layout.LumenCodeRecord)) == u64(DrvRelocatedFn)) {
        fail DrvGlintFixtureMismatch
    }
    if !(m.Word(budget_addr) == budget_guard | u64(Trunc[u32](budget - 1)) && m.Word(adjacent) == DrvUnwritten) {
        fail DrvGlintFixtureMismatch
    }
    if budget <= 0 {
        if !(m.stop == CallStop.Call && m.at == tier_ret && m.target == DrvTierShim) {
            fail DrvGlintFixtureMismatch
        }
        if !(Reg(&m.cpu, Gpr.Rsp) % 16 == 0) {
            fail DrvGlintFixtureMismatch
        }
        if !(Reg(&m.cpu, Gpr.Rcx) == CallCx && Reg(&m.cpu, Gpr.Rdx) == u64(DrvRelocatedFn)) {
            fail DrvGlintFixtureMismatch
        }
        if !(Reg(&m.cpu, Gpr.R8) == u64(TierCheckInvocationPc)) {
            fail DrvGlintFixtureMismatch
        }
        if !(m.Word(CallAt(CallCx, layout.CxExitFp)) == CallRbp) {
            fail DrvGlintFixtureMismatch
        }
        if !(m.Word(CallAt(CallCx, layout.CxExitPc)) == Trunc[u64](tier_ret)) {
            fail DrvGlintFixtureMismatch
        }
        m.cpu.r[int(u8(Gpr.Rax))] = tier_reply
        m.DrvRunGlint(code[..], m.at, false, mut df)
    }
    if !CallLeft(&m, result) || m.Load(CallAt(CallCx, layout.CxJsDepth), 4) != 0 {
        fail DrvGlintFixtureMismatch
    }
}

test "masm Glint 4.3 emits btr memory, cld and rep stosq in LLVM's encodings" (sys: &System) {
    var e := masm_x64.Enc.New(sys.arena)
    e.BtrM64(Mem.Plus(Gpr.Rbx, Trunc[i32](layout.LumenCodeRecord)), Trunc[u8](layout.LumenArgsOnlyBit))
    e.Cld()
    e.RepStosq()
    try e.Finish()
    want := ["btr qword ptr [rbx + 8], 33", "cld", "rep stosq"]
    Assert(try McSame(sys, e.Bytes(), want[..]))
    lines := try Disasm(sys, e.Bytes())
    if actual := lines {
        Assert(actual.Len() == 3)
        Assert(actual.Items()[0].StartsWith("btr\tqword ptr [rbx + 0x8], 0x21"))
        Assert(actual.Items()[1] == "cld")
        Assert(actual.Items()[2].StartsWith("rep\t\tstosq"))
    }
}

test "masm Glint J43 initializes below, at and above A before the bit clear; rep and tier slow agree" (sys: &System) {
    a := sys.arena
    for regs in [0, 1, 16, 17] {
        var g := Glint.New(a)
        fs := GlintFrameSize(2)
        Assert(layout.FrameDescriptor - fs + ShimShadowBytes <= layout.GlintScratch - layout.FrameWordBytes)
        g.Prologue(3, fs)
        paths := g.EmitGlintPrologueBody(DrvFn, DrvIc, 2, Trunc[u16](regs))
        g.ReturnGlintCell(Trunc[i32](layout.LumenArgs))
        g.EmitGlintPrologueSlow(&paths, 2, Trunc[u16](regs))
        g.Tail()
        try g.Finish()
        if listing := try CallListing(sys, g.Bytes(), 0, g.CodeLen()) {
            var stos := 0
            var cut := 0
            var budget := 0
            for line in listing.Items() {
                if line.StartsWith("rep\t\tstosq") { stos += 1 }
                if line.StartsWith("btr\tqword ptr [rbx + 0x8], 0x21") { cut += 1 }
                if line.StartsWith("js\t") { budget += 1 }
            }
            Assert(stos == (if regs > 16 { 1 } else { 0 }))
            Assert(cut == 1 && budget == 1)
        }
        for argc in [0, 1, 2, 4, 24] {
            for budget in [-1, 0, 1] {
                want := if argc == 0 { word.Undefined } else { DrvGlintArg(0) }
                try DrvCheckGlintExecution(a, g.Bytes(), g.Relocs(), fs, 2, regs, argc, Trunc[i32](budget), want)
            }
        }
    }
}
