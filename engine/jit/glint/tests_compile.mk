// Why: Tests end-to-end Glint compilation, emulator execution, OOM limit handling, exception handler trampolines, script constant recording, and call lowering.
// What: `DrvVerifiedFunction` and unit tests covering `CompileGlint`, `CompileGlintFull`, `CompileGlintChecking`, `CompileGlintSingletons`, bytecode size limits, and call routing.
// How: Parses and verifies JS snippets with Prism/Lumen or constructs `CodeBuilder` fixtures, then checks generated `pc_pairs`, `script_constants`, and emulated execution via `masm.DrvCheckGlintExecution`.

import glint_gen
import layout
import oct_front.lumen
import oct_front.lumen.verify
import oct_front.prism
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.word
import oct_platform.cpu
import masm
import std.mem

view struct DrvLumenSink {
    a: &Arena
    records: List[List[u8]]
}

impl lumen.RecordSink for DrvLumenSink {
    Make(mut self, rec: &lumen.CodeRecord): lumen.LumenError!u32 {
        try self.records.Push(try rec.Encode(self.a))
        return Trunc[u32](self.records.Len())
    }
}

struct DrvNoChildren {
    unused: u8
}

impl verify.ChildCaptures for DrvNoChildren {
    Captures(&self, fn_index: u32): ?[]lumen.CaptureDesc from self {
        return none
    }
}

DrvNoEmitter(op: ops.Op): ?GlintEmitter {
    return none
}

DrvTestInput(): GlintCompileInput {
    return GlintCompileInput(function_index: 5, code_object_index: 3, ic_table: 2, features: cpu.FeatureSet.V2, scratch_slots: 0)
}

export DrvVerifiedFunction(a: &Arena, source: str): ?lumen.CodeRecord from a {
    unit := prism.ParseScript(a, "glint-driver.js", source, prism.ParseOptions.Default()) else { return none }
    if !unit.canonical_error.IsNone() {
        return none
    }
    var sink := DrvLumenSink(a: a, records: List[List[u8]].New(a))
    _ = lumen.GenerateScript(a, &unit, mut sink) else { return none }
    if sink.records.Len() == 0 {
        return none
    }
    record := lumen.DecodeCodeRecord(a, sink.records.Items()[0].Items()) else { return none }
    limits := verify.Limits(intrinsics: 0, runtime_fns: 0, messages: 0, module_vars: 0)
    children := DrvNoChildren(unused: 0)
    var verifier := verify.Verifier.New(a)
    verify.Verify(mut verifier, &record, &limits, &children) else { return none }
    return some(record)
}

test "Glint L4-26 compiles verified Lumen for function f(x) { return x } and the emulator returns x" (sys: &System) {
    a := sys.arena
    record := DrvVerifiedFunction(a, "function f(x) { return x }").Must()
    Assert(record.param_count == 1)
    var pc: u32 = 0
    for op in [ops.Op.Return, ops.Op.LdUndef, ops.Op.Return] {
        instr := try lumen.DecodeInstruction(record.code.Items(), pc)
        Assert(instr.op == op)
        pc += instr.len
    }
    Assert(pc == Trunc[u32](record.code.Len()))

    input := DrvTestInput()
    refused := match CompileGlint(a, &record, &input, DrvNoEmitter, none) {
        ok(_) { false }
        err(e) { e.kind == layout.CompileErrorKind.Unsupported }
    }
    Assert(refused)
    code := try CompileGlintChecking(a, &record, &input, glint_gen.LookupGlintEmitter, none)
    tracked := try CompileGlintSingletons(a, &record, &input)
    Assert(code.win64_cold.IsNone() && tracked.win64_cold.IsSome())
    Assert(tracked.native_end == code.native_end && tracked.bytes.Len() == code.bytes.Len())
    for i in 0..code.bytes.Len() {
        Assert(tracked.bytes[i] == code.bytes[i])
    }
    Assert(code.features == input.features && code.ic_site_count == 0)
    Assert(code.stack_maps.Len() == 0 && code.script_constants.Len() == 0)
    Assert(code.pc_pairs.Len() == 3 && code.pc_pairs[0].bytecode_pc == 0)
    Assert(code.pc_pairs[0].code_pc < code.pc_pairs[1].code_pc && code.pc_pairs[1].code_pc < code.pc_pairs[2].code_pc)
    try masm.DrvCheckGlintExecution(a, code.bytes, code.relocs, code.frame_size,
        int(record.param_count), int(record.reg_count), 1, 1, word.BoxInt32(100))
}

test "Glint compiles verified functions with try/catch handlers and CT9.4 sentinel routing" (sys: &System) {
    a := sys.arena
    record := DrvVerifiedFunction(a, "function f(x) { try { throw x } catch { return x } }").Must()
    Assert(record.handlers.Len() != 0)
    input := DrvTestInput()
    code := try CompileGlintFull(a, &record, &input, GlintCompileOptions.Default())
    Assert(code.native_end > 0 && code.win64_cold.IsSome())
}

DrvEmitNop(g: mut masm.Glint, operands: masm.Operands) {}

DrvAllNops(op: ops.Op): ?GlintEmitter {
    return some(DrvEmitNop)
}

DrvNopEmitters(op: ops.Op): ?GlintEmitter {
    return if op == ops.Op.Nop { some(DrvEmitNop) } else { none }
}

test "Glint L4-26 resolves forward targets and builds one pc pair per instruction as input size doubles" (sys: &System) {
    a := sys.arena
    input := DrvTestInput()
    for n in [4096, 8192] {
        var b := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 1)
        end := try b.NewLabel()
        _ = try b.EmitJump(end)
        empty: [0]lumen.Operand = []
        for _ in 0..n {
            _ = try b.Emit(ops.Op.Nop, empty[..])
        }
        try b.BindLabel(end)
        args := [lumen.OpReg(1)]
        _ = try b.Emit(ops.Op.Return, args[..])
        record := try b.Build()
        code := try CompileGlint(a, &record, &input, DrvNopEmitters, none)
        Assert(code.pc_pairs.Len() == n + 2)
        for i in 1..n + 2 {
            Assert(code.pc_pairs[i - 1].bytecode_pc < code.pc_pairs[i].bytecode_pc)
        }
        Assert(code.pc_pairs[1].code_pc == code.pc_pairs[n + 1].code_pc)
        try masm.DrvCheckGlintExecution(a, code.bytes, code.relocs, code.frame_size, 1, 0, 1, 1, word.BoxInt32(100))
        var mem_bytes: [16384]u8 = [0; 16384]
        heap := mem.FixedHeap.New(mut mem_bytes[..])
        var bounded := try Arena.NewIn(heap.Alloc())
        defer bounded.Free()
        match CompileGlint(&bounded, &record, &input, DrvNopEmitters, none) {
            ok(_) { Assert(false) }
            err(e) { Assert(e.kind == layout.CompileErrorKind.Limit) }
        }
    }
}

test "Glint L4-26 refuses bytecode beyond the section 11 limit" (sys: &System) {
    a := sys.arena
    input := DrvTestInput()
    var b := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 0)
    args := [lumen.OpReg(0)]
    _ = try b.Emit(ops.Op.Return, args[..])
    var record := try b.Build()
    try record.code.Resize(DrvBytecodeLimit + 1, ops.OpCode(ops.Op.Nop))
    match CompileGlint(a, &record, &input, DrvNopEmitters, none) {
        ok(_) { Assert(false) }
        err(e) { Assert(e.kind == layout.CompileErrorKind.Limit) }
    }
}

DrvEmitScriptImmediates(g: mut masm.Glint, operands: masm.Operands) {
    g.LoadConst(masm.Gpr.Rax, 0x0055_1234)
    g.LoadConst(masm.Gpr.Rax, 0xFFFF_FFFF)
    g.LoadConst(masm.Gpr.Rax, 0x1_0000_0000)
    g.LoadConst(masm.Gpr.Rax, 0xBFE8_0000_0000_0000)
    g.AddInt32Imm(masm.Gpr.Rax, -129, operands.sentinel)
    g.AddInt32Imm(masm.Gpr.Rax, -128, operands.sentinel)
    g.SubInt32Imm(masm.Gpr.Rax, 127, operands.sentinel)
    g.SubInt32Imm(masm.Gpr.Rax, 128, operands.sentinel)
    g.StoreCell(operands.cell[0], masm.Gpr.Rax)
}

DrvScriptEmitters(op: ops.Op): ?GlintEmitter {
    return if op == ops.Op.LdInt { some(DrvEmitScriptImmediates) } else { none }
}

test "Glint G8 checking records precisely the four- and eight-byte plain script immediates" (sys: &System) {
    a := sys.arena
    input := DrvTestInput()
    var b := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 0)
    b.SetRegisters(0, 1)
    lit := [lumen.OpReg(1), lumen.OpImm(17)]
    _ = try b.Emit(ops.Op.LdInt, lit[..])
    ret := [lumen.OpReg(1)]
    _ = try b.Emit(ops.Op.Return, ret[..])
    record := try b.Build()

    normal := try CompileGlint(a, &record, &input, DrvScriptEmitters, none)
    checked := try CompileGlintChecking(a, &record, &input, DrvScriptEmitters, none)
    Assert(normal.script_constants.Len() == 0)
    constants: [6]u64 = [0x0055_1234, 0xFFFF_FFFF, 0x1_0000_0000, 0xBFE8_0000_0000_0000, 0xFFFF_FF7F, 128]
    Assert(checked.script_constants.Len() == constants.Len())
    for i in 0..constants.Len() {
        Assert(checked.script_constants[i] == constants[i])
    }
    Assert(normal.bytes.Len() == checked.bytes.Len())
    for i in 0..normal.bytes.Len() {
        Assert(normal.bytes[i] == checked.bytes[i])
    }
}

test "Glint refuses a code-object index outside the descriptor field" (sys: &System) {
    a := sys.arena
    var b := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 0)
    ret := [lumen.OpReg(0)]
    _ = try b.Emit(ops.Op.Return, ret[..])
    record := try b.Build()
    var input := DrvTestInput()
    input.code_object_index = layout.DescriptorIndexMask + 1
    match CompileGlint(a, &record, &input, DrvNoEmitter, none) {
        ok(_) { Assert(false) }
        err(e) { Assert(e.kind == layout.CompileErrorKind.Verify) }
    }
}

DrvEmitCallFixture(g: mut masm.Glint, op: masm.Operands) {
    if op.cell[0] != DrvCell(1) || op.cell[1] != DrvCell(2) || op.cell[2] != DrvCell(2) ||
        op.imm[2] != 2 || (op.ic_site else { 1 }) != 0 || op.imm[3] != 0 {
        g.LoadGlintSingleton(masm.Gpr.Rax, word.Undefined)
        g.StoreCell(DrvCell(1), masm.Gpr.Rax)
        return
    }
    _ = g.LoadCell(masm.Gpr.Rax, op.cell[2])
    g.StoreCell(op.cell[0], masm.Gpr.Rax)
}

DrvCallFixture(op: ops.Op): ?GlintEmitter {
    return if op == ops.Op.CallUndefThis { some(DrvEmitCallFixture) } else { none }
}

test "Glint R15 routes default call bytecodes through the designated call lowering" (sys: &System) {
    a := sys.arena
    input := DrvTestInput()
    var b := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 3)
    slot := try b.AllocSlot(sem.SlotKind.Call)
    args := [lumen.OpReg(1), lumen.OpReg(2), lumen.OpRegRun(2, 2), lumen.OpSlot(slot)]
    _ = try b.Emit(ops.Op.CallUndefThis, args[..])
    ret := [lumen.OpReg(1)]
    _ = try b.Emit(ops.Op.Return, ret[..])
    record := try b.Build()

    Assert(GlintDriverOpcode(ops.Op.CallUndefThis) && !GlintDriverOpcode(ops.Op.CallIntrinsic))
    match CompileGlint(a, &record, &input, DrvCallFixture, none) {
        ok(_) { Assert(false) }
        err(e) { Assert(e.kind == layout.CompileErrorKind.Unsupported) }
    }
    code := try CompileGlint(a, &record, &input, DrvNoEmitter, some(DrvCallFixture))
    try masm.DrvCheckGlintExecution(a, code.bytes, code.relocs, code.frame_size, 3, 0, 3, 1, word.BoxInt32(101))
}
