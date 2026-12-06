// Why: Testing forced Helios deoptimization end-to-end needs a constant-blinded guarded native fold bundled with staged exit metadata and unwind info.
// What: FirstHeliosDeoptBundle, FirstHeliosDeoptPlacement, FirstHeliosDeoptInstalled, and InstallFirstHeliosDeopt.
// How: Assembles a guarded x86-64 fold with an ExitSaveArea slow path, pre-validates staged exit records without holding long-lived table loans, seals fresh pages, and manages Validate/Break/Close.

import helios
import helios_ir
import helios_x64
import layout
import oct_base.hash
import oct_exec.runtime
import oct_front.lumen
import oct_front.spectrum.ops
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.protector
import oct_object.realm
import oct_platform.cpu
import oct_platform.vm
import masm
import masm_x64
import std.raw

const DeoptGuardTarget: i32 = 17
const DeoptFoldResult: i32 = 36
const DeoptSaveOffset: int = layout.HeliosClosure - helios.ExitSaveAreaBytes
const DeoptFrameSize: int = masm.ShimShadowBytes - layout.HeliosClosure + helios.ExitSaveAreaBytes
const DeoptShimIds: [7]masm.ShimId = [
    masm.ShimId.Interrupt,
    masm.ShimId.StackRangeError,
    masm.ShimId.DepthRangeError,
    masm.ShimId.Validate,
    masm.ShimId.Exit,
    masm.ShimId.ResumeBaseline,
    masm.ShimId.RunRay,
]

CodeInstaller.HasFirstHeliosDeoptShims(&self): bool {
    if self.ShimCount() != masm.ShimCount {
        return false
    }
    var required: [masm.ShimCount]bool = [false; masm.ShimCount]
    for id in DeoptShimIds {
        required[Cast[int](id.Slot())] = true
    }
    for i in 0..masm.ShimCount {
        var addr: u64 = 0
        for j in 0..8 {
            addr |= u64(self.shims[8 * i + j]) << Cast[u64](8 * j)
        }
        if required[i] && addr == 0 {
            return false
        }
        if !required[i] && addr != 0 {
            return false
        }
    }
    return true
}

struct FirstHeliosDeoptShape {
    guard_pc: u32
    slow_pc: u32
    arity: u16
    regs: u16
}

InspectFirstHeliosDeoptFn(rec: &lumen.CodeRecord, entry: &trusted.CodeTableEntry): ?FirstHeliosDeoptShape {
    if rec.kind != lumen.FunctionKind.Normal || rec.flags != (lumen.FlagStrict | lumen.FlagSimpleParams) ||
        rec.param_count != 1 || rec.local_count != 0 || rec.length != 1 ||
        rec.param_count != entry.Arity() || rec.reg_count != entry.Regs() || rec.reg_count == 0 ||
        rec.captures.Len() != 0 || rec.handlers.Len() != 0 || rec.suspends.Len() != 0 {
        return none
    }
    code := rec.code.Items()
    ld := lumen.DecodeInstruction(code, 0) else { return none }
    if ld.op != ops.Op.LdInt || ld.operands[1].val != i64(DeoptGuardTarget) {
        return none
    }
    eq := lumen.DecodeInstruction(code, ld.pc + ld.len) else { return none }
    if eq.op != ops.Op.StrictEq {
        return none
    }
    tmp := ld.operands[0].val
    s1 := eq.operands[1].val
    s2 := eq.operands[2].val
    if tmp <= 1 || eq.operands[0].val <= 1 || !((s1 == 1 && s2 == tmp) || (s1 == tmp && s2 == 1)) {
        return none
    }
    jmp := lumen.DecodeInstruction(code, eq.pc + eq.len) else { return none }
    if jmp.op != ops.Op.JmpFalse || jmp.operands[0].val != eq.operands[0].val {
        return none
    }
    off := jmp.operands[1].val
    if off <= 0 || off >= i64(code.Len()) - i64(jmp.pc) {
        return none
    }
    slow_pc := jmp.pc +% Trunc[u32](off)
    ld2 := lumen.DecodeInstruction(code, jmp.pc + jmp.len) else { return none }
    add := lumen.DecodeInstruction(code, ld2.pc + ld2.len) else { return none }
    ret := lumen.DecodeInstruction(code, add.pc + add.len) else { return none }
    if ld2.op != ops.Op.LdInt || ld2.operands[1].val != i64(DeoptGuardTarget) ||
        add.op != ops.Op.AddImm || add.operands[1].val != ld2.operands[0].val ||
        add.operands[2].val != 19 ||
        ret.op != ops.Op.Return || ret.operands[0].val != add.operands[0].val {
        return none
    }
    if slow_pc < ret.pc + ret.len || int(slow_pc) >= code.Len() {
        return none
    }
    var pc: u32 = 0
    var slow_valid := false
    for int(pc) < code.Len() {
        ins := lumen.DecodeInstruction(code, pc) else { return none }
        if pc == slow_pc {
            slow_valid = true
            break
        }
        pc += ins.len
    }
    if !slow_valid {
        return none
    }
    return some(FirstHeliosDeoptShape(
        guard_pc: jmp.pc,
        slow_pc: slow_pc,
        arity: rec.param_count,
        regs: rec.reg_count,
    ))
}

// Borrow-free staged exit metadata so FirstHeliosDeoptInstalled holds no CodeTable loan across runtime.Call.
view struct FirstHeliosDeoptExitPlan {
    fn_index: u32
    image: trusted.ImageRef
    bytes: []u8
    constants: []helios_ir.MachConst
    spill_words: u32
    guard_pc: u32
    slow_pc: u32
    arity: u16
    regs: u16
}

DeoptEncodeAndVerifyExit(a: &Arena, sc: &Arena, table: &trusted.CodeTable, fn_index: u32,
    g: &helios_ir.Graph, f: &helios_ir.MachFunc, alloc: &helios_ir.MachAlloc): layout.CompileError!(bytes: []u8, consts: []helios_ir.MachConst, spill_words: u32) from a {
    enc := try helios.ExitEncode(g, f, alloc, sc)
    raw_bytes := enc.Bytes()
    consts := [helios_ir.MachConst(rep: helios_ir.Rep.Word64, bits: 1)]
    // Pre-validate exit metadata staging right now; drop the CodeTable borrow immediately after.
    _ = try StageExitRecords(sc, sc, table, [fn_index][..], raw_bytes, consts[..], alloc)
    var owned_bytes := a.Slice[u8](raw_bytes.Len()) else { fail layout.CompileError(kind: layout.CompileErrorKind.Limit) }
    owned_bytes.CopyFrom(raw_bytes)
    var owned_consts := a.Slice[helios_ir.MachConst](consts.Len()) else { fail layout.CompileError(kind: layout.CompileErrorKind.Limit) }
    owned_consts.CopyFrom(consts[..])
    return (bytes: owned_bytes[..], consts: owned_consts[..], spill_words: alloc.FrameSlots())
}

StageFirstHeliosDeoptExitPlan(a: &Arena, scratch: &Arena, table: &trusted.CodeTable,
    fn_index: u32, image: trusted.ImageRef, shape: &FirstHeliosDeoptShape): layout.CompileError!FirstHeliosDeoptExitPlan from a {
    var sc := scratch.Sub() else { fail layout.CompileError(kind: layout.CompileErrorKind.Limit) }
    defer sc.Free()
    nregs := int(shape.arity) + int(shape.regs)
    nvalues := helios_ir.FsRegs + nregs
    var g := helios_ir.Graph.New(&sc)
    b0 := try g.AddBlock()
    p_x := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    p_argc := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArgc, helios_ir.NoInputs)
    var values := sc.Slice[helios_ir.NodeId](nvalues) else { fail layout.CompileError(kind: layout.CompileErrorKind.Limit) }
    values.Fill(helios_ir.NoNode)
    values[helios_ir.FsArgc] = p_argc
    values[helios_ir.FsRegs] = p_x
    fs := try g.InternFrameState(0, shape.slow_pc, helios_ir.NoFrameState, helios_ir.NoReg, values[..])
    guard := try g.Add(b0, helios_ir.Op.Guard, helios_ir.Rep.None, [p_x][..])
    try g.SetCheckKind(guard, helios_ir.CheckKind.Int32)
    try g.SetFrameState(guard, fs)
    try g.SetSite(guard, 0, shape.guard_pc)

    var f := helios_ir.MachFunc.New(&sc, helios_ir.Abi.Win64)
    _ = try f.AddConst(1, helios_ir.Rep.Word64)
    _ = try f.StartBlock(b0)
    inst := try f.AddInst(0, 0, helios_ir.InstExit, helios_ir.RegSet.None())
    try f.SetInstNode(inst, guard)
    try f.SetInstState(inst, fs)
    _ = try f.AddInst(0, 0, helios_ir.InstTerminator, helios_ir.RegSet.None())
    try f.Finish(&sc)

    var build := try helios_ir.MachAllocBuild.New(&sc, &f)
    build.SetFrameSlots(0)
    var recipes := sc.Slice[helios_ir.Recipe](nvalues) else { fail layout.CompileError(kind: layout.CompileErrorKind.Limit) }
    recipes.Fill(helios_ir.Recipe(tag: helios_ir.RecipeTag.Undefined, reg: 0, kind: helios_ir.TagKind.Object, at: 0))
    recipes[helios_ir.FsCallee] = helios_ir.Recipe(tag: helios_ir.RecipeTag.Slot, reg: 0, kind: helios_ir.TagKind.Object, at: helios_ir.SlotClosure)
    recipes[helios_ir.FsArgc] = helios_ir.Recipe(tag: helios_ir.RecipeTag.Keep, reg: 0, kind: helios_ir.TagKind.Object, at: 0)
    recipes[helios_ir.FsNewTarget] = helios_ir.Recipe(tag: helios_ir.RecipeTag.Undefined, reg: 0, kind: helios_ir.TagKind.Object, at: 0)
    recipes[helios_ir.FsThis] = helios_ir.Recipe(tag: helios_ir.RecipeTag.Undefined, reg: 0, kind: helios_ir.TagKind.Object, at: 0)
    recipes[helios_ir.FsRegs] = helios_ir.Recipe(tag: helios_ir.RecipeTag.Reg, reg: u8(helios_ir.Gpr.Rdx), kind: helios_ir.TagKind.Object, at: 0)
    try build.AddExit(inst, fs, 1, recipes[..])
    alloc := try build.Finish(&sc)
    encoded := try DeoptEncodeAndVerifyExit(a, &sc, table, fn_index, &g, &f, &alloc)
    return FirstHeliosDeoptExitPlan(
        fn_index: fn_index,
        image: image,
        bytes: encoded.bytes,
        constants: encoded.consts,
        spill_words: encoded.spill_words,
        guard_pc: shape.guard_pc,
        slow_pc: shape.slow_pc,
        arity: shape.arity,
        regs: shape.regs,
    )
}

DeoptStageExitRecords(a: &Arena, scratch: &Arena, table: &trusted.CodeTable,
    plan: &FirstHeliosDeoptExitPlan): layout.CompileError!ExitRecords from a, table {
    var f := helios_ir.MachFunc.New(scratch, helios_ir.Abi.Win64)
    try f.Finish(scratch)
    var build := try helios_ir.MachAllocBuild.New(scratch, &f)
    build.SetFrameSlots(plan.spill_words)
    alloc := try build.Finish(scratch)
    return try StageExitRecords(a, scratch, table, [plan.fn_index][..], plan.bytes, plan.constants, &alloc)
}

DeoptMasmGpr(r: helios_ir.Gpr): masm_x64.Gpr {
    return Cast[masm_x64.Gpr](u8(r))
}

DeoptMasmXmm(x: int): masm_x64.Xmm {
    return Cast[masm_x64.Xmm](Trunc[u8](x))
}

DeoptMaskKey(seed: hash.Secret, index: u32, salt: u8, clear_val: word.Value): u64 {
    var input: [8]u8 = [0x4C, 0x48, 0x44, salt, 0, 0, 0, 0]
    for i in 0..4 {
        input[4 + i] = Trunc[u8](index >> Trunc[u32](8 * i))
    }
    var k := hash.Sip13Bytes64(input[..], seed)
    if k == 0 || k == clear_val {
        k ^= 0x9E37_79B9_7F4A_7C15
    }
    if k == 0 || k == clear_val {
        k ^= 0x517C_C1B7_2722_0A95
    }
    return k
}

view struct FirstHeliosDeoptNative {
    code: masm_x64.Asm
    frame: masm.FrameUnwind
    slow: int
    validate_return: int
    exit_return: int
    resume_return: int
    detour_jump: int
    cold_returns: [3]int
    cold_unwind: masm.FrameColdUnwind
    maps: [FirstHeliosMapWords]u32
}

FirstHeliosDeoptNative.Bytes(&self): []u8 {
    return self.code.enc.Bytes()[..self.code.enc.CodeLen()]
}

FirstHeliosDeoptNative.Storage(&self): []u8 from self {
    return self.code.enc.Bytes()
}

FirstHeliosDeoptNative.Relocs(&self): []masm_x64.Reloc {
    return self.code.enc.Relocs()
}

StageFirstHeliosDeoptNative(a: &Arena, index: u32, seed: hash.Secret): layout.CompileError!FirstHeliosDeoptNative from a {
    guard_mask := DeoptMaskKey(seed, index, 1, word.BoxInt32(DeoptGuardTarget))
    ret_mask := DeoptMaskKey(seed, index, 2, word.BoxInt32(DeoptFoldResult))

    var code := masm.HeliosFrameCode(a, cpu.FeatureSet.Baseline)
    var frame := masm.Frame.New(layout.FrameKindHelios)
    frame.PrologueHeliosDefault(mut code, index, DeoptFrameSize)
    if code.enc.Failure() != masm.Fault.None {
        fail layout.CompileError.Verify()
    }
    slow := code.enc.NewLabel()
    homes := code.enc.NewLabel()
    deopt_exit := code.enc.NewLabel()
    resume_done := code.enc.NewLabel()
    detour := code.enc.NewLabel()

    frame.DependencyTest(mut code, index, masm_x64.Gpr.Rax, slow)
    code.enc.Bind(homes)
    frame.LoadHeliosDefaultHomes(mut code)

    rax := masm_x64.Gpr.Rax
    rbx := masm_x64.Gpr.Rbx
    rdx := masm_x64.Gpr.Rdx
    rbp := masm_x64.Gpr.Rbp
    r8 := masm_x64.Gpr.R8
    r15 := masm_x64.Gpr.R15
    w := masm_x64.Width.W64

    // Load arg 0 (x) from the caller's args-only Lumen frame into rdx.
    code.enc.MovRM(w, rdx, masm_x64.Mem.Plus(rbx, Trunc[i32](layout.LumenArgs)))
    // Separate retained guard: x === 17 (blinded constant compare).
    guard_masked := code.enc.Const64(word.BoxInt32(DeoptGuardTarget) ^ guard_mask)
    guard_key := code.enc.Const64(guard_mask)
    code.enc.MovRM(w, rax, masm_x64.Mem.Rip(guard_masked))
    code.enc.AluRM(masm_x64.AluOp.Xor, w, rax, masm_x64.Mem.Rip(guard_key))
    code.enc.AluRR(masm_x64.AluOp.Cmp, w, rdx, rax)
    code.enc.JccRelax(masm_x64.Cond.Ne, deopt_exit)

    // Guard-pass fast path: return blinded 36.
    masm.EmitBlindedHeliosFold(mut code.enc, word.BoxInt32(DeoptFoldResult), ret_mask)
    code.enc.JmpRelax(frame.Exit())

    // Guard-fail forced deopt path: save GPRs and XMMs into ExitSaveArea, admit/reconstruct/collect via Exit,
    // then resume Ray at the exact post-guard PC via ResumeBaseline.
    code.enc.Bind(deopt_exit)
    for k, gpr in helios.ExitSavedGprs {
        code.enc.MovMR(w, masm_x64.Mem.Plus(rbp, Trunc[i32](DeoptSaveOffset + layout.FrameWordBytes * k)), DeoptMasmGpr(gpr))
    }
    for x in 0..helios.ExitSaveXmmCount {
        code.enc.SseStore(masm_x64.VecMove.Movsd,
            masm_x64.Mem.Plus(rbp, Trunc[i32](DeoptSaveOffset + helios.ExitSaveGprCount * layout.FrameWordBytes + layout.FrameWordBytes * x)),
            DeoptMasmXmm(x))
    }
    code.enc.Lea(w, rdx, masm_x64.Mem.Plus(rbp, Trunc[i32](DeoptSaveOffset)))
    code.enc.MovRI(masm_x64.Width.W32, r8, 0)
    exit_ret := frame.CallShim(mut code, masm.ShimId.Exit, none)
    code.enc.TestRR(w, rax, rax)
    code.enc.JccRelax(masm_x64.Cond.Ne, frame.Exit())
    resume_ret := frame.CallShim(mut code, masm.ShimId.ResumeBaseline, some(resume_done))
    code.enc.Bind(resume_done)
    code.enc.StepM(masm_x64.StepOp.Inc, masm_x64.Width.W32, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxJsDepth)))
    code.enc.JmpRelax(frame.Exit())

    code.enc.Bind(slow)
    code.enc.AluMSite(masm_x64.RelocKind.Imm32CodeObject, masm_x64.AluOp.Cmp, masm_x64.Width.W8, rax, Trunc[i32](index), i32(protector.DepUnvalidated))
    code.enc.JccRelax(masm_x64.Cond.Ne, detour)

    frame.LoadHeliosDefaultHomes(mut code)
    validate_ret := frame.CallShim(mut code, masm.ShimId.Validate, none)
    frame.SentinelTest(mut code, frame.Exit())
    frame.DependencyTest(mut code, index, rax, detour)
    code.enc.JmpRelax(homes)

    code.enc.Bind(detour)
    detour_jump := frame.DetourEnterRay(mut code)

    ends := try frame.FinishHeliosDefaultWithUnwind(mut code)
    validate_off := code.enc.LabelOffset(validate_ret) else { fail layout.CompileError.Verify() }
    exit_off := code.enc.LabelOffset(exit_ret) else { fail layout.CompileError.Verify() }
    resume_off := code.enc.LabelOffset(resume_ret) else { fail layout.CompileError.Verify() }
    detour_off := code.enc.LabelOffset(detour_jump) else { fail layout.CompileError.Verify() }
    slow_off := code.enc.LabelOffset(slow) else { fail layout.CompileError.Verify() }

    no_spills: [0]helios_ir.MachMapSlot = []
    var smap := try helios_x64.SmapBuild.New(a)
    for pc in [validate_off, ends.returns[0], ends.returns[1], ends.returns[2]] {
        try smap.Add(a, Trunc[u32](pc), no_spills[..])
    }
    map_words := try smap.Finish(a)
    if map_words.Len() != FirstHeliosMapWords {
        fail layout.CompileError.Verify()
    }
    var maps: [FirstHeliosMapWords]u32 = [0; FirstHeliosMapWords]
    (mut maps[..]).CopyFrom(map_words)
    native := FirstHeliosDeoptNative(
        code: code,
        frame: frame.Win64Unwind(),
        slow: slow_off,
        validate_return: validate_off,
        exit_return: exit_off,
        resume_return: resume_off,
        detour_jump: detour_off,
        cold_returns: ends.returns,
        cold_unwind: ends.cold,
        maps: maps,
    )
    if masm.HasScriptConstant(native.Storage(), word.BoxInt32(DeoptFoldResult), masm.Width.W64) ||
        masm.HasScriptConstant(native.Storage(), word.BoxInt32(DeoptGuardTarget), masm.Width.W64) {
        fail layout.CompileError.Verify()
    }
    return native
}

FirstHeliosDeoptRelocatedMatches(bytes: []u8, native: &FirstHeliosDeoptNative, helios_start: u64,
    stubs: u64, ray_start: u64, index: u32): bool {
    relocs := native.Relocs()
    expected := [
        (kind: masm_x64.RelocKind.Imm32CodeObject, arg: index, end: native.frame.descriptor),
        (kind: masm_x64.RelocKind.Imm32CodeObject, arg: index, end: 0),
        (kind: masm_x64.RelocKind.ShimSlot, arg: masm.ShimId.Exit.Slot(), end: native.exit_return),
        (kind: masm_x64.RelocKind.ShimSlot, arg: masm.ShimId.ResumeBaseline.Slot(), end: native.resume_return),
        (kind: masm_x64.RelocKind.Imm32CodeObject, arg: index, end: native.slow + 6),
        (kind: masm_x64.RelocKind.ShimSlot, arg: masm.ShimId.Validate.Slot(), end: native.validate_return),
        (kind: masm_x64.RelocKind.Imm32CodeObject, arg: index, end: 0),
        (kind: masm_x64.RelocKind.SharedStub, arg: masm.SharedStubId.EnterRay.Id(), end: native.detour_jump + 5),
        (kind: masm_x64.RelocKind.ShimSlot, arg: masm.ShimId.Interrupt.Slot(), end: native.cold_returns[0]),
        (kind: masm_x64.RelocKind.ShimSlot, arg: masm.ShimId.StackRangeError.Slot(), end: native.cold_returns[1]),
        (kind: masm_x64.RelocKind.SharedStub, arg: masm.SharedStubId.EnterRay.Id(), end: native.cold_unwind.depth_start),
        (kind: masm_x64.RelocKind.ShimSlot, arg: masm.ShimId.DepthRangeError.Slot(), end: native.cold_returns[2]),
    ]
    if relocs.Len() != expected.Len() || !FirstHeliosDescriptorMatches(bytes, native.frame.descriptor, index) {
        return false
    }
    var prev_end := 0
    for i, r in relocs {
        site := expected[i]
        at := int(r.at)
        field_end := at + 4
        if r.kind != site.kind || r.arg != site.arg || r.aux != 0 || at < prev_end || field_end > bytes.Len() ||
            (site.end != 0 && field_end != site.end) {
            return false
        }
        prev_end = field_end
        field := InstReadU32(bytes[at..])
        if r.kind == masm_x64.RelocKind.Imm32CodeObject {
            if i != 0 && field != index {
                return false
            }
        } else {
            if !r.kind.IsRel32() {
                return false
            }
            if r.kind == masm_x64.RelocKind.ShimSlot && (at < 2 || bytes[at - 2] != 0xFF || bytes[at - 1] != 0x15) {
                return false
            }
            if r.kind == masm_x64.RelocKind.SharedStub && (at < 1 || bytes[at - 1] != 0xE9) {
                return false
            }
            target := if r.kind == masm_x64.RelocKind.ShimSlot { stubs +% u64(r.arg) * 8 } else { ray_start }
            pc := helios_start +% u64(r.at) +% 4
            if pc +% Trunc[u64](Trunc[i32](field)) != target {
                return false
            }
        }
    }
    return true
}

linear view struct FirstHeliosDeoptBundle {
    owner: &ActiveHeliosRealmDep
    function: u32
    image: trusted.ImageRef
    ray_slot: trusted.PreparedCodeObjectReservation
    entry_slot: trusted.PreparedCodeObjectReservation
    adapters: FirstAdapterStubs
    native: FirstHeliosDeoptNative
}

PrepareFirstHeliosDeoptExitPlan(a: &Arena, scratch: &Arena, table: &trusted.CodeTable,
    function: u32, image: trusted.ImageRef, bytes: []u8, entry: &trusted.CodeTableEntry): layout.CompileError!FirstHeliosDeoptExitPlan from a {
    rec := lumen.ReadImage(scratch, bytes) else {
        fail layout.CompileError.Verify()
    }
    shape := InspectFirstHeliosDeoptFn(&rec, entry) else {
        fail layout.CompileError(kind: layout.CompileErrorKind.Unsupported)
    }
    return try StageFirstHeliosDeoptExitPlan(a, scratch, table, function, image, &shape)
}

StageFirstHeliosDeoptBundle(a: &Arena, scratch: &Arena,
    owner: &ActiveHeliosRealmDep): layout.CompileError!FirstHeliosDeoptBundle from a, owner {
    if !owner.IsCurrent() || !owner.target.IsUnvalidated() {
        fail layout.CompileError.Verify()
    }
    (function, entry, image) := owner.target.Input().ReadInput() else {
        fail layout.CompileError.Verify()
    }
    rec := lumen.ReadImage(scratch, image.Bytes()) else {
        fail layout.CompileError.Verify()
    }
    _ = InspectFirstHeliosDeoptFn(&rec, &entry) else {
        fail layout.CompileError(kind: layout.CompileErrorKind.Unsupported)
    }
    native := try StageFirstHeliosDeoptNative(a, owner.target.Input().Reservation().Index(), owner.seed)
    adapters := try StageFirstAdapterStubs(a)
    ray_slot := owner.target.ReserveAuxSlot(trusted.CodeKindSharedStubs) else {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    entry_slot := owner.target.ReserveAuxSlot(trusted.CodeKindEntryStub) else {
        _ = owner.target.CancelAuxSlot(&ray_slot)
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    return FirstHeliosDeoptBundle(
        owner: owner,
        function: function,
        image: image.Ref(),
        ray_slot: ray_slot,
        entry_slot: entry_slot,
        adapters: adapters,
        native: native,
    )
}

FirstHeliosDeoptBundle.StillLive(&self): bool {
    if !self.owner.IsCurrent() || !self.owner.target.IsUnvalidated() {
        return false
    }
    input := self.owner.target.Input().ReadInput() else { return false }
    return input.function == self.function && input.image.Ref().Addr() == self.image.Addr()
}

FirstHeliosDeoptBundle.Cancel(self): bool {
    FirstHeliosDeoptBundle(owner, function: _, image: _, ray_slot, entry_slot, adapters: _, native: _) := self
    entry := owner.target.CancelAuxSlot(&entry_slot)
    ray := owner.target.CancelAuxSlot(&ray_slot)
    return entry && ray
}

struct FirstHeliosDeoptRelocatedInfo {
    bytes_len: int
    storage_len: int
    maps: [FirstHeliosMapWords]u32
    validate_return: u64
    exit_return: u64
    resume_return: u64
    stack_bytes: u64
}

RelocateFirstHeliosDeoptBundle(bundle: &FirstHeliosDeoptBundle, region: u64, base: u64,
    staging: mut []u8): layout.CompileError!FirstHeliosDeoptRelocatedInfo {
    native := &bundle.native
    bytes := native.Bytes()
    storage := native.Storage()
    bytes_len := bytes.Len()
    storage_len := storage.Len()
    page := Cast[int](vm.PageBytes)
    prefix := FirstUnwindPrefixBytes
    if native.frame.stack_bytes != DeoptFrameSize ||
        native.exit_return <= 0 || native.resume_return <= native.exit_return ||
        native.validate_return <= native.resume_return || native.detour_jump <= native.validate_return ||
        native.detour_jump + 5 > native.cold_unwind.limit_start ||
        native.cold_unwind.depth_leave + 6 != bytes_len || storage_len <= bytes_len || storage_len > page - prefix {
        fail layout.CompileError.Verify()
    }
    smaps := stack.StackMaps.Of(native.maps[..])
    if smaps.Count() != 4 {
        fail layout.CompileError.Verify()
    }
    safepoints := [native.validate_return, native.cold_returns[0], native.cold_returns[1], native.cold_returns[2]]
    for sp in safepoints {
        if sp <= 0 || sp >= bytes_len {
            fail layout.CompileError.Verify()
        }
        smap := smaps.Lookup(Trunc[u32](sp)) else { fail layout.CompileError.Verify() }
        if smap.Len() != 1 || !smap.Slot(0).tagged || smap.Slot(0).rbp_offset != i64(layout.HeliosClosure) {
            fail layout.CompileError.Verify()
        }
    }

    adp := &bundle.adapters
    a_img := &adp.image
    offsets := a_img.stubs
    if region == 0 || region > 0xFFFF_FFFF_FFFF_FFFF - Trunc[u64](vm.CodeRegionBytes) ||
        base < region || base - region < Trunc[u64](vm.CodeChunkBytes) ||
        base - region > Trunc[u64](vm.CodeRegionBytes - vm.CodeChunkBytes) ||
        (base - region) % Trunc[u64](vm.CodeChunkBytes) != 0 || base > 0xFFFF_FFFF_FFFF_FFFF - Trunc[u64](3 * page) ||
        staging.Len() != 3 * page ||
        adp.ray.end <= 0 || adp.ray.end > page - prefix - FirstUnwindRowsBytes || adp.ray.end > adp.entry_start ||
        adp.entry_start >= adp.entry_end || adp.entry_end != a_img.code.Len() ||
        adp.entry_end - adp.entry_start > page - prefix ||
        adp.entry.call_return <= 0 || adp.entry.call_return >= adp.entry_end - adp.entry_start ||
        a_img.relocs.Len() < 5 ||
        offsets.Len() != 3 || offsets[masm.SharedStubId.EnterRay.Id()] != 0 ||
        int(offsets[masm.SharedStubId.EnterNative.Id()]) != adp.ray.end || int(offsets[SharedEntryStubId]) != adp.entry_start {
        fail layout.CompileError.Verify()
    }
    if !AdpVerifyRay(a_img.code, a_img.relocs, &adp.ray) {
        fail layout.CompileError.Verify()
    }
    for r in a_img.relocs[5..] {
        at := int(r.at)
        if at < adp.ray.end || at + r.kind.Width() > adp.entry_start {
            fail layout.CompileError.Verify()
        }
    }

    ray_start := base +% Trunc[u64](prefix)
    entry_start := base +% Trunc[u64](page + prefix)
    helios_start := base +% Trunc[u64](2 * page + prefix)
    reach := masm_x64.Reach(chunk: base, chunk_len: Trunc[u64](vm.CodeChunkBytes), far: false)
    stubs := region +% Trunc[u64](InstallShimTableOffset)

    helios_index := bundle.owner.target.Input().Reservation().Index()
    relocs := native.Relocs()
    var targets: [12]u64 = [0; 12]
    if relocs.Len() != targets.Len() {
        fail layout.CompileError.Verify()
    }
    for i, r in relocs {
        targets[i] = match r.kind {
            .Imm32CodeObject { u64(helios_index) }
            .ShimSlot { stubs +% 8 * u64(r.arg) }
            .SharedStub { ray_start }
            _ { fail layout.CompileError.Verify() }
        }
    }

    var ray_targets: [5]u64 = [0; 5]
    ray_targets[0] = u64(bundle.ray_slot.Index())
    for i in 1..ray_targets.Len() {
        ray_targets[i] = stubs +% 8 * u64(a_img.relocs[i].arg)
    }
    for i in 0..staging.Len() {
        staging[i] = InstPad
    }
    helios_dst := mut staging[2 * page + prefix..2 * page + prefix + storage_len]
    helios_dst.CopyFrom(storage)
    try masm_x64.Relocate(helios_dst, helios_start, relocs, targets[..], &reach)
    if !FirstHeliosDeoptRelocatedMatches(helios_dst[..bytes_len], native, helios_start, stubs, ray_start, helios_index) {
        fail layout.CompileError.Verify()
    }

    ray_bytes := mut staging[prefix..prefix + adp.ray.end]
    ray_bytes.CopyFrom(a_img.code[..adp.ray.end])
    try masm_x64.Relocate(ray_bytes, ray_start, a_img.relocs[..5], ray_targets[..], &reach)
    ray_desc := masm.Descriptor(layout.FrameKindStub, bundle.ray_slot.Index()) else { fail layout.CompileError.Verify() }
    if InstReadU32(ray_bytes[int(a_img.relocs[0].at)..]) != ray_desc ||
        !FirstGlintRelocated(ray_bytes[..], ray_start, a_img.relocs[..5], ray_targets[..]) {
        fail layout.CompileError.Verify()
    }
    (mut staging[page + prefix..page + prefix + adp.entry_end - adp.entry_start]).CopyFrom(a_img.code[adp.entry_start..adp.entry_end])

    region_len := Trunc[u32](vm.CodeRegionBytes)
    (frame: helios_unwind, row: helios_cold) := FirstUnwindChainedFrame(region_len, Trunc[u32](helios_start -% region),
        bytes_len, native.frame, native.cold_unwind) else { fail layout.CompileError.Verify() }
    (frame: ray_unwind, row: ray_cold) := FirstUnwindChainedFrame(region_len, Trunc[u32](ray_start -% region),
        adp.ray.end, adp.ray.primary, adp.ray.cold) else { fail layout.CompileError.Verify() }
    entry_unwind := FirstUnwindEntry(region_len, Trunc[u32](entry_start -% region),
        adp.entry_end - adp.entry_start, adp.entry) else { fail layout.CompileError.Verify() }
    (mut staging[..prefix]).CopyFrom(ray_unwind.prefix[..])
    (mut staging[page..page + prefix]).CopyFrom(entry_unwind.prefix[..])
    (mut staging[2 * page..2 * page + prefix]).CopyFrom(helios_unwind.prefix[..])
    // Scan the entire sealed Helios page to ensure both script constants are blinded.
    page2 := staging[2 * page..3 * page]
    if masm.HasScriptConstant(page2, word.BoxInt32(DeoptFoldResult), masm.Width.W64) ||
        masm.HasScriptConstant(page2, word.BoxInt32(DeoptGuardTarget), masm.Width.W64) {
        fail layout.CompileError.Verify()
    }
    rows := mut staging[page - FirstUnwindRowsBytes..page]
    n := UnwRuntimeFunctionBytes
    (mut rows[..n]).CopyFrom(ray_unwind.prefix[..n])
    (mut rows[n..2 * n]).CopyFrom(ray_cold[..])
    (mut rows[2 * n..3 * n]).CopyFrom(entry_unwind.prefix[..n])
    (mut rows[3 * n..4 * n]).CopyFrom(helios_unwind.prefix[..n])
    (mut rows[4 * n..]).CopyFrom(helios_cold[..])

    return FirstHeliosDeoptRelocatedInfo(
        bytes_len: bytes_len,
        storage_len: storage_len,
        maps: native.maps,
        validate_return: helios_start +% Trunc[u64](native.validate_return),
        exit_return: helios_start +% Trunc[u64](native.exit_return),
        resume_return: helios_start +% Trunc[u64](native.resume_return),
        stack_bytes: Trunc[u64](native.frame.stack_bytes),
    )
}

linear view struct FirstHeliosDeoptPlacement {
    cluster: mut ClusterCode
    installer: &CodeInstaller
    bundle: FirstHeliosDeoptBundle
    ray: vm.FreshCodeWrite
    entry: vm.FreshCodeWrite
    helios: vm.FreshCodeWrite
    info: FirstHeliosDeoptRelocatedInfo
}

FirstHeliosDeoptPlacement.Ranges(&self): [3]vm.CodeRange {
    (chunk: _, start: ray_start, end: ray_end) := self.ray.Extent()
    (chunk: _, start: entry_start, end: entry_end) := self.entry.Extent()
    (chunk: _, start: helios_start, end: _) := self.helios.Extent()
    owner := self.cluster.cluster_id
    ray := vm.CodeRange(start: ray_start, end: ray_end, code_index: self.bundle.ray_slot.Index(), cluster_id: owner)
    entry := vm.CodeRange(start: entry_start, end: entry_end, code_index: self.bundle.entry_slot.Index(), cluster_id: owner)
    helios := vm.CodeRange(start: helios_start, end: helios_start +% Trunc[u64](self.info.bytes_len),
        code_index: self.bundle.owner.target.Input().Reservation().Index(), cluster_id: owner)
    return [ray, entry, helios]
}

ClusterCode.PlaceFirstHeliosDeoptBundle(mut self, inst: &CodeInstaller,
    bundle: FirstHeliosDeoptBundle): layout.CompileError!FirstHeliosDeoptPlacement from self, inst, bundle {
    if self.st.batch.open || self.st.stubs.granules != 0 || self.st.records.Len() != 0 || inst.region_hook.IsSome() ||
        !inst.HasFirstHeliosDeoptShims() || !bundle.StillLive() {
        fail layout.CompileError.Verify()
    }
    self.st.chunks.Reserve(self.a, 1) else { fail layout.CompileError.Internal() }
    (writes, info) := try self.WriteFirstHeliosDeoptBundle(inst, &bundle)
    kinds := [trusted.CodeKindSharedStubs, trusted.CodeKindEntryStub, trusted.CodeKindHeliosFn]
    indexes := [bundle.ray_slot.Index(), bundle.entry_slot.Index(), bundle.owner.target.Input().Reservation().Index()]
    lengths := [
        Trunc[u32](bundle.adapters.ray.end),
        Trunc[u32](bundle.adapters.entry_end - bundle.adapters.entry_start),
        Trunc[u32](info.bytes_len),
    ]
    onerr self.st.records.Clear()
    for i in 0..3 {
        (chunk, start, end: _) := writes[i].Extent()
        entry_return := if kinds[i] == trusted.CodeKindEntryStub { Trunc[u32](bundle.adapters.entry.call_return) } else { u32(0) }
        self.st.records.Push(self.a, CodeObjectRecord(kind: kinds[i], code_index: indexes[i], chunk: chunk,
            offset: Trunc[u32](start - chunk.Base()), length: lengths[i], entry_return: entry_return)) else {
            fail layout.CompileError.Internal()
        }
    }
    return FirstHeliosDeoptPlacement(
        cluster: mut *self,
        installer: inst,
        bundle: bundle,
        ray: writes[0],
        entry: writes[1],
        helios: writes[2],
        info: info,
    )
}

ClusterCode.WriteFirstHeliosDeoptBundle(mut self, inst: &CodeInstaller,
    bundle: &FirstHeliosDeoptBundle): layout.CompileError!(writes: [3]vm.FreshCodeWrite, info: FirstHeliosDeoptRelocatedInfo) {
    chunk := try self.TakeFreshBundleChunk(inst)
    page := Cast[int](vm.PageBytes)
    region := chunk.RegionChunk().Base()
    info := try RelocateFirstHeliosDeoptBundle(bundle, region, chunk.Base(), mut self.st.batch.staging[..3 * page])

    var g := inst.space.Lock()
    defer g.Unlock()
    if !g.FreshPages() || !self.OwnsChunks(&g) || !g.OwnsChunk(chunk) || g.FreshFloor(chunk) != 0 {
        fail layout.CompileError.Internal()
    }
    staging := self.st.batch.staging[..3 * page]
    prefix := FirstUnwindPrefixBytes
    adp := &bundle.adapters
    ray := g.WriteFreshCode(chunk, 0, staging[..page], prefix, adp.ray.end) else err { fail InstSpaceError(err) }
    entry := g.WriteFreshCode(chunk, page, staging[page..2 * page], prefix, adp.entry_end - adp.entry_start) else err { fail InstSpaceError(err) }
    helios := g.WriteFreshCode(chunk, 2 * page, staging[2 * page..], prefix, info.storage_len) else err { fail InstSpaceError(err) }
    return (writes: [ray, entry, helios], info: info)
}

FirstHeliosDeoptPlacement.Cancel(self): bool {
    FirstHeliosDeoptPlacement(cluster, installer: _, bundle, ray: _, entry: _, helios: _, info: _) := self
    cluster.st.records.Clear()
    return bundle.Cancel()
}

FirstHeliosDeoptPlacement.Publish(&self, a: &Arena): layout.CompileError!(code: trusted.FirstHeliosCode, unwind_chunk: vm.Chunk, cell: realm.PreparedNoDebugCell) from a {
    if !self.bundle.StillLive() {
        fail layout.CompileError.Verify()
    }
    ranges := self.Ranges()
    if self.cluster.Records().Len() != 3 {
        fail layout.CompileError.Verify()
    }
    kinds := [trusted.CodeKindSharedStubs, trusted.CodeKindEntryStub, trusted.CodeKindHeliosFn]
    for i in 0..3 {
        if self.cluster.RetainedCodeRecord(i, kinds[i], ranges[i].code_index, ranges[i].start, ranges[i].end).IsNone() {
            fail layout.CompileError.Verify()
        }
    }
    entry_record := self.cluster.RetainedCodeRecord(1, trusted.CodeKindEntryStub, ranges[1].code_index, ranges[1].start, ranges[1].end) else {
        fail layout.CompileError.Verify()
    }
    b := &self.bundle
    if !entry_record.MatchesEntryReturn(ranges[1].start +% Trunc[u64](b.adapters.entry.call_return)) {
        fail layout.CompileError.Verify()
    }
    var cell := realm.AllocInstalledNoDebugCell(a) else { fail layout.CompileError(kind: layout.CompileErrorKind.Limit) }
    onerr cell.Release()
    w := b.owner.target.LockFirstHelios()
    defer w.Unlock()
    var m := self.installer.map.Lock()
    defer m.Unlock()
    t := m.Mut()
    if t.n != 0 || !t.Ensure(3) {
        fail layout.CompileError.CodeSpace()
    }
    var g := self.installer.space.Lock()
    defer g.Unlock()
    (chunk, start: _, end: _) := self.ray.Extent()
    page := Cast[int](vm.PageBytes)
    writes := [self.ray, self.entry, self.helios]
    if !self.cluster.OwnsChunks(&g) || !g.OwnsChunk(chunk) || g.FreshFloor(chunk) < 3 * page {
        fail layout.CompileError.Verify()
    }
    for i in 0..writes.Len() {
        (chunk: object_chunk, start, end) := writes[i].Extent()
        page_start := chunk.Base() + Trunc[u64](i * page)
        page_end := page_start + Trunc[u64](if i == 0 { page - FirstUnwindRowsBytes } else { page })
        if object_chunk.Base() != chunk.Base() || start != page_start + Trunc[u64](FirstUnwindPrefixBytes) || end > page_end {
            fail layout.CompileError.Verify()
        }
        if i == 2 && (self.info.bytes_len <= 0 || Trunc[u64](self.info.bytes_len) >= end - start ||
            self.info.stack_bytes != Trunc[u64](DeoptFrameSize) ||
            self.info.validate_return <= start || self.info.validate_return >= start + Trunc[u64](self.info.bytes_len) ||
            self.info.exit_return <= start || self.info.exit_return >= start + Trunc[u64](self.info.bytes_len) ||
            self.info.resume_return <= start || self.info.resume_return >= start + Trunc[u64](self.info.bytes_len)) {
            fail layout.CompileError.Verify()
        }
    }
    if Target.os != Os.Windows {
        fail layout.CompileError(kind: layout.CompileErrorKind.Unsupported)
    }
    rows_off := page - FirstUnwindRowsBytes
    reservations := [&b.ray_slot, &b.entry_slot, b.owner.target.Input().Reservation()]
    t.Merge(ranges[..])
    onerr t.Unmerge(ranges[..])
    snap := vm.CodeMapSnapshot.Of(t.All()) else { fail layout.CompileError.Internal() }
    g.RegisterUnwind(chunk, rows_off, FirstUnwindRowsBytes) else err {
        fail match err {
            vm.Unsupported { layout.CompileError(kind: layout.CompileErrorKind.Unsupported) }
            vm.RangeError | vm.Misaligned { layout.CompileError.Verify() }
            _ { layout.CompileError.Internal() }
        }
    }
    prepared := w.PrepareFreshHelios(mut g, &snap, &reservations, &writes, b.function, b.image, self.cluster.cluster_id) else err {
        _ = g.UnregisterUnwind(chunk)
        fail InstSpaceError(err)
    }
    return (code: prepared.Finish(), unwind_chunk: chunk, cell: cell)
}

view struct FirstHeliosDeoptPublished {
    code: trusted.FirstHeliosCode
    function: u32
    ranges: [3]vm.CodeRange
    entry_return: u64
    helios_maps: [FirstHeliosMapWords]u32
    ray_maps: [10]u32
    validate_return: u64
    exit_return: u64
    resume_return: u64
    stack_bytes: u64
    helios_storage_end: u64
    exit_plan: FirstHeliosDeoptExitPlan
}

linear view struct FirstHeliosDeoptInstalled {
    cluster: mut ClusterCode
    installer: &CodeInstaller
    helios_write: vm.FreshCodeWrite
    published: FirstHeliosDeoptPublished
    nodebug: realm.InstalledRealmNoDebug
    unwind_chunk: vm.Chunk
}

InstallFirstHeliosDeopt(a: &Arena, scratch: &Arena, cluster: mut ClusterCode,
    installer: &CodeInstaller, owner: ActiveHeliosRealmDep, exit_plan: FirstHeliosDeoptExitPlan,
    epoch: u64): (owner: ?FirstHeliosDeoptInstalled, refusal: ?layout.CompileErrorKind) from cluster, installer, a, exit_plan {
    input := owner.target.Input().ReadInput() else {
        _ = owner.Close(epoch)
        return (owner: none, refusal: some(layout.CompileErrorKind.Verify))
    }
    if exit_plan.fn_index != input.function || exit_plan.image.Addr() != input.image.Ref().Addr() {
        _ = owner.Close(epoch)
        return (owner: none, refusal: some(layout.CompileErrorKind.Verify))
    }
    bundle := StageFirstHeliosDeoptBundle(a, scratch, &owner) else err {
        _ = owner.Close(epoch)
        return (owner: none, refusal: some(err.kind))
    }
    placed := cluster.PlaceFirstHeliosDeoptBundle(installer, bundle) else err {
        _ = bundle.Cancel()
        _ = owner.Close(epoch)
        return (owner: none, refusal: some(err.kind))
    }
    ranges := placed.Ranges()
    (code, unwind_chunk, cell) := placed.Publish(a) else err {
        _ = placed.Cancel()
        _ = owner.Close(epoch)
        return (owner: none, refusal: some(err.kind))
    }
    FirstHeliosDeoptPlacement(cluster: _, installer: _, bundle: done, ray: _, entry: _, helios: helios_write, info) := placed
    FirstHeliosDeoptBundle(owner: _, function, image: _, ray_slot: _, entry_slot: _, adapters, native: _) := done
    entry_return_off := Trunc[u64](adapters.entry.call_return)
    ray_maps := adapters.ray_maps
    (chunk: _, start: _, end: helios_storage_end) := helios_write.Extent()
    nodebug := owner.IntoInstalled(cell)
    published := FirstHeliosDeoptPublished(
        code: code,
        function: function,
        ranges: ranges,
        entry_return: ranges[1].start +% entry_return_off,
        helios_maps: info.maps,
        ray_maps: ray_maps,
        validate_return: info.validate_return,
        exit_return: info.exit_return,
        resume_return: info.resume_return,
        stack_bytes: info.stack_bytes,
        helios_storage_end: helios_storage_end,
        exit_plan: exit_plan,
    )
    installed := FirstHeliosDeoptInstalled(
        cluster: mut *cluster,
        installer: installer,
        helios_write: helios_write,
        published: published,
        nodebug: nodebug,
        unwind_chunk: unwind_chunk,
    )
    kinds := [trusted.CodeKindSharedStubs, trusted.CodeKindEntryStub, trusted.CodeKindHeliosFn]
    for i in 0..3 {
        EtwEmitWithDefaultName(
            installer.etw_sink,
            installer.etw_ctx,
            EtwMethodEventKind.Load,
            ranges[i].start,
            Trunc[u32](ranges[i].end -% ranges[i].start),
            ranges[i].code_index,
            function,
            kinds[i],
            i == 2,
        )
    }
    return (owner: some(installed), refusal: none)
}

FirstHeliosDeoptInstalled.MatchesTable(&self, table: &trusted.CodeTable): bool {
    return self.published.code.Matches(table)
}

FirstHeliosDeoptInstalled.LockInstalledFrameLink(&self, env: &runtime.Env, table: &trusted.CodeTable, cx_addr: uint,
    expected_pc: u64, expected_dep: u8): ?FirstHeliosValidateLink from table {
    c := &*env.s.agent_cx
    current := &*env.realm
    if self.cluster.cluster_id != env.s.c.ClusterId() || c.agent_id == 0 || !env.pk.Pairs(c) ||
        cx_addr != raw.Addr(raw.Of(c)) || c.agent_id != current.AgentId() || !runtime.RealmMatches(c, current) ||
        c.cage_base != env.s.c.ObjBase() ||
        current.Id() != self.nodebug.RealmId() || current.RecordAddr() != self.nodebug.RealmRecord() {
        return none
    }
    if u64(c.exit_pc) != expected_pc {
        return none
    }
    helios_range := self.published.ranges[2]
    index := helios_range.code_index
    if index != self.nodebug.CodeIndex() {
        return none
    }
    record := self.cluster.RetainedCodeRecord(2, trusted.CodeKindHeliosFn, index, helios_range.start, helios_range.end) else {
        return none
    }
    if !self.helios_write.MatchesExtent(record.chunk, helios_range.start, self.published.helios_storage_end) {
        return none
    }
    var space := self.installer.Space().Lock()
    owns_write := space.OwnsFreshWrite(&self.helios_write)
    space.Unlock()
    if !owns_write {
        return none
    }
    guard := self.published.code.LockInstalled(table) else { return none }
    if !self.MatchesInstalledFrame(env, table, record, index, expected_dep) {
        guard.Unlock()
        return none
    }
    return some(FirstHeliosValidateLink(guard: guard, realm_record: self.nodebug.RealmRecord()))
}

FirstHeliosDeoptInstalled.LockInstalledValidateLink(&self, env: &runtime.Env, table: &trusted.CodeTable, cx_addr: uint): ?FirstHeliosValidateLink from table {
    return self.LockInstalledFrameLink(env, table, cx_addr, self.published.validate_return, protector.DepUnvalidated)
}

FirstHeliosDeoptInstalled.LockInstalledExitLink(&self, env: &runtime.Env, table: &trusted.CodeTable, cx_addr: uint): ?FirstHeliosValidateLink from table {
    return self.LockInstalledFrameLink(env, table, cx_addr, self.published.exit_return, protector.DepValid)
}

FirstHeliosDeoptInstalled.MatchesInstalledFrame(&self, env: &runtime.Env, table: &trusted.CodeTable,
    record: &CodeObjectRecord, index: u32, expected_dep: u8): bool {
    c := &*env.s.agent_cx
    range := vm.CodeMapLookup(u64(c.exit_pc)) else { return false }
    if range.cluster_id != self.cluster.cluster_id || range.code_index != index ||
        range.start != record.Start() || range.end != record.End() {
        return false
    }
    entry := table.GetFunction(self.published.function) else { return false }
    frame := stack.ReadDirectWin64Exit(c, &*env.vs, u64(raw.Addr(raw.Of(env))), Cast[u64](SizeOf[runtime.Env]()),
        self.published.function, entry.Arity(), entry.Regs(), true) else { return false }
    expected := (u64(layout.FrameKindHelios) << layout.DescriptorKindShift) | u64(index)
    if frame.descriptor != expected || frame.bytes_below_rbp < self.published.stack_bytes + u64(layout.FrameWordBytes) ||
        frame.route_pc != self.published.entry_return ||
        !self.cluster.MatchesRetainedEntryRoute(table, frame.route_pc, 1) {
        return false
    }
    verified := table.States().Verified(self.published.function) else { return false }
    if verified.Ref().Addr() != self.published.exit_plan.image.Addr() {
        return false
    }
    return (env.realm.ReadCommittedCodeDep(index) else { protector.DepInvalid }) == expected_dep
}

FirstHeliosDeoptInstalled.Validate(mut self, r: &realm.Realm, link: &FirstHeliosValidateLink): vm.Error!bool {
    if !self.published.code.AdmitsGuard(&link.guard) || link.realm_record != self.nodebug.RealmRecord() {
        fail vm.RangeError
    }
    return try self.nodebug.Validate(r, &link.guard)
}

FirstHeliosDeoptInstalled.Break(mut self, r: &realm.Realm, link: &FirstHeliosValidateLink, epoch: u64): bool {
    if !self.published.code.AdmitsGuard(&link.guard) || link.realm_record != self.nodebug.RealmRecord() {
        return false
    }
    return self.nodebug.Break(r, &link.guard, epoch)
}

FirstHeliosDeoptInstalled.Close(self, table: &trusted.CodeTable, r: &realm.Realm, epoch: u64, retain: fn(): never) {
    if self.nodebug.CodeIndex() != self.published.ranges[2].code_index ||
        !self.nodebug.MatchesRealm(r, self.published.ranges[2].code_index) {
        retain()
    }
    retirement := self.published.code.BeginRetirement(table) else { retain() }
    FirstHeliosDeoptInstalled(cluster: _, installer, helios_write: _, published, nodebug, unwind_chunk) := self
    if !nodebug.CloseWithRetirement(r, &retirement, epoch) {
        retain()
    }
    var g := installer.space.Lock()
    unregistered := g.UnregisterUnwind(unwind_chunk)
    g.Unlock()
    if !unregistered {
        retain()
    }
    retirement.Finish()
    kinds := [trusted.CodeKindSharedStubs, trusted.CodeKindEntryStub, trusted.CodeKindHeliosFn]
    for i in 0..3 {
        rg := published.ranges[i]
        EtwEmitWithDefaultName(
            installer.etw_sink,
            installer.etw_ctx,
            EtwMethodEventKind.Unload,
            rg.start,
            Trunc[u32](rg.end -% rg.start),
            rg.code_index,
            published.function,
            kinds[i],
            i == 2,
        )
    }
}
