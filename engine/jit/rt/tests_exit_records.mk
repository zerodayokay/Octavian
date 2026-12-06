// Why: Staged deoptimization metadata extraction needs tests verifying bytecode validation, inline frame resolution, and admission rejections.
// What: Unit tests for StageExitRecords and ExitRecords.AdmitExit.
// How: Builds synthetic Lumen and inline call streams, exercises NaN/tagged recipe validation, and verifies rejection of forged argc, closures, new.target, and stack bounds.

import glint
import helios
import helios_ir
import layout
import oct_front.lumen
import oct_front.spectrum.ops
import oct_heap.cx
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_platform.vm

const ExitTestGuard: int = 9
const ExitTestLedgerCode: int = 10
const ExitTestLedgerPc: int = 11
const ExitTestResumeCode: int = 15
const ExitTestResumePc: int = 16
const ExitTestRegisterCount: int = 18
const ExitTestClosureRecipe: int = 19
const ExitTestArgcRecipe: int = 21
const ExitTestXmm: int = 25
const ExitTestSpill: int = 27
const ExitTestConstantRecipe: int = 28
const ExitTestConstantIndex: int = 29

// One full descriptor with an explicit ledger site and a distinct resume offset.
// The constant at FsArgc is Word64; the last register uses constant 1 as a boxed bit.
const ExitTestStream: [30]u8 = [
    1, 0, 0, 0, 8, 0, 0, 0,
    4, u8(helios_ir.CheckKind.Int32), 0, 0, 0, 0, 1,
    0, 2, 0, 2,
    u8(helios_ir.RecipeTag.Slot), 5,
    u8(helios_ir.RecipeTag.Const), 0,
    u8(helios_ir.RecipeTag.Undefined),
    u8(helios_ir.RecipeTag.Xmm), 0,
    u8(helios_ir.RecipeTag.SlotI32), 7,
    u8(helios_ir.RecipeTag.Const), 1,
]

ExitTestAlloc(a: &Arena, slots: u32): layout.CompileError!helios_ir.MachAlloc from a {
    var f := helios_ir.MachFunc.New(a, helios_ir.Abi.Win64)
    try f.Finish(a)
    var build := try helios_ir.MachAllocBuild.New(a, &f)
    build.SetFrameSlots(slots)
    return try build.Finish(a)
}

ExitTestRecordRefused(a: &Arena, table: &trusted.CodeTable, index: u32,
    constants: []helios_ir.MachConst, slots: &helios_ir.MachAlloc): bool {
    return match StageExitRecords(a, a, table, [index][..], ExitTestStream[..], constants, slots) {
        ok(_) { false }
        err(e) { e.kind == layout.CompileErrorKind.Verify }
    }
}

ExitTestInlineStream(a: &Arena, caller: &lumen.CodeRecord): layout.CompileError![]u8 from a {
    code := caller.code.Items()
    var resume: u8 = 0
    var pending: u8 = 0
    var pc: u32 = 0
    for int(pc) < code.Len() {
        ins := lumen.DecodeInstruction(code, pc) else { fail layout.CompileError.Verify() }
        pc += ins.len
        if ins.op == ops.Op.Call || ins.op == ops.Op.CallUndefThis {
            if pc >= 128 || ins.operands[0].val <= 0 || ins.operands[0].val >= 127 {
                fail layout.CompileError.Verify()
            }
            resume = Trunc[u8](pc)
            pending = Trunc[u8](ins.operands[0].val + 1)
            break
        }
    }
    nregs := int(caller.param_count) + int(caller.reg_count)
    if resume == 0 || nregs >= 128 {
        fail layout.CompileError.Verify()
    }
    tag := helios_ir.RecipeTag.Undefined
    outer := [u8(1), 0, 0, 0, 8, 0, 0, 0, 0, helios.ExitNoKind, 0, 0, 2,
        0, resume, pending, Trunc[u8](nregs), u8(helios_ir.RecipeTag.Slot), 5, u8(helios_ir.RecipeTag.Const), 0, u8(tag), u8(tag)]
    inner := [u8(1), 0, 0, 2, u8(helios_ir.RecipeTag.Reg), 0, u8(helios_ir.RecipeTag.Const), 0, u8(tag), u8(tag), u8(tag), u8(tag)]
    var bytes := a.Slice[u8](outer.Len() + nregs + inner.Len()) else { fail ExitLimit() }
    (mut bytes[..outer.Len()]).CopyFrom(outer[..])
    for i in outer.Len()..outer.Len() + nregs {
        bytes[i] = u8(tag)
    }
    (mut bytes[outer.Len() + nregs..]).CopyFrom(inner[..])
    return bytes[..]
}

ExitTestInline(a: &Arena, table: &trusted.CodeTable, indices: []u32, caller: &lumen.CodeRecord,
    slots: &helios_ir.MachAlloc, saved: &ExitSavedWords, vs: mut stack.VmStack): layout.CompileError!bool {
    constants := [helios_ir.MachConst(rep: helios_ir.Rep.Word64, bits: 1)]
    bytes := try ExitTestInlineStream(a, caller)
    exit := try StageExitRecords(a, a, table, indices, bytes, constants[..], slots)
    var ctx := cx.NewCx()
    ctx.vm_base = Trunc[uint](vs.Base())
    ctx.js_depth = 1
    ctx.js_depth_limit = 2
    total := stack.LumenFrameBytes(caller.param_count, caller.reg_count, 1) + stack.LumenFrameBytes(1, 1, 1)
    ctx.vm_limit = total
    got := exit.AdmitExit(0, saved, ExitFrameForm.Fresh, &ctx, &*vs) else { return false }
    if !got.ledger.IsNone() || got.vm_sp != total || got.js_depth != 2 {
        return false
    }
    ctx.vm_sp = stack.VmStackCellBytes
    ctx.lumen_fp = ctx.vm_sp
    ctx.vm_limit = total + ctx.vm_sp
    if exit.AdmitExit(0, saved, ExitFrameForm.Fresh, &ctx, &*vs).IsSome() {
        return false
    }
    ctx.vm_sp = 0
    ctx.lumen_fp = 0
    ctx.vm_limit = total
    // Zero argc fits either frame but disagrees with the actual one-argument inline call.
    zero := [helios_ir.MachConst(rep: helios_ir.Rep.Word64, bits: 0)]
    wrong_argc := try StageExitRecords(a, a, table, indices, bytes, zero[..], slots)
    if wrong_argc.AdmitExit(0, saved, ExitFrameForm.Fresh, &ctx, &*vs).IsSome() {
        return false
    }
    var changed := a.Slice[u8](bytes.Len()) else { fail ExitLimit() }
    changed.CopyFrom(bytes)
    // The verifier has a real instruction at zero, but it is not a call continuation.
    changed[14] = 0
    wrong_pc := try StageExitRecords(a, a, table, indices, changed[..], constants[..], slots)
    if wrong_pc.AdmitExit(0, saved, ExitFrameForm.Fresh, &ctx, &*vs).IsSome() {
        return false
    }
    changed[14] = bytes[14]
    // Keep the new pending register in range and its placeholder Undefined, but name the wrong destination.
    changed[15] = if bytes[15] == 2 { 3 } else { 2 }
    wrong_reg := try StageExitRecords(a, a, table, indices, changed[..], constants[..], slots)
    if wrong_reg.AdmitExit(0, saved, ExitFrameForm.Fresh, &ctx, &*vs).IsSome() {
        return false
    }
    outer_len := 23 + int(caller.param_count) + int(caller.reg_count)
    // The inner call's new.target cannot be an object, even if the capture contains a valid one.
    inner_target := outer_len + 8
    var constructed := a.Slice[u8](bytes.Len() + 1) else { fail ExitLimit() }
    (mut constructed[..inner_target]).CopyFrom(bytes[..inner_target])
    constructed[inner_target] = u8(helios_ir.RecipeTag.Reg)
    constructed[inner_target + 1] = 0
    (mut constructed[inner_target + 2..]).CopyFrom(bytes[inner_target + 1..])
    bad_target := try StageExitRecords(a, a, table, indices, constructed[..], constants[..], slots)
    if bad_target.AdmitExit(0, saved, ExitFrameForm.Fresh, &ctx, &*vs).IsSome() {
        return false
    }
    // The same call site also supplies the pending destination of a one-frame lazy exit.
    var lazy := a.Slice[u8](outer_len + 1) else { fail ExitLimit() }
    (mut lazy[..13]).CopyFrom(bytes[..13])
    lazy[8] = helios.ExitFlagResult
    lazy[12] = 1
    lazy[13] = u8(helios_ir.RecipeTag.True)
    (mut lazy[14..]).CopyFrom(bytes[13..outer_len])
    lazy_exit := try StageExitRecords(a, a, table, indices, lazy[..], constants[..], slots)
    planned := lazy_exit.AdmitExit(0, saved, ExitFrameForm.Fresh, &ctx, &*vs) else { return false }
    if planned.vm_sp != stack.LumenFrameBytes(caller.param_count, caller.reg_count, 1) || planned.js_depth != 1 || !planned.ledger.IsNone() {
        return false
    }
    lazy[16] = changed[15]
    bad_lazy := try StageExitRecords(a, a, table, indices, lazy[..], constants[..], slots)
    if bad_lazy.AdmitExit(0, saved, ExitFrameForm.Fresh, &ctx, &*vs).IsSome() {
        return false
    }
    ctx.vm_limit = total - stack.VmStackCellBytes
    if exit.AdmitExit(0, saved, ExitFrameForm.Fresh, &ctx, &*vs).IsSome() {
        return false
    }
    ctx.vm_limit = total
    ctx.js_depth_limit = 1
    if exit.AdmitExit(0, saved, ExitFrameForm.Fresh, &ctx, &*vs).IsSome() || ctx.vm_sp != 0 || ctx.js_depth != 1 {
        return false
    }
    outer_fp := stack.NativeMarkerCells * stack.VmStackCellBytes
    child_fp := outer_fp + stack.LumenFrameBytes(caller.param_count, caller.reg_count, 1)
    ctx.lumen_fp = outer_fp
    ctx.vm_sp = child_fp
    ctx.vm_limit = outer_fp + total
    ctx.js_depth_limit = 2
    vs.WriteFrameHeader(outer_fp, stack.LumenFrameHeader(caller_vm_sp: 0, code_cell: stack.EncodeLumenCodeCell(indices[0], true),
        return_state: 19, argc: 1, caller_realm: 0))
    vs.WriteFrameCell(outer_fp, stack.CellCallee, saved.closure)
    vs.WriteFrameCell(outer_fp, stack.CellNewTarget, word.Undefined)
    got_frames := exit.ReconstructExitFrame(0, saved, ExitFrameForm.ArgsOnly, mut ctx, vs) else { return false }
    child := vs.ReadFrameHeader(child_fp)
    call := lumen.DecodeInstruction(caller.code.Items(), Trunc[u32](child.return_state)) else { return false }
    return (call.op == ops.Op.Call || call.op == ops.Op.CallUndefThis) &&
        got_frames.fp == child_fp && got_frames.resume_pc == 0 && got_frames.fn_index == indices[1] &&
        ctx.lumen_fp == child_fp && ctx.js_depth == 2 && ctx.vm_sp == outer_fp + total &&
        child.caller_vm_sp == outer_fp && child.code_cell == stack.EncodeLumenCodeCell(indices[1], false) &&
        child.argc == 1 && vs.ReadFrameCell(child_fp, stack.CellCallee) == saved.save[0] &&
        vs.ReadFrameCell(outer_fp, stack.CellCodeRecord) == stack.EncodeLumenCodeCell(indices[0], false) &&
        vs.ReadFrameCell(outer_fp, stack.CellReturnState) == 19
}

test "JR1a stages immutable verified exit records and checks the current CT4 frame before writes" (sys: &System) {
    a := sys.arena
    var res := vm.ReservationTable.New(a)
    defer res.Close()
    var space := try trusted.TrustedSpace.New(a, mut res, 41, 1024 * 1024)
    var pool := trusted.TrustedPool.New(mut space, &res)
    var alloc := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    (table, cap) := trusted.CodeTable.NewWithVerifyCap(32, 16).Must()
    var ct := table
    var vs := stack.VmStack.New(65_536, 65_536).Must()
    defer vs.Release()

    rec := glint.DrvVerifiedFunction(a, "function id(x) { return x }").Must()
    index := lumen.MakeFunction(mut ct, &alloc, a, &rec).Must()

    slots := ExitTestAlloc(a, 1).Must()
    var pool_entries := [
        helios_ir.MachConst(rep: helios_ir.Rep.Word64, bits: 1),
        helios_ir.MachConst(rep: helios_ir.Rep.Bit, bits: 1),
    ]
    Assert(ExitTestRecordRefused(a, &ct, index, pool_entries[..], &slots))
    Assert(FirstGlintTestVerify(a, &ct, &cap, index))
    Assert(ExitTestRecordRefused(a, &ct, index + ct.CommittedLen(), pool_entries[..], &slots))
    oversized := ExitTestAlloc(a, 0x1000_0000).Must()
    Assert(match StageExitRecords(a, a, &ct, [index][..], ExitTestStream[..], pool_entries[..], &oversized) {
        ok(_) { false }
        err(e) { e.kind == layout.CompileErrorKind.Limit }
    })

    var names := [index]
    var bytes := ExitTestStream
    scratch := Arena.New(sys.heap).Must()
    exits := StageExitRecords(a, &scratch, &ct, names[..], bytes[..], pool_entries[..], &slots).Must()
    scratch.Free()
    names[0] = index + ct.CommittedLen()
    bytes[0] = 0
    pool_entries[0].bits = 0

    var ctx := cx.NewCx()
    ctx.vm_base = Trunc[uint](vs.Base())
    ctx.vm_limit = vs.CommittedBytes()
    ctx.js_depth = 1
    ctx.js_depth_limit = 2
    ctx.vm_sp = stack.LumenFrameBytes(1, 1, 1)
    code_cell := stack.EncodeLumenCodeCell(index, true)
    vs.WriteFrameHeader(0, stack.LumenFrameHeader(caller_vm_sp: 0, code_cell: code_cell, return_state: 0, argc: 1, caller_realm: 0))
    vs.WriteFrameCell(0, stack.CellThis, word.False)

    var save: [helios.ExitSaveAreaBytes / 8]u64 = [0; helios.ExitSaveAreaBytes / 8]
    // Deliberately use an arithmetic NaN with a tag-like bit pattern in the XMM capture.
    save[helios.ExitSaveXmmWord(0).Must()] = 0xFFFB_0000_0000_0001
    // Staged reference encoding only. No fixture or admission code dereferences this word.
    closure := word.EncodeObject(1).Must()
    other_closure := word.EncodeObject(2).Must()
    vs.WriteFrameCell(0, stack.CellCallee, closure)
    vs.WriteFrameCell(0, stack.CellNewTarget, word.Undefined)
    save[0] = other_closure
    spill := [u64(42)]
    saved := ExitSavedWords(closure: closure, spill: spill[..], save: save[..])

    got := exits.AdmitExit(0, &saved, ExitFrameForm.ArgsOnly, &ctx, &vs).Must()
    Assert(got.vm_sp == ctx.vm_sp && got.js_depth == 1)
    ledger := got.ledger.Must()
    Assert(ledger.fn_index == index && ledger.offset == 0 && ledger.kind == helios_ir.CheckKind.Int32)
    Assert(vs.ReadFrameCell(0, stack.CellCodeRecord) == code_cell && vs.ReadFrameCell(0, stack.CellThis) == word.False)
    Assert(exits.AdmitExit(1, &saved, ExitFrameForm.ArgsOnly, &ctx, &vs).IsNone())
    vs.WriteFrameCell(0, stack.CellCallee, other_closure)
    Assert(exits.AdmitExit(0, &saved, ExitFrameForm.ArgsOnly, &ctx, &vs).IsNone())
    vs.WriteFrameCell(0, stack.CellCallee, closure)
    vs.WriteFrameCell(0, stack.CellNewTarget, word.False)
    Assert(exits.AdmitExit(0, &saved, ExitFrameForm.ArgsOnly, &ctx, &vs).IsNone())
    vs.WriteFrameCell(0, stack.CellNewTarget, other_closure)
    Assert(exits.AdmitExit(0, &saved, ExitFrameForm.ArgsOnly, &ctx, &vs).IsNone())
    vs.WriteFrameCell(0, stack.CellNewTarget, word.Undefined)
    Assert(exits.AdmitExit(0, &saved, ExitFrameForm.Full, &ctx, &vs).IsNone())
    ctx.vm_limit = ctx.vm_sp - stack.VmStackCellBytes
    Assert(exits.AdmitExit(0, &saved, ExitFrameForm.ArgsOnly, &ctx, &vs).IsNone())
    ctx.vm_limit = vs.CommittedBytes()
    // Positional Keep reads the caller's existing untagged count, including its reserved overflow cells.
    var keep_argc: [29]u8 = [0; 29]
    (mut keep_argc[..ExitTestArgcRecipe]).CopyFrom(ExitTestStream[..ExitTestArgcRecipe])
    keep_argc[ExitTestArgcRecipe] = u8(helios_ir.RecipeTag.Keep)
    (mut keep_argc[ExitTestArgcRecipe + 1..]).CopyFrom(ExitTestStream[ExitTestArgcRecipe + 2..])
    keep_count := StageExitRecords(a, a, &ct, [index][..], keep_argc[..], pool_entries[..], &slots).Must()
    vs.WriteFrameCell(0, stack.CellArgc, 2)
    Assert(keep_count.AdmitExit(0, &saved, ExitFrameForm.ArgsOnly, &ctx, &vs).IsNone())
    ctx.vm_sp = stack.LumenFrameBytes(1, 1, 2)
    Assert(keep_count.AdmitExit(0, &saved, ExitFrameForm.ArgsOnly, &ctx, &vs).Must().vm_sp == ctx.vm_sp)
    ctx.vm_sp = stack.LumenFrameBytes(1, 1, 1)
    vs.WriteFrameCell(0, stack.CellArgc, 1)
    empty_spill := ExitSavedWords(closure: closure, spill: spill[0..0], save: save[..])
    Assert(exits.AdmitExit(0, &empty_spill, ExitFrameForm.ArgsOnly, &ctx, &vs).IsNone())
    short_save := ExitSavedWords(closure: closure, spill: spill[..], save: save[1..])
    Assert(exits.AdmitExit(0, &short_save, ExitFrameForm.ArgsOnly, &ctx, &vs).IsNone())
    bad_closure := ExitSavedWords(closure: word.False, spill: spill[..], save: save[..])
    Assert(exits.AdmitExit(0, &bad_closure, ExitFrameForm.ArgsOnly, &ctx, &vs).IsNone())

    pool_entries[0].bits = 1
    malformed := [
        (at: ExitTestGuard, value: u8(helios_ir.CheckKindCount)),
        (at: ExitTestLedgerCode, value: u8(1)),
        (at: ExitTestLedgerPc, value: u8(1)),
        (at: ExitTestResumeCode, value: u8(1)),
        (at: ExitTestResumePc, value: u8(3)),
        (at: ExitTestRegisterCount, value: u8(1)),
        (at: ExitTestClosureRecipe, value: u8(helios_ir.RecipeTag.SlotI32)),
        (at: ExitTestArgcRecipe, value: u8(helios_ir.RecipeTag.Reg)),
        (at: ExitTestXmm, value: u8(15)),
        (at: ExitTestSpill, value: u8(9)),
        (at: ExitTestConstantIndex, value: u8(0)),
        (at: ExitTestConstantIndex, value: u8(2)),
    ]
    for change in malformed {
        var changed := ExitTestStream
        changed[change.at] = change.value
        r := StageExitRecords(a, a, &ct, [index][..], changed[..], pool_entries[..], &slots).Must()
        Assert(r.AdmitExit(0, &saved, ExitFrameForm.ArgsOnly, &ctx, &vs).IsNone())
    }
    for k in [
        helios_ir.MachConst(rep: helios_ir.Rep.Int32, bits: 1),
        helios_ir.MachConst(rep: helios_ir.Rep.Word64, bits: 0x1000_0000),
        helios_ir.MachConst(rep: helios_ir.Rep.Word64, bits: 0),
    ] {
        pool_entries[0] = k
        r := StageExitRecords(a, a, &ct, [index][..], ExitTestStream[..], pool_entries[..], &slots).Must()
        Assert(r.AdmitExit(0, &saved, ExitFrameForm.ArgsOnly, &ctx, &vs).IsNone())
    }
    pool_entries[0] = helios_ir.MachConst(rep: helios_ir.Rep.Word64, bits: 1)
    bytes = ExitTestStream
    bytes[ExitTestGuard] = u8(helios_ir.CheckKind.TierUp)
    tierup := StageExitRecords(a, a, &ct, [index][..], bytes[..], pool_entries[..], &slots).Must()
    Assert(tierup.AdmitExit(0, &saved, ExitFrameForm.ArgsOnly, &ctx, &vs).Must().ledger.IsNone())
    bytes[ExitTestConstantRecipe] = u8(helios_ir.RecipeTag.Arguments)
    materialize := StageExitRecords(a, a, &ct, [index][..], bytes[..ExitTestConstantIndex], pool_entries[..], &slots).Must()
    Assert(materialize.AdmitExit(0, &saved, ExitFrameForm.ArgsOnly, &ctx, &vs).IsNone())

    keep := u8(helios_ir.RecipeTag.Keep)
    in_place := [u8(1), 0, 0, 0, 8, 0, 0, 0, 0, helios.ExitNoKind, 0, 0, 1, 0, 2, 0, 2,
        keep, keep, keep, keep, keep, keep]
    kept := StageExitRecords(a, a, &ct, [index][..], in_place[..], pool_entries[..], &slots).Must()
    Assert(kept.AdmitExit(0, &saved, ExitFrameForm.ArgsOnly, &ctx, &vs).IsNone())
    vs.ClearFrameArgsOnly(0)
    kept_top := kept.AdmitExit(0, &saved, ExitFrameForm.Full, &ctx, &vs).Must()
    Assert(kept_top.vm_sp == ctx.vm_sp && kept_top.js_depth == 1 && kept_top.ledger.IsNone())
    vs.WriteFrameCell(0, stack.CellCodeRecord, code_cell)

    caller := glint.DrvVerifiedFunction(a, "function outer(x) { return x(x) }").Must()
    caller_index := lumen.MakeFunction(mut ct, &alloc, a, &caller).Must()
    Assert(FirstGlintTestVerify(a, &ct, &cap, caller_index))
    Assert(ExitTestInline(a, &ct, [caller_index, index][..], &caller, &slots, &saved, mut vs).Must())

    Assert(ct.FreeEntry(index))
    Assert(ExitTestRecordRefused(a, &ct, index, pool_entries[..], &slots))
    _ = ct.FreeImages(&alloc)
    ct.ReleaseWithVerifyCap(cap)
    Assert(alloc.Release().leaked_blocks == 0)
    pool.Close()
    Assert(space.Teardown(mut res) == 0)
}
