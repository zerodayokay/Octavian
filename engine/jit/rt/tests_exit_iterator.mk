// Exercise side exits that land immediately after an iterator operation.
// Invalid records must fail before touching the original argument cells.

import glint
import helios
import helios_ir
import oct_base.hash
import oct_exec.runtime
import oct_front.lumen
import oct_front.spectrum.ops
import oct_heap.cx
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.closure
import oct_object.shape
import oct_object.string

test "lazy iterator exits unpack one traced pair and distinguish undefined from done" (sys: &System) {
    var checks := string.Checks.New()
    data: [0]u8 = []
    try string.RunOnHeap(sys.arena, &data, hash.Secret(k0: 17, k1: 23), CheckIteratorExits, mut checks)
    Assert(checks.AllHeld())
}

CheckIteratorExits(input: []u8, a: &Arena, s: mut string.StrHeap, h: &string.HeapEnv, ck: mut string.Checks): string.HeapError!void {
    var alloc := trusted.ClusterTrustedAlloc.New(h.pool, trusted.UnlimitedTrustedBytes)
    defer { _ = alloc.Release() }
    var ss := try shape.ShapeSpace.New(h.pool, &alloc, 4096, 64, cx.NoChecksHooks)
    defer { _ = ss.Release() }
    (table, cap) := try trusted.CodeTable.NewWithVerifyCap(32, 16)
    var ct := table
    defer {
        _ = ct.FreeImages(&alloc)
        ct.ReleaseWithVerifyCap(cap)
    }
    rec := glint.DrvVerifiedFunction(a, "function walk(xs) { for (let x of xs) return x }") else {
        ck.That(false)
        return
    }
    index := lumen.MakeFunction(mut ct, &alloc, a, &rec) else {
        ck.That(false)
        return
    }
    if !FirstGlintTestVerify(a, &ct, &cap, index) {
        ck.That(false)
        return
    }
    var vs := try stack.VmStack.New(65_536, 65_536)
    defer vs.Release()
    var ctx := cx.NewCx()
    fp := FirstHeliosMarkerBytes
    ctx.vm_base = Trunc[uint](vs.Base())
    ctx.js_depth = 1
    ctx.js_depth_limit = 2
    ctx.lumen_fp = fp
    ctx.vm_sp = fp + stack.LumenFrameBytes(rec.param_count, rec.reg_count, 1)
    ctx.vm_limit = vs.CommittedBytes()
    code_cell := stack.EncodeLumenCodeCell(index, true)
    var heap := runtime.HeapOf(s)
    // This fixture is unattached. The two references are distinct old cells.
    iter := word.EncodeObjectUnchecked(try closure.EmptyCaptureList(mut heap, 1))
    next := word.EncodeObjectUnchecked(try closure.EmptyCaptureList(mut heap, 1))
    pair := word.EncodeObjectUnchecked(try closure.NewCaptureList(mut heap, &[iter, next]))
    constants := [helios_ir.MachConst(rep: helios_ir.Rep.Word64, bits: 1)]
    slots := ExitTestAlloc(a, 0) else {
        ck.That(false)
        return
    }
    nregs := int(rec.param_count) + int(rec.reg_count)
    var pc: u32 = 0
    rax := helios.ExitSaveGprWord(u8(helios_ir.Gpr.Rax)) else {
        ck.That(false)
        return
    }
    var exercised := 0
    for int(pc) < rec.code.Len() {
        ins := lumen.DecodeInstruction(rec.code.Items(), pc) else {
            ck.That(false)
            return
        }
        pc += ins.len
        if ins.op != ops.Op.GetIterator && ins.op != ops.Op.IterNext { continue }
        dest := Trunc[u32](ins.operands[0].val)
        // One descriptor, one named register saved in RAX, no inlining.
        // All fields in this small function fit one-byte varints.
        if pc >= 128 || nregs >= 127 || int(dest) > nregs {
            ck.That(false)
            return
        }
        undef := u8(helios_ir.RecipeTag.Undefined)
        head := [u8(1), 0, 0, 0, 8, 0, 0, 0, helios.ExitFlagResult, helios.ExitNoKind, 0, 0, 1,
            u8(helios_ir.RecipeTag.Reg), u8(helios_ir.Gpr.Rax),
            0, Trunc[u8](pc), Trunc[u8](dest + 1), Trunc[u8](nregs),
            u8(helios_ir.RecipeTag.Slot), 5, u8(helios_ir.RecipeTag.Const), 0, undef, undef]
        bytes := try a.Slice[u8](head.Len() + nregs)
        bytes.Fill(undef)
        (mut bytes[..head.Len()]).CopyFrom(&head)
        exits := StageExitRecords(a, a, &ct, &[index], bytes[..], &constants, &slots) else {
            ck.That(false)
            return
        }
        for mode in 0..2 {
            vs.WriteFrameHeader(fp, stack.LumenFrameHeader(
                caller_vm_sp: 0, code_cell: code_cell, return_state: 0, argc: 1, caller_realm: 0,
            ))
            vs.WriteFrameCell(fp, stack.CellCallee, iter)
            vs.WriteFrameCell(fp, stack.CellNewTarget, word.Undefined)
            vs.WriteFrameCell(fp, stack.CellThis, word.Undefined)
            vs.WriteFrameCell(fp, stack.CellArgsBase, word.BoxInt32(7))
            var save: [helios.ExitSaveAreaBytes / 8]u64 = [0; helios.ExitSaveAreaBytes / 8]
            save[rax] = if ins.op == ops.Op.GetIterator {
                if mode == 0 { iter } else { pair }
            } else {
                if mode == 0 { word.Hole } else { word.Undefined }
            }
            spill: [0]u64 = []
            saved := ExitSavedWords(closure: iter, spill: &spill, save: &save)
            var remat := ExitRematBuf.New(a)
            result := exits.ReconstructExitFrameWithRemat(0, &saved, ExitFrameForm.ArgsOnly,
                mut ctx, mut vs, &ss, mut remat, s.Cells())
            if ins.op == ops.Op.GetIterator && mode == 0 {
                ck.That(result.IsNone() && vs.ReadFrameCell(fp, stack.CellCodeRecord) == code_cell &&
                    vs.ReadFrameCell(fp, stack.CellArgsBase) == word.BoxInt32(7))
            } else {
                exit := result else {
                    ck.That(false)
                    return
                }
                ck.That(exit.resume_pc == pc)
                if ins.op == ops.Op.GetIterator {
                    ck.That(vs.ReadReg(fp, dest) == iter && vs.ReadReg(fp, dest + 1) == next &&
                        vs.ReadReg(fp, dest + 2) == word.False)
                } else {
                    record := Trunc[u32](ins.operands[1].val)
                    ck.That(vs.ReadReg(fp, dest) == word.Undefined && vs.ReadReg(fp, record + 2) == word.BoxBool(mode == 0))
                }
            }
            exercised += 1
        }
    }
    ck.That(exercised == 4)
}
