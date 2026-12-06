// Why: Forced Helios deoptimization must reconstruct a valid full Lumen VM frame from captured native state before any GC or Ray continuation.
// What: ExitReconstruction and ExitRecords.ReconstructExitFrame.
// How: Admits the exit first, shifts overflow arguments when expanding args-only frames, materializes register recipes and pending post-call values, and clears ArgsOnly last.

import helios_ir
import oct_heap.cx
import oct_heap.stack

/// Result of root-first args-only frame reconstruction before any GC or Ray continuation.
export struct ExitReconstruction {
    export fn_index: u32
    export resume_pc: u32
    export fp: u64
    export vm_sp: u64
    export js_depth: u32
    export ledger: ?ExitLedgerSite
}

/// Validates exit admission first, then completes the caller-pushed args-only Lumen frame
/// in place from the captured native words and clears the args-only bit last so all roots live
/// in the VM stack before any allocation or collection.
export ExitRecords.ReconstructExitFrame(&self, index: u32, saved: &ExitSavedWords,
    form: ExitFrameForm, c: mut cx.Cx, vs: mut stack.VmStack): ?ExitReconstruction {
    if form != ExitFrameForm.ArgsOnly && form != ExitFrameForm.Full {
        return none
    }
    adm := self.AdmitExit(index, saved, form, &*c, &*vs) else { return none }
    d := self.stream.Descriptor(int(index)) else { return none }
    var frames := self.stream.Frames(&d)
    var fp := c.lumen_fp
    var end := c.vm_sp
    var next_argc: u32 = 0
    var call_pc: u32 = 0
    var resume_pc: u32 = 0
    var fn_index: u32 = 0
    for i in 0..d.nframes {
        // AdmitExit checked every record, recipe and stack extent before the first write.
        f := frames.Next() else { return none }
        suspended := i + 1 < d.nframes
        (record: rec, inline_argc) := self.ExitRecord(f.code, f.offset, f.pending, suspended) else { return none }
        if i > 0 {
            parent := fp
            fp = end
            vs.WriteFrameHeader(fp, stack.LumenFrameHeader(caller_vm_sp: parent, code_cell: stack.EncodeLumenCodeCell(rec.fn_index, false),
                return_state: u64(call_pc), argc: u64(next_argc), caller_realm: u64(c.realm)))
            end += stack.LumenFrameBytes(rec.arity, rec.regs, u64(next_argc))
        }
        h := vs.ReadFrameHeader(fp)
        // Only shift overflow arguments when expanding an `ArgsOnly` frame; a `Full` OSR frame already has locals placed.
        if i == 0 && form == ExitFrameForm.ArgsOnly && rec.regs > 0 && h.argc > u64(rec.arity) {
            var arg := h.argc
            a_u64 := u64(rec.arity)
            r_u64 := u64(rec.regs)
            for arg > a_u64 {
                arg -= 1
                vs.WriteFrameCell(fp, stack.CellArgsBase +% r_u64 +% arg, vs.ReadFrameCell(fp, stack.CellArgsBase +% arg))
            }
        }
        total := helios_ir.FsRegs + int(f.nregs)
        for k in 0..total {
            r := frames.Recipe() else { return none }
            if k == helios_ir.FsArgc {
                _ = self.ExitArgc(saved, r, some(h.argc)) else { return none }
                continue
            }
            if form == ExitFrameForm.Full && r.tag == helios_ir.RecipeTag.Keep {
                continue
            }
            if k == helios_ir.FsCallee {
                v := self.ExitValue(saved, r) else { return none }
                vs.WriteFrameCell(fp, stack.CellCallee, v)
            } else if k == helios_ir.FsNewTarget {
                v := self.ExitValue(saved, r) else { return none }
                vs.WriteFrameCell(fp, stack.CellNewTarget, v)
            } else if k == helios_ir.FsThis {
                v := self.ExitValue(saved, r) else { return none }
                vs.WriteFrameCell(fp, stack.CellThis, v)
            } else {
                if k < helios_ir.FsRegs {
                    return none
                }
                v := self.ExitValue(saved, r) else { return none }
                vs.WriteFrameCell(fp, stack.CellArgsBase +% Trunc[u64](k - helios_ir.FsRegs), v)
            }
        }
        // Lazy post-call exit (`CT4.7`): store the call's returned value into its verified `pending` destination register.
        if !suspended && d.has_result {
            res_v := self.ExitValue(saved, d.result) else { return none }
            vs.WriteFrameCell(fp, stack.CellArgsBase +% u64(f.pending - 1), res_v)
        }
        if i == 0 && form == ExitFrameForm.ArgsOnly {
            vs.ClearFrameArgsOnly(fp)
        }
        if suspended {
            call_pc = self.PreviousExitStart(&rec, f.offset)
            next_argc = inline_argc
        }
        fn_index = rec.fn_index
        resume_pc = f.offset
    }
    c.lumen_fp = fp
    c.vm_sp = adm.vm_sp
    c.js_depth = adm.js_depth
    return some(ExitReconstruction(
        fn_index: fn_index,
        resume_pc: resume_pc,
        fp: fp,
        vm_sp: adm.vm_sp,
        js_depth: adm.js_depth,
        ledger: adm.ledger,
    ))
}
