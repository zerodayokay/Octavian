// Why: Deoptimization must validate captured native register words, frame form, and VM stack bounds before mutating stack state or allocating.
// What: ExitSavedWords, ExitFrameForm, ExitLedgerSite, ExitAdmission, and ExitRecords.AdmitExit.
// How: Decodes and range-checks argc, closure, new.target, tagged value recipes, and stack capacity read-only before reconstruction or ledger updates proceed.

import helios
import helios_ir
import oct_heap.cx
import oct_heap.stack
import oct_heap.word
import oct_object.shape

/// The typed bounds of the staged exit's captured native words. Spills are in descending slot order,
/// from SlotFirstSpill. The closure slot is separate from the spill range and save area.
export view struct ExitSavedWords {
    export closure: word.Value
    export spill: []u64
    export save: []u64
}

/// Whether the optimized activation already has an outer Lumen frame.
export enum ExitFrameForm {
    Fresh
    ArgsOnly
    Full
}

/// The exact live function and bytecode offset of a guard's ledger entry.
export struct ExitLedgerSite {
    export fn_index: u32
    export offset: u32
    export kind: helios_ir.CheckKind
}

/// The checked stack top and depth after reconstruction, and the ledger selection.
/// These are scalar facts for the staged witness. They carry no decoded values or write authority.
export struct ExitAdmission {
    export vm_sp: u64
    export js_depth: u32
    export ledger: ?ExitLedgerSite
    export needs_remat: bool
}

/// Checks a selected exit before any ledger update, VM stack write, growth or allocation.
/// The caller supplies the activation's matching frame form and captured words.
/// The non-allocating subset admits direct recipes and in-place Keep (`d.nobjects == 0`, no Remat/Arguments).
export ExitRecords.AdmitExit(&self, index: u32, saved: &ExitSavedWords,
    form: ExitFrameForm, c: &cx.Cx, vs: &stack.VmStack): ?ExitAdmission {
    return self.AdmitExitInternal(index, saved, form, c, vs, none)
}

/// Checks a selected exit including CT4.3 `Remat` object table entries and `Arguments` recipes against `ss`
/// before any ledger update, VM stack write, or heap materialization.
export ExitRecords.AdmitExitWithRemat(&self, index: u32, saved: &ExitSavedWords,
    form: ExitFrameForm, c: &cx.Cx, vs: &stack.VmStack, ss: &shape.ShapeSpace): ?ExitAdmission {
    return self.AdmitExitInternal(index, saved, form, c, vs, some(ss))
}

ExitRecords.AdmitExitInternal(&self, index: u32, saved: &ExitSavedWords,
    form: ExitFrameForm, c: &cx.Cx, vs: &stack.VmStack, ss_opt: ?&shape.ShapeSpace): ?ExitAdmission {
    d := self.stream.Descriptor(int(index)) else { return none }
    allow_remat := ss_opt.IsSome()
    // Top-level `Script`/`Eval` OSR frames (`ExitFrameForm.Full`) have `CellCallee == word.Undefined`.
    valid_closure := ExitObject(saved.closure) || (form == ExitFrameForm.Full && saved.closure == word.Undefined)
    if saved.save.Len() != helios.ExitSaveAreaBytes / 8 || saved.spill.Len() != int(self.spill_words) ||
        !valid_closure || (!allow_remat && d.nobjects != 0) || c.vm_base != Trunc[uint](vs.Base()) ||
        c.vm_limit > vs.CommittedBytes() || c.vm_sp > c.vm_limit ||
        c.vm_sp % stack.VmStackCellBytes != 0 || c.lumen_fp % stack.VmStackCellBytes != 0 ||
        c.lumen_fp > c.vm_sp || c.js_depth == 0 || c.js_depth > c.js_depth_limit ||
        d.nframes - 1 > c.js_depth_limit - c.js_depth {
        return none
    }
    var needs_remat := d.nobjects > 0
    if ss := ss_opt {
        if d.nobjects > 0 {
            var objs := self.stream.Objects(&d)
            var no: u32 = 0
            var nf: u32 = 0
            for {
                obj := objs.Next() else { break }
                if obj.shape == 0 {
                    return none
                }
                srec := ss.GetShape(obj.shape)
                if !srec.IsValid() || srec.instance_type != shape.InstanceOrdinary ||
                    (srec.flags & (shape.ShapeFlagDictionary | shape.ShapeFlagExoticGet | shape.ShapeFlagNoTransitions)) != 0 ||
                    u32(srec.prop_count) > u32(srec.inline_cap) || obj.nfields != u32(srec.prop_count) {
                    return none
                }
                for _ in 0..int(obj.nfields) {
                    fr := objs.Field() else { return none }
                    if fr.tag == helios_ir.RecipeTag.Remat {
                        if fr.at < 0 || Cast[u64](fr.at) >= u64(d.nobjects) {
                            return none
                        }
                    } else if fr.tag == helios_ir.RecipeTag.Arguments {
                        needs_remat = true
                    } else if self.ExitValue(saved, fr).IsNone() {
                        return none
                    }
                    nf += 1
                }
                no += 1
            }
            if no != d.nobjects || nf != d.nfields {
                return none
            }
        }
    }
    outer_record := self.records[0]
    var outer_argc: ?u64 = none
    var outer_target: ?word.Value = none
    if form != ExitFrameForm.Fresh {
        h := ExitOuterFrame(c, vs, &outer_record, saved.closure, form == ExitFrameForm.ArgsOnly) else { return none }
        outer_argc = some(h.argc)
        outer_target = some(h.new_target)
    } else if c.vm_sp != 0 && c.vm_sp - c.lumen_fp < stack.NativeMarkerCells * stack.VmStackCellBytes {
        // A borrowed ancestor lies below the push point, with room for at least a native marker.
        return none
    }
    var ledger: ?ExitLedgerSite = none
    if kind := d.Kind() {
        (record: site, inline_argc: _) := self.ExitRecord(d.site.code, d.site.offset, helios_ir.NoReg, false) else { return none }
        if kind != helios_ir.CheckKind.TierUp {
            ledger = some(ExitLedgerSite(fn_index: site.fn_index, offset: d.site.offset, kind: kind))
        }
    }
    if d.has_result {
        if allow_remat && d.result.tag == helios_ir.RecipeTag.Remat {
            if d.result.at < 0 || Cast[u64](d.result.at) >= u64(d.nobjects) {
                return none
            }
            needs_remat = true
        } else if allow_remat && d.result.tag == helios_ir.RecipeTag.Arguments {
            needs_remat = true
        } else if self.ExitValue(saved, d.result).IsNone() {
            return none
        }
    }
    var end := c.vm_sp
    var frames := self.stream.Frames(&d)
    var caller_argc: u32 = 0
    var caller_code: u32 = 0
    for i in 0..d.nframes {
        f := frames.Next() else { return none }
        outer := i == 0
        suspended := i + 1 < d.nframes
        if (outer && f.code != 0) || (!outer && f.code <= caller_code) || (suspended && f.pending == helios_ir.NoReg) {
            return none
        }
        (record: rec, inline_argc) := self.ExitRecord(f.code, f.offset, f.pending, suspended) else { return none }
        if f.nregs != u32(rec.arity) + u32(rec.regs) {
            return none
        }
        if f.pending != helios_ir.NoReg && (f.pending == 0 || f.pending > f.nregs) {
            return none
        }
        if !suspended && (f.pending != helios_ir.NoReg) != d.has_result {
            return none
        }
        var argc: u64 = 0
        for k in 0..helios_ir.FsRegs + int(f.nregs) {
            r := frames.Recipe() else { return none }
            if k == helios_ir.FsArgc {
                argc = self.ExitArgc(saved, r, if outer { outer_argc } else { none }) else { return none }
            } else if outer && form == ExitFrameForm.Full && r.tag == helios_ir.RecipeTag.Keep {
                // In-place full-frame (OSR) exit may keep unmodified cells intact.
            } else if allow_remat && k != helios_ir.FsCallee && k != helios_ir.FsNewTarget &&
                r.tag == helios_ir.RecipeTag.Remat {
                if r.at < 0 || Cast[u64](r.at) >= u64(d.nobjects) {
                    return none
                }
                needs_remat = true
            } else if allow_remat && k != helios_ir.FsCallee && k != helios_ir.FsNewTarget &&
                r.tag == helios_ir.RecipeTag.Arguments {
                needs_remat = true
            } else {
                value := self.ExitValue(saved, r) else { return none }
                if k == helios_ir.FsCallee {
                    callee_ok := ExitObject(value) || (outer && form == ExitFrameForm.Full && value == word.Undefined)
                    if !callee_ok || (outer && value != saved.closure) {
                        return none
                    }
                }
                if k == helios_ir.FsNewTarget {
                    // Inlined Call/CallUndefThis are never constructor invocations.
                    if !ExitNewTarget(value) || (!outer && value != word.Undefined) {
                        return none
                    }
                    if outer {
                        if original := outer_target {
                            if original != value {
                                return none
                            }
                        }
                    }
                }
            }
        }
        if !outer || form == ExitFrameForm.Fresh {
            // A newly pushed frame has recipes for A + R cells. Only an existing frame owns overflow arguments.
            if argc > u64(rec.arity) || (!outer && argc != u64(caller_argc)) {
                return none
            }
            bytes := stack.LumenFrameBytes(rec.arity, rec.regs, argc)
            if bytes > c.vm_limit - end {
                return none
            }
            end += bytes
        }
        caller_argc = inline_argc
        caller_code = f.code
    }
    return some(ExitAdmission(vm_sp: end, js_depth: c.js_depth + (d.nframes - 1), ledger: ledger, needs_remat: needs_remat))
}

// Default-form callers reserve the full frame even while its args-only bit is set.
ExitOuterFrame(c: &cx.Cx, vs: &stack.VmStack, r: &ExitCodeRecord, closure: word.Value, args_only: bool): ?(argc: u64, new_target: word.Value) {
    fp := c.lumen_fp
    bytes := c.vm_sp - fp
    if bytes < stack.LumenHeaderFixedCells * stack.VmStackCellBytes {
        return none
    }
    h := vs.ReadFrameHeader(fp)
    target := vs.ReadFrameCell(fp, stack.CellNewTarget)
    if h.code_cell != stack.EncodeLumenCodeCell(r.fn_index, args_only) || h.argc > ExitMaxArgc ||
        h.caller_vm_sp % stack.VmStackCellBytes != 0 || (h.caller_vm_sp != 0 && h.caller_vm_sp >= fp) ||
        bytes != stack.LumenFrameBytes(r.arity, r.regs, h.argc) || vs.ReadFrameCell(fp, stack.CellCallee) != closure ||
        !ExitNewTarget(target) {
        return none
    }
    return some((argc: h.argc, new_target: target))
}

ExitObject(value: word.Value): bool {
    return word.IsObject(value) && word.RefIndex(value) != 0
}

ExitNewTarget(value: word.Value): bool {
    return value == word.Undefined || ExitObject(value)
}

// The same count bound as the producer (verify_rel.ExitArgcFits) and runtime call preparation.
const ExitMaxArgc: u64 = 0x0FFF_FFFF

ExitRecords.ExitConst(&self, r: helios_ir.Recipe): ?helios_ir.MachConst {
    if r.at < 0 || int(r.at) >= self.constants.Len() {
        return none
    }
    return some(self.constants[int(r.at)])
}

ExitRecords.ExitArgc(&self, saved: &ExitSavedWords, r: helios_ir.Recipe, existing: ?u64): ?u64 {
    if r.tag == helios_ir.RecipeTag.Keep {
        return existing
    }
    var bits: u64 = 0
    match r.tag {
        .Const {
            k := self.ExitConst(r) else { return none }
            if k.rep != helios_ir.Rep.Word64 {
                return none
            }
            bits = k.bits
        }
        .Reg {
            at := helios.ExitSaveWordOf(r) else { return none }
            bits = saved.save[at]
        }
        .Slot {
            at := i64(helios_ir.SlotFirstSpill) - i64(r.at)
            if at < 0 || at >= i64(saved.spill.Len()) {
                return none
            }
            bits = saved.spill[int(at)]
        }
        _ { return none }
    }
    if bits > ExitMaxArgc {
        return none
    }
    if argc := existing {
        if argc != bits {
            return none
        }
    }
    return some(bits)
}

// Checks a tagged word's encoding. Verifying that a captured reference really names the live object belongs
// to the native capture and heap custody proof. This path never dereferences a recipe or publishes its value.
ExitTagged(bits: u64): bool {
    return word.IsInt32(bits) || word.IsValidBoxedDouble(bits) || (bits >= word.Undefined && bits <= word.ArgumentsMarker) ||
        (word.RefIndex(bits) != 0 && (word.IsObject(bits) || word.IsString(bits) || word.IsSymbol(bits) || word.IsBigInt(bits)))
}

ExitRecords.ExitValue(&self, saved: &ExitSavedWords, r: helios_ir.Recipe): ?word.Value {
    return match r.tag {
        .Undefined { some(word.Undefined) }
        .True { some(word.True) }
        .False { some(word.False) }
        .Const {
            k := self.ExitConst(r) else { return none }
            match k.rep {
                .Tagged {
                    if !word.IsReference(k.bits) && ExitTagged(k.bits) { some(k.bits) } else { none }
                }
                .Int32 { some(word.BoxInt32(Trunc[i32](k.bits))) }
                .Uint32 { some(word.Box(f64(Trunc[u32](k.bits)))) }
                .Float64 {
                    if word.IsValidBoxedDouble(k.bits) { some(word.Box(f64.FromBits(k.bits))) } else { none }
                }
                .Bit { ExitBit(k.bits) }
                _ { none }
            }
        }
        .Reg | .RegI32 | .RegU32 | .RegBit | .RegIdx | .Xmm {
            at := helios.ExitSaveWordOf(r) else { return none }
            ExitCaptured(r, saved.save[at])
        }
        .Slot | .SlotI32 | .SlotU32 | .SlotF64 | .SlotBit | .SlotIdx {
            if r.at == helios_ir.SlotClosure {
                if r.tag == helios_ir.RecipeTag.Slot {
                    some(saved.closure)
                } else {
                    none
                }
            } else {
                at := i64(helios_ir.SlotFirstSpill) - i64(r.at)
                if at < 0 || at >= i64(saved.spill.Len()) {
                    return none
                }
                ExitCaptured(r, saved.spill[int(at)])
            }
        }
        _ { none }
    }
}

ExitBit(bits: u64): ?word.Value {
    return if bits <= 1 { some(word.BoxBool(bits != 0)) } else { none }
}

ExitCaptured(r: helios_ir.Recipe, bits: u64): ?word.Value {
    return match r.tag {
        .Slot | .Reg { if ExitTagged(bits) { some(bits) } else { none } }
        .SlotI32 | .RegI32 { some(word.BoxInt32(Trunc[i32](bits))) }
        .SlotU32 | .RegU32 { some(word.Box(f64(Trunc[u32](bits)))) }
        .SlotF64 | .Xmm { some(word.Box(f64.FromBits(bits))) }
        .SlotBit | .RegBit { ExitBit(bits) }
        .SlotIdx | .RegIdx {
            if bits > 0xFFFF_FFFF {
                return none
            }
            idx := Trunc[u32](bits)
            match r.kind {
                .Object { word.EncodeObject(idx) }
                .String { word.EncodeString(idx) }
                .Symbol { word.EncodeSymbol(idx) }
                .BigInt { word.EncodeBigInt(idx) }
                _ { none }
            }
        }
        _ { none }
    }
}
