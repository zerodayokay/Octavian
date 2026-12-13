// Why: Forced Helios deoptimization must reconstruct a valid full Lumen VM frame from captured native state before any GC or Ray continuation.
// What: ExitReconstruction and ExitRecords.ReconstructExitFrame.
// How: Admits the exit first, shifts overflow arguments when expanding args-only frames, materializes register recipes and pending post-call values, and clears ArgsOnly last.

import helios_ir
import oct_exec.runtime
import oct_heap.barrier
import oct_heap.cx
import oct_heap.stack
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.shape
import oct_object.string

/// Result of root-first args-only frame reconstruction before any GC or Ray continuation.
export struct ExitReconstruction {
    export fn_index: u32
    export resume_pc: u32
    export fp: u64
    export vm_sp: u64
    export js_depth: u32
    export ledger: ?ExitLedgerSite
}

/// Staged CT4.3 `Remat` object header to allocate outside `state_lock`.
export struct ExitRematObjSpec {
    export shape_id: u32
    export nfields: u32
    export first_field: u32
}

/// Staged CT4.3 `Remat` object field initializer (decoded before releasing `saved` words).
export struct ExitRematFieldSpec {
    export is_remat: bool
    export is_args: bool
    export remat_id: u32
    export val: word.Value
}

/// Staged CT4.3 VM-stack cell patch pointing to a materialized `Remat` or `Arguments` object.
export struct ExitRematPatch {
    export fp: u64
    export cell_offset: u64
    export is_args: bool
    export remat_id: u32
}

/// Arena-backed staging buffer for CT4.3 `Remat` + `Arguments` materialization outside `state_lock`.
export view struct ExitRematBuf {
    export objs: List[ExitRematObjSpec]
    export field_specs: List[ExitRematFieldSpec]
    export patches: List[ExitRematPatch]
    export inner_fp: u64
}

/// Creates an empty `ExitRematBuf` in arena `a`.
export ExitRematBuf.New(a: &Arena): ExitRematBuf from a {
    return ExitRematBuf(
        objs: List[ExitRematObjSpec].New(a),
        field_specs: List[ExitRematFieldSpec].New(a),
        patches: List[ExitRematPatch].New(a),
        inner_fp: 0,
    )
}

/// True when any `Remat` object or `Arguments` object must be materialized outside `state_lock`.
export ExitRematBuf.NeedsMaterialize(&self): bool {
    return self.objs.Len() > 0 || self.patches.Len() > 0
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
    return self.WriteReconstructedFrames(index, saved, form, &adm, c, vs, none)
}

/// CT4.3 root-first frame reconstruction with PEA `RematObject` and `Arguments` staging (`V2`):
/// validates with `AdmitExitWithRemat`, writes all direct frame cells (and `word.Undefined` placeholders
/// for `Remat`/`Arguments` cells) into `vs` clearing `ArgsOnly` last so every live reference is rooted
/// on `vs`, and populates `remat` with object/field/patch specs to materialize outside `state_lock`.
export ExitRecords.ReconstructExitFrameWithRemat(&self, index: u32, saved: &ExitSavedWords,
    form: ExitFrameForm, c: mut cx.Cx, vs: mut stack.VmStack, ss: &shape.ShapeSpace,
    remat: mut ExitRematBuf, cells: string.Cells): ?ExitReconstruction {
    if form != ExitFrameForm.ArgsOnly && form != ExitFrameForm.Full {
        return none
    }
    adm := self.AdmitExitWithRemat(index, saved, form, &*c, &*vs, ss) else { return none }
    remat.objs.Clear()
    remat.field_specs.Clear()
    remat.patches.Clear()
    remat.inner_fp = 0
    base_fp := c.lumen_fp
    base_sp := c.vm_sp
    if adm.needs_remat {
        if !self.CollectExitRemat(index, saved, form, base_fp, base_sp, remat) {
            return none
        }
    }
    return self.WriteReconstructedFrames(index, saved, form, &adm, c, vs, some(cells))
}

ExitRecords.CollectExitRemat(&self, index: u32, saved: &ExitSavedWords, form: ExitFrameForm,
    base_fp: u64, base_sp: u64, remat: mut ExitRematBuf): bool {
    d := self.stream.Descriptor(int(index)) else { return false }
    if d.nobjects > 0 {
        var objs := self.stream.Objects(&d)
        for {
            obj := objs.Next() else { break }
            first_f := Trunc[u32](remat.field_specs.Len())
            remat.objs.Push(ExitRematObjSpec(shape_id: obj.shape, nfields: obj.nfields, first_field: first_f)) else {
                return false
            }
            for _ in 0..int(obj.nfields) {
                fr := objs.Field() else { return false }
                if fr.tag == helios_ir.RecipeTag.Remat {
                    remat.field_specs.Push(ExitRematFieldSpec(is_remat: true, is_args: false, remat_id: Trunc[u32](fr.at), val: word.Undefined)) else {
                        return false
                    }
                } else if fr.tag == helios_ir.RecipeTag.Arguments {
                    remat.field_specs.Push(ExitRematFieldSpec(is_remat: false, is_args: true, remat_id: 0, val: word.Undefined)) else {
                        return false
                    }
                } else {
                    fv := self.ExitValue(saved, fr) else { return false }
                    remat.field_specs.Push(ExitRematFieldSpec(is_remat: false, is_args: false, remat_id: 0, val: fv)) else {
                        return false
                    }
                }
            }
        }
    }
    var frames := self.stream.Frames(&d)
    var fp := base_fp
    var end := base_sp
    var next_argc: u32 = 0
    for i in 0..d.nframes {
        f := frames.Next() else { return false }
        suspended := i + 1 < d.nframes
        (record: rec, inline_argc) := self.ExitRecord(f.code, f.offset, f.pending, suspended) else { return false }
        if i > 0 {
            fp = end
            end += stack.LumenFrameBytes(rec.arity, rec.regs, u64(next_argc))
        }
        total := helios_ir.FsRegs + int(f.nregs)
        for k in 0..total {
            r := frames.Recipe() else { return false }
            if k == helios_ir.FsArgc {
                continue
            }
            if form == ExitFrameForm.Full && r.tag == helios_ir.RecipeTag.Keep {
                continue
            }
            if r.tag == helios_ir.RecipeTag.Remat || r.tag == helios_ir.RecipeTag.Arguments {
                cell_off := if k == helios_ir.FsCallee {
                    stack.CellCallee
                } else if k == helios_ir.FsNewTarget {
                    stack.CellNewTarget
                } else if k == helios_ir.FsThis {
                    stack.CellThis
                } else {
                    if k < helios_ir.FsRegs {
                        return false
                    }
                    stack.CellArgsBase +% Trunc[u64](k - helios_ir.FsRegs)
                }
                remat.patches.Push(ExitRematPatch(
                    fp: fp,
                    cell_offset: cell_off,
                    is_args: r.tag == helios_ir.RecipeTag.Arguments,
                    remat_id: if r.tag == helios_ir.RecipeTag.Remat { Trunc[u32](r.at) } else { u32(0) },
                )) else { return false }
            }
        }
        if !suspended && d.has_result &&
            (d.result.tag == helios_ir.RecipeTag.Remat || d.result.tag == helios_ir.RecipeTag.Arguments) {
            res_off := stack.CellArgsBase +% u64(f.pending - 1)
            remat.patches.Push(ExitRematPatch(
                fp: fp,
                cell_offset: res_off,
                is_args: d.result.tag == helios_ir.RecipeTag.Arguments,
                remat_id: if d.result.tag == helios_ir.RecipeTag.Remat { Trunc[u32](d.result.at) } else { u32(0) },
            )) else { return false }
        }
        if suspended {
            next_argc = inline_argc
        }
    }
    remat.inner_fp = fp
    return true
}

ExitRecords.WriteReconstructedFrames(&self, index: u32, saved: &ExitSavedWords,
    form: ExitFrameForm, adm: &ExitAdmission, c: mut cx.Cx, vs: mut stack.VmStack, cells: ?string.Cells): ?ExitReconstruction {
    d := self.stream.Descriptor(int(index)) else { return none }
    extra := self.IteratorResult(&d, saved, cells) else { return none }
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
            cell_off := if k == helios_ir.FsCallee {
                stack.CellCallee
            } else if k == helios_ir.FsNewTarget {
                stack.CellNewTarget
            } else if k == helios_ir.FsThis {
                stack.CellThis
            } else {
                if k < helios_ir.FsRegs {
                    return none
                }
                stack.CellArgsBase +% Trunc[u64](k - helios_ir.FsRegs)
            }
            if r.tag == helios_ir.RecipeTag.Remat || r.tag == helios_ir.RecipeTag.Arguments {
                if !adm.needs_remat {
                    return none
                }
                vs.WriteFrameCell(fp, cell_off, word.Undefined)
            } else {
                v := self.ExitValue(saved, r) else { return none }
                vs.WriteFrameCell(fp, cell_off, v)
            }
        }
        // Lazy post-call exit (`CT4.7`): store the call's returned value into its verified `pending` destination register.
        if !suspended && extra.reg != 0 {
            extra.Restore(vs, fp)
        } else if !suspended && d.has_result {
            res_off := stack.CellArgsBase +% u64(f.pending - 1)
            if d.result.tag == helios_ir.RecipeTag.Remat || d.result.tag == helios_ir.RecipeTag.Arguments {
                if !adm.needs_remat {
                    return none
                }
                vs.WriteFrameCell(fp, res_off, word.Undefined)
            } else {
                res_v := self.ExitValue(saved, d.result) else { return none }
                vs.WriteFrameCell(fp, res_off, res_v)
            }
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

// Finds `fp` in `args_fps`, returning its index or -1.
FindArgsFpSlot(args_fps: []u64, fp: u64): int {
    for i, f in args_fps {
        if f == fp {
            return i
        }
    }
    return -1
}

/// CT4.3 collecting materialization of `RematObject` and `Arguments` recipes (`V2`).
/// MUST be called OUTSIDE `LiveTierState.state_lock` after `ReconstructExitFrameWithRemat` has rooted
/// all reconstructed frames on `env.vs`. Roots all decoded field values and newly allocated objects
/// in a temporary `VmStack` frame (`runtime.ReserveTopWith`) across every heap allocation so moving
/// nursery GC updates every reference cleanly with zero raw words held across collecting calls (CS38).
export MaterializeExitRemat(env: mut runtime.Env, remat: &ExitRematBuf): bool {
    if !remat.NeedsMaterialize() {
        return true
    }
    var sc := env.scratch.Sub() else { return false }
    defer sc.Free()
    objs := remat.objs.Items()
    fspecs := remat.field_specs.Items()
    patches := remat.patches.Items()
    nfields := fspecs.Len()
    nobjs := objs.Len()

    // Collect unique frame pointers that require an unmapped `Arguments` object.
    var args_fps := List[u64].New(&sc)
    for f in fspecs {
        if f.is_args && FindArgsFpSlot(args_fps.Items(), remat.inner_fp) < 0 {
            args_fps.Push(remat.inner_fp) else { return false }
        }
    }
    for p in patches {
        if p.is_args && FindArgsFpSlot(args_fps.Items(), p.fp) < 0 {
            args_fps.Push(p.fp) else { return false }
        }
    }
    nargs := args_fps.Len()
    // Sort `args_fps` ascending (outer-to-inner frame order) so outer `Arguments` objects are materialized
    // and patched before inner frames' `CreateArgumentsObject` copies incoming arguments (`B1`).
    if nargs > 1 {
        afp := args_fps.ItemsMut()
        for i in 1..nargs {
            key := afp[i]
            var j := i
            for j > 0 && afp[j - 1] > key {
                afp[j] = afp[j - 1]
                j -= 1
            }
            afp[j] = key
        }
    }
    total_roots := nfields + nobjs + nargs
    if total_roots == 0 {
        return true
    }
    var init_roots := sc.Slice[word.Value](total_roots) else { return false }
    for fi in 0..nfields {
        f := fspecs[fi]
        init_roots[fi] = if f.is_remat || f.is_args { word.Undefined } else { f.val }
    }
    for ri in nfields..total_roots {
        init_roots[ri] = word.Undefined
    }
    // Root all decoded field values + object/arguments placeholders on VmStack BEFORE the first allocation!
    t := runtime.ReserveTopWith(env, init_roots[..]) else { return false }
    defer runtime.Release(env, t)

    // 1. Allocate every `RematObject` cell in id order (all inline slots initialized to `word.Undefined`).
    for oi in 0..nobjs {
        sid := objs[oi].shape_id
        srec := env.ss.GetShape(sid)
        var h := runtime.HeapOf(mut *env.s)
        o := closure.NewObjectCell(mut h, sid, &srec, elements.KindPackedInt32, &closure.NoSlots) else {
            return false
        }
        t.Store(mut *env.vs, Trunc[u64](nfields + oi), word.EncodeObjectUnchecked(o.idx))
    }

    // 1b. Immediately patch all `!p.is_args` (`RematObject`) frame cells from `t` into `env.vs` (zero allocations;
    // `env.vs` frames are live GC roots) BEFORE Step 2 calls `CreateArgumentsObject`, so any `Remat` incoming
    // argument cell is visible to `CreateArgumentsObject` instead of its `word.Undefined` placeholder (`B1`).
    for p in patches {
        if !p.is_args {
            val := t.Load(&*env.vs, Trunc[u64](nfields + Cast[int](p.remat_id)))
            env.vs.WriteFrameCell(p.fp, p.cell_offset, val)
        }
    }

    // 2. Allocate every required unmapped `Arguments` object in ascending outer-to-inner `fp` order,
    // storing into `t` and immediately patching that frame's `p.is_args` cells before advancing (`B1`).
    empty_cells: [0]u32 = []
    for ai in 0..nargs {
        cur_fp := args_fps[ai]
        w := runtime.CreateArgumentsObject(env, cur_fp, false, &empty_cells)
        if word.IsSentinel(w) || !word.IsObject(w) {
            return false
        }
        t.Store(mut *env.vs, Trunc[u64](nfields + nobjs + ai), w)
        for p in patches {
            if p.is_args && p.fp == cur_fp {
                env.vs.WriteFrameCell(p.fp, p.cell_offset, w)
            }
        }
    }

    // 3. Populate every inline field of every allocated `RematObject` (zero allocations; handles cycles/back-edges;
    // reads `obj_w` and every field value fresh from `t` so all pointers reflect post-Step-2 moving GC locations).
    for oi in 0..nobjs {
        spec := objs[oi]
        obj_w := t.Load(&*env.vs, Trunc[u64](nfields + oi))
        if !word.IsObject(obj_w) {
            return false
        }
        obj_idx := word.RefIndex(obj_w)
        srec := env.ss.GetShape(spec.shape_id)
        cell_size := cell.ObjectCellSize(u32(srec.internal_words), u32(srec.inline_cap))
        for k in 0..Cast[int](spec.nfields) {
            fi := Cast[int](spec.first_field) + k
            fs := fspecs[fi]
            val := if fs.is_remat {
                t.Load(&*env.vs, Trunc[u64](nfields + Cast[int](fs.remat_id)))
            } else if fs.is_args {
                ai := FindArgsFpSlot(args_fps.Items(), remat.inner_fp)
                if ai < 0 {
                    return false
                }
                t.Load(&*env.vs, Trunc[u64](nfields + nobjs + ai))
            } else {
                t.Load(&*env.vs, Trunc[u64](fi))
            }
            off := cell.InlineSlotOffset(u32(srec.internal_words), Trunc[u32](k))
            if !barrier.WriteBarrierValue(env.s.c, mut *env.s.bt, mut *env.s.bctx, mut *env.s.agent_cx, obj_idx, cell_size, off, val) {
                return false
            }
        }
    }
    return true
}
