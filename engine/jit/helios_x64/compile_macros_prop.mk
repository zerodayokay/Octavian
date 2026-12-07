// Helios x86-64 single-block polymorphic & megamorphic property-load codegen :
// - `PipeEmitLoadPropPoly`: branchless `cmove` dispatch over 2..4 `PropKindOwnInline` arms, preserving exact
// failing `shape_id` in `r11d` for A-22 and J27 register restore on miss.
// - `PipeEmitLoadPropMega`: Tier A single-block 2-way Fibonacci-hash inline probe via `Cx.mega_prop_table`
// (zero safepoint, zero call clobbers; handles both `PropKindOwnInline` and `PropKindOwnOverflow`).
// - `PipeEmitMegaGetFastProbe`: Tier B inline 2-way probe prepended to `PipeEmitMegaGetStub` (zero saves since
// `CallStub` already clobbers `ShimCallClobbers`; falls through intact to `HeliosClusterMegaGet` on miss).

import helios_ir
import layout
import masm_x64
import oct_exec.ic
import oct_heap.word
import oct_object.elements

enum PipePropSlowKind: u8 {
    PolyMiss
    MegaSlow
}

struct PipePropSlow {
    kind: PipePropSlowKind
    entry: masm_x64.Label
    try_way1: masm_x64.Label
    try_way1_reload: masm_x64.Label
    hit_lbl: masm_x64.Label
    miss: masm_x64.Label
    done: masm_x64.Label
    exit_lbl: masm_x64.Label
    key_atom: u32
    r_dst: masm_x64.Gpr
    r_work: masm_x64.Gpr
    r_ent: masm_x64.Gpr
    r_t1: masm_x64.Gpr
    recv_loc: helios_ir.Location
    dst_loc: helios_ir.Location
    restore_dst: bool
    recv_in_aux0: bool
    poly_mem_sid: bool
}

// Picks a non-pinned, non-r11 scratch GPR strictly distinct from `avoid0..avoid3`.
PipePickPropScratch4(avoid0: masm_x64.Gpr, avoid1: masm_x64.Gpr, avoid2: masm_x64.Gpr, avoid3: masm_x64.Gpr): masm_x64.Gpr {
    cands: [6]masm_x64.Gpr = [
        masm_x64.Gpr.Rax,
        masm_x64.Gpr.Rcx,
        masm_x64.Gpr.Rdx,
        masm_x64.Gpr.R8,
        masm_x64.Gpr.R9,
        masm_x64.Gpr.R10,
    ]
    for g in cands {
        if g != avoid0 && g != avoid1 && g != avoid2 && g != avoid3 {
            return g
        }
    }
    return masm_x64.Gpr.Rax
}

// Picks a non-pinned, non-r11 scratch GPR strictly distinct from `avoid0`, `avoid1`, and `avoid2`.
PipePickPropScratch3(avoid0: masm_x64.Gpr, avoid1: masm_x64.Gpr, avoid2: masm_x64.Gpr): masm_x64.Gpr {
    return PipePickPropScratch4(avoid0, avoid1, avoid2, masm_x64.Gpr.R11)
}

// Picks a non-pinned, non-r11 scratch GPR strictly distinct from `avoid0` and `avoid1`.
PipePickPropScratch(avoid0: masm_x64.Gpr, avoid1: masm_x64.Gpr): masm_x64.Gpr {
    return PipePickPropScratch3(avoid0, avoid1, masm_x64.Gpr.R11)
}

// Finds a provably dead GPR across instruction `ii` that is distinct from `avoid0..avoid2`, not live in `al` at
// `PointBefore(ii)` or `PointAfter(ii)`, not used in any operand of `ii`, and not read by `MovesAt(PointAfter(ii))`
// . Checks caller-saved GPRs (`rax/rcx/rdx/r8/r9/r10`) first, then callee-saved GPRs (`rsi/rdi/r12/r13`)
// that are already allocated elsewhere in `f` (so the entry/frame already preserves them).
// Returns `none` when all candidates are live or if `al` carries no vreg ranges (synthetic unit tests).
// True when `v` is the output vreg of an active sunk FrameState-only `PipeLazyBox` (never read on the hot path
// and always overwritten from `a_loc` in every cold exit trampoline, so its GPR is free scratch; ).
PipeIsLazyBoxVreg(lazy_boxes: []PipeLazyBox, v: helios_ir.Vreg): bool {
    for b in lazy_boxes {
        if b.box_inst != helios_ir.NoMachIndex && b.d_vreg == v {
            return true
        }
    }
    return false
}

PipeFindDeadGprSpan(
    f: &helios_ir.MachFunc,
    al: &helios_ir.MachAlloc,
    lazy_boxes: []PipeLazyBox,
    start_ii: u32,
    end_ii: u32,
    avoid0: masm_x64.Gpr,
    avoid1: masm_x64.Gpr,
    avoid2: masm_x64.Gpr,
    avoid3: masm_x64.Gpr,
): ?masm_x64.Gpr {
    nv := f.VregCount()
    var any_range := false
    var func_used: u16 = 0
    var used: u16 = (u16(1) << Trunc[u16](u8(avoid0))) |
        (u16(1) << Trunc[u16](u8(avoid1))) |
        (u16(1) << Trunc[u16](u8(avoid2))) |
        (u16(1) << Trunc[u16](u8(avoid3)))
    pb := helios_ir.PointBefore(start_ii)
    pa := helios_ir.PointAfter(end_ii)
    for vi in 0..nv {
        v := Trunc[u32](vi)
        rs := al.RangesOf(v)
        if rs.Len() == 0 {
            continue
        }
        any_range = true
        is_lazy := lazy_boxes.Len() > 0 && PipeIsLazyBoxVreg(lazy_boxes, v)
        for r in rs {
            if r.loc.kind == helios_ir.LocKind.Gpr {
                gbit := u16(1) << Trunc[u16](u8(PipeMasmGpr(r.loc.Gpr())))
                func_used = func_used | gbit
                if !is_lazy && r.from <= pa && r.to > pb {
                    used = used | gbit
                }
            }
        }
    }
    if !any_range {
        return none
    }
    var cur := start_ii
    for cur <= end_ii {
        ops := f.Operands(cur)
        for k in 0..ops.Len() {
            if lazy_boxes.Len() > 0 && PipeIsLazyBoxVreg(lazy_boxes, ops[k].vreg) {
                continue
            }
            loc := al.OperandLoc(f, cur, k)
            if loc.kind == helios_ir.LocKind.Gpr {
                used = used | (u16(1) << Trunc[u16](u8(PipeMasmGpr(loc.Gpr()))))
            }
        }
        cur += 1
    }
    for m in al.MovesAt(pb) {
        if m.dst.kind == helios_ir.LocKind.Gpr {
            used = used | (u16(1) << Trunc[u16](u8(PipeMasmGpr(m.dst.Gpr()))))
        }
    }
    for m in al.MovesAt(pa) {
        if m.src.kind == helios_ir.LocKind.Gpr {
            used = used | (u16(1) << Trunc[u16](u8(PipeMasmGpr(m.src.Gpr()))))
        }
    }
    caller_cands: [6]masm_x64.Gpr = [
        masm_x64.Gpr.Rax,
        masm_x64.Gpr.Rcx,
        masm_x64.Gpr.Rdx,
        masm_x64.Gpr.R8,
        masm_x64.Gpr.R9,
        masm_x64.Gpr.R10,
    ]
    for g in caller_cands {
        if (used & (u16(1) << Trunc[u16](u8(g)))) == 0 {
            return some(g)
        }
    }
    saved_cands: [4]masm_x64.Gpr = [
        masm_x64.Gpr.Rsi,
        masm_x64.Gpr.Rdi,
        masm_x64.Gpr.R12,
        masm_x64.Gpr.R13,
    ]
    for g in saved_cands {
        bit := u16(1) << Trunc[u16](u8(g))
        if (func_used & bit) != 0 && (used & bit) == 0 {
            return some(g)
        }
    }
    return none
}

PipeFindDeadGpr(
    f: &helios_ir.MachFunc,
    al: &helios_ir.MachAlloc,
    lazy_boxes: []PipeLazyBox,
    ii: u32,
    avoid0: masm_x64.Gpr,
    avoid1: masm_x64.Gpr,
    avoid2: masm_x64.Gpr,
): ?masm_x64.Gpr {
    return PipeFindDeadGprSpan(f, al, lazy_boxes, ii, ii, avoid0, avoid1, avoid2, masm_x64.Gpr.R11)
}

// True when `r` appears in any frame-state / Remat leaf operand (`ops[2..]`) of exiting instruction `ii` OR is the
// live unboxed source of a sunk FrameState-only `BoxInt32`/`BoxIndex` needed at `ii`, so `r` must be saved before
// clobbering and restored in the cold miss stub before jumping to the exit descriptor (J27, ).
PipePropRegLiveAtExit(f: &helios_ir.MachFunc, al: &helios_ir.MachAlloc, lazy_boxes: []PipeLazyBox, ii: u32, r: masm_x64.Gpr): bool {
    ops := f.Operands(ii)
    for k in 2..ops.Len() {
        loc := al.OperandLoc(f, ii, k)
        if loc.kind == helios_ir.LocKind.Gpr && PipeMasmGpr(loc.Gpr()) == r {
            return true
        }
    }
    return PipeLazyBoxSourceGprAtExit(f, al, lazy_boxes, ii, r)
}

// Emits single-block inline compare-and-load `Op.LoadPropPoly` (`MopX64.LoadPropPoly`; ).
// On GPR receiver/dst, NEVER touches `r11` on the hit path (preserving block-local `ElemBase` cache!) and avoids
// stack spills completely via `r_dst` (when not live at exit) or a provably dead caller-saved GPR (or direct memory
// compares if all 6 caller-saved GPRs are live). Preserves failing `shape_id` in `r11d` for A-22 on miss (J27).
PipeEmitLoadPropPoly(ctx: mut PipeEmitCtx, ii: u32): layout.CompileError!void {
    ins := ctx.f.InstAt(ii)
    desc := ctx.exits.DescriptorOf(ii)
    if desc == helios_ir.NoMachIndex || int(desc) >= ctx.exit_labels.Len() ||
        ins.node == helios_ir.NoNode || int(ins.node) >= ctx.g.NodeCount() ||
        ctx.g.Op(ins.node) != helios_ir.Op.LoadPropPoly || ctx.f.Operands(ii).Len() < 2 {
        fail layout.CompileError.Verify()
    }
    pairs := ctx.g.ExtraRun(ins.imm)
    if pairs.Len() < 2 || (pairs.Len() & 1) != 0 || pairs.Len() > 32 {
        fail layout.CompileError.Verify()
    }
    n_arms := pairs.Len() / 2
    for k in 0..n_arms {
        if pairs[k * 2 + 1] < Trunc[u32](layout.ObjectHeaderBytes) || pairs[k * 2 + 1] > 0x7FFF_FFFF {
            fail layout.CompileError.Verify()
        }
    }

    obj_loc := ctx.al.OperandLoc(ctx.f, ii, 0)
    dst_loc := ctx.al.OperandLoc(ctx.f, ii, 1)
    if obj_loc.kind == helios_ir.LocKind.Gpr && (helios_ir.PinnedRegs().HasGpr(obj_loc.Gpr()) || obj_loc.Gpr() == helios_ir.Gpr.R11) {
        fail layout.CompileError.Internal()
    }
    if dst_loc.kind == helios_ir.LocKind.Gpr && (helios_ir.PinnedRegs().HasGpr(dst_loc.Gpr()) || dst_loc.Gpr() == helios_ir.Gpr.R11) {
        fail layout.CompileError.Internal()
    }
    if dst_loc.kind != helios_ir.LocKind.Gpr && dst_loc.kind != helios_ir.LocKind.Slot {
        fail layout.CompileError.Internal()
    }

    exit_lbl := try PipeExitLabelFor(ctx, ii, true)

    e := mut ctx.code.enc
    w32 := masm_x64.Width.W32
    w64 := masm_x64.Width.W64
    r11 := masm_x64.Gpr.R11
    r14 := masm_x64.Gpr.R14

    // Group arms by distinct inline byte offset so shapes sharing a slot layout share one load block.
    var grp_offs: [16]u32 = [0; 16]
    var grp_lbls: [16]masm_x64.Label = [masm_x64.Label(id: 0); 16]
    var arm_grp: [16]int = [0; 16]
    var n_grps := 0
    for k in 0..n_arms {
        off := pairs[k * 2 + 1]
        var found := -1
        for gi in 0..n_grps {
            if grp_offs[gi] == off {
                found = gi
                break
            }
        }
        if found < 0 {
            found = n_grps
            grp_offs[n_grps] = off
            grp_lbls[n_grps] = e.NewLabel()
            n_grps += 1
        }
        arm_grp[k] = found
    }

    if obj_loc.kind == helios_ir.LocKind.Gpr && dst_loc.kind == helios_ir.LocKind.Gpr {
        // Fast path: ZERO stack spills, ZERO `r11` clobber on hit (preserves `ctx.elem_base_valid`!).
        r_obj := PipeMasmGpr(obj_loc.Gpr())
        r_dst := PipeMasmGpr(dst_loc.Gpr())
        dst_is_obj := r_dst == r_obj
        save_dst := dst_is_obj || PipePropRegLiveAtExit(ctx.f, ctx.al, ctx.lazy_boxes, ii, r_dst)
        elem_avoid := if ctx.elem_base_valid { ctx.elem_base_gpr } else { r11 }
        var r_sid := r_dst
        var use_mem_sid := false
        if save_dst {
            if dead := PipeFindDeadGpr(ctx.f, ctx.al, ctx.lazy_boxes, ii, r_dst, r_obj, elem_avoid) {
                r_sid = dead
            } else {
                use_mem_sid = true
            }
        }
        miss_lbl := e.NewLabel()
        ctx.prop_slows.Push(PipePropSlow(
            kind: PipePropSlowKind.PolyMiss,
            entry: miss_lbl,
            try_way1: miss_lbl,
            try_way1_reload: miss_lbl,
            hit_lbl: miss_lbl,
            miss: miss_lbl,
            done: miss_lbl,
            exit_lbl: exit_lbl,
            key_atom: 0,
            r_dst: r_dst,
            r_work: r_sid,
            r_ent: r11,
            r_t1: r11,
            recv_loc: obj_loc,
            dst_loc: dst_loc,
            restore_dst: false,
            recv_in_aux0: false,
            poly_mem_sid: use_mem_sid,
        )) else { fail helios_ir.LimitError() }

        if !use_mem_sid {
            e.MovRM(w32, r_sid, masm_x64.Mem.Indexed(r14, r_obj, masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)))
        }
        last_grp := arm_grp[n_arms - 1]
        for k in 0..(n_arms - 1) {
            sid := pairs[k * 2]
            if use_mem_sid {
                e.AluMI(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Indexed(r14, r_obj, masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)), Trunc[i32](sid))
            } else {
                e.AluRI(masm_x64.AluOp.Cmp, w32, r_sid, Trunc[i32](sid))
            }
            e.JccRelax(masm_x64.Cond.E, grp_lbls[arm_grp[k]])
        }
        last_sid := pairs[(n_arms - 1) * 2]
        if use_mem_sid {
            e.AluMI(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Indexed(r14, r_obj, masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)), Trunc[i32](last_sid))
        } else {
            e.AluRI(masm_x64.AluOp.Cmp, w32, r_sid, Trunc[i32](last_sid))
        }
        e.JccRelax(masm_x64.Cond.Ne, miss_lbl)

        done_lbl := e.NewLabel()
        // Emit `last_grp` first so the final compare falls straight into its inline load.
        e.Bind(grp_lbls[last_grp])
        e.MovRM(w64, r_dst, masm_x64.Mem.Indexed(r14, r_obj, masm_x64.Scale.S8, Trunc[i32](grp_offs[last_grp])))
        if n_grps > 1 {
            e.JmpRelax(done_lbl)
            var rem := n_grps - 1
            for gi in 0..n_grps {
                if gi == last_grp {
                    continue
                }
                rem -= 1
                e.Bind(grp_lbls[gi])
                e.MovRM(w64, r_dst, masm_x64.Mem.Indexed(r14, r_obj, masm_x64.Scale.S8, Trunc[i32](grp_offs[gi])))
                if rem > 0 {
                    e.JmpRelax(done_lbl)
                }
            }
            e.Bind(done_lbl)
        }
        if ctx.elem_base_valid && r_dst == ctx.elem_base_gpr {
            ctx.elem_base_valid = false
        }
        return
    }

    // Fallback when `obj_loc` is spilled/const or `dst_loc` is a stack slot: touches `r11`.
    ctx.elem_base_valid = false
    var r_dst := masm_x64.Gpr.Rax
    var dst_is_slot := false
    var save_dst := false
    if dst_loc.kind == helios_ir.LocKind.Gpr {
        r_dst = PipeMasmGpr(dst_loc.Gpr())
        save_dst = PipePropRegLiveAtExit(ctx.f, ctx.al, ctx.lazy_boxes, ii, r_dst)
    } else {
        avoid := if obj_loc.kind == helios_ir.LocKind.Gpr { PipeMasmGpr(obj_loc.Gpr()) } else { r11 }
        r_dst = PipePickPropScratch(avoid, r11)
        dst_is_slot = true
        save_dst = true
    }

    var miss_lbl := exit_lbl
    if save_dst {
        miss_lbl = e.NewLabel()
        ctx.prop_slows.Push(PipePropSlow(
            kind: PipePropSlowKind.PolyMiss,
            entry: miss_lbl,
            try_way1: miss_lbl,
            try_way1_reload: miss_lbl,
            hit_lbl: miss_lbl,
            miss: miss_lbl,
            done: miss_lbl,
            exit_lbl: exit_lbl,
            key_atom: 0,
            r_dst: r_dst,
            r_work: r11,
            r_ent: r11,
            r_t1: r11,
            recv_loc: obj_loc,
            dst_loc: dst_loc,
            restore_dst: true,
            recv_in_aux0: false,
            poly_mem_sid: false,
        )) else { fail helios_ir.LimitError() }
        e.MovMR(w64, PipeRspMem(PipeAuxTmp0Off), r_dst)
    }

    match obj_loc.kind {
        .Gpr {
            r_obj := PipeMasmGpr(obj_loc.Gpr())
            e.MovRM(w32, r11, masm_x64.Mem.Indexed(r14, r_obj, masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)))
        }
        .Slot {
            e.MovRM(w32, r11, PipeSlotMem(obj_loc.at))
            e.MovRM(w32, r11, masm_x64.Mem.Indexed(r14, r11, masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)))
        }
        .Const {
            try PipeLoadGpr(e, ctx.f, r11, obj_loc, w32)
            e.MovRM(w32, r11, masm_x64.Mem.Indexed(r14, r11, masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)))
        }
        _ { fail layout.CompileError.Internal() }
    }

    last_grp := arm_grp[n_arms - 1]
    for k in 0..(n_arms - 1) {
        e.AluRI(masm_x64.AluOp.Cmp, w32, r11, Trunc[i32](pairs[k * 2]))
        e.JccRelax(masm_x64.Cond.E, grp_lbls[arm_grp[k]])
    }
    e.AluRI(masm_x64.AluOp.Cmp, w32, r11, Trunc[i32](pairs[(n_arms - 1) * 2]))
    e.JccRelax(masm_x64.Cond.Ne, miss_lbl)

    done_lbl := e.NewLabel()
    var rem := n_grps
    for step in 0..n_grps {
        gi := if step == 0 { last_grp } else if step <= last_grp { step - 1 } else { step }
        rem -= 1
        e.Bind(grp_lbls[gi])
        if obj_loc.kind == helios_ir.LocKind.Gpr {
            e.MovRM(w64, r_dst, masm_x64.Mem.Indexed(r14, PipeMasmGpr(obj_loc.Gpr()), masm_x64.Scale.S8, Trunc[i32](grp_offs[gi])))
        } else {
            try PipeLoadGpr(e, ctx.f, r11, obj_loc, w32)
            e.MovRM(w64, r_dst, masm_x64.Mem.Indexed(r14, r11, masm_x64.Scale.S8, Trunc[i32](grp_offs[gi])))
        }
        if rem > 0 {
            e.JmpRelax(done_lbl)
        }
    }
    if n_grps > 1 {
        e.Bind(done_lbl)
    }
    if dst_is_slot {
        e.MovMR(w64, PipeSlotMem(dst_loc.at), r_dst)
        e.MovRM(w64, r_dst, PipeRspMem(PipeAuxTmp0Off))
    }
}

// Emits Tier A single-block `Op.LoadPropMega` (`MopX64.LoadPropMega`; ): receiver is unboxed `Rep.Index32`
// (`CheckTag(Object)` + `UnboxIndex` already emitted by lowering). Uses a 2-way Fibonacci-hash probe into
// `Cx.mega_prop_table` with ZERO `r_t1` hot-path stack spill, ZERO `k_key_hi` RIP-const load, imm32 `key_atom`
// and imm8 `PropKind` compares, single post-match multi-realm check, and `PipeFindDeadGpr` to eliminate `r_dst`
// stack spills even when `r_dst == r_recv` or `r_dst` is live at exit (J27-sound).
PipeEmitLoadPropMega(ctx: mut PipeEmitCtx, ii: u32): layout.CompileError!void {
    ins := ctx.f.InstAt(ii)
    desc := ctx.exits.DescriptorOf(ii)
    if desc == helios_ir.NoMachIndex || int(desc) >= ctx.exit_labels.Len() ||
        ins.node == helios_ir.NoNode || int(ins.node) >= ctx.g.NodeCount() ||
        ctx.g.Op(ins.node) != helios_ir.Op.LoadPropMega || ctx.f.Operands(ii).Len() < 2 ||
        layout.MegaOffShapeId != 0 || layout.MegaOffKeyAtom != 4 {
        fail layout.CompileError.Verify()
    }
    key_atom := Trunc[u32](ins.imm)
    c_key := Trunc[i32](key_atom *% ic.MegaPropHashKeyMul)
    recv_loc := ctx.al.OperandLoc(ctx.f, ii, 0)
    dst_loc := ctx.al.OperandLoc(ctx.f, ii, 1)

    exit_lbl := try PipeExitLabelFor(ctx, ii, false)
    e := mut ctx.code.enc
    if recv_loc.kind == helios_ir.LocKind.Gpr && (helios_ir.PinnedRegs().HasGpr(recv_loc.Gpr()) || recv_loc.Gpr() == helios_ir.Gpr.R11) {
        fail layout.CompileError.Internal()
    }
    if recv_loc.kind == helios_ir.LocKind.Const {
        if int(recv_loc.at) >= ctx.f.ConstCount() {
            fail layout.CompileError.Internal()
        }
        if (ctx.f.ConstAt(Trunc[u32](recv_loc.at)).bits & 0xFFFF_FFFF) == 0 {
            e.JmpRelax(exit_lbl)
            return
        }
    }

    r11 := masm_x64.Gpr.R11
    avoid_recv := if recv_loc.kind == helios_ir.LocKind.Gpr { PipeMasmGpr(recv_loc.Gpr()) } else { r11 }
    elem_avoid := if ctx.elem_base_valid { ctx.elem_base_gpr } else { r11 }
    var r_dst := masm_x64.Gpr.Rax
    var r_work := masm_x64.Gpr.Rax
    var dst_is_recv := false
    var dst_is_slot := false
    var need_save_dst := false
    if dst_loc.kind == helios_ir.LocKind.Gpr {
        if helios_ir.PinnedRegs().HasGpr(dst_loc.Gpr()) || dst_loc.Gpr() == helios_ir.Gpr.R11 {
            fail layout.CompileError.Internal()
        }
        r_dst = PipeMasmGpr(dst_loc.Gpr())
        dst_is_recv = recv_loc.kind == helios_ir.LocKind.Gpr && PipeMasmGpr(recv_loc.Gpr()) == r_dst
        save_dst := dst_is_recv || PipePropRegLiveAtExit(ctx.f, ctx.al, ctx.lazy_boxes, ii, r_dst)
        if !save_dst {
            r_work = r_dst
        } else if dead := PipeFindDeadGprSpan(ctx.f, ctx.al, ctx.lazy_boxes, ii, ii, r_dst, avoid_recv, elem_avoid, r11) {
            // `dead` is distinct from `r_dst`, `r_recv`, and `elem_base_gpr` and dead across `ii`: ZERO spills!
            r_work = dead
        } else {
            r_work = r_dst
            need_save_dst = true
        }
    } else if dst_loc.kind == helios_ir.LocKind.Slot {
        if dead := PipeFindDeadGprSpan(ctx.f, ctx.al, ctx.lazy_boxes, ii, ii, avoid_recv, elem_avoid, r11, r11) {
            r_dst = dead
            r_work = dead
        } else {
            r_dst = PipePickPropScratch(avoid_recv, r11)
            r_work = r_dst
            need_save_dst = true
        }
        dst_is_slot = true
    } else {
        fail layout.CompileError.Internal()
    }
    // Prefer a dead non-`r11` GPR for the mega entry pointer (`r_ent`) on GPR receivers so `LoadPropMega` NEVER
    // clobbers `r11`, preserving the block-local `ElemBase` cache across all 4 unrolled mega probes !
    var r_ent := r11
    if recv_loc.kind == helios_ir.LocKind.Gpr {
        if dead_ent := PipeFindDeadGprSpan(ctx.f, ctx.al, ctx.lazy_boxes, ii, ii, r_dst, avoid_recv, r_work, elem_avoid) {
            r_ent = dead_ent
        }
    }
    r_t1 := PipePickPropScratch4(r_dst, avoid_recv, r_work, r_ent)

    w8 := masm_x64.Width.W8
    w32 := masm_x64.Width.W32
    w64 := masm_x64.Width.W64
    r14 := masm_x64.Gpr.R14
    r15 := masm_x64.Gpr.R15

    try_way1 := e.NewLabel()
    try_way1_reload := e.NewLabel()
    hit_lbl := e.NewLabel()
    ov_lbl := e.NewLabel()
    miss_lbl := e.NewLabel()
    done_lbl := e.NewLabel()
    recv_in_aux0 := need_save_dst && dst_is_recv

    ctx.prop_slows.Push(PipePropSlow(
        kind: PipePropSlowKind.MegaSlow,
        entry: ov_lbl,
        try_way1: try_way1,
        try_way1_reload: try_way1_reload,
        hit_lbl: hit_lbl,
        miss: miss_lbl,
        done: done_lbl,
        exit_lbl: exit_lbl,
        key_atom: key_atom,
        r_dst: r_dst,
        r_work: r_work,
        r_ent: r_ent,
        r_t1: r_t1,
        recv_loc: recv_loc,
        dst_loc: dst_loc,
        restore_dst: need_save_dst,
        recv_in_aux0: recv_in_aux0,
        poly_mem_sid: false,
    )) else { fail helios_ir.LimitError() }

    if need_save_dst {
        e.MovMR(w64, PipeRspMem(PipeAuxTmp0Off), r_dst)
    }

    // 1. Guard non-zero `Index32` cage index (cage page 0 guard) and load 32-bit `shape_id` into `r_work`.
    // Empty mega entries have `kind == 0` (`!= PropKindOwnInline(1)` and `!= PropKindOwnOverflow(2)`), so
    // `shape_id == 0` always rejects cleanly at the `PropKind` check without an extra hot branch.
    match recv_loc.kind {
        .Gpr {
            r_recv := PipeMasmGpr(recv_loc.Gpr())
            e.TestRR(w32, r_recv, r_recv)
            e.JccRelax(masm_x64.Cond.E, miss_lbl)
            e.MovRM(w32, r_work, masm_x64.Mem.Indexed(r14, r_recv, masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)))
        }
        .Slot {
            e.MovRM(w32, r11, PipeSlotMem(recv_loc.at))
            e.TestRR(w32, r11, r11)
            e.JccRelax(masm_x64.Cond.E, miss_lbl)
            e.MovRM(w32, r_work, masm_x64.Mem.Indexed(r14, r11, masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)))
        }
        .Const {
            try PipeLoadGpr(e, ctx.f, r11, recv_loc, w32)
            e.TestRR(w32, r11, r11)
            e.JccRelax(masm_x64.Cond.E, miss_lbl)
            e.MovRM(w32, r_work, masm_x64.Mem.Indexed(r14, r11, masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)))
        }
        _ { fail layout.CompileError.Internal() }
    }

    // 2. 2-way Fibonacci set pointer in `r_ent`: `Cx.mega_prop_table + (((sid * 0x7F4A7C15 + C_key) & 2047) << 6)`.
    e.ImulRRI(w32, r_ent, r_work, Trunc[i32](ic.MegaPropHashShapeMul))
    e.AluRI(masm_x64.AluOp.Add, w32, r_ent, c_key)
    e.AluRI(masm_x64.AluOp.And, w32, r_ent, Trunc[i32](layout.MegaSetMask))
    e.ShiftRI(masm_x64.ShiftOp.Shl, w32, r_ent, layout.MegaSetShift)
    if !ctx.mega_table_guarded {
        e.AluMI(masm_x64.AluOp.Cmp, w64, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxMegaPropTable)), 0)
        e.JccRelax(masm_x64.Cond.E, miss_lbl)
    }
    e.AluRM(masm_x64.AluOp.Add, w64, r_ent, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxMegaPropTable)))

    // 3. Probe Way 0 (`[r_ent + 0]`) straight-line (ZERO taken jumps on Way 0 hit!); Way 1 runs out-of-line.
    // On Way 0 realm mismatch, fall back to Way 1 before bailing to `miss_lbl` .
    e.AluMR(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Plus(r_ent, Trunc[i32](layout.MegaOffShapeId)), r_work)
    e.JccRelax(masm_x64.Cond.Ne, try_way1)
    e.AluMI(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Plus(r_ent, Trunc[i32](layout.MegaOffKeyAtom)), Trunc[i32](key_atom))
    e.JccRelax(masm_x64.Cond.Ne, try_way1)
    if ctx.const_realm_id != 0 {
        e.AluMI(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Plus(r_ent, Trunc[i32](layout.MegaOffRealmId)), Trunc[i32](ctx.const_realm_id))
        e.JccRelax(masm_x64.Cond.Ne, try_way1)
    } else {
        e.MovRM(w64, r_work, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxRealm)))
        e.MovRM(w32, r_work, masm_x64.Mem.Plus(r_work, Trunc[i32](layout.RealmIndex)))
        e.AluMR(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Plus(r_ent, Trunc[i32](layout.MegaOffRealmId)), r_work)
        e.JccRelax(masm_x64.Cond.Ne, try_way1_reload)
    }

    // 4. Hit: imm8 `PropKindOwnInline` check + inline slot load.
    e.Bind(hit_lbl)
    e.AluMI(masm_x64.AluOp.Cmp, w8, masm_x64.Mem.Plus(r_ent, Trunc[i32](layout.MegaOffKind)), i32(ic.PropKindOwnInline))
    e.JccRelax(masm_x64.Cond.Ne, ov_lbl)
    e.MovRM(w32, r_work, masm_x64.Mem.Plus(r_ent, Trunc[i32](layout.MegaOffByteOff)))
    if recv_in_aux0 {
        e.MovRM(w32, r_ent, PipeRspMem(PipeAuxTmp0Off))
        e.Lea(w64, r_ent, masm_x64.Mem.Indexed(r14, r_ent, masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)))
    } else if recv_loc.kind == helios_ir.LocKind.Gpr {
        e.Lea(w64, r_ent, masm_x64.Mem.Indexed(r14, PipeMasmGpr(recv_loc.Gpr()), masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)))
    } else if recv_loc.kind == helios_ir.LocKind.Slot {
        e.MovRM(w32, r_ent, PipeSlotMem(recv_loc.at))
        e.Lea(w64, r_ent, masm_x64.Mem.Indexed(r14, r_ent, masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)))
    } else {
        try PipeLoadGpr(e, ctx.f, r_ent, recv_loc, w32)
        e.Lea(w64, r_ent, masm_x64.Mem.Indexed(r14, r_ent, masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)))
    }
    e.MovRM(w64, r_dst, masm_x64.Mem.Indexed(r_ent, r_work, masm_x64.Scale.S1, Trunc[i32](layout.ObjShapeId)))
    if dst_is_slot {
        e.MovMR(w64, PipeSlotMem(dst_loc.at), r_dst)
        if need_save_dst {
            e.MovRM(w64, r_dst, PipeRspMem(PipeAuxTmp0Off))
        }
    }
    e.Bind(done_lbl)
    if r_ent == r11 || recv_loc.kind != helios_ir.LocKind.Gpr ||
        (ctx.elem_base_valid && (r_dst == ctx.elem_base_gpr || r_work == ctx.elem_base_gpr || r_ent == ctx.elem_base_gpr)) {
        ctx.elem_base_valid = false
    }
}

// Emits queued out-of-line cold stubs for `LoadPropPoly` (A-22 failing shape_id + J27 register restore) and
// `LoadPropMega` (overflow load with cold `r_t1` save + J27 restore).
PipeEmitPropSlow(ctx: mut PipeEmitCtx, s: &PipePropSlow) {
    e := mut ctx.code.enc
    w8 := masm_x64.Width.W8
    w32 := masm_x64.Width.W32
    w64 := masm_x64.Width.W64
    r11 := masm_x64.Gpr.R11
    r14 := masm_x64.Gpr.R14
    match s.kind {
        .PolyMiss {
            e.Bind(s.entry)
            if s.poly_mem_sid {
                e.MovRM(w32, r11, masm_x64.Mem.Indexed(r14, PipeMasmGpr(s.recv_loc.Gpr()), masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)))
            } else if s.r_work != r11 {
                e.MovRR(w32, r11, s.r_work)
            }
            if s.restore_dst {
                e.MovRM(w64, s.r_dst, PipeRspMem(PipeAuxTmp0Off))
            }
            e.JmpRelax(s.exit_lbl)
        }
        .MegaSlow {
            // Out-of-line Way 1 probe (`[r11 + 32]`): keeps Way 0 hits straight-line with zero taken jumps.
            if ctx.const_realm_id == 0 {
                // Way 0 matched `(shape_id, key_atom)` from another realm, so `r_work` holds `realm_id`:
                // reload `shape_id` into `r_work` before probing Way 1 .
                e.Bind(s.try_way1_reload)
                if s.recv_in_aux0 {
                    e.MovRM(w32, s.r_work, PipeRspMem(PipeAuxTmp0Off))
                    e.MovRM(w32, s.r_work, masm_x64.Mem.Indexed(r14, s.r_work, masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)))
                } else if s.recv_loc.kind == helios_ir.LocKind.Gpr {
                    e.MovRM(w32, s.r_work, masm_x64.Mem.Indexed(r14, PipeMasmGpr(s.recv_loc.Gpr()), masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)))
                } else if s.recv_loc.kind == helios_ir.LocKind.Slot {
                    e.MovRM(w32, s.r_work, PipeSlotMem(s.recv_loc.at))
                    e.MovRM(w32, s.r_work, masm_x64.Mem.Indexed(r14, s.r_work, masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)))
                } else {
                    e.MovRI(w32, s.r_work, Trunc[i32](ctx.f.ConstAt(Trunc[u32](s.recv_loc.at)).bits))
                    e.MovRM(w32, s.r_work, masm_x64.Mem.Indexed(r14, s.r_work, masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)))
                }
            }
            e.Bind(s.try_way1)
            e.AluRI(masm_x64.AluOp.Add, w64, s.r_ent, Trunc[i32](layout.MegaEntryBytes))
            e.AluMR(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Plus(s.r_ent, Trunc[i32](layout.MegaOffShapeId)), s.r_work)
            e.JccRelax(masm_x64.Cond.Ne, s.miss)
            e.AluMI(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Plus(s.r_ent, Trunc[i32](layout.MegaOffKeyAtom)), Trunc[i32](s.key_atom))
            e.JccRelax(masm_x64.Cond.Ne, s.miss)
            if ctx.const_realm_id != 0 {
                e.AluMI(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Plus(s.r_ent, Trunc[i32](layout.MegaOffRealmId)), Trunc[i32](ctx.const_realm_id))
                e.JccRelax(masm_x64.Cond.E, s.hit_lbl)
                e.JmpRelax(s.miss)
            } else {
                r15 := masm_x64.Gpr.R15
                e.MovRM(w64, s.r_work, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxRealm)))
                e.MovRM(w32, s.r_work, masm_x64.Mem.Plus(s.r_work, Trunc[i32](layout.RealmIndex)))
                e.AluMR(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Plus(s.r_ent, Trunc[i32](layout.MegaOffRealmId)), s.r_work)
                e.JccRelax(masm_x64.Cond.E, s.hit_lbl)
                e.JmpRelax(s.miss)
            }

            // Out-of-line `PropKindOwnOverflow` fast path (`ov != 0 && overflow_idx < ov_cap`).
            // Uses `s.r_ent` instead of `r11` so returning to `s.done` never corrupts `r11` `ElemBase` !
            ov_miss := e.NewLabel()
            e.Bind(s.entry)
            e.AluMI(masm_x64.AluOp.Cmp, w8, masm_x64.Mem.Plus(s.r_ent, Trunc[i32](layout.MegaOffKind)), i32(ic.PropKindOwnOverflow))
            e.JccRelax(masm_x64.Cond.Ne, s.miss)
            e.MovMR(w64, PipeRspMem(PipeAuxTmp1Off), s.r_t1)
            if s.recv_in_aux0 {
                e.MovRM(w32, s.r_t1, PipeRspMem(PipeAuxTmp0Off))
            } else if s.recv_loc.kind == helios_ir.LocKind.Gpr {
                e.MovRR(w32, s.r_t1, PipeMasmGpr(s.recv_loc.Gpr()))
            } else if s.recv_loc.kind == helios_ir.LocKind.Slot {
                e.MovRM(w32, s.r_t1, PipeSlotMem(s.recv_loc.at))
            } else {
                e.MovRI(w32, s.r_t1, Trunc[i32](ctx.f.ConstAt(Trunc[u32](s.recv_loc.at)).bits))
            }
            e.MovRM(w32, s.r_t1, masm_x64.Mem.Indexed(r14, s.r_t1, masm_x64.Scale.S8, Trunc[i32](layout.ObjOverflow)))
            e.TestRR(w32, s.r_t1, s.r_t1)
            e.JccRelax(masm_x64.Cond.E, ov_miss)
            e.MovRM(w32, s.r_work, masm_x64.Mem.Plus(s.r_ent, Trunc[i32](layout.MegaOffOverflowIdx)))
            e.AluRM(masm_x64.AluOp.Cmp, w32, s.r_work, masm_x64.Mem.Indexed(r14, s.r_t1, masm_x64.Scale.S8, Trunc[i32](layout.OverflowCap)))
            e.JccRelax(masm_x64.Cond.Ae, ov_miss)
            e.Lea(w64, s.r_ent, masm_x64.Mem.Indexed(r14, s.r_t1, masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)))
            e.MovRM(w64, s.r_dst, masm_x64.Mem.Indexed(s.r_ent, s.r_work, masm_x64.Scale.S8, Trunc[i32](layout.OverflowHeaderBytes)))
            if s.dst_loc.kind == helios_ir.LocKind.Slot {
                e.MovMR(w64, PipeSlotMem(s.dst_loc.at), s.r_dst)
                if s.restore_dst {
                    e.MovRM(w64, s.r_dst, PipeRspMem(PipeAuxTmp0Off))
                }
            }
            e.MovRM(w64, s.r_t1, PipeRspMem(PipeAuxTmp1Off))
            e.JmpRelax(s.done)

            // Cold miss stub: restore borrowed scratch (overflow path) + saved dst before jumping to exit descriptor.
            e.Bind(ov_miss)
            e.MovRM(w64, s.r_t1, PipeRspMem(PipeAuxTmp1Off))
            e.Bind(s.miss)
            if s.restore_dst {
                e.MovRM(w64, s.r_dst, PipeRspMem(PipeAuxTmp0Off))
            }
            e.JmpRelax(s.exit_lbl)
        }
    }
}

// Emits Tier B inline 2-way megamorphic probe at the start of `PipeEmitMegaGetStub` (`CallStub` clobbers
// `ShimCallClobbers`: rax, r8, r9, r10, r11 are all free and disjoint from `r_recv` = `rdx` (Win64) / `rsi` (SysV)).
// Preserves `r_recv` untouched on every miss path so fallback `HeliosClusterMegaGet(cx, recv, key_atom)` runs cleanly;
// on hit returns result directly in `rax` and jumps to `done` (bypassing call, sentinel check, and dep check).
PipeEmitMegaGetFastProbe(ctx: mut PipeEmitCtx, r_recv: masm_x64.Gpr, key_atom: u32, done: masm_x64.Label) {
    e := mut ctx.code.enc
    w8 := masm_x64.Width.W8
    w32 := masm_x64.Width.W32
    w64 := masm_x64.Width.W64
    rax := masm_x64.Gpr.Rax
    r8 := masm_x64.Gpr.R8
    r9 := masm_x64.Gpr.R9
    r10 := masm_x64.Gpr.R10
    r11 := masm_x64.Gpr.R11
    r14 := masm_x64.Gpr.R14
    r15 := masm_x64.Gpr.R15

    c_key := Trunc[i32](key_atom *% ic.MegaPropHashKeyMul)
    try_way1 := e.NewLabel()
    hit_lbl := e.NewLabel()
    check_ov := e.NewLabel()
    slow_lbl := e.NewLabel()

    // 1. Object tag check & non-zero cage index in `eax`.
    e.MovRR(w64, r11, r_recv)
    e.ShiftRI(masm_x64.ShiftOp.Shr, w64, r11, 48)
    e.AluRI(masm_x64.AluOp.Cmp, w32, r11, Trunc[i32](word.TagObject))
    e.JccRelax(masm_x64.Cond.Ne, slow_lbl)
    e.MovRR(w32, rax, r_recv)
    e.TestRR(w32, rax, rax)
    e.JccRelax(masm_x64.Cond.E, slow_lbl)

    // 2. Load `Cx.mega_prop_table` into `r9` and receiver `shape_id` into `r8d`.
    e.MovRM(w64, r9, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxMegaPropTable)))
    e.TestRR(w64, r9, r9)
    e.JccRelax(masm_x64.Cond.E, slow_lbl)
    e.MovRM(w32, r8, masm_x64.Mem.Indexed(r14, rax, masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)))
    e.TestRR(w32, r8, r8)
    e.JccRelax(masm_x64.Cond.E, slow_lbl)

    // 3. 2-way Fibonacci hash set pointer `r9 = mega_prop_table + (((sid * 0x7F4A7C15 + C_key) & 2047) << 6)`.
    e.ImulRRI(w32, r11, r8, Trunc[i32](ic.MegaPropHashShapeMul))
    e.AluRI(masm_x64.AluOp.Add, w32, r11, c_key)
    e.AluRI(masm_x64.AluOp.And, w32, r11, Trunc[i32](layout.MegaSetMask))
    e.ShiftRI(masm_x64.ShiftOp.Shl, w32, r11, layout.MegaSetShift)
    e.AluRR(masm_x64.AluOp.Add, w64, r9, r11)

    // 4. Current realm id (imm32 when guarded in prologue, else `[[r15 + CxRealm] + RealmIndex]`) and packed `(key_atom << 32) | shape_id`.
    k_key_hi := e.Const64(u64(key_atom) << 32)
    e.AluRM(masm_x64.AluOp.Or, w64, r8, masm_x64.Mem.Rip(k_key_hi))
    if ctx.const_realm_id == 0 {
        e.MovRM(w64, r10, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxRealm)))
        e.MovRM(w32, r10, masm_x64.Mem.Plus(r10, Trunc[i32](layout.RealmIndex)))
    }

    // 5. Probe Way 0, then Way 1 (single 64-bit aligned compare covers both `shape_id` and `key_atom`).
    e.AluMR(masm_x64.AluOp.Cmp, w64, masm_x64.Mem.Plus(r9, Trunc[i32](layout.MegaOffShapeId)), r8)
    e.JccRelax(masm_x64.Cond.Ne, try_way1)
    if ctx.const_realm_id != 0 {
        e.AluMI(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Plus(r9, Trunc[i32](layout.MegaOffRealmId)), Trunc[i32](ctx.const_realm_id))
    } else {
        e.AluMR(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Plus(r9, Trunc[i32](layout.MegaOffRealmId)), r10)
    }
    e.JccRelax(masm_x64.Cond.E, hit_lbl)

    e.Bind(try_way1)
    e.AluRI(masm_x64.AluOp.Add, w64, r9, Trunc[i32](layout.MegaEntryBytes))
    e.AluMR(masm_x64.AluOp.Cmp, w64, masm_x64.Mem.Plus(r9, Trunc[i32](layout.MegaOffShapeId)), r8)
    e.JccRelax(masm_x64.Cond.Ne, slow_lbl)
    if ctx.const_realm_id != 0 {
        e.AluMI(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Plus(r9, Trunc[i32](layout.MegaOffRealmId)), Trunc[i32](ctx.const_realm_id))
    } else {
        e.AluMR(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Plus(r9, Trunc[i32](layout.MegaOffRealmId)), r10)
    }
    e.JccRelax(masm_x64.Cond.Ne, slow_lbl)

    // 6. Hit: inline or overflow own property load into `rax`, jump to `done`.
    e.Bind(hit_lbl)
    e.MovzxRM(w32, r11, w8, masm_x64.Mem.Plus(r9, Trunc[i32](layout.MegaOffKind)))
    e.AluRI(masm_x64.AluOp.Cmp, w32, r11, i32(ic.PropKindOwnInline))
    e.JccRelax(masm_x64.Cond.Ne, check_ov)
    e.MovRM(w32, r11, masm_x64.Mem.Plus(r9, Trunc[i32](layout.MegaOffByteOff)))
    e.Lea(w64, r9, masm_x64.Mem.Indexed(r14, rax, masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)))
    e.MovRM(w64, rax, masm_x64.Mem.Indexed(r9, r11, masm_x64.Scale.S1, Trunc[i32](layout.ObjShapeId)))
    e.JmpRelax(done)

    e.Bind(check_ov)
    e.AluRI(masm_x64.AluOp.Cmp, w32, r11, i32(ic.PropKindOwnOverflow))
    e.JccRelax(masm_x64.Cond.Ne, slow_lbl)
    e.MovRM(w32, r10, masm_x64.Mem.Indexed(r14, rax, masm_x64.Scale.S8, Trunc[i32](layout.ObjOverflow)))
    e.TestRR(w32, r10, r10)
    e.JccRelax(masm_x64.Cond.E, slow_lbl)
    e.MovRM(w32, r11, masm_x64.Mem.Plus(r9, Trunc[i32](layout.MegaOffOverflowIdx)))
    e.AluRM(masm_x64.AluOp.Cmp, w32, r11, masm_x64.Mem.Indexed(r14, r10, masm_x64.Scale.S8, Trunc[i32](layout.OverflowCap)))
    e.JccRelax(masm_x64.Cond.Ae, slow_lbl)
    e.Lea(w64, r9, masm_x64.Mem.Indexed(r14, r10, masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)))
    e.MovRM(w64, rax, masm_x64.Mem.Indexed(r9, r11, masm_x64.Scale.S8, Trunc[i32](layout.OverflowHeaderBytes)))
    e.JmpRelax(done)

    e.Bind(slow_lbl)
}

// Peephole for `TagMacro(TagTest(Int32/Object/String/Symbol/BigInt)) + Test32(d, d) + ExitIf(Cond.E)` :
// fuses all 3 into `mov d, a; shr d, 32; cmp d32, Hi*; jne exit_lbl` when `d` is a dead-after-exit GPR distinct
// from `a` and not read by `ExitIf`'s frame state (J27-sound). Eliminates 4 instructions AND never clobbers `r11`,
// preserving the block-local `ElemBase` cache across `CheckTag` guards inside unrolled loops!
PipeTryEmitTagGuard3Op(ctx: mut PipeEmitCtx, blk: &helios_ir.MachBlock, k: int, ii: u32): layout.CompileError!bool {
    if k + 2 >= int(blk.ninsts) {
        return false
    }
    f := ctx.f
    al := ctx.al
    ins0 := f.InstAt(ii)
    if ins0.op != u16(MopX64.TagMacro) {
        return false
    }
    op0 := Cast[helios_ir.Op](Trunc[u16](ins0.imm & 0xFFFF))
    if op0 != helios_ir.Op.TagTest {
        return false
    }
    tag_imm := Trunc[u8]((ins0.imm >> 16) & 0xFF)
    if int(tag_imm) >= helios_ir.TagKindCount {
        return false
    }
    hi_word := match Cast[helios_ir.TagKind](tag_imm) {
        .Int32 { word.HiInt32 }
        .Object { word.HiObject }
        .String { word.HiString }
        .Symbol { word.HiSymbol }
        .BigInt { word.HiBigInt }
        _ { return false }
    }
    ins1 := f.InstAt(ii + 1)
    ins2 := f.InstAt(ii + 2)
    if ins1.op != u16(MopX64.Test32) || ins2.op != u16(MopX64.ExitIf) || ins2.imm != u64(u8(masm_x64.Cond.E)) {
        return false
    }
    if al.MovesAt(helios_ir.PointAfter(ii)).Len() != 0 ||
        al.MovesAt(helios_ir.PointBefore(ii + 1)).Len() != 0 ||
        al.MovesAt(helios_ir.PointAfter(ii + 1)).Len() != 0 ||
        al.MovesAt(helios_ir.PointBefore(ii + 2)).Len() != 0 {
        return false
    }
    ops0 := f.Operands(ii)
    ops1 := f.Operands(ii + 1)
    ops2 := f.Operands(ii + 2)
    if ops0.Len() != 2 || ops1.Len() != 2 {
        return false
    }
    a_loc := al.OperandLoc(f, ii, 0)
    d_loc := al.OperandLoc(f, ii, 1)
    if a_loc.kind != helios_ir.LocKind.Gpr || d_loc.kind != helios_ir.LocKind.Gpr ||
        a_loc.Gpr() == helios_ir.Gpr.R11 || d_loc.Gpr() == helios_ir.Gpr.R11 ||
        a_loc.Same(d_loc) || IselBadLocation(a_loc) || IselBadLocation(d_loc) {
        return false
    }
    if !ops1[0].loc.Same(d_loc) || !ops1[1].loc.Same(d_loc) {
        return false
    }
    // J27 soundness: `d_loc` must not hold any live value in `ExitIf`'s frame-state operands or a sunk box source.
    for ko in 0..ops2.Len() {
        if al.OperandLoc(f, ii + 2, ko).Same(d_loc) {
            return false
        }
    }
    if PipeLazyBoxSourceGprAtExit(f, al, ctx.lazy_boxes, ii + 2, PipeMasmGpr(d_loc.Gpr())) {
        return false
    }
    // `d_vreg` must be dead after `ExitIf` (no subsequent instruction or move reads the 0/1 bool result).
    d_vreg := ops0[1].vreg
    pa := helios_ir.PointAfter(ii + 2)
    if !al.LocationAt(d_vreg, pa).IsNone() {
        return false
    }
    for m in al.MovesAt(pa) {
        if m.src.Same(d_loc) {
            return false
        }
    }
    desc := ctx.exits.DescriptorOf(ii + 2)
    if desc == helios_ir.NoMachIndex || int(desc) >= ctx.exit_labels.Len() {
        return false
    }
    exit_lbl := try PipeExitLabelFor(ctx, ii + 2, false)
    a_gpr := PipeMasmGpr(a_loc.Gpr())
    d_gpr := PipeMasmGpr(d_loc.Gpr())
    e := mut ctx.code.enc
    e.MovRR(masm_x64.Width.W64, d_gpr, a_gpr)
    e.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W64, d_gpr, 32)
    e.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, d_gpr, Trunc[i32](hi_word))
    e.JccRelax(masm_x64.Cond.Ne, exit_lbl)
    if ctx.elem_base_valid && d_gpr == ctx.elem_base_gpr {
        ctx.elem_base_valid = false
    }
    return true
}

// Peephole for `BoxMacro(BoxInt32 | BoxIndex)` when both source and destination are GPRs (`!= r11`): writes
// `d_gpr` directly (`mov d32, a32; or d64, [rip + tag]`) without clobbering `r11`, preserving the block-local
// `ElemBase` cache across `BoxIndex` / `BoxInt32` .
PipeTryEmitBoxGprDirect(ctx: mut PipeEmitCtx, ii: u32): bool {
    f := ctx.f
    al := ctx.al
    ins := f.InstAt(ii)
    if ins.op != u16(MopX64.BoxMacro) || f.Operands(ii).Len() != 2 {
        return false
    }
    op := Cast[helios_ir.Op](Trunc[u16](ins.imm & 0xFFFF))
    if op != helios_ir.Op.BoxInt32 && op != helios_ir.Op.BoxIndex {
        return false
    }
    a_loc := al.OperandLoc(f, ii, 0)
    d_loc := al.OperandLoc(f, ii, 1)
    if a_loc.kind != helios_ir.LocKind.Gpr || d_loc.kind != helios_ir.LocKind.Gpr ||
        a_loc.Gpr() == helios_ir.Gpr.R11 || d_loc.Gpr() == helios_ir.Gpr.R11 ||
        IselBadLocation(a_loc) || IselBadLocation(d_loc) {
        return false
    }
    tag := if op == helios_ir.Op.BoxInt32 {
        word.TagInt32
    } else {
        tag_imm := Trunc[u8]((ins.imm >> 16) & 0xFF)
        match Cast[helios_ir.TagKind](tag_imm) {
            .String { word.TagString }
            .Symbol { word.TagSymbol }
            .BigInt { word.TagBigInt }
            _ { word.TagObject }
        }
    }
    a_gpr := PipeMasmGpr(a_loc.Gpr())
    d_gpr := PipeMasmGpr(d_loc.Gpr())
    e := mut ctx.code.enc
    e.MovRR(masm_x64.Width.W32, d_gpr, a_gpr)
    k := e.Const64(u64(tag) << 48)
    e.AluRM(masm_x64.AluOp.Or, masm_x64.Width.W64, d_gpr, masm_x64.Mem.Rip(k))
    if ctx.elem_base_valid && d_gpr == ctx.elem_base_gpr {
        ctx.elem_base_valid = false
    }
    return true
}

// Peephole for `MemMacro(Op.LoadElement | Op.StoreElement)` when the array's `elems` store pointer was spilled
// to a stack slot (`s_loc.kind == Slot`) and operand 2 (`dst` / `val`) is a GPR (`CellInt32`, `CellRef32`,
// `CellAny`; ): caches `r11 = r14 + elems*8 + (ElemsStart << scale) + ElemsHeaderBytes` keyed by
// `(elem_base_gpr == R11, elem_base_slot == s_loc.at, elem_base_scale == scale)`. Eliminates
// `PipeEmitElemByteOffset`'s 2 store-forwarding stalls and shares `[r11 + idx*scale]` across loads & stores!
PipeTryEmitSlotElemLoadElemBase(ctx: mut PipeEmitCtx, ii: u32): layout.CompileError!bool {
    f := ctx.f
    al := ctx.al
    ins := f.InstAt(ii)
    if ins.op != u16(MopX64.MemMacro) || ins.node == helios_ir.NoNode || int(ins.node) >= ctx.g.NodeCount() ||
        f.Operands(ii).Len() < 3 {
        return false
    }
    op := ctx.g.Op(ins.node)
    is_store := op == helios_ir.Op.StoreElement
    if op != helios_ir.Op.LoadElement && !is_store {
        return false
    }
    s_loc := al.OperandLoc(f, ii, 0)
    i_loc := al.OperandLoc(f, ii, 1)
    d_loc := al.OperandLoc(f, ii, 2)
    if s_loc.kind != helios_ir.LocKind.Slot || d_loc.kind != helios_ir.LocKind.Gpr ||
        d_loc.Gpr() == helios_ir.Gpr.R11 || IselBadLocation(d_loc) {
        return false
    }
    cell := elements.CellOf(Trunc[u8](ins.imm))
    if cell == elements.CellDouble {
        return false
    }
    scale: u8 = if cell == elements.CellInt32 || cell == elements.CellRef32 { 2 } else { 3 }
    w := if cell == elements.CellAny { masm_x64.Width.W64 } else { masm_x64.Width.W32 }
    r11 := masm_x64.Gpr.R11
    d_gpr := PipeMasmGpr(d_loc.Gpr())
    var i_gpr_opt := r11
    var mem := masm_x64.Mem.At(r11)
    match i_loc.kind {
        .Gpr {
            i_gpr := PipeMasmGpr(i_loc.Gpr())
            if i_gpr == r11 || IselBadLocation(i_loc) {
                return false
            }
            i_gpr_opt = i_gpr
            mem = masm_x64.Mem.Indexed(r11, i_gpr, Cast[masm_x64.Scale](scale), IselNoDisp)
        }
        .Const {
            if int(i_loc.at) >= f.ConstCount() {
                fail layout.CompileError.Internal()
            }
            iv := u64(Trunc[u32](f.ConstAt(Trunc[u32](i_loc.at)).bits))
            off := iv << scale
            if off > 0x7FFF_FFFF {
                return false
            }
            mem = masm_x64.Mem.Plus(r11, Trunc[i32](off))
        }
        _ { return false }
    }
    e := mut ctx.code.enc
    if !(ctx.elem_base_valid && ctx.elem_base_gpr == r11 && ctx.elem_base_slot == s_loc.at && ctx.elem_base_scale == scale) {
        w32 := masm_x64.Width.W32
        w64 := masm_x64.Width.W64
        r14 := masm_x64.Gpr.R14
        var t_gpr := d_gpr
        var save_t := false
        if is_store || d_gpr == i_gpr_opt {
            if dead := PipeFindDeadGpr(f, al, ctx.lazy_boxes, ii, d_gpr, i_gpr_opt, r11) {
                t_gpr = dead
            } else {
                t_gpr = PipePickPropScratch3(d_gpr, i_gpr_opt, r11)
                save_t = true
            }
        }
        if save_t {
            e.MovMR(w64, PipeRspMem(PipeAuxTmp0Off), t_gpr)
        }
        e.MovRM(w32, t_gpr, PipeSlotMem(s_loc.at))
        e.MovRM(w32, r11, masm_x64.Mem.Indexed(r14, t_gpr, masm_x64.Scale.S8, Trunc[i32](layout.ElemsStart)))
        e.ShiftRI(masm_x64.ShiftOp.Shl, w64, r11, scale)
        e.Lea(w64, r11, masm_x64.Mem.Indexed(r11, t_gpr, masm_x64.Scale.S8, IselNoDisp))
        e.Lea(w64, r11, masm_x64.Mem.Indexed(r14, r11, masm_x64.Scale.S1, Trunc[i32](layout.ElemsHeaderBytes)))
        if save_t {
            e.MovRM(w64, t_gpr, PipeRspMem(PipeAuxTmp0Off))
        }
        ctx.elem_base_valid = true
        ctx.elem_base_gpr = r11
        ctx.elem_base_slot = s_loc.at
        ctx.elem_base_scale = scale
    }
    if is_store {
        e.MovMR(w, mem, d_gpr)
    } else {
        e.MovRM(w, d_gpr, mem)
    }
    return true
}
