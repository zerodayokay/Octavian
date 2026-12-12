// Why: All Helios x86-64 calls need consistent argument placement and exit state.
// What: Direct, host, inline cache, runtime and JavaScript call lowering.
// How: Stage arguments in ABI locations and register stack maps at each return PC.

import helios
import helios_ir
import layout
import masm
import masm_x64
import oct_exec.ic
import oct_heap.barrier
import oct_heap.cage
import oct_front.spectrum.ops
import oct_heap.word

// A cage index counts eight-byte granules. A smaller XOR of two reference
// words means their tags and block numbers agree, including the generation.
const GlobalBlockGranules: i32 = Trunc[i32](cage.BlockSize >> 3)

// CT4.7 / 12-jit.md 3.8: after any call in a dependency-guarded Helios frame, verify our `DepEntry` byte is
// still `DepValid` (using scratch `r11`, preserving call return value in `rax`) and take the lazy exit if invalidated.
PipeEmitPostCallDepCheck(ctx: mut PipeEmitCtx, ii: u32) {
    if !ctx.opts.dep_entry || !ctx.has_exit_save {
        return
    }
    desc := ctx.exits.DescriptorOf(ii)
    if desc == helios_ir.NoMachIndex || int(desc) >= ctx.exit_labels.Len() {
        return
    }
    ctx.exit_used[int(desc)] = true
    ctx.frame.DependencyTest(mut ctx.code, ctx.opts.code_index, masm_x64.Gpr.R11, ctx.exit_labels[int(desc)])
}

// Cycle-safe parallel move of 3 64-bit call arguments into C-ABI registers `PipeAbiArgReg(abi, 1..3)`.
// Uses scratch `r11` (never an ABI arg register on Win64 or SysV) to break any register cycle; emits 0 moves
// when `mach_lift` has already placed all 3 operands in their target registers.
PipeEmitDirectCallArgs3(
    e: mut masm_x64.Enc,
    f: &helios_ir.MachFunc,
    abi: helios_ir.Abi,
    locs: [3]helios_ir.Location,
): layout.CompileError!void {
    w64 := masm_x64.Width.W64
    r11 := masm_x64.Gpr.R11
    dst: [3]masm_x64.Gpr = [PipeAbiArgReg(abi, 1), PipeAbiArgReg(abi, 2), PipeAbiArgReg(abi, 3)]
    var src_is_gpr: [3]bool = [false, false, false]
    var src_gpr: [3]masm_x64.Gpr = [r11, r11, r11]
    var done: [3]bool = [false, false, false]

    for i in 0..3 {
        if locs[i].kind == helios_ir.LocKind.Gpr {
            g := PipeMasmGpr(locs[i].Gpr())
            if g == dst[i] {
                done[i] = true
            } else {
                src_is_gpr[i] = true
                src_gpr[i] = g
            }
        }
    }

    for _ in 0..6 {
        var moved := false
        for i in 0..3 {
            if done[i] || !src_is_gpr[i] {
                continue
            }
            var clobbers_pending := false
            for j in 0..3 {
                if !done[j] && src_is_gpr[j] && src_gpr[j] == dst[i] {
                    clobbers_pending = true
                    break
                }
            }
            if !clobbers_pending {
                e.MovRR(w64, dst[i], src_gpr[i])
                done[i] = true
                moved = true
                break
            }
        }
        if moved {
            continue
        }
        var broke_cycle := false
        for i in 0..3 {
            if !done[i] && src_is_gpr[i] {
                saved := src_gpr[i]
                e.MovRR(w64, r11, saved)
                for j in 0..3 {
                    if !done[j] && src_is_gpr[j] && src_gpr[j] == saved {
                        src_gpr[j] = r11
                    }
                }
                broke_cycle = true
                break
            }
        }
        if !broke_cycle {
            break
        }
    }

    for i in 0..3 {
        if !done[i] {
            try PipeLoadGpr(e, f, dst[i], locs[i], w64)
        }
    }
}

// ---- CallFast (LowHostEntryBit fast host call with StackMap; non-host JS CallFast fails closed per [N-Promote-1]) ----

PipeEmitCallFast(ctx: mut PipeEmitCtx, ii: u32): layout.CompileError!void {
    ins := ctx.f.InstAt(ii)
    if ins.node == helios_ir.NoNode || int(ins.node) >= ctx.g.NodeCount() {
        fail layout.CompileError.Internal()
    }
    f := ctx.f
    al := ctx.al
    nins := ctx.g.InputCount(ins.node)
    if ctx.uses_ymm {
        ctx.code.enc.Vzeroupper()
    }
    if !helios.LowIsHostEntry(ins.imm) {
        // `[N-Promote-1]`: Helios fast-entry prologues (`FastArgGpr`) are not yet emitted; fail closed so enabling
        // `js_fast` cannot silently jump into a default-entry prologue with mismatched calling convention.
        fail helios_ir.UnsupportedError()
    }
    // Bound host `fast_ok` call (06 B1/B3): direct 3-arg RegExp leaf passes `(cx, callee, this, arg0)` in
    // C-ABI registers with zero stack staging (`W3B`); other host fast calls stage `(callee, this, args...)`.
    host_idx := Trunc[u32](ins.imm & ~helios.LowHostEntryBit)
    abi := ctx.opts.abi
    ret := ctx.code.enc.NewLabel()
    done := ctx.code.enc.NewLabel()
    hint := Trunc[u32]((ins.imm & ~helios.LowHostEntryBit) >> 32)
    target := hint & layout.DescriptorIndexMask
    kind := hint >> layout.DescriptorKindShift
    if PipeDirectLeafId(host_idx) != 0 && nins == 3 {
        locs: [3]helios_ir.Location = [al.OperandLoc(f, ii, 0), al.OperandLoc(f, ii, 1), al.OperandLoc(f, ii, 2)]
        try PipeEmitDirectCallArgs3(mut ctx.code.enc, f, abi, locs)
        if host_idx == helios.LowHostBuiltinDirect && target != 0 {
            for i in 0..3 {
                ctx.code.enc.MovMR(masm_x64.Width.W64, PipeRspMem(PipeAuxTmp0Off + i * layout.FrameWordBytes), PipeAbiArgReg(abi, i + 1))
            }
            if kind == helios.HintWrite {
                PipeIndexWrite(mut ctx.code.enc, masm_x64.Gpr.Rsp, Trunc[i32](PipeAuxTmp0Off), target, false, done)
            } else {
                PipeIndexRead(mut ctx.code.enc, target, kind, done)
            }
            for i in 0..3 {
                ctx.code.enc.MovRM(masm_x64.Width.W64, PipeAbiArgReg(abi, i + 1), PipeRspMem(PipeAuxTmp0Off + i * layout.FrameWordBytes))
            }
        }
        ctx.code.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxExitFp)), masm_x64.Gpr.Rbp)
        ctx.code.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Mem.Rip(ret))
        ctx.code.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxExitPc)), masm_x64.Gpr.Rax)
        ctx.code.enc.MovRR(masm_x64.Width.W64, PipeAbiArgReg(abi, 0), masm_x64.Gpr.R15)
        leaf_id := PipeDirectLeafId(host_idx)
        rx_slot := ctx.code.enc.Abs64(masm_x64.RelocKind.Abs64Cluster, leaf_id)
        ctx.code.CallM(masm_x64.Mem.Rip(rx_slot))
    } else if host_idx == helios.LowHostWasmDirect && nins >= 2 && nins <= 6 {
        try PipeEmitWasmDirectCall(ctx, ii, nins)
        return
    } else if (host_idx & helios.LowHostCreateClosureBit) != 0 && nins >= 2 {
        child_fn := host_idx & helios.LowHostCreateClosureFnMask
        ncap := nins - 2
        for k in 0..ncap {
            slot_off := ctx.js_call_off + k * layout.FrameWordBytes
            try PipeEmitStoreWordToSlot(mut ctx.code.enc, f, al.OperandLoc(f, ii, k + 2), slot_off)
        }
        ctx.code.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxExitFp)), masm_x64.Gpr.Rbp)
        ctx.code.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Mem.Rip(ret))
        ctx.code.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxExitPc)), masm_x64.Gpr.Rax)
        ctx.code.enc.MovRR(masm_x64.Width.W64, PipeAbiArgReg(abi, 0), masm_x64.Gpr.R15)
        ctx.code.enc.MovRI(masm_x64.Width.W32, PipeAbiArgReg(abi, 1), Trunc[i32](child_fn))
        ctx.code.enc.Lea(masm_x64.Width.W64, PipeAbiArgReg(abi, 2), masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, Trunc[i32](ctx.js_call_off)))
        ctx.code.enc.MovRI(masm_x64.Width.W32, PipeAbiArgReg(abi, 3), Trunc[i32](ncap))
        cc_slot := ctx.code.enc.Abs64(masm_x64.RelocKind.Abs64Cluster, HeliosClusterCreateClosure)
        ctx.code.CallM(masm_x64.Mem.Rip(cc_slot))
    } else {
        if PipeIsBuiltinLeaf(host_idx) {
            // The builtin shim id with another input count names no host-table entry: fail closed.
            fail layout.CompileError.Internal()
        }
        for k in 0..nins {
            slot_off := ctx.js_call_off + k * layout.FrameWordBytes
            try PipeEmitStoreWordToSlot(mut ctx.code.enc, f, al.OperandLoc(f, ii, k), slot_off)
        }
        if host_idx == helios.LowHostStagedSet && nins == 4 && target != 0 {
            PipeIndexWrite(mut ctx.code.enc, masm_x64.Gpr.Rbp, Trunc[i32](ctx.js_call_off), target, true, done)
        }
        ctx.code.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxExitFp)), masm_x64.Gpr.Rbp)
        ctx.code.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Mem.Rip(ret))
        ctx.code.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxExitPc)), masm_x64.Gpr.Rax)
        ctx.code.enc.MovRR(masm_x64.Width.W64, PipeAbiArgReg(abi, 0), masm_x64.Gpr.R15)
        ctx.code.enc.MovRI(masm_x64.Width.W32, PipeAbiArgReg(abi, 1), Trunc[i32](host_idx))
        ctx.code.enc.Lea(masm_x64.Width.W64, PipeAbiArgReg(abi, 2), masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, Trunc[i32](ctx.js_call_off)))
        ctx.code.enc.MovRI(masm_x64.Width.W32, PipeAbiArgReg(abi, 3), Trunc[i32](nins))
        tbl := ctx.code.enc.Abs64(masm_x64.RelocKind.Abs64Cluster, HeliosClusterHostFastTable)
        ctx.code.CallM(masm_x64.Mem.Rip(tbl))
    }
    ctx.code.enc.Bind(ret)
    if (ctx.g.NodeAt(ins.node).flags & helios_ir.CallMayCollect) != 0 {
        ctx.smap_sites.Push(PipeSmapSite(label: ret, inst: ii)) else { fail helios_ir.LimitError() }
    }
    // Unconditionally test `rax` for `word.Exc`/`word.Term` on every `CallFast` leaf so even `may_throw == false`
    // host fast entries never leak raw sentinel bits on rope-flatten OOM, scratch OOM, `EntInternal`, or termination (`B-2`).
    ctx.need_sentinel = true
    PipeEmitCallResult(ctx, ii)
    ctx.code.enc.Bind(done)
}

// ---- CallStub (safe Spectrum generic-op dispatch with exact GC rooting and StackMap, [B-8]) ----

PipeEmitCallStub(ctx: mut PipeEmitCtx, ii: u32): layout.CompileError!void {
    ins := ctx.f.InstAt(ii)
    f := ctx.f
    al := ctx.al
    abi := ctx.opts.abi
    w32 := masm_x64.Width.W32
    w64 := masm_x64.Width.W64
    nins := ctx.g.InputCount(ins.node)
    if ctx.uses_ymm {
        ctx.code.enc.Vzeroupper()
    }
    // Fast O(1) megamorphic property cache leaf dispatch (`O12B`, bit 7 in high word set by `LowRayProp`).
    hi_stub := Trunc[u32](ins.imm >> 32)
    if (hi_stub & 0x80) != 0 {
        key_atom := Trunc[u32](ins.imm & 0xFFFF_FFFF)
        kind := Trunc[u8](hi_stub & 0x3F)
        if kind == ic.StubKindGet && nins == 1 && key_atom != 0 {
            try PipeEmitMegaGetStub(ctx, ii, key_atom)
            return
        }
        if kind == ic.StubKindSet && nins == 2 && key_atom != 0 {
            try PipeEmitMegaSetStub(ctx, ii, key_atom, (hi_stub & 0x40) != 0)
            return
        }
    }
    // `[B-8]`: stage IR inputs cleanly and invoke `HeliosClusterGenericOp(cx, (0xFFFF_FFFF<<32)|fs_off, stage_ptr, nins)`
    // with real `smap_words` and sentinel handling (eliminating OOB stub-table reads and mismatched `icc` ABI).
    for k in 0..nins {
        slot_off := ctx.js_call_off + k * layout.FrameWordBytes
        try PipeEmitStoreWordToSlot(mut ctx.code.enc, f, al.OperandLoc(f, ii, k), slot_off)
    }
    var pc: u32 = 0
    if ins.state != helios_ir.NoFrameState {
        pc = ctx.g.FrameStateAt(ins.state).offset
    }
    resolved_pc := DirectPc(SiteAt(ctx.bytecode_sites, AnySiteOp, pc), pc)
    packed_fb := (u64(0xFFFF_FFFF) << 32) | u64(resolved_pc)
    ret_fb := ctx.code.enc.NewLabel()
    ctx.code.enc.MovMR(w64, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxExitFp)), masm_x64.Gpr.Rbp)
    ctx.code.enc.Lea(w64, masm_x64.Gpr.Rax, masm_x64.Mem.Rip(ret_fb))
    ctx.code.enc.MovMR(w64, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxExitPc)), masm_x64.Gpr.Rax)
    ctx.code.enc.MovRR(w64, PipeAbiArgReg(abi, 0), masm_x64.Gpr.R15)
    ctx.code.enc.MovImm64(PipeAbiArgReg(abi, 1), Trunc[i64](packed_fb))
    ctx.code.enc.Lea(w64, PipeAbiArgReg(abi, 2), masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, Trunc[i32](ctx.js_call_off)))
    ctx.code.enc.MovRI(w32, PipeAbiArgReg(abi, 3), Trunc[i32](nins))
    slot_fb := ctx.code.enc.Abs64(masm_x64.RelocKind.Abs64Cluster, HeliosClusterGenericOp)
    ctx.code.CallM(masm_x64.Mem.Rip(slot_fb))
    ctx.code.enc.Bind(ret_fb)
    ctx.smap_sites.Push(PipeSmapSite(label: ret_fb, inst: ii)) else { fail helios_ir.LimitError() }
    ctx.need_sentinel = true
    PipeEmitCallResult(ctx, ii)
}

// a live module-binding read calls `HeliosClusterLdModuleVar(cx, (slot << 32) | resolved_pc)`, which
// returns an initialized binding's value directly and hands a miss or TDZ hole to the generic op at `resolved_pc`
// (which owns the throw): no frame staging, bytecode decode or `args_only` promotion on the hot path. The exit
// frame, stack map site, sentinel test and post-call dependency check are those of the generic call it replaces; a
// stack map site that cannot be recorded fails the compile like every other call site's.
PipeEmitLdModuleVar(ctx: mut PipeEmitCtx, ii: u32, mv_slot: u32, resolved_pc: u32): layout.CompileError!void {
    abi := ctx.opts.abi
    w64 := masm_x64.Width.W64
    ctx.need_sentinel = true
    ret := ctx.code.enc.NewLabel()
    ctx.code.enc.MovMR(w64, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxExitFp)), masm_x64.Gpr.Rbp)
    ctx.code.enc.Lea(w64, masm_x64.Gpr.Rax, masm_x64.Mem.Rip(ret))
    ctx.code.enc.MovMR(w64, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxExitPc)), masm_x64.Gpr.Rax)
    ctx.code.enc.MovRR(w64, PipeAbiArgReg(abi, 0), masm_x64.Gpr.R15)
    ctx.code.enc.MovImm64(PipeAbiArgReg(abi, 1), Trunc[i64]((u64(mv_slot) << 32) | u64(resolved_pc)))
    slot := ctx.code.enc.Abs64(masm_x64.RelocKind.Abs64Cluster, HeliosClusterLdModuleVar)
    ctx.code.CallM(masm_x64.Mem.Rip(slot))
    ctx.code.enc.Bind(ret)
    ctx.smap_sites.Push(PipeSmapSite(label: ret, inst: ii)) else { fail helios_ir.LimitError() }
    PipeEmitCallResult(ctx, ii)
}

// ---- CallShim (`CallGeneric` & `CallRuntime` argument marshaling + `StackMap`) ----

PipeEmitCallShim(ctx: mut PipeEmitCtx, ii: u32): layout.CompileError!void {
    ins := ctx.f.InstAt(ii)
    f := ctx.f
    al := ctx.al
    abi := ctx.opts.abi
    nins := ctx.g.InputCount(ins.node)
    if ctx.uses_ymm {
        ctx.code.enc.Vzeroupper()
    }
    if ctx.g.Op(ins.node) == helios_ir.Op.CallGeneric {
        // Stage ALL explicit IR inputs of `CallGeneric` into `[rbp + js_call_off + k*8]` so `HeliosLeafGenericOp`
        // materializes them into `lumen_fp`, executes Spectrum op at exact PC, and returns dest word in `rax`!
        for k in 0..nins {
            slot_off := ctx.js_call_off + k * layout.FrameWordBytes
            try PipeEmitStoreWordToSlot(mut ctx.code.enc, f, al.OperandLoc(f, ii, k), slot_off)
        }
        var fs_off: u32 = 0
        if ins.state != helios_ir.NoFrameState {
            fs_off = ctx.g.FrameStateAt(ins.state).offset
        }
        op32 := Trunc[u32](ins.imm)
        site := SiteAt(ctx.bytecode_sites, op32, fs_off)
        resolved_off := DirectPc(site, fs_off)
        if nins == 0 && op32 == u32(ops.OpCode(ops.Op.LdModuleVar)) {
            if mv := SlottedSite(site) {
                if mv.has_fold {
                    // an initialized module-owned `const` primitive never changes again (no throw, no
                    // safepoint, no allocation), so its read is the constant word itself, left in `rax` as the call's
                    // result would be.
                    ctx.code.enc.MovImm64(masm_x64.Gpr.Rax, Trunc[i64](mv.fold))
                    return
                }
                try PipeEmitLdModuleVar(ctx, ii, mv.slot, resolved_off)
                return
            }
        }
        // `[B-11]` + `O12B`: fast path for non-configurable, writable, non-accessor `Mutable` `SetGlobal` sites:
        // Inline primitives and same-block references outside marking.
        // Changes of block and marking use HeliosClusterStoreGlobalRef.
        fast_gs := if nins == 1 { SlottedSite(site) } else { none }
        slow_gen := ctx.code.enc.NewLabel()
        done_gen := ctx.code.enc.NewLabel()
        iter_step := nins == 3 && op32 == u32(ops.OpCode(ops.Op.IterNext))
        ascii_index := nins == 2 && op32 == u32(ops.OpCode(ops.Op.GetKeyed))
        string_cmp := nins == 2 && (op32 == u32(ops.OpCode(ops.Op.StrictEq)) || op32 == u32(ops.OpCode(ops.Op.StrictNe)))
        decimal := nins == 1 && (op32 == u32(ops.OpCode(ops.Op.ToNumber)) || op32 == u32(ops.OpCode(ops.Op.ToNumeric)))
        inline_op := iter_step || ascii_index || string_cmp || decimal
        if inline_op {
            off := Trunc[i32](ctx.js_call_off)
            if iter_step {
                PipeIteratorStep(mut ctx.code.enc, off, slow_gen, done_gen)
            } else if ascii_index {
                PipeAsciiIndex(mut ctx.code.enc, off, slow_gen, done_gen)
            } else if string_cmp {
                PipeShortEqual(mut ctx.code.enc, off, op32 == u32(ops.OpCode(ops.Op.StrictNe)), slow_gen, done_gen)
            } else {
                PipeShortDecimal(mut ctx.code.enc, off, slow_gen, done_gen)
            }
            ctx.code.enc.Bind(slow_gen)
        }
        if gs := fast_gs {
            w32 := masm_x64.Width.W32
            w64 := masm_x64.Width.W64
            r11 := masm_x64.Gpr.R11
            rax := masm_x64.Gpr.Rax
            r15 := masm_x64.Gpr.R15
            is_scope := (u64(gs.slot) & helios_ir.GlobalScopeSlotBit) != 0
            raw_slot := u64(gs.slot) & ~helios_ir.GlobalScopeSlotBit
            byte_off := raw_slot *% Cast[u64](GlobalCellStride)
            tbl_off := if is_scope { layout.RealmScriptScope } else { layout.RealmGlobalDict }
            ref_store := ctx.code.enc.NewLabel()
            ctx.code.enc.MovRM(w64, r11, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxRealm)))
            ctx.code.enc.MovImm64(rax, Trunc[i64](gs.realm_addr))
            ctx.code.enc.AluRR(masm_x64.AluOp.Cmp, w64, r11, rax)
            ctx.code.enc.JccRelax(masm_x64.Cond.Ne, slow_gen)
            ctx.code.enc.MovRM(w64, r11, masm_x64.Mem.Plus(r11, Trunc[i32](tbl_off)))
            ctx.code.enc.TestRR(w64, r11, r11)
            ctx.code.enc.JccRelax(masm_x64.Cond.E, slow_gen)
            if byte_off != 0 {
                if byte_off <= 0x7FFF_FFFF {
                    ctx.code.enc.AluRI(masm_x64.AluOp.Add, w64, r11, Trunc[i32](byte_off))
                } else {
                    k_off := ctx.code.enc.Const64(byte_off)
                    ctx.code.enc.AluRM(masm_x64.AluOp.Add, w64, r11, masm_x64.Mem.Rip(k_off))
                }
            }
            ctx.code.enc.AluMI(masm_x64.AluOp.Cmp, w32, masm_x64.Mem.Plus(r11, GlobalKeyOff), Trunc[i32](gs.key_atom))
            ctx.code.enc.JccRelax(masm_x64.Cond.Ne, slow_gen)
            ctx.code.enc.AluMI(masm_x64.AluOp.Cmp, masm_x64.Width.W8, masm_x64.Mem.Plus(r11, GlobalDeletedOff), 0)
            ctx.code.enc.JccRelax(masm_x64.Cond.Ne, slow_gen)
            ctx.code.enc.AluMI(masm_x64.AluOp.Cmp, masm_x64.Width.W8, masm_x64.Mem.Plus(r11, GlobalStateOff), GlobalStateMutable)
            ctx.code.enc.JccRelax(masm_x64.Cond.Ne, slow_gen)
            ctx.code.enc.MovzxRM(w32, rax, masm_x64.Width.W8, masm_x64.Mem.Plus(r11, GlobalAttrsOff))
            ctx.code.enc.AluRI(masm_x64.AluOp.And, w32, rax, GlobalAttrWritableOrAccessor)
            ctx.code.enc.AluRI(masm_x64.AluOp.Cmp, w32, rax, GlobalAttrWritable)
            ctx.code.enc.JccRelax(masm_x64.Cond.Ne, slow_gen)
            // Cell verified valid/writable/Mutable: check marking & heap-ref tag.
            ctx.code.enc.TestMI(masm_x64.Width.W8, masm_x64.Mem.Plus(r15, Trunc[i32](layout.CxBarrierState)), Trunc[i32](barrier.BarrierStateMarkingMask))
            ctx.code.enc.JccRelax(masm_x64.Cond.Ne, ref_store)
            ctx.code.enc.MovRM(w64, rax, masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, Trunc[i32](ctx.js_call_off)))
            ctx.code.enc.MovRR(w64, masm_x64.Gpr.Rcx, rax)
            ctx.code.enc.ShiftRI(masm_x64.ShiftOp.Shr, w64, masm_x64.Gpr.Rcx, 48)
            ctx.code.enc.AluRI(masm_x64.AluOp.Sub, w32, masm_x64.Gpr.Rcx, Trunc[i32](word.RefBase >> 48))
            ctx.code.enc.AluRI(masm_x64.AluOp.Cmp, w32, masm_x64.Gpr.Rcx, Trunc[i32]((word.RefSpan >> 48) - 1))
            write_cell := ctx.code.enc.NewLabel()
            check_ref := ctx.code.enc.NewLabel()
            ctx.code.enc.JccRelax(masm_x64.Cond.Be, check_ref)
            ctx.code.enc.Bind(write_cell)
            ctx.code.enc.MovMR(w64, masm_x64.Mem.Plus(r11, GlobalValOff), rax)
            ctx.code.enc.MovImm64(rax, Trunc[i64](word.Undefined))
            ctx.code.enc.JmpRelax(done_gen)
            ctx.code.enc.Bind(check_ref)
            // Outside marking a trusted global needs only a nursery reminder.
            // The reminder names this slot, not the referent. If the previous
            // reference names the same block, the slot is already covered, or
            // neither is young. A tag or block change takes the full barrier.
            ctx.code.enc.MovRM(w64, masm_x64.Gpr.Rcx, masm_x64.Mem.Plus(r11, GlobalValOff))
            ctx.code.enc.AluRR(masm_x64.AluOp.Xor, w64, masm_x64.Gpr.Rcx, rax)
            ctx.code.enc.AluRI(masm_x64.AluOp.Cmp, w64, masm_x64.Gpr.Rcx, GlobalBlockGranules)
            ctx.code.enc.JccRelax(masm_x64.Cond.B, write_cell)
            // Direct non-allocating ref/SATB store helper (preserves `trusted_rem` + SATB with zero generic overhead).
            ctx.code.enc.Bind(ref_store)
            ctx.code.enc.MovRR(w64, PipeAbiArgReg(abi, 0), r15)
            ctx.code.enc.MovRI(w32, PipeAbiArgReg(abi, 1), Trunc[i32](gs.slot))
            ctx.code.enc.MovRM(w64, PipeAbiArgReg(abi, 2), masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, Trunc[i32](ctx.js_call_off)))
            slot_ref := ctx.code.enc.Abs64(masm_x64.RelocKind.Abs64Cluster, HeliosClusterStoreGlobalRef)
            ctx.code.CallM(masm_x64.Mem.Rip(slot_ref))
            ctx.code.enc.MovImm64(rax, Trunc[i64](word.Undefined))
            ctx.code.enc.JmpRelax(done_gen)
            ctx.code.enc.Bind(slow_gen)
        }
        packed := (u64(op32) << 32) | u64(resolved_off)
        ctx.need_sentinel = true
        ret := ctx.code.enc.NewLabel()
        ctx.code.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxExitFp)), masm_x64.Gpr.Rbp)
        ctx.code.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Mem.Rip(ret))
        ctx.code.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxExitPc)), masm_x64.Gpr.Rax)
        ctx.code.enc.MovRR(masm_x64.Width.W64, PipeAbiArgReg(abi, 0), masm_x64.Gpr.R15)
        ctx.code.enc.MovImm64(PipeAbiArgReg(abi, 1), Trunc[i64](packed))
        ctx.code.enc.Lea(masm_x64.Width.W64, PipeAbiArgReg(abi, 2), masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, Trunc[i32](ctx.js_call_off)))
        ctx.code.enc.MovRI(masm_x64.Width.W32, PipeAbiArgReg(abi, 3), Trunc[i32](nins))
        slot := ctx.code.enc.Abs64(masm_x64.RelocKind.Abs64Cluster, HeliosClusterGenericOp)
        ctx.code.CallM(masm_x64.Mem.Rip(slot))
        ctx.code.enc.Bind(ret)
        ctx.smap_sites.Push(PipeSmapSite(label: ret, inst: ii)) else { fail helios_ir.LimitError() }
        PipeEmitCallResult(ctx, ii)
        if fast_gs.IsSome() || inline_op {
            ctx.code.enc.Bind(done_gen)
        }
        return
    }
    // `CallRuntime`: `OsrRtValidate` invokes `ShimId.Validate` directly (no sentinel exit: `OsrBuildDepTest`
    // tests `TagTest(Sentinel)` on `rax`); other Spectrum runtime helpers (`StringEq`,
    // `StringNe`, `StringCompare`, `BigInt*`) invoke `HeliosClusterCallRuntime(cx, arg0, arg1, rt_idx)` with
    // `arg0`/`arg1` already placed in `ShimArgGpr(abi, 1..2)` by `mach_lift` (`O16`).
    if ins.imm == helios.OsrRtValidate {
        ret := try PipeEmitShimCall(abi, &ctx.frame, mut ctx.code, masm.ShimId.Validate, none)
        ctx.smap_sites.Push(PipeSmapSite(label: ret, inst: ii)) else { fail helios_ir.LimitError() }
        PipeEmitPostCallDepCheck(ctx, ii)
        return
    }
    if nins < 1 {
        r1 := PipeAbiArgReg(abi, 1)
        ctx.code.enc.AluRR(masm_x64.AluOp.Xor, masm_x64.Width.W32, r1, r1)
    }
    if nins < 2 {
        r2 := PipeAbiArgReg(abi, 2)
        ctx.code.enc.AluRR(masm_x64.AluOp.Xor, masm_x64.Width.W32, r2, r2)
    }
    try PipeEmitRuntimeCall(ctx, ii)
}

// Hot shim calls and queued slow paths need the same precise return PC,
// stack map, exception check and dependency check.
PipeEmitRuntimeCall(ctx: mut PipeEmitCtx, ii: u32): layout.CompileError!void {
    abi := ctx.opts.abi
    rt := ctx.f.InstAt(ii).imm
    ctx.need_sentinel = true
    ret := ctx.code.enc.NewLabel()
    ctx.code.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxExitFp)), masm_x64.Gpr.Rbp)
    ctx.code.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Mem.Rip(ret))
    ctx.code.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxExitPc)), masm_x64.Gpr.Rax)
    ctx.code.enc.MovRR(masm_x64.Width.W64, PipeAbiArgReg(abi, 0), masm_x64.Gpr.R15)
    ctx.code.enc.MovRI(masm_x64.Width.W32, PipeAbiArgReg(abi, 3), Trunc[i32](rt))
    slot_rt := ctx.code.enc.Abs64(masm_x64.RelocKind.Abs64Cluster, HeliosClusterCallRuntime)
    ctx.code.CallM(masm_x64.Mem.Rip(slot_rt))
    ctx.code.enc.Bind(ret)
    ctx.smap_sites.Push(PipeSmapSite(label: ret, inst: ii)) else { fail helios_ir.LimitError() }
    PipeEmitCallResult(ctx, ii)
}

// ---- CallJs & ConstructJs ----

PipeEmitCallJs(ctx: mut PipeEmitCtx, ii: u32): layout.CompileError!void {
    ins := ctx.f.InstAt(ii)
    if ins.node == helios_ir.NoNode || int(ins.node) >= ctx.g.NodeCount() {
        fail layout.CompileError.Internal()
    }
    // Call states resume after the operation. Store the call site in
    // child frames and publish it to shims which may enter JS or throw.
    var call_pc: u32 = 0
    if ins.state != helios_ir.NoFrameState {
        offset := ctx.g.FrameStateAt(ins.state).offset
        call_pc = if site := SiteAt(ctx.bytecode_sites, AnySiteOp, offset) { site.ins_pc } else { offset }
    }
    op := ctx.g.Op(ins.node)
    if op != helios_ir.Op.CallJs && op != helios_ir.Op.ConstructJs {
        fail layout.CompileError.Internal()
    }
    ninputs := ctx.g.InputCount(ins.node)
    argc := ninputs - 2
    if argc < 0 || argc > masm.JsCallMaxArgs || ctx.f.Operands(ii).Len() < ninputs {
        fail layout.CompileError.Verify()
    }
    if ctx.uses_ymm {
        ctx.code.enc.Vzeroupper()
    }
    for oi in 0..ninputs {
        slot_off := ctx.js_call_off + (oi + 1) * layout.FrameWordBytes
        try PipeEmitStoreWordToSlot(mut ctx.code.enc, ctx.f, ctx.al.OperandLoc(ctx.f, ii, oi), slot_off)
    }
    ctx.need_sentinel = true
    if op == helios_ir.Op.ConstructJs {
        ctx.code.enc.MovMI(masm_x64.Width.W32, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxLumenPc)), Trunc[i32](call_pc))
        // `HeliosClusterConstructJs(cx, stage_ptr, argc)` stages `(callee, new_target, args...)` with full exit record + StackMap!
        abi := ctx.opts.abi
        ret := ctx.code.enc.NewLabel()
        ctx.code.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxExitFp)), masm_x64.Gpr.Rbp)
        ctx.code.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Mem.Rip(ret))
        ctx.code.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxExitPc)), masm_x64.Gpr.Rax)
        ctx.code.enc.MovRR(masm_x64.Width.W64, PipeAbiArgReg(abi, 0), masm_x64.Gpr.R15)
        ctx.code.enc.Lea(masm_x64.Width.W64, PipeAbiArgReg(abi, 1), masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, Trunc[i32](ctx.js_call_off + layout.FrameWordBytes)))
        ctx.code.enc.MovRI(masm_x64.Width.W32, PipeAbiArgReg(abi, 2), Trunc[i32](argc))
        slot := ctx.code.enc.Abs64(masm_x64.RelocKind.Abs64Cluster, HeliosClusterConstructJs)
        ctx.code.CallM(masm_x64.Mem.Rip(slot))
        ctx.code.enc.Bind(ret)
        ctx.smap_sites.Push(PipeSmapSite(label: ret, inst: ii)) else { fail helios_ir.LimitError() }
        PipeEmitCallResult(ctx, ii)
        return
    }
    callee_off := ctx.js_call_off + layout.FrameWordBytes
    this_off := callee_off + layout.FrameWordBytes
    args_off := this_off + layout.FrameWordBytes

    // Inline callee guard (`O16`): fast-path `CallJs` ONLY for non-zero same-realm Object cells whose
    // `instance_type` is in `[InstanceFunction..InstanceMethodFunction]` (3..5), excluding `BoundFunction`,
    // `Proxy`, `ClassConstructor`, `Generator`/`Async`, cross-realm closures, and non-callables.
    slow_call := ctx.code.enc.NewLabel()
    done_call := ctx.code.enc.NewLabel()
    same_realm_ok := ctx.code.enc.NewLabel()
    ctx.code.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.R10, masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, Trunc[i32](callee_off)))
    ctx.code.enc.MovRR(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Gpr.R10)
    ctx.code.enc.ShiftRI(masm_x64.ShiftOp.Shr, masm_x64.Width.W64, masm_x64.Gpr.Rax, 32)
    ctx.code.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.Rax, Trunc[i32](word.HiObject))
    ctx.code.enc.Jcc(masm_x64.Cond.Ne, slow_call)
    ctx.code.enc.MovRR(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Gpr.R10)
    ctx.code.enc.TestRR(masm_x64.Width.W32, masm_x64.Gpr.Rax, masm_x64.Gpr.Rax)
    ctx.code.enc.Jcc(masm_x64.Cond.E, slow_call)
    ctx.code.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxShapeTable)))
    ctx.code.enc.TestRR(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Gpr.Rcx)
    ctx.code.enc.Jcc(masm_x64.Cond.E, slow_call)
    ctx.code.enc.MovRM(masm_x64.Width.W32, masm_x64.Gpr.Rdx, masm_x64.Mem.Indexed(masm_x64.Gpr.R14, masm_x64.Gpr.Rax, masm_x64.Scale.S8, Trunc[i32](layout.ObjShapeId)))
    ctx.code.enc.AluRI(masm_x64.AluOp.And, masm_x64.Width.W32, masm_x64.Gpr.Rdx, HeliosShapeIndexMask)
    ctx.code.enc.ShiftRI(masm_x64.ShiftOp.Shl, masm_x64.Width.W64, masm_x64.Gpr.Rdx, HeliosShapeSlotShift)
    ctx.code.enc.MovzxRM(masm_x64.Width.W32, masm_x64.Gpr.Rdx, masm_x64.Width.W16, masm_x64.Mem.Indexed(masm_x64.Gpr.Rcx, masm_x64.Gpr.Rdx, masm_x64.Scale.S1, HeliosShapeInstTypeDisp))
    ctx.code.enc.AluRI(masm_x64.AluOp.Sub, masm_x64.Width.W32, masm_x64.Gpr.Rdx, HeliosInstanceFunction)
    ctx.code.enc.AluRI(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.Rdx, HeliosCallableDirectRange)
    ctx.code.enc.Jcc(masm_x64.Cond.A, slow_call)
    ctx.code.enc.MovRM(masm_x64.Width.W32, masm_x64.Gpr.Rdx, masm_x64.Mem.Indexed(masm_x64.Gpr.R14, masm_x64.Gpr.Rax, masm_x64.Scale.S8, HeliosClosureRealmDisp))
    ctx.code.enc.TestRR(masm_x64.Width.W32, masm_x64.Gpr.Rdx, masm_x64.Gpr.Rdx)
    ctx.code.enc.JccShort(masm_x64.Cond.E, same_realm_ok)
    ctx.code.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxRealm)))
    ctx.code.enc.TestRR(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Gpr.Rcx)
    ctx.code.enc.Jcc(masm_x64.Cond.E, slow_call)
    ctx.code.enc.AluRM(masm_x64.AluOp.Cmp, masm_x64.Width.W32, masm_x64.Gpr.Rdx, masm_x64.Mem.Plus(masm_x64.Gpr.Rcx, Trunc[i32](layout.RealmIndex)))
    ctx.code.enc.Jcc(masm_x64.Cond.Ne, slow_call)
    ctx.code.enc.Bind(same_realm_ok)
    ctx.code.enc.MovRM(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxCodeTable)))
    ctx.code.enc.TestRR(masm_x64.Width.W64, masm_x64.Gpr.Rcx, masm_x64.Gpr.Rcx)
    ctx.code.enc.Jcc(masm_x64.Cond.E, slow_call)

    local := PipeHasHandler(&*ctx, ii)
    sentinel := if local { ctx.code.enc.NewLabel() } else { ctx.sentinel_exit }
    jc := masm.JsCall(
        callee: masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, Trunc[i32](callee_off)),
        this: masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, Trunc[i32](this_off)),
        args: masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, Trunc[i32](args_off)),
        argc: argc,
        new_target: none,
        call_pc: call_pc,
        save: masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, Trunc[i32](ctx.js_call_off)),
        sentinel: sentinel,
    )
    site := ctx.frame.CallJs(mut ctx.code, &jc)
    ctx.smap_sites.Push(PipeSmapSite(label: site.ret, inst: ii)) else { fail helios_ir.LimitError() }
    ctx.js_slows.Push(PipeJsSlow(slow: site.slow, inst: ii)) else { fail helios_ir.LimitError() }
    ctx.code.enc.Jmp(done_call)

    // Slow path: route BoundFunction / Proxy / ClassConstructor / Generator / Async / cross-realm / non-callable via `runtime.Call`.
    ctx.code.enc.Bind(slow_call)
    ctx.code.enc.MovMI(masm_x64.Width.W32, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxLumenPc)), Trunc[i32](call_pc))
    abi := ctx.opts.abi
    slow_ret := ctx.code.enc.NewLabel()
    ctx.code.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxExitFp)), masm_x64.Gpr.Rbp)
    ctx.code.enc.Lea(masm_x64.Width.W64, masm_x64.Gpr.Rax, masm_x64.Mem.Rip(slow_ret))
    ctx.code.enc.MovMR(masm_x64.Width.W64, masm_x64.Mem.Plus(masm_x64.Gpr.R15, Trunc[i32](layout.CxExitPc)), masm_x64.Gpr.Rax)
    ctx.code.enc.MovRR(masm_x64.Width.W64, PipeAbiArgReg(abi, 0), masm_x64.Gpr.R15)
    ctx.code.enc.Lea(masm_x64.Width.W64, PipeAbiArgReg(abi, 1), masm_x64.Mem.Plus(masm_x64.Gpr.Rbp, Trunc[i32](callee_off)))
    ctx.code.enc.MovRI(masm_x64.Width.W32, PipeAbiArgReg(abi, 2), Trunc[i32](argc))
    slot_c := ctx.code.enc.Abs64(masm_x64.RelocKind.Abs64Cluster, HeliosClusterCallJs)
    ctx.code.CallM(masm_x64.Mem.Rip(slot_c))
    ctx.code.enc.Bind(slow_ret)
    ctx.smap_sites.Push(PipeSmapSite(label: slow_ret, inst: ii)) else { fail helios_ir.LimitError() }
    ctx.frame.SentinelTest(mut ctx.code, sentinel)
    ctx.code.enc.Bind(done_call)
    PipeEmitPostCallDepCheck(ctx, ii)
    if local {
        ctx.code.enc.Bind(sentinel)
    }
}

// A local exception handler needs the register values on the exceptional
// edge. Let the verified Sentinel/Term branches dispatch that edge instead
// of jumping straight to the frame epilogue. Dependency invalidation only
// resumes after a successful call, never with an outstanding exception.
PipeHasHandler(ctx: &PipeEmitCtx, ii: u32): bool {
    return (ctx.g.NodeAt(ctx.f.InstAt(ii).node).flags & helios_ir.CallLocalHandler) != 0
}

PipeEmitCallResult(ctx: mut PipeEmitCtx, ii: u32) {
    if PipeHasHandler(&*ctx, ii) {
        after := ctx.code.enc.NewLabel()
        ctx.frame.SentinelTest(mut ctx.code, after)
        PipeEmitPostCallDepCheck(ctx, ii)
        ctx.code.enc.Bind(after)
    } else {
        ctx.frame.SentinelTest(mut ctx.code, ctx.sentinel_exit)
        PipeEmitPostCallDepCheck(ctx, ii)
    }
}
