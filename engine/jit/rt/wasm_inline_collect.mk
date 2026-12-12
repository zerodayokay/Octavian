// WebAssembly call-site hint collection & tiny pure Wasm-IR leaf extraction for Helios JS O2 (`W1L`):
//   - Hydrates monomorphic Wasm call feedback onto `prof_buf` and inlined callees (`PopulateWasmCallHints`).
//   - Builds `PipeWasmCallFast` hints for pure-scalar `0..4`-arg Wasm sites.
//   - Inspects `is_pure_fast` module bodies via `wasm_ir.BuildFunc` + `wasm_ir.OptimizeO2` and emits compact
//     `helios.LowWasmInlineBody` records for tiny single-block pure leaves (`<= 24` ops, 0 calls/loops/mem/table/global).
// 100% pure safe Mk (zero unsafe).

import front_wasm = oct_front.wasm
import helios
import helios_ir
import helios_x64
import oct_exec.runtime
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.realm
import oct_object.shape
import std.atomic
import std.raw
import wasm_ir
import wasm_jit = wasm

const WasmInlineBuildMaxInsts: u32 = 256
const WasmInlineBuildMaxBlocks: u32 = 16
const WasmInlineNoValSlot: u8 = 0xFF
const WasmInlineForbiddenFlags: u16 = wasm_ir.InstFlagMayTrap | wasm_ir.InstFlagSideEffect |
    wasm_ir.InstFlagReadsMem | wasm_ir.InstFlagReadsGlobal | wasm_ir.InstFlagMayGrowMem

// Resolves canonical unmodified realm shapes for Exported Wasm Functions and `WebAssembly.Instance` objects (`W1L`).
ResolveWasmFastShapes(env: &runtime.Env): (wasm_sid: u32, inst_sid: u32) {
    sub := env.realm.Subspace()
    w_root := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(
        cell.InstanceMethodFunction,
        realm.EncodeIntrinsicProto(realm.IntrinsicId.FunctionProto),
        2,
        Trunc[u8](closure.FunctionInternalWords(2)),
        sub,
        0,
    )) else { return (wasm_sid: 0, inst_sid: 0) }
    w_len := env.ss.AddDataProperty(w_root, env.names.length, shape.AttrConfigurable) else {
        return (wasm_sid: 0, inst_sid: 0)
    }
    w_sid := env.ss.AddDataProperty(w_len, env.names.name, shape.AttrConfigurable) else {
        return (wasm_sid: 0, inst_sid: 0)
    }
    i_sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(
        cell.InstanceWasmInstance,
        realm.EncodeIntrinsicProto(realm.IntrinsicId.WebAssemblyInstanceProto),
        0,
        2,
        sub,
        0,
    )) else { return (wasm_sid: 0, inst_sid: 0) }
    return (wasm_sid: w_sid, inst_sid: i_sid)
}

WasmValTypeToPipeTag(vt: front_wasm.ValType): ?u8 {
    return match vt {
        .I32 { some(helios_x64.PipeWasmValI32) }
        .F32 { some(helios_x64.PipeWasmValF32) }
        .F64 { some(helios_x64.PipeWasmValF64) }
        _ { none }
    }
}

WasmIrTypeToLowType(ty: wasm_ir.IrType): ?helios.LowWasmValType {
    return match ty {
        .Void { some(helios.LowWasmValType.Void) }
        .I32 { some(helios.LowWasmValType.I32) }
        .F32 { some(helios.LowWasmValType.F32) }
        .F64 { some(helios.LowWasmValType.F64) }
        _ { none }
    }
}

WasmIrOpToLowOp(op: wasm_ir.IrOp): ?helios.LowWasmInlineOp {
    return match op {
        .ConstI32 { some(helios.LowWasmInlineOp.ConstI32) }
        .ConstF32 { some(helios.LowWasmInlineOp.ConstF32) }
        .ConstF64 { some(helios.LowWasmInlineOp.ConstF64) }
        .Copy { some(helios.LowWasmInlineOp.Copy) }
        .Select { some(helios.LowWasmInlineOp.Select) }
        .I32Add { some(helios.LowWasmInlineOp.I32Add) }
        .I32Sub { some(helios.LowWasmInlineOp.I32Sub) }
        .I32Mul { some(helios.LowWasmInlineOp.I32Mul) }
        .I32And { some(helios.LowWasmInlineOp.I32And) }
        .I32Or { some(helios.LowWasmInlineOp.I32Or) }
        .I32Xor { some(helios.LowWasmInlineOp.I32Xor) }
        .I32Shl { some(helios.LowWasmInlineOp.I32Shl) }
        .I32ShrS { some(helios.LowWasmInlineOp.I32ShrS) }
        .I32ShrU { some(helios.LowWasmInlineOp.I32ShrU) }
        .I32Rotl { some(helios.LowWasmInlineOp.I32Rotl) }
        .I32Rotr { some(helios.LowWasmInlineOp.I32Rotr) }
        .I32Clz { some(helios.LowWasmInlineOp.I32Clz) }
        .I32Extend8S { some(helios.LowWasmInlineOp.I32Extend8S) }
        .I32Extend16S { some(helios.LowWasmInlineOp.I32Extend16S) }
        .I32Eqz { some(helios.LowWasmInlineOp.I32Eqz) }
        .I32Eq { some(helios.LowWasmInlineOp.I32Eq) }
        .I32Ne { some(helios.LowWasmInlineOp.I32Ne) }
        .I32LtS { some(helios.LowWasmInlineOp.I32LtS) }
        .I32LtU { some(helios.LowWasmInlineOp.I32LtU) }
        .I32GtS { some(helios.LowWasmInlineOp.I32GtS) }
        .I32GtU { some(helios.LowWasmInlineOp.I32GtU) }
        .I32LeS { some(helios.LowWasmInlineOp.I32LeS) }
        .I32LeU { some(helios.LowWasmInlineOp.I32LeU) }
        .I32GeS { some(helios.LowWasmInlineOp.I32GeS) }
        .I32GeU { some(helios.LowWasmInlineOp.I32GeU) }
        .F64Add { some(helios.LowWasmInlineOp.F64Add) }
        .F64Sub { some(helios.LowWasmInlineOp.F64Sub) }
        .F64Mul { some(helios.LowWasmInlineOp.F64Mul) }
        .F64Div { some(helios.LowWasmInlineOp.F64Div) }
        .F64Neg { some(helios.LowWasmInlineOp.F64Neg) }
        .F64Abs { some(helios.LowWasmInlineOp.F64Abs) }
        .F64Sqrt { some(helios.LowWasmInlineOp.F64Sqrt) }
        .F64Floor { some(helios.LowWasmInlineOp.F64Floor) }
        .F64Ceil { some(helios.LowWasmInlineOp.F64Ceil) }
        .F64Trunc { some(helios.LowWasmInlineOp.F64Trunc) }
        .F64Eq { some(helios.LowWasmInlineOp.F64Eq) }
        .F64Ne { some(helios.LowWasmInlineOp.F64Ne) }
        .F64Lt { some(helios.LowWasmInlineOp.F64Lt) }
        .F64Gt { some(helios.LowWasmInlineOp.F64Gt) }
        .F64Le { some(helios.LowWasmInlineOp.F64Le) }
        .F64Ge { some(helios.LowWasmInlineOp.F64Ge) }
        .F64ConvertI32S { some(helios.LowWasmInlineOp.F64ConvertI32S) }
        .F64ConvertI32U { some(helios.LowWasmInlineOp.F64ConvertI32U) }
        .F64PromoteF32 { some(helios.LowWasmInlineOp.F64PromoteF32) }
        .F32DemoteF64 { some(helios.LowWasmInlineOp.F32DemoteF64) }
        .F32Neg { some(helios.LowWasmInlineOp.F32Neg) }
        .F32Abs { some(helios.LowWasmInlineOp.F32Abs) }
        .F32Eq { some(helios.LowWasmInlineOp.F32Eq) }
        .F32Ne { some(helios.LowWasmInlineOp.F32Ne) }
        .F32Lt { some(helios.LowWasmInlineOp.F32Lt) }
        .F32Gt { some(helios.LowWasmInlineOp.F32Gt) }
        .F32Le { some(helios.LowWasmInlineOp.F32Le) }
        .F32Ge { some(helios.LowWasmInlineOp.F32Ge) }
        .F32ConvertI32S { some(helios.LowWasmInlineOp.F32ConvertI32S) }
        .F32ConvertI32U { some(helios.LowWasmInlineOp.F32ConvertI32U) }
        _ { none }
    }
}

// Canonicalizes an `f64` bit pattern to J6 `word.CanonicalNaN` when NaN.
CanonicalizeF64Bits(bits: u64): u64 {
    v := f64.FromBits(bits)
    return if v != v { word.CanonicalNaN } else { bits }
}

// Inspects `mref.mod` defined function `w_func_idx` via `wasm_ir.BuildFunc` + `OptimizeO2` and extracts a
// compact `helios.LowWasmInlineBody` when it is a tiny single-block pure leaf (`<= 24` ops, 0 traps/calls/mem/globals).
TryExtractLowWasmInlineBody(
    a: &Arena,
    mref: &LiveWasmModule,
    w_func_idx: u32,
    inst_id: u32,
    wasm_fn_idx: u32,
    wasm_sid: u32,
    inst_sid: u32,
): ?helios.LowWasmInlineBody {
    if mref.dropped || w_func_idx < mref.mod.num_imported_funcs {
        return none
    }
    local_idx := w_func_idx -% mref.mod.num_imported_funcs
    if Cast[int](local_idx) >= mref.mod.codes.Len() {
        return none
    }
    var sc := a.Sub() else { return none }
    defer sc.Free()

    b_opts := wasm_ir.BuildOptions(
        guarded_memory: false,
        mem0_max_pages: 0,
        enable_inline_hints: false,
        max_insts: WasmInlineBuildMaxInsts,
        max_blocks: WasmInlineBuildMaxBlocks,
    )
    var f := wasm_ir.BuildFunc(&sc, &mref.mod, local_idx, b_opts) else { return none }
    var o_opts := wasm_ir.OptOptions.Default()
    o_opts.enable_inline = false
    o_opts.enable_unroll = false
    o_opts.verify_each_pass = false
    wasm_ir.OptimizeO2(&sc, mut f, &mref.mod, o_opts) else { return none }

    // Require single live block (entry block 0) ending with `Term.Return` (0 or 1 result).
    if f.LiveBlockCount() != 1 || f.blocks.Len() == 0 || f.blocks[0].dead {
        return none
    }
    var ret_vals_off: u32 = 0
    var ret_vals_len: u16 = 0
    match f.blocks[0].term {
        .Return(vals_off, vals_len) {
            ret_vals_off = vals_off
            ret_vals_len = vals_len
        }
        _ { return none }
    }
    if ret_vals_len > 1 {
        return none
    }

    // Validate signature: `0..=4` params in `{i32, f32, f64}` and return in `{void, i32, f32, f64}`.
    pn := Cast[int](f.blocks[0].params_len)
    if pn > helios.LowWasmInlineMaxParams || f.result_types.Len() != Cast[int](ret_vals_len) {
        return none
    }
    var ptypes: [helios.LowWasmInlineMaxParams]helios.LowWasmValType = [helios.LowWasmValType.Void; helios.LowWasmInlineMaxParams]
    var val_map := sc.Slice[u8](f.values.Len()) else { return none }
    for vi in 0..val_map.Len() {
        val_map[vi] = WasmInlineNoValSlot
    }
    p_off := Cast[int](f.blocks[0].params_off)
    for pi in 0..pn {
        pv := f.param_pool[p_off + pi]
        if Cast[int](pv) >= f.values.Len() {
            return none
        }
        lt := WasmIrTypeToLowType(f.values[Cast[int](pv)].ty) else { return none }
        if lt == helios.LowWasmValType.Void {
            return none
        }
        ptypes[pi] = lt
        val_map[Cast[int](pv)] = Trunc[u8](pi)
    }

    var rtype := helios.LowWasmValType.Void
    if ret_vals_len == 1 {
        rt := WasmIrTypeToLowType(f.result_types[0]) else { return none }
        if rt == helios.LowWasmValType.Void {
            return none
        }
        rtype = rt
    }

    // Walk entry block instructions and lower up to `LowWasmInlineMaxOps` pure ops.
    var ops_arr: [helios.LowWasmInlineMaxOps]helios.LowWasmInlineInst = [helios.LowWasmInlineInst.Empty(); helios.LowWasmInlineMaxOps]
    var op_count := 0
    var id := f.blocks[0].first_inst
    for id != wasm_ir.NoInst {
        ins := &f.insts[Cast[int](id)]
        nxt := ins.next
        if (ins.flags & wasm_ir.InstFlagDead) != 0 {
            id = nxt
            continue
        }
        if op_count >= helios.LowWasmInlineMaxOps ||
            (ins.flags & WasmInlineForbiddenFlags) != 0 ||
            ins.results_extra_len != 0 || ins.result == wasm_ir.NoVal {
            return none
        }
        low_op := WasmIrOpToLowOp(ins.op) else { return none }
        res_ty := WasmIrTypeToLowType(ins.ty) else { return none }
        if res_ty == helios.LowWasmValType.Void {
            return none
        }
        // NB-7: the argument count must be exactly the op's arity, so no operand slot is left defaulted to 0.
        if Cast[int](ins.args_len) != low_op.Arity() {
            return none
        }
        var a_s: u8 = 0
        var b_s: u8 = 0
        var c_s: u8 = 0
        a_off := Cast[int](ins.args_off)
        for k in 0..Cast[int](ins.args_len) {
            av := f.args_pool[a_off + k]
            if Cast[int](av) >= val_map.Len() || val_map[Cast[int](av)] == WasmInlineNoValSlot {
                return none
            }
            slot := val_map[Cast[int](av)]
            if k == 0 {
                a_s = slot
            } else if k == 1 {
                b_s = slot
            } else {
                c_s = slot
            }
        }
        var imm_v := ins.imm
        if low_op == helios.LowWasmInlineOp.ConstF32 {
            f32_v := f32.FromBits(Trunc[u32](ins.imm))
            imm_v = CanonicalizeF64Bits(f64(f32_v).Bits())
        } else if low_op == helios.LowWasmInlineOp.ConstF64 {
            imm_v = CanonicalizeF64Bits(ins.imm)
        }
        ops_arr[op_count] = helios.LowWasmInlineInst(
            op: low_op,
            ty: res_ty,
            a: a_s,
            b: b_s,
            c: c_s,
            imm: imm_v,
        )
        if Cast[int](ins.result) >= val_map.Len() {
            return none
        }
        val_map[Cast[int](ins.result)] = Trunc[u8](pn + op_count)
        op_count += 1
        id = nxt
    }

    var ret_slot: u8 = 0
    if ret_vals_len == 1 {
        rv := f.args_pool[Cast[int](ret_vals_off)]
        if Cast[int](rv) >= val_map.Len() || val_map[Cast[int](rv)] == WasmInlineNoValSlot {
            return none
        }
        ret_slot = val_map[Cast[int](rv)]
    }

    return some(helios.LowWasmInlineBody(
        wasm_fn_index: wasm_fn_idx,
        wasm_shape_id: wasm_sid,
        inst_shape_id: inst_sid,
        target_inst_id: inst_id,
        target_func_idx: w_func_idx,
        param_count: Trunc[u8](pn),
        param_types: ptypes,
        ret_type: rtype,
        op_count: Trunc[u8](op_count),
        ret_val: ret_slot,
        ops: ops_arr,
    ))
}

PushWasmHostFastTarget(out: mut List[helios.LowHostFastEntry], target: u32) {
    if target == 0 {
        return
    }
    for e in out.Items() {
        if e.target == target {
            return
        }
    }
    out.Push(helios.LowHostFastEntry(
        target: target,
        desc: helios.LowHostFast(
            entry: helios.LowHostWasmDirect,
            arity: Trunc[u8](helios.LowWasmInlineMaxParams),
            values: true,
            flags: helios_ir.CallMayCollect | helios_ir.CallMayThrow | helios_ir.CallMayRunScript,
            arg_guards: 0,
        ),
    )) else {}
}

// Collects `PipeWasmCallFast` and tiny pure `LowWasmInlineSite` records for one function `(target_fn, target_rec)`.
LiveTierState.CollectWasmSitesForFn(
    &self,
    a: &Arena,
    target_fn: u32,
    target_rec: &lumen.CodeRecord,
    target_profs: mut []helios.SiteProfile,
    wasm_ctor_fn: u32,
    shapes: (wasm_sid: u32, inst_sid: u32),
    emit_pipe_hints: bool,
    call_list: mut List[helios_x64.PipeWasmCallFast],
    inline_list: mut List[helios.LowWasmInlineSite],
) {
    code_bytes := target_rec.code.Items()
    for hot in &self.hot_fns {
        if hot.fn_index != target_fn {
            continue
        }
        for s in &hot.calls {
            if (s.slot & WasmCallSiteTagBit) == 0 {
                continue
            }
            call_pc := s.slot & ~WasmCallSiteTagBit
            ins := lumen.DecodeInstruction(code_bytes, call_pc) else { continue }
            if ins.op != ops.Op.Call && ins.op != ops.Op.CallUndefThis {
                continue
            }
            want_ops := if ins.op == ops.Op.Call { 5 } else { 4 }
            if int(ins.operand_count) != want_ops {
                continue
            }
            run_i := if ins.op == ops.Op.Call { 3 } else { 2 }
            if ins.operands[run_i + 1].kind != sem.OperandKind.Slot {
                continue
            }
            fb_slot := int(ins.operands[run_i + 1].val)
            if fb_slot < 0 || fb_slot >= target_profs.Len() {
                continue
            }
            if target_profs[fb_slot].ntargets == 0 && wasm_ctor_fn != 0 {
                target_profs[fb_slot].ntargets = 1
                target_profs[fb_slot].targets[0] = wasm_ctor_fn
            }
            // Build inline/direct-call hints only for monomorphic, pure-scalar, <= LowWasmInlineMaxParams-arg Wasm calls.
            if s.megamorphic || s.ntargets != 1 || shapes.wasm_sid == 0 || shapes.inst_sid == 0 {
                continue
            }
            argc := ins.operands[run_i].count
            if Cast[int](argc) > helios.LowWasmInlineMaxParams {
                continue
            }
            inst_id := s.targets[0]
            w_func_idx := s.targets[1]
            inst_addr := self.FindWasmInstAddr(inst_id)
            if inst_addr == 0 {
                continue
            }
            inst_ro := RtRef[NativeWasmInst](inst_addr)
            if !inst_ro.is_pure_fast || Cast[int](w_func_idx) >= inst_ro.func_table.Len() {
                continue
            }
            mref := self.FindWasmModuleRef(inst_ro.module_handle) else { continue }
            if mref.dropped {
                continue
            }
            type_idx := mref.mod.FuncTypeIdxOf(w_func_idx) else { continue }
            ft := &mref.mod.types[Cast[int](type_idx)]
            if !wasm_jit.IsFastJsWrapperEligible(ft) || Cast[u32](ft.params.Len()) > argc {
                continue
            }
            if wbody := TryExtractLowWasmInlineBody(a, mref, w_func_idx, inst_id, wasm_ctor_fn, shapes.wasm_sid, shapes.inst_sid) {
                inline_list.Push(helios.LowWasmInlineSite(
                    fn_index: target_fn,
                    pc: call_pc,
                    body: wbody,
                )) else {}
                // relaxed; monotonic telemetry counter read by LiveWasmStats
                _ = self.wasm.inlined_sites.FetchAdd(1, atomic.Relaxed)
            }
            if !emit_pipe_hints {
                continue
            }
            var ptypes: [helios.LowWasmInlineMaxParams]u8 = [0; helios.LowWasmInlineMaxParams]
            if ft.params.Len() > ptypes.Len() {
                continue
            }
            var sig_ok := true
            for pi in 0..ft.params.Len() {
                if tag := WasmValTypeToPipeTag(ft.params[pi]) {
                    ptypes[pi] = tag
                } else {
                    sig_ok = false
                    break
                }
            }
            var rtype: u8 = helios_x64.PipeWasmValVoid
            if sig_ok && ft.results.Len() == 1 {
                if rtag := WasmValTypeToPipeTag(ft.results[0]) {
                    rtype = rtag
                } else {
                    sig_ok = false
                }
            } else if ft.results.Len() > 1 {
                sig_ok = false
            }
            if !sig_ok {
                continue
            }
            call_list.Push(helios_x64.PipeWasmCallFast(
                ins_pc: call_pc,
                next_pc: call_pc +% ins.len,
                target_inst_id: inst_id,
                target_func_idx: w_func_idx,
                wasm_fn_index: wasm_ctor_fn,
                wasm_shape_id: shapes.wasm_sid,
                inst_shape_id: shapes.inst_sid,
                inst_addr: u64(inst_addr),
                func_slot_addr: u64(raw.Addr(raw.Of(&inst_ro.func_table[Cast[int](w_func_idx)]))),
                dropped_addr: u64(raw.Addr(raw.Of(&mref.dropped))),
                native_calls_addr: u64(raw.Addr(raw.Of(&self.wasm.native_calls))),
                fast_calls_addr: u64(raw.Addr(raw.Of(&self.wasm.fast_wrapper_calls))),
                off_stack_limit: wasm_jit.OffVmStackLimit,
                off_trap_code: wasm_jit.OffVmTrapCode,
                param_count: Trunc[u8](ft.params.Len()),
                param_types: ptypes,
                ret_type: rtype,
            )) else { break }
        }
        break
    }
}

// Hydrates monomorphic Wasm Exported Function and `CodeKindFnWasm` call targets onto `prof_buf` (and inlined
// callees), builds `PipeWasmCallFast` hints, and extracts tiny pure `LowWasmInlineSite` bodies (`W1L`).
LiveTierState.PopulateWasmCallHints(
    &self,
    a: &Arena,
    env: &runtime.Env,
    fn_index: u32,
    rec: &lumen.CodeRecord,
    prof_buf: mut []helios.SiteProfile,
    callees: mut LiveCallees,
): (host_fast: []helios.LowHostFastEntry, wasm_calls: []helios_x64.PipeWasmCallFast, wasm_inlines: []helios.LowWasmInlineSite) from a {
    var host_list := List[helios.LowHostFastEntry].New(a)
    var call_list := List[helios_x64.PipeWasmCallFast].New(a)
    var inline_list := List[helios.LowWasmInlineSite].New(a)
    if env.WasmHooks().IsNone() {
        return (host_fast: host_list.Done()[..], wasm_calls: call_list.Done()[..], wasm_inlines: inline_list.Done()[..])
    }
    wasm_ctor_fn := ResolveLiveWasmExportFnIndex(env)
    PushWasmHostFastTarget(mut host_list, wasm_ctor_fn)

    // Pass A: hydrate `HarvestCallSamples` (Glint `ic_table` + Ray `hot.calls`) for `fn_index` and inlined callees.
    sites := self.HarvestCallSamples(a, fn_index, rec)
    for site in &sites {
        if site.megamorphic || site.ntargets != 1 || (site.slot & WasmCallSiteTagBit) != 0 ||
            int(site.slot) >= prof_buf.Len() {
            continue
        }
        tgt := site.targets[0]
        is_export := wasm_ctor_fn != 0 && tgt == wasm_ctor_fn
        is_wasm_fn := if fe := env.code.GetFunction(tgt) { fe.Kind() == trusted.CodeKindFnWasm } else { false }
        if (is_export || is_wasm_fn) && prof_buf[int(site.slot)].ntargets == 0 {
            prof_buf[int(site.slot)].ntargets = 1
            prof_buf[int(site.slot)].targets[0] = tgt
            PushWasmHostFastTarget(mut host_list, tgt)
        }
    }
    for ci in 0..callees.targets.Len() {
        t_idx := callees.targets[ci].index
        t_sites := self.HarvestCallSamples(a, t_idx, &callees.targets[ci].rec)
        for site in &t_sites {
            if site.megamorphic || site.ntargets != 1 || (site.slot & WasmCallSiteTagBit) != 0 ||
                int(site.slot) >= callees.targets[ci].profiles.Len() {
                continue
            }
            tgt := site.targets[0]
            is_export := wasm_ctor_fn != 0 && tgt == wasm_ctor_fn
            is_wasm_fn := if fe := env.code.GetFunction(tgt) { fe.Kind() == trusted.CodeKindFnWasm } else { false }
            if (is_export || is_wasm_fn) && callees.targets[ci].profiles[int(site.slot)].ntargets == 0 {
                callees.targets[ci].profiles[int(site.slot)].ntargets = 1
                callees.targets[ci].profiles[int(site.slot)].targets[0] = tgt
                PushWasmHostFastTarget(mut host_list, tgt)
            }
        }
    }

    // Pass B: inspect `WasmCallSiteTagBit | call_pc` samples for root `fn_index` and inlined JS callees.
    shapes := ResolveWasmFastShapes(env)
    self.CollectWasmSitesForFn(a, fn_index, rec, prof_buf, wasm_ctor_fn, shapes, true, mut call_list, mut inline_list)
    for ci in 0..callees.targets.Len() {
        tgt := mut callees.targets.ItemsMut()[ci]
        self.CollectWasmSitesForFn(a, tgt.index, &tgt.rec, mut tgt.profiles[..], wasm_ctor_fn, shapes, false, mut call_list, mut inline_list)
    }
    return (host_fast: host_list.Done()[..], wasm_calls: call_list.Done()[..], wasm_inlines: inline_list.Done()[..])
}
