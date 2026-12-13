// Why: Both the native call stage and the interpreter need the same instruction.
// What: Resolve the verified site once, then marshal registers for the fallback.
// How: Temporarily promote arguments-only frames and pin any overwritten arguments.
// Restore their layout after the runtime operation, including on exceptional exit.

import oct_exec.builtins.table
import oct_exec.runtime
import oct_front.lumen
import oct_front.spectrum.ops
import oct_heap.stack
import oct_heap.word

struct HeliosGenericOpArg {
    op_code: u32
    fs_off: u32
    stage_ptr: uint
    nins: u32
}

// CallGeneric sites normally carry an exact pc. Resolve a frame-state
// offset only for a call that has not been bound to an instruction yet.
GenericPc(env: &runtime.Env, fn_idx: u32, op_code: u32, fs_off: u32): ?u32 {
    if (fs_off & 0x8000_0000) != 0 {
        return some(fs_off & 0x7FFF_FFFF)
    }
    img := env.code.States().Verified(fn_idx) else { return none }
    code := runtime.CodeOf(img.Bytes())
    var cur: u32 = 0
    for cur <= fs_off && cur < Trunc[u32](code.Len()) {
        d := lumen.DecodeInstruction(code, cur) else { return none }
        next_pc := cur +% d.len
        if (next_pc == fs_off || cur == fs_off) &&
            (op_code == 0xFFFF_FFFF || u32(ops.OpCode(d.op)) == op_code) {
            return some(cur)
        }
        cur = next_pc
    }
    return none
}

HeliosLeafGenericOp(cx_addr: uint, packed: u64, stage_ptr: uint, nins: u32): u64 {
    arg := HeliosGenericOpArg(
        op_code: Trunc[u32](packed >> 32),
        fs_off: Trunc[u32](packed & 0xFFFF_FFFF),
        stage_ptr: stage_ptr,
        nins: nins,
    )
    return EntDispatchEnv[HeliosGenericOpArg](cx_addr, arg, HeliosGenericOpIn)
}

// `HeliosClusterLdModuleVar(cx, (slot << 32) | resolved_pc)`: an initialized live module binding's
// value straight from the native module-record cache; a miss or TDZ hole runs the generic op at
// `resolved_pc` exactly as `HeliosLeafGenericOp` would, which owns every throw.
HeliosLeafLdModuleVar(cx_addr: uint, packed: u64): u64 {
    return EntDispatchEnv[u64](cx_addr, packed, fn(env: mut runtime.Env, p: u64): u64 {
        fp := env.s.agent_cx.lumen_fp
        if fp != 0 {
            fn_idx := stack.DecodeFrameFnIndex(env.vs.ReadFrameCell(fp, stack.CellCodeRecord))
            if v := runtime.TryLoadModuleVarFast(env, fn_idx, Trunc[u32](p >> 32)) {
                return v
            }
        }
        return HeliosGenericOpIn(env, HeliosGenericOpArg(
            op_code: u32(ops.OpCode(ops.Op.LdModuleVar)),
            fs_off: Trunc[u32](p & 0xFFFF_FFFF),
            stage_ptr: 0,
            nins: 0,
        ))
    })
}

// The generic Spectrum op behind `HeliosLeafGenericOp`, run on the dispatched `env`.
HeliosGenericOpIn(env: mut runtime.Env, a: HeliosGenericOpArg): u64 {
    fp := env.s.agent_cx.lumen_fp
    if fp == 0 || (a.nins > 0 && (a.stage_ptr == 0 || (a.stage_ptr & 7) != 0)) || a.nins > 256 {
        return EntInternal(env)
    }
    code_cell := env.vs.ReadFrameCell(fp, stack.CellCodeRecord)
    fn_idx := stack.DecodeFrameFnIndex(code_cell)
    was_args_only := stack.IsArgsOnlyCell(code_cell)
    fn_entry := env.code.GetFunction(fn_idx) else { return EntInternal(env) }
    arity := fn_entry.Arity()
    regs := fn_entry.Regs()
    argc := env.vs.ReadFrameCell(fp, stack.CellArgc)
    ins_pc := GenericPc(&*env, fn_idx, a.op_code, a.fs_off) else { return EntInternal(env) }
    site := runtime.PrepareGenericSite(env, fp, ins_pc) else { return EntInternal(env) }
    if site.Op() == ops.Op.LdModuleVar && a.nins == 0 {
        // a live module binding read returns its value directly (no re-decode, staging or frame
        // promotion); a miss or TDZ hole takes the generic path below, which owns the throw.
        if v := runtime.TryLoadModuleVarFast(env, fn_idx, site.Operand(1)) {
            return v
        }
    }
    // Small scalar and property operations can finish before prologue.
    // Only verified opcodes with exactly the expected arguments qualify.
    if a.nins <= 3 {
        var args: [3]word.Value = [word.Undefined; 3]
        for i in 0..Cast[int](a.nins) {
            args[i] = *RtRef[word.Value](a.stage_ptr +% Cast[uint](i) * 8)
        }
        match site.Op() {
            .GetPrivate | .SetPrivate {
                if hit := runtime.TryPrivateOp(env, site.Op(), ins_pc, args[..Cast[int](a.nins)]) { return hit }
            }
            .GetIterator | .IterNext | .IterClose | .IterCloseQuiet | .GetPending {
                return HeliosIteratorOp(env, site.Op(), ins_pc, args[..Cast[int](a.nins)])
            }
            _ {}
        }
        if hit := runtime.TryGenericHit(env, &site, fn_idx, args[0..Cast[int](a.nins)]) { return hit }
    }
    meta := ops.OpMetaOf(site.Op())
    // Small fast staging buffer (avoids 3.3 KB stack zeroing and `env.scratch.Sub()` OS alloc/free on 99.9% of calls).
    var small_regs: [8]u32 = [0; 8]
    var small_vals: [8]word.Value = [word.Undefined; 8]
    var sc_opt: ?Arena = if a.nins > 8 {
        some(env.scratch.Sub() else { return EntInternal(env) })
    } else {
        none
    }
    defer {
        if sc_v := sc_opt {
            sc_v.Free()
        }
    }
    var stage_regs: mut []u32 = if sc_ref := &sc_opt {
        sc_ref.Slice[u32](Cast[int](a.nins)) else { return EntInternal(env) }
    } else {
        mut small_regs
    }
    var stage_vals: mut []word.Value = if sc_ref := &sc_opt {
        sc_ref.Slice[word.Value](Cast[int](a.nins)) else { return EntInternal(env) }
    } else {
        mut small_vals
    }
    var arg_k: u32 = 0
    var has_dest := false
    var dest_reg: u32 = 0
    for i in 0..int(meta.operand_count) {
        match meta.operands[i] {
            .Reg {
                if (meta.write_mask & (u8(1) << Trunc[u8](i))) == 0 {
                    if arg_k >= a.nins {
                        return EntInternal(env)
                    }
                    stage_regs[Cast[int](arg_k)] = site.Operand(i)
                    stage_vals[Cast[int](arg_k)] = *RtRef[word.Value](a.stage_ptr +% Cast[uint](arg_k) * 8)
                    arg_k += 1
                } else if !has_dest {
                    has_dest = true
                    dest_reg = site.Operand(i)
                }
            }
            .RegRun {
                var r := site.Operand(i)
                end_r := r +% site.RunCount(i)
                for r < end_r {
                    if arg_k >= a.nins {
                        return EntInternal(env)
                    }
                    stage_regs[Cast[int](arg_k)] = r
                    stage_vals[Cast[int](arg_k)] = *RtRef[word.Value](a.stage_ptr +% Cast[uint](arg_k) * 8)
                    arg_k += 1
                    r = r +% 1
                }
            }
            _ {}
        }
    }
    // If `fp` is an `args_only` Helios frame (CT1.1 / J43), promote it to a full traced Lumen frame for the duration
    // of `ExecuteGenericSite` so `WalkRoots` visits & relocates all staged registers across GC!
    var saved_regs: [32]u32 = [0; 32]
    var saved_pins: [32]u32 = [0; 32]
    var saved_n := 0
    if was_args_only {
        full_bytes := stack.LumenFrameBytes(arity, regs, argc)
        if fp +% full_bytes > env.s.agent_cx.vm_sp {
            return EntInternal(env)
        }
        live_args := if argc < u64(arity) { argc } else { u64(arity) }
        // Preserve any original `this` (`r0`) or declared-argument (`r1..r_{live_args}`) cells overwritten below.
        var check_n := Cast[int](arg_k)
        for k in 0..(check_n + (if has_dest { 1 } else { 0 })) {
            r := if k < check_n { stage_regs[k] } else { dest_reg }
            if u64(r) <= live_args {
                var dup := false
                for si in 0..saved_n {
                    if saved_regs[si] == r {
                        dup = true
                        break
                    }
                }
                if !dup {
                    if saved_n >= 32 {
                        for ui in 0..saved_n {
                            runtime.UnpinJobRoot(env, saved_pins[ui])
                        }
                        return EntInternal(env)
                    }
                    pin := runtime.PinJobRoot(env, env.vs.ReadReg(fp, r)) else {
                        for ui in 0..saved_n {
                            runtime.UnpinJobRoot(env, saved_pins[ui])
                        }
                        return EntInternal(env)
                    }
                    saved_regs[saved_n] = r
                    saved_pins[saved_n] = pin
                    saved_n += 1
                }
            }
        }
        runtime.Prologue(mut *env.vs, fp, arity, regs, Trunc[u32](argc))
    }
    for k in 0..Cast[int](arg_k) {
        env.vs.WriteReg(fp, stage_regs[k], stage_vals[k])
    }
    res := runtime.ExecuteGenericSite(env, fp, &site)
    ret_val := if word.IsSentinel(res) {
        res
    } else if has_dest {
        env.vs.ReadReg(fp, dest_reg)
    } else {
        word.Undefined
    }
    if was_args_only {
        for si in 0..saved_n {
            env.vs.WriteReg(fp, saved_regs[si], runtime.GetPinnedJobRoot(&*env, saved_pins[si]))
            runtime.UnpinJobRoot(env, saved_pins[si])
        }
        if regs > 0 {
            a64 := u64(arity)
            r64 := u64(regs)
            var ov := a64
            for ov < argc {
                env.vs.WriteFrameCell(fp, stack.CellArgsBase +% ov, env.vs.ReadFrameCell(fp, stack.CellArgsBase +% r64 +% ov))
                ov = ov +% 1
            }
        }
        env.vs.WriteFrameCell(fp, stack.CellCodeRecord, stack.EncodeLumenCodeCell(fn_idx, true))
    }
    return ret_val
}

// Iterator bytecodes consume SSA values directly. They need neither
// frame promotion nor an implicit read from stale Lumen register slots.
// Rooting starts in the protocol helpers before the first collection.
HeliosIteratorOp(env: mut runtime.Env, op: ops.Op, pc: u32, args: []word.Value): word.Value {
    old_pc := env.s.agent_cx.lumen_pc
    env.s.agent_cx.lumen_pc = pc
    defer { env.s.agent_cx.lumen_pc = old_pc }
    match op {
        .GetIterator {
            if args.Len() == 1 { return runtime.OpenIteratorPair(env, args[0], table.IteratorSelfOrdinal) }
        }
        .IterNext {
            if args.Len() == 3 { return runtime.NativeIteratorStep(env, args) }
        }
        .IterClose | .IterCloseQuiet {
            if args.Len() == 2 {
                if args[1] == word.True { return word.Undefined }
                return runtime.CloseIteratorValue(env, args[0], op == ops.Op.IterCloseQuiet)
            }
        }
        .GetPending {
            if args.Len() == 0 {
                runtime.MaterializePendingError(env)
                pending := env.s.agent_cx.pending
                env.s.agent_cx.pending = word.Undefined
                return pending
            }
        }
        _ {}
    }
    return EntInternal(env)
}
