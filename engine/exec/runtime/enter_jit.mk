// Why: entering compiled JIT code from an interpreter call, OSR loop point, or generic
// shim requires a valid native-marker frame boundary and a live Env handoff.
// What: EnterJitOsr, ExecuteGlintGenericOp, and internal EnterJit.
// How: reserves the NativeMarker and full args-only frame on the VM stack, copies hook
// state before lending Env, and dispatches single Spectrum opcodes on generic fallback.

import ic
import oct_base.bits
import oct_base.sync
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word

const RjeMarkerBytes: u64 = stack.NativeMarkerCells * stack.VmStackCellBytes

// 03 4.1.2 step 4: Ray has already left its frame loop with NeedsEnv.
// Resolve selected an ordinary call and its caller checked the native stack. Copy the hook table before lending Env.
EnterJit(env: mut Env, r: &Resolved, args: []word.Value, run: ArgRun, fn_index: u32, entry: trusted.CodeTableEntry): word.Value {
    argc := Cast[u64](args.Len()) +% u64(run.count)
    if argc > u64(MaxArgs) {
        return ThrowIn(env, ErrorKind.RangeError, "too many arguments")
    }
    marker := env.s.agent_cx.vm_sp
    caller_fp := env.s.agent_cx.lumen_fp
    caller_pc := env.s.agent_cx.lumen_pc
    caller_realm := env.s.agent_cx.realm
    bytes := stack.LumenFrameBytes(entry.Arity(), entry.Regs(), argc)
    if bytes +% RjeMarkerBytes > Room(&*env.s.agent_cx, marker) {
        res := GrowVmStackForEntry(env, marker +% RjeMarkerBytes +% bytes)
        if word.IsSentinel(res) {
            return res
        }
    }
    hooks := env.tier else {
        return InternalIn(env)
    }
    // No safepoint until the hook's entry stub fills the marker's cell 2 and links its record (CT1.2).
    // The generated prologue and tail own the callee's depth (CT1.6), including early failure before counting it.
    env.vs.WriteNativeMarker(marker, caller_fp, 0)
    env.s.agent_cx.lumen_fp = marker
    fp := marker +% RjeMarkerBytes
    frame := CallFrame(fn_index: fn_index, arity: entry.Arity(), regs: entry.Regs(), argc: Trunc[u32](argc),
        return_state: u64(caller_pc), callee: r.target, new_target: word.Undefined, this: r.this, realm: caller_realm)
    WriteCalleeFrame(mut *env.s.agent_cx, mut *env.vs, fp, bytes, &frame)
    RjeWriteArgs(mut *env.vs, fp, 0, args, run)
    // CT12.1. The frame above saved the caller realm. A generated call
    // that failed its same-realm guard reaches this entry too. Switch
    // both the trusted realm pointer and the environment before the
    // first global lookup, including any deoptimization back to Ray.
    var prev: ?u32 = none
    if env.realm.SecondaryRealmCount() != 0 {
        prev = SwitchEnvToCalleeRealm(env, CalleeArg(&*env, fp))
    }
    defer RestoreEnvFromCalleeRealm(env, prev)
    res := hooks.Enter(env, Trunc[uint](entry.EntryAddr()), fp)
    // Also valid when an interrupt redirected the callee to Ray and Ray already popped the Lumen frame.
    env.s.agent_cx.vm_sp = marker
    env.s.agent_cx.lumen_fp = caller_fp
    env.s.agent_cx.lumen_pc = caller_pc
    env.s.agent_cx.realm = caller_realm
    return res
}

/// Enters a compiled Glint OSR entry point mid-loop for the active Ray frame at `ray_fp`.
/// Pushes a CT1.2 `NativeMarker` and a fully initialized copy of the Lumen frame above `ray_fp`,
/// maintaining exact CT1.1/CT1.2/CT1.4 moving-GC stack-walk invariants across OSR execution.
export EnterJitOsr(env: mut Env, ray_fp: u64, fn_index: u32, loop_pc: u32, osr_addr: uint): word.Value {
    if osr_addr == 0 {
        return InternalIn(env)
    }
    if word.IsSentinel(StackIn(env)) {
        return word.Exc
    }
    marker := env.s.agent_cx.vm_sp
    if marker <= ray_fp || ((marker | ray_fp) & 7) != 0 {
        return InternalIn(env)
    }
    frame_bytes := marker -% ray_fp
    if frame_bytes < stack.LumenHeaderFixedCells * stack.VmStackCellBytes {
        return InternalIn(env)
    }
    if frame_bytes +% RjeMarkerBytes > Room(&*env.s.agent_cx, marker) {
        grown := GrowVmStackForEntry(env, marker +% RjeMarkerBytes +% frame_bytes)
        if word.IsSentinel(grown) {
            return grown
        }
    }
    hooks := env.tier else { return InternalIn(env) }
    caller_fp := env.s.agent_cx.lumen_fp
    caller_pc := env.s.agent_cx.lumen_pc
    caller_realm := env.s.agent_cx.realm
    osr_fp := marker +% RjeMarkerBytes
    env.vs.WriteNativeMarker(marker, ray_fp, 0)
    cells := frame_bytes >> 3
    var ci: u64 = 0
    for ci < cells {
        w := env.vs.ReadFrameCell(ray_fp, ci)
        env.vs.WriteFrameCell(osr_fp, ci, w)
        ci = ci +% 1
    }
    env.vs.WriteFrameCell(osr_fp, stack.CellCallerVmSp, marker)
    env.vs.WriteFrameCell(osr_fp, stack.CellCodeRecord, stack.EncodeLumenCodeCell(fn_index, false))
    env.vs.WriteFrameCell(osr_fp, stack.CellCallerRealm, u64(caller_realm))
    // The original frame remains a GC root. Debuggers and error stacks
    // skip it, while deoptimization still sees the original low-word PC.
    state := env.vs.ReadFrameCell(ray_fp, stack.CellReturnState)
    env.vs.WriteFrameCell(osr_fp, stack.CellReturnState, state | stack.ReturnOsrCopy)
    env.s.agent_cx.vm_sp = osr_fp +% frame_bytes
    env.s.agent_cx.lumen_fp = osr_fp
    env.s.agent_cx.lumen_pc = loop_pc
    res := hooks.Enter(env, osr_addr, osr_fp)
    env.s.agent_cx.vm_sp = marker
    env.s.agent_cx.lumen_fp = caller_fp
    env.s.agent_cx.lumen_pc = caller_pc
    env.s.agent_cx.realm = caller_realm
    return res
}

/// Executes any single Spectrum bytecode instruction at `(fp, pc)` on behalf of Glint's `ShimId.GenericOp`.
/// Returns `word.Exc`/`word.Term` on throw/termination, `1`/`0` for conditional jumps, target PC for switches,
/// or `0` on normal completion. Never panics on any input (G1).
export ExecuteGlintGenericOp(env: mut Env, fp: u64, op_code: u32, pc: u32): word.Value {
    _ = op_code
    saved_pc := env.s.agent_cx.lumen_pc
    env.s.agent_cx.lumen_pc = pc
    defer {
        env.s.agent_cx.lumen_pc = saved_pc
    }
    SafepointIfDue(env)
    x := Decode(env, fp, pc) else {
        return InternalIn(env)
    }
    return ExecuteStaged(env, fp, &x)
}

/// A generic operation needs its source register numbers before the
/// native stage can promote the frame. Keep this copy independent of
/// the exit cache, which nested calls can evict.
export struct GenericSite {
    exit: Exited
}

/// Resolve the instruction while its immutable code is still verified.
/// No heap indices or bytecode loans escape in the returned plan.
export PrepareGenericSite(env: mut Env, fp: u64, pc: u32): ?GenericSite {
    x := Decode(env, fp, pc) else { return none }
    return some(GenericSite(exit: x))
}

/// The opcode whose metadata describes the native stage.
export GenericSite.Op(&self): ops.Op {
    return self.exit.ins.op
}

/// Register, constant or immediate operand from the verified instruction.
export GenericSite.Operand(&self, i: int): u32 {
    return self.exit.ins.operands[i].val
}

/// Number of consecutive registers in a run operand.
export GenericSite.RunCount(&self, i: int): u32 {
    return self.exit.ins.operands[i].count
}

/// Execute after the native frame's arguments have become traced Lumen
/// registers. The site belongs to that same frame throughout the call.
export ExecuteGenericSite(env: mut Env, fp: u64, site: &GenericSite): word.Value {
    saved_pc := env.s.agent_cx.lumen_pc
    env.s.agent_cx.lumen_pc = site.exit.ins.pc
    defer { env.s.agent_cx.lumen_pc = saved_pc }
    SafepointIfDue(env)
    return ExecuteStaged(env, fp, &site.exit)
}

ExecuteStaged(env: mut Env, fp: u64, x: &Exited): word.Value {
    pc := x.ins.pc
    op := x.ins.op
    // Fast inline/control cases that Ray handles without PerformEnvExit.
    match op {
        ops.Op.Nop { return 0 }
        ops.Op.Debugger | ops.Op.Break {
            // Raise InterruptDebugBit so the active debugger / exit path observes the trap cleanly (G1-safe).
            if ag := trusted.LendAgent(mut *env.s.agent_cx, env.pk) {
                var ag_v := ag
                var sy := sync.EngineSync.New()
                _ = ag_v.Defer(mut sy, InterruptDebugBit)
            }
            if TermPending(&*env) {
                return word.Term
            }
            return 0
        }
        ops.Op.LdConst {
            // Decode has already checked the constant tag. Atoms are
            // pinned, so the ID remains valid across collections.
            if x.k != NoAtom && x.k != 0 {
                env.vs.WriteReg(fp, Reg(x, 0), word.EncodeStringUnchecked(x.k))
                return 0
            }
            img := FrameImage(&*env.code, &*env.vs, fp) else { return InternalIn(env) }
            k := Trunc[u32](x.ins.operands[1].val)
            v := RayRt.Const(RayRt.Consts(img.Bytes()), k)
            if v != sem.FallbackWord {
                env.vs.WriteReg(fp, Reg(x, 0), v)
                return 0
            }
        }
        ops.Op.LdCallee {
            env.vs.WriteReg(fp, Reg(x, 0), env.vs.ReadFrameCell(fp, stack.CellCallee))
            return 0
        }
        ops.Op.LdModuleVar {
            // initialized live module binding read without `PerformEnvExit`; misses/TDZ fall through.
            fn_idx := stack.DecodeFrameFnIndex(env.vs.ReadFrameCell(fp, stack.CellCodeRecord))
            if mv := TryLoadModuleVarFast(env, fn_idx, Trunc[u32](x.ins.operands[1].val)) {
                env.vs.WriteReg(fp, Reg(x, 0), mv)
                return 0
            }
        }
        ops.Op.LdNewTarget {
            env.vs.WriteReg(fp, Reg(x, 0), env.vs.ReadFrameCell(fp, stack.CellNewTarget))
            return 0
        }
        ops.Op.StrictEq | ops.Op.StrictNe {
            if same := TryStrictComparison(&*env, In(&*env, fp, x, 1), In(&*env, fp, x, 2)) {
                env.vs.WriteReg(fp, Reg(x, 0), word.BoxBool(same == (op == ops.Op.StrictEq)))
                return 0
            }
        }
        ops.Op.LdCapture {
            capture := RayEnvOps.FastLdCapture(env, fp, Reg(x, 1))
            env.vs.WriteReg(fp, Reg(x, 0), capture)
            return 0
        }
        ops.Op.LdCell | ops.Op.LdCellChecked {
            if captured_cell := RayEnvOps.FastLdCellHit(env, fp, Reg(x, 1), op == ops.Op.LdCellChecked) {
                env.vs.WriteReg(fp, Reg(x, 0), captured_cell)
                return 0
            }
        }
        ops.Op.LdLocalCell | ops.Op.LdLocalCellChecked {
            if local_cell := RayEnvOps.FastLdLocalCellHit(env, In(&*env, fp, x, 1), op == ops.Op.LdLocalCellChecked) {
                env.vs.WriteReg(fp, Reg(x, 0), local_cell)
                return 0
            }
        }
        ops.Op.Mov {
            env.vs.WriteReg(fp, Reg(x, 0), In(&*env, fp, x, 1))
            return 0
        }
        ops.Op.LdInt {
            env.vs.WriteReg(fp, Reg(x, 0), word.BoxInt32(Trunc[i32](x.ins.operands[1].val)))
            return 0
        }
        ops.Op.LdUndef {
            env.vs.WriteReg(fp, Reg(x, 0), word.Undefined)
            return 0
        }
        ops.Op.LdNull {
            env.vs.WriteReg(fp, Reg(x, 0), word.Null)
            return 0
        }
        ops.Op.LdFalse {
            env.vs.WriteReg(fp, Reg(x, 0), word.False)
            return 0
        }
        ops.Op.LdTrue {
            env.vs.WriteReg(fp, Reg(x, 0), word.True)
            return 0
        }
        ops.Op.LdHole {
            env.vs.WriteReg(fp, Reg(x, 0), word.Hole)
            return 0
        }
        ops.Op.IsUndef {
            env.vs.WriteReg(fp, Reg(x, 0), word.BoxBool(In(&*env, fp, x, 1) == word.Undefined))
            return 0
        }
        ops.Op.Throw | ops.Op.ReThrow {
            env.s.agent_cx.pending = In(&*env, fp, x, 0)
            return word.Exc
        }
        ops.Op.GetGlobal {
            fn_idx := stack.DecodeFrameFnIndex(env.vs.ReadFrameCell(fp, stack.CellCodeRecord))
            if hit := RayEnvOps.FastGetGlobalHit(env, fn_idx, pc) {
                env.vs.WriteReg(fp, Reg(x, 0), hit)
                return 0
            }
            gv := GenericGetGlobal(env, x.k)
            if word.IsSentinel(gv) {
                return gv
            }
            env.vs.WriteReg(fp, Reg(x, 0), gv)
            // Attach monomorphic GlobalCell IC entry for subsequent fast hits (re-reading atom after possible GC).
            if img2 := FrameImage(&*env.code, &*env.vs, fp) {
                atom2 := ConstField(RayRt.Consts(img2.Bytes()), x.ins.operands[1].val, lumen.ConstTag.Atom)
                if info := env.realm.LookupGlobalCellSlot(atom2) {
                    var is_acc := false
                    if !info.is_scope {
                        if c := env.realm.GlobalObject().ReadGlobalCellAt(info.slot) {
                            is_acc = (c.attrs & 0x08) != 0
                        }
                    }
                    if !is_acc {
                        slot := env.jobs.ray_ic.GlobalSlot(fn_idx, pc)
                        if slot >= 0 {
                            env.jobs.ray_ic.globals.ItemsMut()[slot] = ic.GlobalIcEntry(
                                valid: true, is_scope: info.is_scope, writable: info.writable,
                                fn_index: fn_idx, pc: pc, realm_id: env.realm.Id(),
                                key_atom: atom2, cell_slot: info.slot, scope_len: info.scope_len,
                            )
                        }
                    }
                }
            }
            SafepointIfDue(env)
            return 0
        }
        ops.Op.SetGlobal {
            fn_idx := stack.DecodeFrameFnIndex(env.vs.ReadFrameCell(fp, stack.CellCodeRecord))
            val := In(&*env, fp, x, 1)
            if RayEnvOps.FastSetGlobalHit(env, fn_idx, pc, val) {
                return 0
            }
            res := PerformDecoded(env, fp, pc, x)
            if word.IsSentinel(res.raise) {
                return res.raise
            }
            SafepointIfDue(env)
            return 0
        }
        ops.Op.GetNamed | ops.Op.GetNamedOpt {
            fn_idx := stack.DecodeFrameFnIndex(env.vs.ReadFrameCell(fp, stack.CellCodeRecord))
            opt := op == ops.Op.GetNamedOpt
            if hit := RayEnvOps.FastGetNamedHit(env, fn_idx, pc, In(&*env, fp, x, 1), opt) {
                env.vs.WriteReg(fp, Reg(x, 0), hit)
                return 0
            }
            v := RayEnvOps.MissGetNamedAtom(env, fp, fn_idx, pc, x.k, Reg(x, 1), opt)
            if word.IsSentinel(v) {
                return v
            }
            env.vs.WriteReg(fp, Reg(x, 0), v)
            SafepointIfDue(env)
            return 0
        }
        ops.Op.SetNamed {
            fn_idx := stack.DecodeFrameFnIndex(env.vs.ReadFrameCell(fp, stack.CellCodeRecord))
            if RayEnvOps.FastSetNamedHit(env, fn_idx, pc, In(&*env, fp, x, 0), In(&*env, fp, x, 2)) {
                return 0
            }
            r := RayEnvOps.MissSetNamedAtom(env, fp, fn_idx, pc, x.k, x.strict, Reg(x, 0), Reg(x, 2))
            if word.IsSentinel(r) {
                return r
            }
            SafepointIfDue(env)
            return 0
        }
        ops.Op.DefineNamed {
            fn_idx := stack.DecodeFrameFnIndex(env.vs.ReadFrameCell(fp, stack.CellCodeRecord))
            if RayEnvOps.FastDefineNamedHit(env, fn_idx, pc, In(&*env, fp, x, 0), In(&*env, fp, x, 2)) {
                return 0
            }
            r := RayEnvOps.MissDefineNamedAtom(env, fp, fn_idx, pc, x.k, Reg(x, 0), Reg(x, 2))
            if word.IsSentinel(r) {
                return r
            }
            SafepointIfDue(env)
            return 0
        }
        ops.Op.GetKeyed {
            fn_idx := stack.DecodeFrameFnIndex(env.vs.ReadFrameCell(fp, stack.CellCodeRecord))
            if hit := RayEnvOps.FastGetKeyedHit(env, fn_idx, pc, In(&*env, fp, x, 1), In(&*env, fp, x, 2)) {
                env.vs.WriteReg(fp, Reg(x, 0), hit)
                return 0
            }
            v := RayEnvOps.MissGetKeyed(env, fp, fn_idx, pc, Reg(x, 1), Reg(x, 2))
            if word.IsSentinel(v) {
                return v
            }
            env.vs.WriteReg(fp, Reg(x, 0), v)
            SafepointIfDue(env)
            return 0
        }
        ops.Op.SetKeyed {
            fn_idx := stack.DecodeFrameFnIndex(env.vs.ReadFrameCell(fp, stack.CellCodeRecord))
            if RayEnvOps.FastSetKeyedHit(env, fn_idx, pc, In(&*env, fp, x, 0), In(&*env, fp, x, 1), In(&*env, fp, x, 2)) {
                return 0
            }
            r := RayEnvOps.MissSetKeyed(env, fp, fn_idx, pc, x.strict, Reg(x, 0), Reg(x, 1), Reg(x, 2))
            if word.IsSentinel(r) {
                return r
            }
            SafepointIfDue(env)
            return 0
        }
        ops.Op.NewObject {
            fn_idx := stack.DecodeFrameFnIndex(env.vs.ReadFrameCell(fp, stack.CellCodeRecord))
            v := RayEnvOps.FastNewObject(env, fn_idx, pc)
            if word.IsSentinel(v) {
                return v
            }
            env.vs.WriteReg(fp, Reg(x, 0), v)
            SafepointIfDue(env)
            return 0
        }
        ops.Op.SwitchInt {
            k := Trunc[u32](x.ins.operands[1].val)
            img := FrameImage(&*env.code, &*env.vs, fp) else { return InternalIn(env) }
            bytes := img.Bytes()
            sw_val := In(&*env, fp, x, 0)
            // Mirror rt.SwitchIntKey (ECMA-262 14.12.3): match both Int32 and exact integer-valued f64 (-0.0, 1.0).
            var sw_key: ?u32 = none
            if word.IsInt32(sw_val) {
                sw_key = some(bits.I32Bits(word.UnboxInt32(sw_val)))
            } else if word.IsDouble(sw_val) {
                d := word.UnboxDouble(sw_val)
                iv := bits.ClampF64ToI32(d)
                if Cast[f64](iv) == d {
                    sw_key = some(bits.I32Bits(iv))
                }
            }
            if key := sw_key {
                if tgt := SwitchFind(bytes, k, key) {
                    return u64(tgt)
                }
            }
            def_pc := SwitchDefault(bytes, k) else { return InternalIn(env) }
            return u64(def_pc)
        }
        ops.Op.SwitchCompletion {
            k := Trunc[u32](x.ins.operands[2].val)
            img := FrameImage(&*env.code, &*env.vs, fp) else { return InternalIn(env) }
            bytes := img.Bytes()
            sw_comp := In(&*env, fp, x, 0)
            // Mirror rt.GenericSwitchCompletion (ECMA-262 14.15.3): corrupt kind -> InternalError; CompletionThrow -> rethrow pending.
            if !word.IsInt32(sw_comp) {
                return InternalIn(env)
            }
            ck := word.UnboxInt32(sw_comp)
            if ck == lumen.CompletionThrow {
                env.s.agent_cx.pending = In(&*env, fp, x, 1)
                return word.Exc
            }
            if tgt := SwitchFind(bytes, k, bits.I32Bits(ck)) {
                return u64(tgt)
            }
            def_pc := SwitchDefault(bytes, k) else { return InternalIn(env) }
            return u64(def_pc)
        }
        _ {}
    }
    res := PerformDecoded(env, fp, pc, x)
    if word.IsSentinel(res.raise) {
        return res.raise
    }
    // Direct same-realm Ray call pushed a new callee frame: run it synchronously in Ray and store result!
    if res.fp != fp && res.fp != SuspendReturnFp {
        ray := env.ray else { return InternalIn(env) }
        val := ray.RunIn(env, res.fp, 0)
        if env.s.agent_cx.lumen_fp == res.fp && env.s.agent_cx.vm_sp > res.fp {
            _ = PopFrame(mut *env.s.agent_cx, &*env.vs, res.fp)
        }
        if word.IsSentinel(val) {
            return val
        }
        env.vs.WriteReg(fp, Reg(x, 0), val)
        SafepointIfDue(env)
        return 0
    }
    // Service any GC/safepoint requested during PerformEnvExit (e.g. `$262.gc()` or allocation),
    // matching Ray's E4ActionEnvExit post-exit safepoint (`ray.mk`).
    SafepointIfDue(env)
    // Conditional jump ops return 1 when taken, 0 when falling through.
    match op {
        ops.Op.JmpTrue | ops.Op.JmpFalse | ops.Op.JmpNullish | ops.Op.JmpUndef | ops.Op.ForInNext {
            return if res.pc != x.next { u64(1) } else { u64(0) }
        }
        ops.Op.SwitchStr {
            return u64(res.pc)
        }
        _ {}
    }
    return 0
}
