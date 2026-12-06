// Why: Executes a single replaced instruction for `Op.Break` continuation in Ray debug mode.
// What: Internal helpers (`CopyWithOpcodeAt`, `IsTerminatorOp`, `IsCondJumpOp`, `DebugQuickTruthiness`, `StepSwitchDebugInstr`, and `SingleStepResult`).
// How: Dispatches switch/jump/call/return/throw transitions accurately or runs non-terminating instructions inside an isolated copy with `Op.Return` patched after the stepped instruction.

import oct_base.bits
import oct_front.lumen
import oct_front.spectrum.ops
import oct_heap.roots
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import rt
import runtime
import std.build

// Copies `src` into `dst` and replaces the opcode byte at `pc` (if valid) with `op_byte`.
CopyWithOpcodeAt(src: []u8, dst: mut List[u8], pc: u32, op_byte: u8): bool {
    op_off := runtime.OpcodeOffsetAt(src, pc) else {
        return false
    }
    dst.Clear()
    for b in src {
        dst.Push(b) else {
            return false
        }
    }
    dst.ItemsMut()[Cast[int](op_off)] = op_byte
    return true
}

// Checks whether `op` is a frame-terminating opcode that never continues inside `StepSingleDebugInstr`.
IsTerminatorOp(op: ops.Op): bool {
    return match op {
        ops.Op.Return { true }
        ops.Op.Throw { true }
        ops.Op.ReThrow { true }
        ops.Op.AsyncReturn { true }
        ops.Op.AsyncThrow { true }
        _ { false }
    }
}

// Checks whether `op` is a conditional jump whose operand 1 is a signed relative Jump target.
IsCondJumpOp(op: ops.Op): bool {
    return match op {
        ops.Op.JmpTrue { true }
        ops.Op.JmpFalse { true }
        ops.Op.JmpNullish { true }
        ops.Op.JmpUndef { true }
        _ { false }
    }
}

// Fast non-allocating ToBoolean for pure scalar value words (falls back to `none` -> Env for Objects/Strings/BigInts).
DebugQuickTruthiness(v: word.Value): ?bool {
    if word.IsBoolean(v) {
        return some(v == word.True)
    }
    if word.IsUndefinedOrNull(v) {
        return some(false)
    }
    if word.IsInt32(v) {
        return some(word.UnboxInt32(v) != 0)
    }
    if word.IsDouble(v) {
        d := word.UnboxDouble(v)
        return some(d != 0.0 && d == d)
    }
    return none
}

// Steps `SwitchInt`, `SwitchStr`, or `SwitchCompletion` directly from the verified switch table in `bytes`.
StepSwitchDebugInstr(
    h: mut roots.Heap,
    vs: &stack.VmStack,
    fp: u64,
    bytes: []u8,
    pc: u32,
    ins: &lumen.DecodedInstr,
): ?SingleStepResult {
    if ins.op == ops.Op.SwitchInt {
        k := Trunc[u32](ins.operands[1].val)
        def := runtime.SwitchDefault(bytes, k) else {
            _ = runtime.InternalError(mut *h)
            return some(SingleStepResult(res: word.Exc, next_pc: pc, needs_env: false))
        }
        key := rt.SwitchIntKey(vs.ReadReg(fp, Trunc[u32](ins.operands[0].val)))
        if want := key {
            if hit := runtime.SwitchFind(bytes, k, want) {
                return some(SingleStepResult(res: rt.Fallback, next_pc: hit, needs_env: false))
            }
        }
        return some(SingleStepResult(res: rt.Fallback, next_pc: def, needs_env: false))
    }
    if ins.op == ops.Op.SwitchStr {
        k := Trunc[u32](ins.operands[1].val)
        def := runtime.SwitchDefault(bytes, k) else {
            _ = runtime.InternalError(mut *h)
            return some(SingleStepResult(res: word.Exc, next_pc: pc, needs_env: false))
        }
        s := vs.ReadReg(fp, Trunc[u32](ins.operands[0].val))
        if !word.IsString(s) {
            return some(SingleStepResult(res: rt.Fallback, next_pc: def, needs_env: false))
        }
        if hit := runtime.SwitchFind(bytes, k, word.RefIndex(s)) {
            return some(SingleStepResult(res: rt.Fallback, next_pc: hit, needs_env: false))
        }
        return some(SingleStepResult(res: rt.Fallback, next_pc: pc, needs_env: true))
    }
    if ins.op == ops.Op.SwitchCompletion {
        kind := vs.ReadReg(fp, Trunc[u32](ins.operands[0].val))
        if !word.IsInt32(kind) {
            _ = runtime.InternalError(mut *h)
            return some(SingleStepResult(res: word.Exc, next_pc: pc, needs_env: false))
        }
        kv := word.UnboxInt32(kind)
        if kv == lumen.CompletionThrow {
            h.CxMut().pending = vs.ReadReg(fp, Trunc[u32](ins.operands[1].val))
            h.CxMut().lumen_pc = pc
            return some(SingleStepResult(res: word.Exc, next_pc: pc, needs_env: false))
        }
        k := Trunc[u32](ins.operands[2].val)
        def := runtime.SwitchDefault(bytes, k) else {
            _ = runtime.InternalError(mut *h)
            return some(SingleStepResult(res: word.Exc, next_pc: pc, needs_env: false))
        }
        if hit := runtime.SwitchFind(bytes, k, bits.I32Bits(kv)) {
            return some(SingleStepResult(res: rt.Fallback, next_pc: hit, needs_env: false))
        }
        return some(SingleStepResult(res: rt.Fallback, next_pc: def, needs_env: false))
    }
    return none
}

// Outcome of executing one instruction past an `Op.Break` using side-table opcode `orig_opcode`.
struct SingleStepResult {
    // Frame-loop return word: `rt.Fallback` if stopped cleanly at `next_pc` or needs Env at `pc`.
    res: word.Value
    // Next bytecode offset in the frame (when `res == rt.Fallback` and `needs_env == false`), or abort pc.
    next_pc: u32
    // True when the stepped instruction itself requires `Env` (`Call`, `GetNamed`, `Loop` poll, etc.).
    needs_env: bool
}

// Executes the single instruction at `pc` using `orig_opcode` (from `DebugCopy.side_table`), keeping all
// other breakpoints in the function armed so later iterations and multi-agent execution stop properly.
StepSingleDebugInstr[H: DebugPauseHandler](
    run_frame: FrameLoop,
    h: mut roots.Heap,
    vs: mut stack.VmStack,
    ct: &trusted.CodeTable,
    cluster: mut runtime.ClusterDebugState,
    agent: mut runtime.AgentDebugState,
    handler: mut H,
    fp: u64,
    fn_index: u32,
    img: &trusted.TrustedImage,
    pc: u32,
    orig_opcode: u8,
): SingleStepResult {
    return StepSingleDebugInstrWithHooks(
        run_frame,
        h,
        vs,
        ct,
        &trusted.NoInterruptHooks,
        cluster,
        agent,
        handler,
        fp,
        fn_index,
        img,
        pc,
        orig_opcode,
    )
}

StepSingleDebugInstrWithHooks[H: DebugPauseHandler](
    run_frame: FrameLoop,
    h: mut roots.Heap,
    vs: mut stack.VmStack,
    ct: &trusted.CodeTable,
    hooks: &trusted.InterruptHooks,
    cluster: mut runtime.ClusterDebugState,
    agent: mut runtime.AgentDebugState,
    handler: mut H,
    fp: u64,
    fn_index: u32,
    img: &trusted.TrustedImage,
    pc: u32,
    orig_opcode: u8,
): SingleStepResult {
    bytes := img.Bytes()
    base_code := runtime.CodeSectionOf(bytes) else {
        _ = runtime.InternalError(mut *h)
        return SingleStepResult(res: word.Exc, next_pc: pc, needs_env: false)
    }
    consts := runtime.RayRt.Consts(bytes)

    eff_op := rt.ResolveDispatchOpcode(base_code, orig_opcode, pc) else {
        _ = runtime.InternalError(mut *h)
        return SingleStepResult(res: word.Exc, next_pc: pc, needs_env: false)
    }
    ins := lumen.DecodeInstruction(base_code, pc) else {
        _ = runtime.InternalError(mut *h)
        return SingleStepResult(res: word.Exc, next_pc: pc, needs_env: false)
    }

    // Handle `Loop` explicitly so `Loop pc` (target == pc) or tight loops cannot trap on `step_buf`.
    if ins.op == ops.Op.Loop {
        target := runtime.RayRt.JumpTarget(base_code, pc, 0) else {
            _ = runtime.InternalError(mut *h)
            return SingleStepResult(res: word.Exc, next_pc: pc, needs_env: false)
        }
        polled := DebugEntryPoll(h, &*vs, ct, hooks, cluster, agent, handler, fp, target)
        if word.IsSentinel(polled) {
            return SingleStepResult(res: polled, next_pc: pc, needs_env: false)
        }
        return SingleStepResult(res: rt.Fallback, next_pc: target, needs_env: false)
    }

    // Handle `SwitchInt` / `SwitchStr` / `SwitchCompletion` directly so targets stop cleanly after one step.
    if sw := StepSwitchDebugInstr(h, &*vs, fp, bytes, pc, &ins) {
        return sw
    }

    // Unconditional `Jmp` to self: handle poll and return target directly without copying.
    if ins.op == ops.Op.Jmp {
        target := runtime.RayRt.JumpTarget(base_code, pc, 0) else {
            _ = runtime.InternalError(mut *h)
            return SingleStepResult(res: word.Exc, next_pc: pc, needs_env: false)
        }
        if target == pc {
            polled := DebugEntryPoll(h, &*vs, ct, hooks, cluster, agent, handler, fp, target)
            if word.IsSentinel(polled) {
                return SingleStepResult(res: polled, next_pc: pc, needs_env: false)
            }
            return SingleStepResult(res: rt.Fallback, next_pc: target, needs_env: false)
        }
    }

    // Conditional jump targeting self (`target == pc`) cannot arm `Break` at target inside `step_buf`:
    // poll interrupts and resolve the step directly so a taken self-branch cannot spin inside `run_frame`.
    var cond_target: ?u32 = none
    if IsCondJumpOp(ins.op) {
        target := runtime.RayRt.JumpTarget(base_code, pc, 1) else {
            _ = runtime.InternalError(mut *h)
            return SingleStepResult(res: word.Exc, next_pc: pc, needs_env: false)
        }
        if target == pc {
            polled := DebugEntryPoll(h, &*vs, ct, hooks, cluster, agent, handler, fp, target)
            if word.IsSentinel(polled) {
                return SingleStepResult(res: polled, next_pc: pc, needs_env: false)
            }
            v := vs.ReadReg(fp, Trunc[u32](ins.operands[0].val))
            fallthrough := pc +% ins.len
            if ins.op == ops.Op.JmpNullish {
                next := if word.IsUndefinedOrNull(v) { pc } else { fallthrough }
                return SingleStepResult(res: rt.Fallback, next_pc: next, needs_env: false)
            }
            if ins.op == ops.Op.JmpUndef {
                next := if word.IsUndefined(v) { pc } else { fallthrough }
                return SingleStepResult(res: rt.Fallback, next_pc: next, needs_env: false)
            }
            truth := DebugQuickTruthiness(v) else {
                return SingleStepResult(res: rt.Fallback, next_pc: pc, needs_env: true)
            }
            taken := if ins.op == ops.Op.JmpTrue { truth } else { !truth }
            next := if taken { pc } else { fallthrough }
            return SingleStepResult(res: rt.Fallback, next_pc: next, needs_env: false)
        }
        cond_target = some(target)
    }

    var sc := cluster.AllocArena().Sub() else {
        _ = runtime.InternalError(mut *h)
        return SingleStepResult(res: word.Exc, next_pc: pc, needs_env: false)
    }
    defer sc.Free()
    var step_buf := List[u8].New(&sc)
    defer {
        _ = step_buf.Done()
    }
    active := cluster.ActiveCode(fn_index, base_code)
    if !CopyWithOpcodeAt(active, mut step_buf, pc, eff_op) {
        _ = runtime.InternalError(mut *h)
        return SingleStepResult(res: word.Exc, next_pc: pc, needs_env: false)
    }

    if ins.op == ops.Op.Jmp {
        target := runtime.RayRt.JumpTarget(base_code, pc, 0) else {
            _ = runtime.InternalError(mut *h)
            return SingleStepResult(res: word.Exc, next_pc: pc, needs_env: false)
        }
        t_off := runtime.OpcodeOffsetAt(base_code, target) else {
            _ = runtime.InternalError(mut *h)
            return SingleStepResult(res: word.Exc, next_pc: pc, needs_env: false)
        }
        if Cast[int](t_off) >= step_buf.Len() {
            _ = runtime.InternalError(mut *h)
            return SingleStepResult(res: word.Exc, next_pc: pc, needs_env: false)
        }
        step_buf.ItemsMut()[Cast[int](t_off)] = ops.OpCode(ops.Op.Break)
    } else if !IsTerminatorOp(ins.op) {
        fallthrough := pc +% ins.len
        if Cast[int](fallthrough) < base_code.Len() {
            ft_off := runtime.OpcodeOffsetAt(base_code, fallthrough) else {
                _ = runtime.InternalError(mut *h)
                return SingleStepResult(res: word.Exc, next_pc: pc, needs_env: false)
            }
            if Cast[int](ft_off) >= step_buf.Len() {
                _ = runtime.InternalError(mut *h)
                return SingleStepResult(res: word.Exc, next_pc: pc, needs_env: false)
            }
            step_buf.ItemsMut()[Cast[int](ft_off)] = ops.OpCode(ops.Op.Break)
        }
        if target := cond_target {
            t_off := runtime.OpcodeOffsetAt(base_code, target) else {
                _ = runtime.InternalError(mut *h)
                return SingleStepResult(res: word.Exc, next_pc: pc, needs_env: false)
            }
            if Cast[int](t_off) >= step_buf.Len() {
                _ = runtime.InternalError(mut *h)
                return SingleStepResult(res: word.Exc, next_pc: pc, needs_env: false)
            }
            step_buf.ItemsMut()[Cast[int](t_off)] = ops.OpCode(ops.Op.Break)
        }
    }

    if build.Profile != build.ProfileKind.Release {
        CheckFrame(h.Cx(), &*vs, ct, fp)
    }
    h.CxMut().code = img.Ref().Addr() +% Cast[uint](lumen.ImageCodeOffset)
    var step_pc: u32 = pc
    res := run_frame(h, vs, fp, consts, step_buf.Items(), pc, mut step_pc)
    if rt.IsFallback(res) {
        if step_pc == pc {
            return SingleStepResult(res: rt.Fallback, next_pc: pc, needs_env: true)
        }
        return SingleStepResult(res: rt.Fallback, next_pc: step_pc, needs_env: false)
    }
    return SingleStepResult(res: res, next_pc: step_pc, needs_env: false)
}
