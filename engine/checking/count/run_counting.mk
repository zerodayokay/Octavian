// Why: the --count and --dump=cases flags require live execution that tallies every bytecode, case, and slow path.
// What: CountingRunOptions, CountingRunInEnv, RunCountingCapture, and RunCountingScript.
// How: passes an atomic counter table through EnterHooks via std.dyn.SharedRef and dispatches Ray frames over ray_gen.RunFrame and PerformEnvExit.

import count_gen
import oct_base.bits
import oct_exec.ray
import oct_exec.ray_gen
import oct_exec.rt
import oct_exec.runtime
import oct_front.lumen
import oct_front.spectrum.ops
import oct_heap.roots
import oct_heap.stack
import oct_heap.word
import jit_rt = oct_jit.rt
import octavian
import std.atomic
import std.dyn

const SmallCountCodeCap: int = 2048
const SmallCountConstsCap: int = 1024
/// Per-run shared counter table passed into `CountingRunInEnv` via `EnterHooks.event_loop.host`.
view struct SharedCountingState {
    slots: []atomic.Atomic[u64]
    case_idx: count_gen.CaseIndexTable
}

SharedCountingState.New(a: &Arena, case_idx: count_gen.CaseIndexTable): OutOfMemory!SharedCountingState from a {
    var s := List[atomic.Atomic[u64]].New(a)
    try s.Reserve(CountSlots)
    for _ in 0..CountSlots {
        try s.Push(atomic.Atomic[u64].New(0))
    }
    return SharedCountingState(slots: s.Done()[..], case_idx: case_idx)
}

SlowCovIdForOp(op: ops.Op): ?u32 {
    return match op {
        .GetNamed | .GetNamedOpt | .GetSuper | .GetPrivate | .GetGlobal { some(runtime.CovGetNamed) }
        .GetKeyed | .GetSuperKeyed { some(runtime.CovGetKeyed) }
        .SetNamed | .SetPrivate | .SetGlobal { some(runtime.CovSetNamed) }
        .SetKeyed | .SetSuperKeyed { some(runtime.CovSetKeyed) }
        .DefineKeyed { some(runtime.CovDefineKeyed) }
        .DefineNamed | .DefineMethod | .DefineGetter | .DefineSetter | .DefinePrivate { some(runtime.CovDefineNamed) }
        .DeleteNamed | .DeleteName | .DeleteGlobal { some(runtime.CovDeleteNamed) }
        .DeleteKeyed { some(runtime.CovDeleteKeyed) }
        .HasKeyed | .HasPrivate { some(runtime.CovHasKeyed) }
        .Call | .CallUndefThis | .CallSpread | .CallEval | .CallEvalSpread | .CallIntrinsic | .CallRuntime { some(runtime.CovCall) }
        .New | .NewSpread { some(runtime.CovConstruct) }
        _ { none }
    }
}

SharedCountingState.RecordOp(&self, op: ops.Op, slow_path: bool) {
    items := self.slots
    op_idx := Cast[int](CountOpBase) + Cast[int](ops.OpCode(op))
    if op_idx >= Cast[int](CountOpBase) && op_idx < items.Len() {
        // relaxed; single-agent counting table snapshotted after octavian.Run joins.
        _ = items[op_idx].FetchAdd(1, atomic.Relaxed)
    }
    cc := self.case_idx.OpCaseCount(op)
    if cc > 0 {
        c_off: u32 = if slow_path && cc > 1 { cc -% 1 } else { 0 }
        if slot := self.case_idx.SlotOf(op, c_off) {
            si := Cast[int](slot)
            if si >= 0 && si < Cast[int](runtime.CovRuntimeBase) && si < items.Len() {
                // relaxed; single-agent counting table snapshotted after octavian.Run joins.
                _ = items[si].FetchAdd(1, atomic.Relaxed)
            }
        }
    }
    if slow_path {
        if cov_id := SlowCovIdForOp(op) {
            ci := Cast[int](cov_id)
            if ci >= Cast[int](runtime.CovRuntimeBase) && ci < Cast[int](runtime.CovEnd) && ci < items.Len() {
                // relaxed; single-agent counting table snapshotted after octavian.Run joins.
                _ = items[ci].FetchAdd(1, atomic.Relaxed)
            }
        }
    }
}

SharedCountingState.Snapshot(&self, a: &Arena): OutOfMemory![]u64 from a {
    items := self.slots
    var out := try a.Slice[u64](CountSlots)
    for i in 0..CountSlots {
        // relaxed; called after octavian.Run joins synchronously in RunCountingCapture.
        out[i] = if i < items.Len() { items[i].Load(atomic.Relaxed) } else { 0 }
    }
    return out[..]
}

CountingHostFromEnv(env: &runtime.Env): ?dyn.SharedRef from env {
    hooks := env.host_event_loop else { return none }
    return hooks.host
}

IsControlFlowOp(op: ops.Op): bool {
    return match op {
        .Jmp | .JmpTrue | .JmpFalse | .JmpNullish | .JmpUndef | .Loop |
            .SwitchInt | .SwitchStr | .SwitchCompletion |
            .Return | .Throw | .ReThrow | .AsyncReturn | .AsyncThrow |
            .Yield | .Await | .Break | .Debugger { true }
        _ { false }
    }
}

IsCondBranchOp(op: ops.Op): bool {
    return match op {
        .JmpTrue | .JmpFalse | .JmpNullish | .JmpUndef { true }
        _ { false }
    }
}

IsReturnOp(op: ops.Op): bool {
    return op == ops.Op.Return
}

// FrameLoop that immediately returns `rt.Fallback` at `pc`, allowing `ray.Step` to handle
// exception unwinding (`Unwind`), `PopFrame`, and `EntryPoll` and hand back the exact handler pc.
StopImmediatelyLoop(
    h: mut roots.Heap,
    vs: mut stack.VmStack,
    fp: u64,
    consts: []u8,
    code: []u8,
    pc: u32,
    thrown: mut u32,
): word.Value {
    _ = h
    _ = vs
    _ = fp
    _ = consts
    _ = code
    *thrown = pc
    return rt.Fallback
}

// Counts every instruction decoded linearly in `[start_pc, end_pc)` as fast-path, plus optionally `end_pc` itself.
CountLinearRange(st: &SharedCountingState, code: []u8, start_pc: u32, end_pc: u32, include_end: bool, end_slow: bool) {
    var cur := start_pc
    var guard := 0
    for cur < end_pc && Cast[int](cur) < code.Len() && guard < 16384 {
        dec := lumen.DecodeInstruction(code, cur) else { break }
        st.RecordOp(dec.op, false)
        if dec.len == 0 {
            break
        }
        cur = cur +% dec.len
        guard += 1
    }
    if include_end && Cast[int](end_pc) < code.Len() {
        match lumen.DecodeInstruction(code, end_pc) {
            ok(dec) { st.RecordOp(dec.op, end_slow) }
            err(_) {}
        }
    }
}

// Finds the byte offset where the straight-line basic block starting at `start_pc` ends (just before the first
// control-flow op or end of `code`). Returns `start_pc` if `code[start_pc]` is itself a control-flow op.
FindBasicBlockEnd(code: []u8, start_pc: u32): u32 {
    var cur := start_pc
    var guard := 0
    for Cast[int](cur) < code.Len() && guard < 1024 {
        dec := lumen.DecodeInstruction(code, cur) else { break }
        if IsControlFlowOp(dec.op) {
            break
        }
        if dec.len == 0 {
            break
        }
        cur = cur +% dec.len
        guard += 1
    }
    return cur
}

// Delivers a callee's return value `v` to the caller's call instruction at `call_pc`.
DeliverReturnToCaller(vs: mut stack.VmStack, fp: u64, code: []u8, call_pc: u32, v: word.Value): ?u32 {
    ins := lumen.DecodeInstruction(code, call_pc) else { return none }
    if ins.operand_count == 0 || ins.operands[0].val < 0 {
        return none
    }
    vs.WriteReg(fp, Trunc[u32](ins.operands[0].val), v)
    return some(call_pc +% ins.len)
}

// Outcome of executing one basic block or single control-flow instruction in a copied code buffer.
struct StepBlockOutcome {
    // `rt.Fallback` if continuing in frame (`next_pc`) or needing `PerformEnvExit` (`needs_env = true`);
    // `< rt.Fallback` if returning a normal JS value from the current frame;
    // `word.Exc` / `word.Term` if unwinding an exception or termination at `next_pc`.
    res: word.Value
    next_pc: u32
    needs_env: bool
}

// Executes one straight-line basic block or control-flow op from `at` inside `patched_code` (mutable copy of `orig_code`).
ExecuteCountedStep(
    st: &SharedCountingState,
    h: mut roots.Heap,
    vs: mut stack.VmStack,
    fp: u64,
    img_bytes: []u8,
    consts: []u8,
    orig_code: []u8,
    patched: mut []u8,
    at: u32,
): StepBlockOutcome {
    ins := lumen.DecodeInstruction(orig_code, at) else {
        _ = runtime.InternalError(mut *h)
        return StepBlockOutcome(res: word.Exc, next_pc: at, needs_env: false)
    }

    // 1. Switch instructions (evaluated directly against the verified switch table in `img_bytes`).
    if ins.op == ops.Op.SwitchInt {
        st.RecordOp(ins.op, false)
        k := Trunc[u32](ins.operands[1].val)
        def := runtime.SwitchDefault(img_bytes, k) else {
            _ = runtime.InternalError(mut *h)
            return StepBlockOutcome(res: word.Exc, next_pc: at, needs_env: false)
        }
        key := rt.SwitchIntKey(vs.ReadReg(fp, Trunc[u32](ins.operands[0].val)))
        if want := key {
            if hit := runtime.SwitchFind(img_bytes, k, want) {
                return StepBlockOutcome(res: rt.Fallback, next_pc: hit, needs_env: false)
            }
        }
        return StepBlockOutcome(res: rt.Fallback, next_pc: def, needs_env: false)
    }
    if ins.op == ops.Op.SwitchStr {
        k := Trunc[u32](ins.operands[1].val)
        def := runtime.SwitchDefault(img_bytes, k) else {
            st.RecordOp(ins.op, true)
            _ = runtime.InternalError(mut *h)
            return StepBlockOutcome(res: word.Exc, next_pc: at, needs_env: false)
        }
        s := vs.ReadReg(fp, Trunc[u32](ins.operands[0].val))
        if !word.IsString(s) {
            st.RecordOp(ins.op, false)
            return StepBlockOutcome(res: rt.Fallback, next_pc: def, needs_env: false)
        }
        if hit := runtime.SwitchFind(img_bytes, k, word.RefIndex(s)) {
            st.RecordOp(ins.op, false)
            return StepBlockOutcome(res: rt.Fallback, next_pc: hit, needs_env: false)
        }
        st.RecordOp(ins.op, true)
        return StepBlockOutcome(res: rt.Fallback, next_pc: at, needs_env: true)
    }
    if ins.op == ops.Op.SwitchCompletion {
        st.RecordOp(ins.op, false)
        kind := vs.ReadReg(fp, Trunc[u32](ins.operands[0].val))
        if !word.IsInt32(kind) {
            _ = runtime.InternalError(mut *h)
            return StepBlockOutcome(res: word.Exc, next_pc: at, needs_env: false)
        }
        kv := word.UnboxInt32(kind)
        if kv == lumen.CompletionThrow {
            h.CxMut().pending = vs.ReadReg(fp, Trunc[u32](ins.operands[1].val))
            h.CxMut().lumen_pc = at
            return StepBlockOutcome(res: word.Exc, next_pc: at, needs_env: false)
        }
        k := Trunc[u32](ins.operands[2].val)
        def := runtime.SwitchDefault(img_bytes, k) else {
            _ = runtime.InternalError(mut *h)
            return StepBlockOutcome(res: word.Exc, next_pc: at, needs_env: false)
        }
        if hit := runtime.SwitchFind(img_bytes, k, bits.I32Bits(kv)) {
            return StepBlockOutcome(res: rt.Fallback, next_pc: hit, needs_env: false)
        }
        return StepBlockOutcome(res: rt.Fallback, next_pc: def, needs_env: false)
    }

    // 2. Unconditional Jmp: count and jump directly (zero RunFrame round-trip!).
    if ins.op == ops.Op.Jmp {
        st.RecordOp(ins.op, false)
        target := runtime.RayRt.JumpTarget(orig_code, at, 0) else {
            _ = runtime.InternalError(mut *h)
            return StepBlockOutcome(res: word.Exc, next_pc: at, needs_env: false)
        }
        return StepBlockOutcome(res: rt.Fallback, next_pc: target, needs_env: false)
    }

    // 3. Loop header: poll interrupt via RunFrame if pending, else step past Loop header cleanly.
    if ins.op == ops.Op.Loop {
        fallthrough := at +% ins.len
        var p1_off: ?u32 = none
        var p1_orig: u8 = 0
        if Cast[int](fallthrough) < patched.Len() {
            match runtime.OpcodeOffsetAt(orig_code, fallthrough) {
                ok(off) {
                    p1_off = some(off)
                    p1_orig = patched[Cast[int](off)]
                    patched[Cast[int](off)] = ops.OpCode(ops.Op.Break)
                }
                err(_) {}
            }
        }
        var thrown: u32 = at
        res := ray_gen.RunFrame(h, vs, fp, consts, patched[..], at, mut thrown)
        if off := p1_off {
            patched[Cast[int](off)] = p1_orig
        }
        if rt.IsFallback(res) {
            if thrown == at {
                st.RecordOp(ins.op, true)
                return StepBlockOutcome(res: rt.Fallback, next_pc: at, needs_env: true)
            }
            st.RecordOp(ins.op, false)
            return StepBlockOutcome(res: rt.Fallback, next_pc: thrown, needs_env: false)
        }
        st.RecordOp(ins.op, false)
        return StepBlockOutcome(res: res, next_pc: thrown, needs_env: false)
    }

    // 4. Conditional branch (`JmpTrue`, `JmpFalse`, `JmpNullish`, `JmpUndef`): patch `Op.Break` at both
    //    `fallthrough` and `target` so `ray_gen.RunFrame` evaluates the exact spec condition and stops right after.
    if IsCondBranchOp(ins.op) {
        fallthrough := at +% ins.len
        target := runtime.RayRt.JumpTarget(orig_code, at, 1) else {
            st.RecordOp(ins.op, true)
            _ = runtime.InternalError(mut *h)
            return StepBlockOutcome(res: word.Exc, next_pc: at, needs_env: false)
        }
        var p1_off: ?u32 = none
        var p1_orig: u8 = 0
        var p2_off: ?u32 = none
        var p2_orig: u8 = 0
        if Cast[int](fallthrough) < patched.Len() && fallthrough != at {
            match runtime.OpcodeOffsetAt(orig_code, fallthrough) {
                ok(off) {
                    p1_off = some(off)
                    p1_orig = patched[Cast[int](off)]
                    patched[Cast[int](off)] = ops.OpCode(ops.Op.Break)
                }
                err(_) {}
            }
        }
        if Cast[int](target) < patched.Len() && target != at && target != fallthrough {
            match runtime.OpcodeOffsetAt(orig_code, target) {
                ok(off) {
                    p2_off = some(off)
                    p2_orig = patched[Cast[int](off)]
                    patched[Cast[int](off)] = ops.OpCode(ops.Op.Break)
                }
                err(_) {}
            }
        }
        var thrown: u32 = at
        res := ray_gen.RunFrame(h, vs, fp, consts, patched[..], at, mut thrown)
        if off := p2_off {
            patched[Cast[int](off)] = p2_orig
        }
        if off := p1_off {
            patched[Cast[int](off)] = p1_orig
        }
        if rt.IsFallback(res) {
            if thrown == at {
                st.RecordOp(ins.op, true)
                return StepBlockOutcome(res: rt.Fallback, next_pc: at, needs_env: true)
            }
            st.RecordOp(ins.op, false)
            return StepBlockOutcome(res: rt.Fallback, next_pc: thrown, needs_env: false)
        }
        st.RecordOp(ins.op, false)
        return StepBlockOutcome(res: res, next_pc: thrown, needs_env: false)
    }

    // 5. Return, Throw, ReThrow, AsyncReturn, AsyncThrow, Yield, Await, Break, Debugger: single op.
    if IsControlFlowOp(ins.op) {
        var thrown: u32 = at
        res := ray_gen.RunFrame(h, vs, fp, consts, orig_code, at, mut thrown)
        if rt.IsFallback(res) {
            st.RecordOp(ins.op, true)
            return StepBlockOutcome(res: rt.Fallback, next_pc: at, needs_env: true)
        }
        st.RecordOp(ins.op, false)
        return StepBlockOutcome(res: res, next_pc: thrown, needs_env: false)
    }

    // 6. Straight-line basic block `[at.. block_end)`: patch a single `Op.Break` at `block_end` and run at full speed!
    block_end := FindBasicBlockEnd(orig_code, at)
    var p_off: ?u32 = none
    var p_orig: u8 = 0
    if Cast[int](block_end) < patched.Len() {
        match runtime.OpcodeOffsetAt(orig_code, block_end) {
            ok(off) {
                p_off = some(off)
                p_orig = patched[Cast[int](off)]
                patched[Cast[int](off)] = ops.OpCode(ops.Op.Break)
            }
            err(_) {}
        }
    }
    var thrown: u32 = at
    res := ray_gen.RunFrame(h, vs, fp, consts, patched[..], at, mut thrown)
    if off := p_off {
        patched[Cast[int](off)] = p_orig
    }
    if rt.IsFallback(res) {
        if p_off.IsSome() && thrown == block_end {
            CountLinearRange(st, orig_code, at, block_end, false, false)
            return StepBlockOutcome(res: rt.Fallback, next_pc: block_end, needs_env: false)
        }
        CountLinearRange(st, orig_code, at, thrown, true, true)
        return StepBlockOutcome(res: rt.Fallback, next_pc: thrown, needs_env: true)
    }
    CountLinearRange(st, orig_code, at, thrown, true, false)
    return StepBlockOutcome(res: res, next_pc: thrown, needs_env: false)
}

// Runs one step in a large function (> SmallCountCodeCap) using a scoped sub-arena copy.
RunLargeCountedStep(
    env: mut runtime.Env,
    fp: u64,
    at: u32,
): ?StepBlockOutcome {
    var sub := env.scratch.Sub() else { return none }
    defer sub.Free()
    img := runtime.FrameImage(&*env.code, &*env.vs, fp) else { return none }
    bytes := img.Bytes()
    src_code := runtime.CodeOf(bytes)
    src_consts := runtime.RayRt.Consts(bytes)
    var code_buf := sub.Slice[u8](src_code.Len()) else { return none }
    var consts_buf := sub.Slice[u8](src_consts.Len()) else { return none }
    var img_buf := sub.Slice[u8](bytes.Len()) else { return none }
    code_buf.CopyFrom(src_code)
    consts_buf.CopyFrom(src_consts)
    img_buf.CopyFrom(bytes)
    var patched := sub.Slice[u8](src_code.Len()) else { return none }
    patched.CopyFrom(src_code)
    env.s.agent_cx.code = img.Ref().Addr() +% Cast[uint](lumen.ImageCodeOffset)
    var h := roots.Heap.NewRunning(mut *env.s.agent_cx, env.pk, &*env.code) else { return none }
    hooks := env.host_event_loop else { return none }
    host_ref := hooks.host else { return none }
    return some(ExecuteCountedStep(host_ref.Get[SharedCountingState](), mut h, mut *env.vs, fp, img_buf[..], consts_buf[..], code_buf[..], patched, at))
}

/// Installed on `env.ray.run_env` during `--count` / `--dump=cases` runs to count every executed Lumen
/// bytecode, Spectrum case, and runtime slow path across all frames and callbacks.
export CountingRunInEnv(env: mut runtime.Env, base: u64, pc: u32, cache: ?mut runtime.RayFrameCache): word.Value {
    if CountingHostFromEnv(&*env).IsNone() {
        return ray.RunInEnv(env, base, pc, cache)
    }
    // Extract the `SharedRef` cleanly inside each non-mutating step so `*env` is never held borrowed across mutations.
    caller_code := env.s.agent_cx.code
    caller_pc := Trunc[u32](env.vs.ReadFrameCell(base, stack.CellReturnState))
    env.s.agent_cx.lumen_pc = pc

    var fp := base
    var at := pc
    var raise := word.Undefined

    var small_code: [SmallCountCodeCap]u8 = [0; SmallCountCodeCap]
    var small_patched: [SmallCountCodeCap]u8 = [0; SmallCountCodeCap]
    var small_consts: [SmallCountConstsCap]u8 = [0; SmallCountConstsCap]

    for {
        runtime.SafepointIfDue(env)
        if word.IsSentinel(raise) {
            var exit := runtime.EnvExit(fp: fp, pc: at)
            var h := roots.Heap.NewRunning(mut *env.s.agent_cx, env.pk, &*env.code) else {
                env.s.agent_cx.code = caller_code
                env.s.agent_cx.lumen_pc = caller_pc
                return if raise == word.Term { word.Term } else { word.Exc }
            }
            u_res := ray.Step(StopImmediatelyLoop, mut h, mut *env.vs, &*env.code, &env.interrupt_hooks, base, fp, at, raise, mut exit)
            if !rt.IsFallback(u_res) {
                env.s.agent_cx.code = caller_code
                env.s.agent_cx.lumen_pc = caller_pc
                return u_res
            }
            fp = exit.fp
            at = exit.pc
            raise = word.Undefined
            continue
        }

        // Load frame code into local non-borrowing copy (fast stack path for small functions, sub-arena for large).
        var outcome := StepBlockOutcome(res: word.Exc, next_pc: at, needs_env: false)
        var used_small := false
        var has_frame := false
        var code_len := 0
        var consts_len := 0
        var code_addr: uint = 0
        var need_img_bytes := false
        if img := runtime.FrameImage(&*env.code, &*env.vs, fp) {
            has_frame = true
            bytes := img.Bytes()
            src_code := runtime.CodeOf(bytes)
            src_consts := runtime.RayRt.Consts(bytes)
            code_addr = img.Ref().Addr() +% Cast[uint](lumen.ImageCodeOffset)
            match lumen.DecodeInstruction(src_code, at) {
                ok(ins0) {
                    if ins0.op == ops.Op.SwitchInt || ins0.op == ops.Op.SwitchStr || ins0.op == ops.Op.SwitchCompletion {
                        need_img_bytes = true
                    }
                }
                err(_) {}
            }
            if !need_img_bytes && src_code.Len() <= SmallCountCodeCap && src_consts.Len() <= SmallCountConstsCap {
                used_small = true
                code_len = src_code.Len()
                consts_len = src_consts.Len()
                for i in 0..code_len {
                    b := src_code[i]
                    small_code[i] = b
                    small_patched[i] = b
                }
                for i in 0..consts_len {
                    small_consts[i] = src_consts[i]
                }
            }
        }
        if !has_frame {
            env.s.agent_cx.code = caller_code
            env.s.agent_cx.lumen_pc = caller_pc
            return runtime.InternalIn(env)
        }
        if used_small {
            env.s.agent_cx.code = code_addr
            var h := roots.Heap.NewRunning(mut *env.s.agent_cx, env.pk, &*env.code) else {
                env.s.agent_cx.code = caller_code
                env.s.agent_cx.lumen_pc = caller_pc
                return runtime.InternalIn(env)
            }
            empty_img: [0]u8 = []
            hooks := env.host_event_loop else {
                env.s.agent_cx.code = caller_code
                env.s.agent_cx.lumen_pc = caller_pc
                return runtime.InternalIn(env)
            }
            host_ref := hooks.host else {
                env.s.agent_cx.code = caller_code
                env.s.agent_cx.lumen_pc = caller_pc
                return runtime.InternalIn(env)
            }
            outcome = ExecuteCountedStep(host_ref.Get[SharedCountingState](), mut h, mut *env.vs, fp, &empty_img, small_consts[0..consts_len], small_code[0..code_len], mut small_patched[0..code_len], at)
        } else if big := RunLargeCountedStep(env, fp, at) {
            outcome = big
        } else {
            env.s.agent_cx.code = caller_code
            env.s.agent_cx.lumen_pc = caller_pc
            return runtime.InternalIn(env)
        }

        if rt.IsFallback(outcome.res) {
            if !outcome.needs_env {
                at = outcome.next_pc
                continue
            }
            env.s.agent_cx.code = caller_code
            resume := runtime.PerformEnvExit(env, fp, outcome.next_pc)
            if resume.fp == runtime.SuspendReturnFp {
                env.s.agent_cx.code = caller_code
                env.s.agent_cx.lumen_pc = caller_pc
                return resume.raise
            }
            fp = resume.fp
            at = resume.pc
            raise = resume.raise
            continue
        }

        if outcome.res < rt.Fallback {
            call_pc := Trunc[u32](env.vs.ReadFrameCell(fp, stack.CellReturnState))
            prev := runtime.PopFrame(mut *env.s.agent_cx, &*env.vs, fp)
            if fp <= base {
                env.s.agent_cx.code = caller_code
                env.s.agent_cx.lumen_pc = caller_pc
                return outcome.res
            }
            fp = prev
            var delivered := false
            if img := runtime.FrameImage(&*env.code, &*env.vs, prev) {
                if next := DeliverReturnToCaller(mut *env.vs, prev, runtime.CodeOf(img.Bytes()), call_pc, outcome.res) {
                    at = next
                    delivered = true
                }
            }
            if !delivered {
                at = call_pc
                raise = rt.Fallback
            }
            continue
        }

        // Exception or termination sentinel: unwind via `ray.Step(StopImmediatelyLoop...)`.
        at = outcome.next_pc
        raise = outcome.res
    }
}

/// Options driving one real `octavian_check --count` / `--dump=cases` execution.
export struct CountingRunOptions {
    export count: bool
    export dump_cases: bool
    export script_name: str
    export script_src: str
    export seed: ?u64
    export timeout_ms: u32
    export nursery_blocks: u32
    export stress: u32
    export lockdown: bool
    export proposals: str
}

view struct CountingRunCtx {
    sys: &System
    opts: &CountingRunOptions
    cluster_opts: octavian.ClusterOptions
    shared: &SharedCountingState
    exit_code: atomic.Atomic[u32]
}

CountingEngineBody(e: mut octavian.Engine, sc: &Scope, ctx: &CountingRunCtx into sc) {
    _ = sc
    var cl := e.NewCluster(ctx.sys.arena, ctx.cluster_opts) else {
        ctx.sys.PrintErr("octavian_check: cannot create cluster for --count\n") else {}
        // relaxed; read after octavian.Run joins synchronously in RunCountingCapture.
        ctx.exit_code.Store(2, atomic.Relaxed)
        return
    }
    var hooks := octavian.NoEnterHooks
    hooks.event_loop = some(runtime.HostEventLoopHooks(
        host: some(dyn.SharedRef.Of(ctx.shared)),
        ctx: 0,
        wake: none,
        on_enqueue_microtask: none,
        drain_microtasks: none,
        async_context_snapshot: none,
        async_context_enter: none,
        async_context_leave: none,
    ))
    var cur := ctx
    _ = cl.EnterWithHooks(&*e, ctx.sys.arena, ctx.opts.seed, hooks, mut cur, CountingInside) else {
        ctx.sys.PrintErr("octavian_check: cannot enter agent for --count\n") else {}
        // relaxed; read after octavian.Run joins synchronously in RunCountingCapture.
        ctx.exit_code.Store(2, atomic.Relaxed)
    }
    cl.Close(e)
}

CountingInside(w: mut octavian.Inside, ctx_ptr: mut &CountingRunCtx) {
    ctx := *ctx_ptr
    // Force Ray interpreter with our counting `RunInEnv` hook so every bytecode & slow path is counted.
    _ = octavian.TierSetMode(&*w.EnvMut(), jit_rt.TierMode.RayOnly)
    if cur_ray := w.EnvMut().ray {
        var next_ray := cur_ray
        next_ray.run_env = some(CountingRunInEnv)
        w.EnvMut().ray = some(next_ray)
    }

    var code: u32 = 0
    _ = w.Eval(ctx.opts.script_name, ctx.opts.script_src) else err {
        f := octavian.FailureOf(err)
        code = match f {
            .ThrewParse { 3 }
            .Terminated { 4 }
            _ { 1 }
        }
    }
    if code == 0 {
        w.MicrotaskCheckpoint() else err {
            f := octavian.FailureOf(err)
            code = match f {
                .Terminated { 4 }
                _ { 1 }
            }
        }
    }
    out_bytes := w.Output()
    if out_bytes.Len() > 0 {
        ctx.sys.Print("{s}", (s: str.From(out_bytes) else { "" })) else {}
        w.ClearOutput()
    }
    if w.HeapLost() {
        ctx.sys.PrintErr("octavian_check: heap failed HV1 verification\n") else {}
        code = 70
    }
    // relaxed; read after octavian.Run joins synchronously in RunCountingCapture.
    ctx.exit_code.Store(code, atomic.Relaxed)
}

/// Runs `opts.script_src` under `RayCounting`, returning `(exit_code, formatted_count_output, formatted_case_output)`.
export RunCountingCapture(
    sys: &System,
    opts: &CountingRunOptions,
    checks_slot: uint,
    check_stress: u32,
): OutOfMemory!(code: int, count_text: str, case_text: str) from sys.arena {
    a := sys.arena
    case_idx := count_gen.BuildCaseIndexTable(a) else {
        return (code: 2, count_text: "", case_text: "")
    }
    shared := try SharedCountingState.New(a, case_idx)
    var co := octavian.ClusterOptions.Default()
    co.shared_memory = true
    co.lockdown = opts.lockdown
    if opts.proposals.Len() > 0 {
        co.proposals = octavian.ParseClusterProposals(opts.proposals)
    }
    eng_opts := octavian.Options(
        simulated: false,
        checks: octavian.ChecksRecord(slot: checks_slot, stress: opts.stress | check_stress),
        coverage: 0,
        nursery_blocks: opts.nursery_blocks,
        cluster_inbox_slots: 0,
    )
    ctx := CountingRunCtx(
        sys: sys,
        opts: opts,
        cluster_opts: co,
        shared: &shared,
        exit_code: atomic.Atomic[u32].New(0),
    )
    octavian.Run[&CountingRunCtx](a, sys.io, eng_opts, &ctx, CountingEngineBody) else {
        return (code: 2, count_text: "", case_text: "")
    }
    snap := try shared.Snapshot(a)
    count_text := if opts.count { try CountLines(a, snap) } else { "" }
    case_text := if opts.dump_cases { try CaseLines(a, snap, &case_idx.bases, case_idx.cases) } else { "" }
    // relaxed; written before octavian.Run returned synchronously above.
    return (code: Cast[int](ctx.exit_code.Load(atomic.Relaxed)), count_text: count_text, case_text: case_text)
}

/// CLI runner for `octavian_check --count` and `--dump=cases` (prints reports to stdout and returns exit status).
export RunCountingScript(
    sys: &System,
    opts: &CountingRunOptions,
    checks_slot: uint,
    check_stress: u32,
): int {
    res := RunCountingCapture(sys, opts, checks_slot, check_stress) else {
        sys.PrintErr("octavian_check: out of memory during --count\n") else {}
        return 2
    }
    if res.count_text.Len() > 0 {
        sys.Print("{t}", (t: res.count_text)) else {}
    }
    if res.case_text.Len() > 0 {
        sys.Print("{t}", (t: res.case_text)) else {}
    }
    return res.code
}
