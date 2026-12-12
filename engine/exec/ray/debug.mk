// Why: Runs Ray interpreter frames with debugger breakpoints, stepping (`StepInto`/`StepOver`/`StepOut`), `debugger;` traps, and C-frame deferral.
// What: `DebugAction`, `DebugPauseInfo`, `DebugPauseHandler`, `DebugEnvPauseHandler`, `RunWithDebug`, `RunDebug`, `RunInWithDebug`, `RunInWithDebugEnv`, `PollDebug`, `StepWithDebug`, and `StepWithDebugWithHooks`.
// How: Leaves shipping `ray_gen.RunFrame` untouched when no breakpoint is active; in debug mode enters published `DebugCopy` bytecode, resolves `Op.Break` via `rt.ResolveDebugBreak`, and single-steps replaced opcodes cleanly.

import oct_front.lumen
import oct_front.spectrum.ops
import oct_heap.cx
import oct_heap.roots
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import ray_gen
import rt
import runtime
import std.build
import stdrt = std.runtime

/// Action returned by `DebugPauseHandler.OnPause`.
export enum DebugAction {
    /// Resume execution past the paused instruction (or poll).
    Continue
    /// Step into the next statement or callee.
    StepInto
    /// Step over calls in the current frame to the next statement.
    StepOver
    /// Step out of the current frame to the caller's next statement.
    StepOut
    /// Terminate execution immediately (`word.Term`).
    Abort
}

/// Snapshot passed to `DebugPauseHandler.OnPause` describing the pause location and kind.
export struct DebugPauseInfo {
    /// Function entry index in `CodeTable`.
    export fn_index: u32
    /// Frame pointer of the paused frame.
    export fp: u64
    /// Bytecode offset of the paused instruction (or poll pc for deferred hits).
    export pc: u32
    /// Replaced side-table opcode byte at `pc` (or `0` if triggered at a poll without a trap instruction).
    export orig_opcode: u8
    /// True iff this pause was deferred across a live C frame.
    export deferred: bool
    /// True iff triggered by an agent single-step target.
    export is_step: bool
    /// True iff triggered by an agent breakpoint.
    export is_breakpoint: bool
}

/// Host/debugger callback interface invoked when an agent pauses at a breakpoint, step, or deferred poll.
export interface DebugPauseHandler {
    OnPause(
        mut self,
        cluster: mut runtime.ClusterDebugState,
        agent: mut runtime.AgentDebugState,
        vs: &stack.VmStack,
        ct: &trusted.CodeTable,
        info: &DebugPauseInfo,
    ): DebugAction
}

/// Full-environment debugger pause handler receiving `mut runtime.Env` while the paused JS stack remains live
/// on `env.vs`, enabling live `Runtime.evaluate`, `Debugger.evaluateOnCallFrame`, `Runtime.getProperties`,
/// `HeapProfiler.takeHeapSnapshot`, and `` breakpoint changes during pause.
export interface DebugEnvPauseHandler {
    OnPauseEnv(
        mut self,
        env: mut runtime.Env,
        cluster: mut runtime.ClusterDebugState,
        agent: mut runtime.AgentDebugState,
        info: &DebugPauseInfo,
    ): DebugAction
}

struct NoOpPauseHandler {}

impl DebugPauseHandler for NoOpPauseHandler {
    OnPause(
        mut self,
        cluster: mut runtime.ClusterDebugState,
        agent: mut runtime.AgentDebugState,
        vs: &stack.VmStack,
        ct: &trusted.CodeTable,
        info: &DebugPauseInfo,
    ): DebugAction {
        _ = cluster
        _ = agent
        _ = vs
        _ = ct
        _ = info
        return DebugAction.Continue
    }
}

struct PauseSlot {
    hit: bool
    info: DebugPauseInfo
}

EmptyPauseInfo(): DebugPauseInfo {
    return DebugPauseInfo(fn_index: 0, fp: 0, pc: 0, orig_opcode: 0, deferred: false, is_step: false, is_breakpoint: false)
}

/// Runs the frame at `start_fp` from `pc` through `run_frame` with debug-copy breakpoint support.
/// Environment-required exits other than `Loop` polls or `Op.Break` raise an internal error at `exit.pc`,
/// matching `RunWith`.
export RunWithDebug[H: DebugPauseHandler](
    run_frame: FrameLoop,
    h: mut roots.Heap,
    vs: mut stack.VmStack,
    ct: &trusted.CodeTable,
    cluster: mut runtime.ClusterDebugState,
    agent: mut runtime.AgentDebugState,
    handler: mut H,
    base: u64,
    start_fp: u64,
    pc: u32,
): word.Value {
    var exit := runtime.EnvExit(fp: start_fp, pc: pc)
    var res := StepWithDebug(run_frame, h, vs, ct, cluster, agent, handler, base, start_fp, pc, word.Undefined, mut exit)
    for rt.IsFallback(res) {
        if header := PollExitTarget(ct, &*vs, &exit) {
            res = StepWithDebug(run_frame, h, vs, ct, cluster, agent, handler, base, exit.fp, header, word.Undefined, mut exit)
            continue
        }
        raise := runtime.InternalError(mut *h)
        res = StepWithDebug(run_frame, h, vs, ct, cluster, agent, handler, base, exit.fp, exit.pc, raise, mut exit)
    }
    return res
}

/// Convenience wrapper for `RunWithDebug` using `ray_gen.RunFrame` starting at `base`.
export RunDebug[H: DebugPauseHandler](
    h: mut roots.Heap,
    vs: mut stack.VmStack,
    ct: &trusted.CodeTable,
    cluster: mut runtime.ClusterDebugState,
    agent: mut runtime.AgentDebugState,
    handler: mut H,
    base: u64,
    pc: u32,
): word.Value {
    return RunWithDebug(ray_gen.RunFrame, h, vs, ct, cluster, agent, handler, base, base, pc)
}

/// Runs frames through `StepWithDebugWithHooks` inside `mut runtime.Env`, performing environment ops (`Call`,
/// `GetNamed`, `Loop` polls, etc.) via `runtime.PerformEnvExit` while servicing breakpoints, `StepInto`/`StepOver`/
/// `StepOut`, `Op.Debugger`, deferred C-frame polls, and `&env.interrupt_hooks`.
export RunInWithDebug[H: DebugPauseHandler](
    run_frame: FrameLoop,
    env: mut runtime.Env,
    cluster: mut runtime.ClusterDebugState,
    agent: mut runtime.AgentDebugState,
    handler: mut H,
    base: u64,
    pc: u32,
): word.Value {
    var exit := runtime.EnvExit(fp: base, pc: pc)
    var at := runtime.Resume(fp: base, pc: pc, raise: word.Undefined)
    for {
        runtime.SafepointIfDue(env)
        var h := roots.Heap.NewRunning(mut *env.s.agent_cx, env.pk, &*env.code) else {
            return runtime.InternalIn(env)
        }
        res := StepWithDebugWithHooks(
            run_frame,
            mut h,
            mut *env.vs,
            &*env.code,
            &env.interrupt_hooks,
            cluster,
            agent,
            handler,
            base,
            at.fp,
            at.pc,
            at.raise,
            mut exit,
        )
        if !rt.IsFallback(res) {
            return res
        }
        at = runtime.PerformEnvExit(env, exit.fp, exit.pc)
        if at.fp == runtime.SuspendReturnFp {
            return at.raise
        }
    }
}

/// Like `RunInWithDebug`, delivering pauses to `DebugEnvPauseHandler.OnPauseEnv` with full `mut runtime.Env`
/// while the paused call stack stays live on `env.vs` (for CDP Debugger/Runtime/Profiler/HeapProfiler).
export RunInWithDebugEnv[H: DebugEnvPauseHandler](
    run_frame: FrameLoop,
    env: mut runtime.Env,
    cluster: mut runtime.ClusterDebugState,
    agent: mut runtime.AgentDebugState,
    handler: mut H,
    base: u64,
    pc: u32,
): word.Value {
    var exit := runtime.EnvExit(fp: base, pc: pc)
    var at := runtime.Resume(fp: base, pc: pc, raise: word.Undefined)
    var noop := NoOpPauseHandler()
    for {
        runtime.SafepointIfDue(env)
        var h := roots.Heap.NewRunning(mut *env.s.agent_cx, env.pk, &*env.code) else {
            return runtime.InternalIn(env)
        }
        var pslot := PauseSlot(hit: false, info: EmptyPauseInfo())
        res := StepWithDebugCore(
            run_frame, mut h, mut *env.vs, &*env.code, &env.interrupt_hooks,
            cluster, agent, mut noop, some(mut pslot), base, at.fp, at.pc, at.raise, mut exit,
        )
        if !rt.IsFallback(res) {
            return res
        }
        if pslot.hit {
            pinfo := pslot.info
            act := handler.OnPauseEnv(env, cluster, agent, &pinfo)
            if act == DebugAction.Abort {
                return word.Term
            }
            var h2 := roots.Heap.NewRunning(mut *env.s.agent_cx, env.pk, &*env.code) else {
                return runtime.InternalIn(env)
            }
            ApplyDebugAction(mut h2, &*env.vs, &*env.code, cluster, agent, base, pinfo.fp, pinfo.fn_index, act)
            img := env.code.States().Verified(pinfo.fn_index) else {
                return runtime.InternalIn(env)
            }
            if pinfo.orig_opcode == ops.OpCode(ops.Op.Debugger) {
                base_c := runtime.CodeSectionOf(img.Bytes()) else { return runtime.InternalIn(env) }
                ilen := DecodeInstrLen(base_c, pinfo.pc) else { return runtime.InternalIn(env) }
                at = runtime.Resume(fp: pinfo.fp, pc: pinfo.pc +% ilen, raise: word.Undefined)
                continue
            }
            base_c := runtime.CodeSectionOf(img.Bytes()) else { return runtime.InternalIn(env) }
            if !IsBreakAt(cluster.ActiveCode(pinfo.fn_index, base_c), pinfo.pc) {
                at = runtime.Resume(fp: pinfo.fp, pc: pinfo.pc, raise: word.Undefined)
                continue
            }
            stepped := StepSingleDebugInstrWithHooks(
                run_frame, mut h2, mut *env.vs, &*env.code, &env.interrupt_hooks,
                cluster, agent, mut noop, pinfo.fp, pinfo.fn_index, &img, pinfo.pc, pinfo.orig_opcode,
            )
            if !rt.IsFallback(stepped.res) {
                if stepped.res < rt.Fallback {
                    call_pc := Trunc[u32](env.vs.ReadFrameCell(pinfo.fp, stack.CellReturnState))
                    prev := runtime.PopFrame(mut *env.s.agent_cx, &*env.vs, pinfo.fp)
                    if pinfo.fp <= base {
                        return stepped.res
                    }
                    // Mirror StepWithDebugCore caller-flooding when StepOver/StepInto leaves a frame on a return.
                    sm := agent.StepModeOf()
                    if (sm == runtime.StepMode.Over && prev < agent.StepTargetFp()) || sm == runtime.StepMode.Into {
                        if sm == runtime.StepMode.Over {
                            agent.SetStepTargetFp(prev)
                        }
                        caller_fn := stack.DecodeFrameFnIndex(env.vs.ReadFrameCell(prev, stack.CellCodeRecord))
                        FloodFnForStep(cluster, agent, &*env.code, caller_fn)
                    }
                    if prev_img := runtime.FrameImage(&*env.code, &*env.vs, prev) {
                        if prev_code := runtime.CodeSectionOf(prev_img.Bytes()) {
                            if next := Deliver(mut *env.vs, prev, prev_code, call_pc, stepped.res) {
                                at = runtime.Resume(fp: prev, pc: next, raise: word.Undefined)
                                continue
                            }
                        }
                    }
                    return runtime.InternalIn(env)
                }
                at = runtime.Resume(fp: pinfo.fp, pc: stepped.next_pc, raise: stepped.res)
                continue
            }
            if stepped.needs_env {
                at = runtime.PerformEnvExit(env, pinfo.fp, stepped.next_pc)
                if at.fp == runtime.SuspendReturnFp {
                    return at.raise
                }
                continue
            }
            at = runtime.Resume(fp: pinfo.fp, pc: stepped.next_pc, raise: word.Undefined)
            continue
        }
        at = runtime.PerformEnvExit(env, exit.fp, exit.pc)
        if at.fp == runtime.SuspendReturnFp {
            return at.raise
        }
    }
}

/// Checks at an entry or loop poll whether a deferred C-frame hit is ready to pause,
/// and invokes `handler.OnPause` if so.
export PollDebug[H: DebugPauseHandler](
    cluster: mut runtime.ClusterDebugState,
    agent: mut runtime.AgentDebugState,
    vs: &stack.VmStack,
    ct: &trusted.CodeTable,
    fp: u64,
    pc: u32,
    handler: mut H,
): DebugAction {
    hit := rt.CheckDeferredBreakAtPoll(agent) else {
        return DebugAction.Continue
    }
    info := DebugPauseInfo(
        fn_index: hit.fn_index,
        fp: fp,
        pc: hit.pc,
        orig_opcode: hit.orig_opcode,
        deferred: true,
        is_step: false,
        is_breakpoint: true,
    )
    return handler.OnPause(cluster, agent, vs, ct, &info)
}

// Entry/loop poll for debug runs: checks deferred C-frame breakpoint hits first, then runs
// the interrupt poll with `hooks` if agent poke bits are pending.
DebugEntryPoll[H: DebugPauseHandler](
    h: mut roots.Heap,
    vs: &stack.VmStack,
    ct: &trusted.CodeTable,
    hooks: &trusted.InterruptHooks,
    cluster: mut runtime.ClusterDebugState,
    agent: mut runtime.AgentDebugState,
    handler: mut H,
    fp: u64,
    pc: u32,
): word.Value {
    if PollDebug(cluster, agent, vs, ct, fp, pc, handler) == DebugAction.Abort {
        return word.Term
    }
    if (h.Cx().flags & cx.FlagIntegrity) != 0 {
        return word.Term
    }
    if stdrt.Unlikely(h.AgentPoke().Pending()) {
        return EntryPoll(h, vs, hooks, fp, pc)
    }
    return word.Undefined
}

// True iff `code` currently has `Op.Debugger` at `pc`'s opcode byte.
IsDebuggerOpAt(code: []u8, pc: u32): bool {
    op_off := runtime.OpcodeOffsetAt(code, pc) else {
        return false
    }
    return code[Cast[int](op_off)] == ops.OpCode(ops.Op.Debugger)
}

// Returns the byte length of the instruction at `pc`, or `none` if decoding fails.
DecodeInstrLen(code: []u8, pc: u32): ?u32 {
    ins := lumen.DecodeInstruction(code, pc) else {
        return none
    }
    return some(ins.len)
}

// Floods all statement-start positions of `fn_index` into `cluster`/`agent` for stepping.
FloodFnForStep(
    cluster: mut runtime.ClusterDebugState,
    agent: mut runtime.AgentDebugState,
    ct: &trusted.CodeTable,
    fn_index: u32,
) {
    img := ct.States().Verified(fn_index) else { return }
    _ = cluster.FloodStatements(agent, fn_index, img.Bytes(), 0) else {}
}

// Applies `action` returned by `DebugPauseHandler.OnPause`: configures `StepMode`, floods target
// statements for `StepInto`/`StepOver`/`StepOut`, and arms/disarms `InterruptStepBit`.
ApplyDebugAction(
    h: mut roots.Heap,
    vs: &stack.VmStack,
    ct: &trusted.CodeTable,
    cluster: mut runtime.ClusterDebugState,
    agent: mut runtime.AgentDebugState,
    base: u64,
    fp: u64,
    fn_index: u32,
    action: DebugAction,
) {
    match action {
        .Continue | .Abort {
            _ = cluster.ClearAgentStepBreaks(agent)
            agent.ClearStepState()
            runtime.ClearStepInterrupt(h)
        }
        .StepOver {
            _ = cluster.ClearAgentStepBreaks(agent)
            agent.StartStepState(runtime.StepMode.Over, fp, fp, false, false)
            FloodFnForStep(cluster, agent, ct, fn_index)
            _ = runtime.ArmStepInterrupt(h)
        }
        .StepInto {
            _ = cluster.ClearAgentStepBreaks(agent)
            agent.StartStepState(runtime.StepMode.Into, fp, fp, false, false)
            FloodFnForStep(cluster, agent, ct, fn_index)
            _ = runtime.ArmStepInterrupt(h)
        }
        .StepOut {
            _ = cluster.ClearAgentStepBreaks(agent)
            if fp > base {
                caller_fp := vs.ReadFrameCell(fp, stack.CellCallerVmSp)
                caller_fn := stack.DecodeFrameFnIndex(vs.ReadFrameCell(caller_fp, stack.CellCodeRecord))
                agent.StartStepState(runtime.StepMode.Out, fp, caller_fp, false, false)
                FloodFnForStep(cluster, agent, ct, caller_fn)
                _ = runtime.ArmStepInterrupt(h)
            } else {
                agent.StartStepState(runtime.StepMode.Out, fp, 0, true, false)
                runtime.ClearStepInterrupt(h)
            }
        }
    }
}

// Enters the frame loop for `img`, executing `cluster.ActiveCode(fn_index, base_code)` (which returns
// the published `DebugCopy` if active, quickened copy if active, or verified base code).
EnterDebugCode(
    run_frame: FrameLoop,
    h: mut roots.Heap,
    vs: mut stack.VmStack,
    ct: &trusted.CodeTable,
    cluster: &runtime.ClusterDebugState,
    fp: u64,
    fn_index: u32,
    img: &trusted.TrustedImage,
    at: u32,
    thrown: mut u32,
): word.Value {
    if build.Profile != build.ProfileKind.Release {
        CheckFrame(h.Cx(), &*vs, ct, fp)
    }
    bytes := img.Bytes()
    base_code := runtime.CodeSectionOf(bytes) else {
        return runtime.InternalError(mut *h)
    }
    active := cluster.ActiveCode(fn_index, base_code)
    h.CxMut().code = img.Ref().Addr() +% Cast[uint](lumen.ImageCodeOffset)
    return run_frame(h, vs, fp, runtime.RayRt.Consts(bytes), active, at, thrown)
}

// True iff `code` currently has `Op.Break` at `pc`'s opcode byte (strictly after any Wide/ExtraWide prefix).
IsBreakAt(code: []u8, pc: u32): bool {
    op_off := runtime.OpcodeOffsetAt(code, pc) else {
        return false
    }
    return code[Cast[int](op_off)] == ops.OpCode(ops.Op.Break)
}

/// Mirror of `Step` (`ray.mk`) that runs frames using `ClusterDebugState` debug copies and
/// `AgentDebugState` per-agent breakpoints/stepping/deferrals.
export StepWithDebug[H: DebugPauseHandler](
    run_frame: FrameLoop,
    h: mut roots.Heap,
    vs: mut stack.VmStack,
    ct: &trusted.CodeTable,
    cluster: mut runtime.ClusterDebugState,
    agent: mut runtime.AgentDebugState,
    handler: mut H,
    base: u64,
    start_fp: u64,
    pc: u32,
    raise: word.Value,
    exit: mut runtime.EnvExit,
): word.Value {
    return StepWithDebugWithHooks(run_frame, h, vs, ct, &trusted.NoInterruptHooks, cluster, agent, handler, base, start_fp, pc, raise, exit)
}

/// `StepWithDebug` parameterized over explicit `hooks: &trusted.InterruptHooks`,
/// supporting full `StepInto` / `StepOver` / `StepOut` stepping and `Op.Debugger` pauses.
export StepWithDebugWithHooks[H: DebugPauseHandler](
    run_frame: FrameLoop,
    h: mut roots.Heap,
    vs: mut stack.VmStack,
    ct: &trusted.CodeTable,
    hooks: &trusted.InterruptHooks,
    cluster: mut runtime.ClusterDebugState,
    agent: mut runtime.AgentDebugState,
    handler: mut H,
    base: u64,
    start_fp: u64,
    pc: u32,
    raise: word.Value,
    exit: mut runtime.EnvExit,
): word.Value {
    return StepWithDebugCore(run_frame, h, vs, ct, hooks, cluster, agent, handler, none, base, start_fp, pc, raise, exit)
}

StepWithDebugCore[H: DebugPauseHandler](
    run_frame: FrameLoop,
    h: mut roots.Heap,
    vs: mut stack.VmStack,
    ct: &trusted.CodeTable,
    hooks: &trusted.InterruptHooks,
    cluster: mut runtime.ClusterDebugState,
    agent: mut runtime.AgentDebugState,
    handler: mut H,
    pause_out: ?mut PauseSlot,
    base: u64,
    start_fp: u64,
    pc: u32,
    raise: word.Value,
    exit: mut runtime.EnvExit,
): word.Value {
    var p_out := pause_out
    var fp := start_fp
    var at := pc
    var raising := word.IsSentinel(raise)
    var raise_term := raise == word.Term
    raise_fallback := rt.IsFallback(raise)
    caller := Caller(code: h.Cx().code, pc: Trunc[u32](vs.ReadFrameCell(base, stack.CellReturnState)))
    h.CxMut().lumen_pc = pc

    // Entry poll + deferred C-frame breakpoint check.
    if !raising && (stdrt.Unlikely(h.AgentPoke().Pending()) || (agent.HasDeferredHit() && !agent.InCFrame())) {
        polled := DebugEntryPoll(h, &*vs, ct, hooks, cluster, agent, handler, start_fp, pc)
        if word.IsSentinel(polled) {
            raising = true
            raise_term = polled == word.Term
        }
    }

    var ret: ?word.Value = none
    var after_return := false
    var call_pc: u32 = 0
    var loop_pc: u32 = 0
    for {
        var res := rt.Fallback
        var thrown: ?u32 = none
        if raising {
            raising = false
            res = if raise_term { word.Term } else if raise_fallback { rt.Fallback } else { word.Exc }
            thrown = some(at)
        } else if img := runtime.FrameImage(ct, &*vs, fp) {
            if v := ret {
                ret = none
                after_return = false
                if code_sec := runtime.CodeSectionOf(img.Bytes()) {
                    if next := Deliver(vs, fp, code_sec, call_pc, v) {
                        at = next
                    } else {
                        h.CxMut().lumen_pc = call_pc
                        thrown = some(call_pc)
                    }
                } else {
                    _ = runtime.InternalError(mut *h)
                    h.CxMut().lumen_pc = call_pc
                    thrown = some(call_pc)
                }
            }
            if thrown.IsNone() {
                fn_index := stack.DecodeFrameFnIndex(vs.ReadFrameCell(fp, stack.CellCodeRecord))
                // Patch any `Op.Debugger` statements on entry to `fn_index` so `debugger;` traps cleanly.
                if at == 0 {
                    _ = cluster.PatchDebuggerStatements(agent, fn_index, img.Bytes())
                }
                // StepInto: flood any newly entered callee (at == 0) so we pause on its first statement.
                if at == 0 && agent.StepModeOf() == runtime.StepMode.Into {
                    _ = cluster.FloodStatements(agent, fn_index, img.Bytes(), 0) else {}
                }
                res = EnterDebugCode(run_frame, h, vs, ct, &*cluster, fp, fn_index, &img, at, mut loop_pc)
                for rt.IsFallback(res) {
                    // Distinguish Op.Break / Op.Debugger traps from a true Env exit.
                    var is_break := false
                    var is_debugger_stmt := false
                    if base_code := runtime.CodeSectionOf(img.Bytes()) {
                        active := cluster.ActiveCode(fn_index, base_code)
                        is_break = IsBreakAt(active, loop_pc)
                        if !is_break {
                            is_debugger_stmt = IsDebuggerOpAt(active, loop_pc)
                        }
                    } else {
                        _ = runtime.InternalError(mut *h)
                        res = word.Exc
                        break
                    }
                    if is_debugger_stmt {
                        // `debugger;` statement pause.
                        _ = cluster.ClearAgentStepBreaks(agent)
                        agent.ClearStepState()
                        runtime.ClearStepInterrupt(h)
                        info := DebugPauseInfo(
                            fn_index: fn_index,
                            fp: fp,
                            pc: loop_pc,
                            orig_opcode: ops.OpCode(ops.Op.Debugger),
                            deferred: false,
                            is_step: false,
                            is_breakpoint: true,
                        )
                        if ps := mut p_out {
                            ps.hit = true
                            ps.info = info
                            h.CxMut().lumen_fp = fp
                            h.CxMut().lumen_pc = loop_pc
                            h.CxMut().code = caller.code
                            *exit = runtime.EnvExit(fp: fp, pc: loop_pc)
                            return rt.Fallback
                        }
                        act := handler.OnPause(cluster, agent, &*vs, ct, &info)
                        if act == DebugAction.Abort {
                            res = word.Term
                            break
                        }
                        ApplyDebugAction(h, &*vs, ct, cluster, agent, base, fp, fn_index, act)
                        if base_dbg := runtime.CodeSectionOf(img.Bytes()) {
                            if ilen := DecodeInstrLen(base_dbg, loop_pc) {
                                at = loop_pc +% ilen
                                res = EnterDebugCode(run_frame, h, vs, ct, &*cluster, fp, fn_index, &img, at, mut loop_pc)
                                continue
                            }
                        }
                        _ = runtime.InternalError(mut *h)
                        res = word.Exc
                        break
                    }
                    if !is_break {
                        // Also check deferred C-frame hit before returning to Env on a poll/exit if no C frame is live.
                        if agent.HasDeferredHit() && !agent.InCFrame() {
                            if PollDebug(cluster, agent, &*vs, ct, fp, loop_pc, handler) == DebugAction.Abort {
                                res = word.Term
                                break
                            }
                        }
                        h.CxMut().code = caller.code
                        *exit = runtime.EnvExit(fp: fp, pc: loop_pc)
                        return rt.Fallback
                    }
                    br := rt.ResolveDebugBreak(&*cluster, agent, h.CxMut(), fn_index, loop_pc)
                    if br.action == rt.BreakActionKind.InternalError {
                        _ = runtime.InternalError(mut *h)
                        res = word.Exc
                        break
                    }
                    // Step-only hits respect `AcceptsStepFrame(fp)` so `StepOver` skips recursive callees and `StepOut` skips inner frames.
                    var should_pause := br.action == rt.BreakActionKind.Pause
                    if should_pause && br.is_step && !br.is_breakpoint && !agent.AcceptsStepFrame(fp) {
                        should_pause = false
                    }
                    if should_pause {
                        _ = cluster.ClearAgentStepBreaks(agent)
                        agent.ClearStepState()
                        runtime.ClearStepInterrupt(h)
                        info := DebugPauseInfo(
                            fn_index: fn_index,
                            fp: fp,
                            pc: loop_pc,
                            orig_opcode: br.orig_opcode,
                            deferred: false,
                            is_step: br.is_step,
                            is_breakpoint: br.is_breakpoint,
                        )
                        if ps := mut p_out {
                            ps.hit = true
                            ps.info = info
                            h.CxMut().lumen_fp = fp
                            h.CxMut().lumen_pc = loop_pc
                            h.CxMut().code = caller.code
                            *exit = runtime.EnvExit(fp: fp, pc: loop_pc)
                            return rt.Fallback
                        }
                        act := handler.OnPause(cluster, agent, &*vs, ct, &info)
                        if act == DebugAction.Abort {
                            res = word.Term
                            break
                        }
                        ApplyDebugAction(h, &*vs, ct, cluster, agent, base, fp, fn_index, act)
                        if br.orig_opcode == ops.OpCode(ops.Op.Debugger) {
                            if base_c := runtime.CodeSectionOf(img.Bytes()) {
                                if ilen := DecodeInstrLen(base_c, loop_pc) {
                                    at = loop_pc +% ilen
                                    res = EnterDebugCode(run_frame, h, vs, ct, &*cluster, fp, fn_index, &img, at, mut loop_pc)
                                    continue
                                }
                            }
                            _ = runtime.InternalError(mut *h)
                            res = word.Exc
                            break
                        }
                        // If last breakpoint at `loop_pc` was removed while paused, resume on restored code!
                        var restored := false
                        if base_reloaded := runtime.CodeSectionOf(img.Bytes()) {
                            reloaded := cluster.ActiveCode(fn_index, base_reloaded)
                            restored = !IsBreakAt(reloaded, loop_pc)
                        } else {
                            _ = runtime.InternalError(mut *h)
                            res = word.Exc
                            break
                        }
                        if restored {
                            at = loop_pc
                            res = EnterDebugCode(run_frame, h, vs, ct, &*cluster, fp, fn_index, &img, at, mut loop_pc)
                            continue
                        }
                    }
                    if br.orig_opcode == ops.OpCode(ops.Op.Debugger) {
                        if base_c := runtime.CodeSectionOf(img.Bytes()) {
                            if ilen := DecodeInstrLen(base_c, loop_pc) {
                                at = loop_pc +% ilen
                                res = EnterDebugCode(run_frame, h, vs, ct, &*cluster, fp, fn_index, &img, at, mut loop_pc)
                                continue
                            }
                        }
                        _ = runtime.InternalError(mut *h)
                        res = word.Exc
                        break
                    }
                    stepped := StepSingleDebugInstrWithHooks(
                        run_frame,
                        h,
                        vs,
                        ct,
                        hooks,
                        cluster,
                        agent,
                        handler,
                        fp,
                        fn_index,
                        &img,
                        loop_pc,
                        br.orig_opcode,
                    )
                    if rt.IsFallback(stepped.res) {
                        if stepped.needs_env {
                            h.CxMut().lumen_pc = stepped.next_pc
                            h.CxMut().code = caller.code
                            *exit = runtime.EnvExit(fp: fp, pc: stepped.next_pc)
                            return rt.Fallback
                        }
                        at = stepped.next_pc
                        res = EnterDebugCode(run_frame, h, vs, ct, &*cluster, fp, fn_index, &img, at, mut loop_pc)
                        continue
                    }
                    res = stepped.res
                    loop_pc = stepped.next_pc
                    break
                }
                if res >= rt.Fallback {
                    thrown = some(loop_pc)
                }
            }
        } else {
            h.CxMut().lumen_pc = if after_return { call_pc } else { at }
        }
        if res < rt.Fallback {
            call_pc = Trunc[u32](vs.ReadFrameCell(fp, stack.CellReturnState))
            prev := runtime.PopFrame(h.CxMut(), &*vs, fp)
            if fp <= base {
                Leave(h.CxMut(), &caller)
                return res
            }
            // Stepping propagation across frame pop: if StepOver/StepInto leaves a frame, flood the caller!
            sm := agent.StepModeOf()
            if (sm == runtime.StepMode.Over && prev < agent.StepTargetFp()) || sm == runtime.StepMode.Into {
                if sm == runtime.StepMode.Over {
                    agent.SetStepTargetFp(prev)
                }
                caller_fn := stack.DecodeFrameFnIndex(vs.ReadFrameCell(prev, stack.CellCodeRecord))
                FloodFnForStep(cluster, agent, ct, caller_fn)
            }
            fp = prev
            ret = some(res)
            after_return = true
            continue
        }
        term := res == word.Term || (h.Cx().flags & cx.FlagIntegrity) != 0
        ret = none
        after_return = false
        if rt.IsFallback(res) {
            _ = runtime.InternalError(mut *h)
        }
        to := Unwind(h, &*vs, ct, fp, base, term, thrown) else {
            Leave(h.CxMut(), &caller)
            return if term { word.Term } else { word.Exc }
        }
        fp = to.fp
        at = to.pc
    }
}
