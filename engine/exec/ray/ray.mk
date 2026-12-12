// Why: Implements the Ray interpreter entry points, frame loop drivers (`Run`, `RunWith`, `Step`, `RunInEnv`), interrupt polling, and OSR hooks.
// What: `Layer`, `FrameLoop`, `DefaultLoop`, `DefaultLoop.Run`, `RunInEnv`, `Run`, `RunWith`, and `Step`.
// How: Drives generated `$pnone` threaded dispatch over `VmStack` frames, caches small verified bytecode/consts on the stack for zero-borrow `RunInEnv` execution, handles inline ICs and Ray-to-Ray calls, and unwinds via `exc.mk`.

import ic
import oct_front.lumen
import oct_front.lumen.rows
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

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + ic.Layer() + rows.Layer() + ray_gen.Layer() + rt.Layer()
}

// Run's entry and exit around the generated frame loop. The loop runs
// one frame until it returns or ends abruptly; Run loads each frame's code from its function state record, pops the
// returning frame, hands its value to the caller's call instruction, and on a sentinel runs 03 2.5's table walk
// (exc.mk), resuming at the handler it finds or popping every frame down to and including `base` (RY5). Run polls
// interrupts at its entry (EntryPoll) and the arms at every `Loop` (03 4.1.6); frame pushes from the Call arms are
// 's.

/// The frame loop Run uses: ray_gen's arms, or a checking bin's other shape or fallback-only arms.
/// Its parameters are the frame's base, its image's constants' section (`runtime.RayRt.Consts`), its code array, the
/// pc to start at, and where it writes, on an abrupt end only, the offset of the instruction that left it (03 2.5).
/// An arm leaves with NeedsEnv before a TierHooks entry runs generated code.
export type FrameLoop = fn(mut roots.Heap, mut stack.VmStack, u64, []u8, []u8, u32, mut u32): word.Value

/// FrameLoop adapter exposing `ray_gen.RunFrame` as a static method on a type so `dispatch_gen` aliases
/// `--dispatch=t4p`/`t6` without duplicating 256-entry `$pnone` tables.
export struct DefaultLoop {}

/// Runs `ray_gen.RunFrame` with the standard `FrameLoop` signature.
export DefaultLoop.Run(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, consts: []u8, code: []u8, pc: u32, thrown: mut u32): word.Value {
    return ray_gen.RunFrame(h, vs, fp, consts, code, pc, thrown)
}

// Fast return descriptor for cross-function Ray-to-Ray calls in `RunInEnv`.
struct FastRet {
    callee_fp: u64
    dest_reg: u32
    next_pc: u32
    caller_loop_limit: i32
}

const SmallCodeCap: int = 512
const SmallConstsCap: int = 256
const CodeCacheSlots: int = 4

// 4-slot L1 stack cache of verified small function bytecode/consts so `RunInEnv` passes zero-borrow slices
// into `ray_gen.RunFrameEnv` without holding a loan on `env.code` across `mut runtime.Env`.
struct SmallCodeEntry {
    valid: bool
    fn_index: u32
    code_addr: uint
    strict: bool
    code_len: int
    consts_len: int
    code_buf: [SmallCodeCap]u8
    consts_buf: [SmallConstsCap]u8
}

const EmptySmallCode: SmallCodeEntry = SmallCodeEntry(
    valid: false,
    fn_index: 0,
    code_addr: 0,
    strict: false,
    code_len: 0,
    consts_len: 0,
    code_buf: [0; SmallCodeCap],
    consts_buf: [0; SmallConstsCap],
)

// Copies a large verified image's code and constants into scratch lists so no loan on `env.code` crosses `RunFrameEnv`.
CopyLargeImage(
    env: &runtime.Env,
    fp: u64,
    code_copy: mut List[u8],
    consts_copy: mut List[u8],
): ?(strict: bool, code_addr: uint) {
    img := runtime.FrameImage(&*env.code, &*env.vs, fp) else {
        return none
    }
    bytes := img.Bytes()
    info := lumen.ImageFunction(bytes) else {
        return none
    }
    code_addr := img.Ref().Addr() +% Cast[uint](lumen.ImageCodeOffset)
    src_code := runtime.CodeOf(bytes)
    src_consts := runtime.RayRt.Consts(bytes)
    code_copy.Reserve(src_code.Len()) else {
        return none
    }
    for i in 0..src_code.Len() {
        code_copy.Push(src_code[i]) else {
            return none
        }
    }
    consts_copy.Reserve(src_consts.Len()) else {
        return none
    }
    for i in 0..src_consts.Len() {
        consts_copy.Push(src_consts[i]) else {
            return none
        }
    }
    return some((strict: info.strict, code_addr: code_addr))
}

// Runs one large function (`code.Len() > SmallCodeCap || consts.Len() > SmallConstsCap`) by copying its bytes
// into a scoped scratch sub-arena (zero `unsafe`, zero borrow on `env.code`).
RunLargeFrameEnv(
    env: mut runtime.Env,
    fp: u64,
    fn_index: u32,
    at: u32,
    regs: mut [256]u64,
    out: mut ray_gen.E4Exit,
): ?word.Value {
    var sub := env.scratch.Sub() else {
        return none
    }
    defer sub.Free()
    var code_copy := List[u8].New(&sub)
    var consts_copy := List[u8].New(&sub)
    meta := CopyLargeImage(&*env, fp, mut code_copy, mut consts_copy) else {
        return none
    }
    env.s.agent_cx.code = meta.code_addr
    return some(ray_gen.RunFrameEnv(env, fp, fn_index, meta.strict, consts_copy.Items(), code_copy.Items(), at, regs, out))
}

// Outcome of preparing the active frame for `RunFrameEnv` while borrowing `&*env.code` briefly.
struct FramePrep {
    has_img: bool
    is_small: bool
    at: u32
    thrown: ?u32
}

// Validates the frame and refreshes the 4-slot L1 bytecode cache.
PrepareFrameEnv(
    cx_ref: mut cx.Cx,
    vs: mut stack.VmStack,
    code: &trusted.CodeTable,
    fp: u64,
    fn_idx: u32,
    at: u32,
    ent: mut SmallCodeEntry,
): FramePrep {
    img := runtime.FrameImage(code, &*vs, fp) else {
        cx_ref.lumen_pc = at
        return FramePrep(has_img: false, is_small: false, at: at, thrown: none)
    }
    bytes := img.Bytes()
    c_addr := img.Ref().Addr() +% Cast[uint](lumen.ImageCodeOffset)
    if build.Profile != build.ProfileKind.Release {
        CheckFrame(&*cx_ref, &*vs, code, fp)
    }
    if ent.valid && ent.fn_index == fn_idx && ent.code_addr == c_addr {
        return FramePrep(has_img: true, is_small: true, at: at, thrown: none)
    }
    info := lumen.ImageFunction(bytes) else {
        cx_ref.lumen_pc = at
        return FramePrep(has_img: true, is_small: false, at: at, thrown: some(at))
    }
    src_code := runtime.CodeOf(bytes)
    src_consts := runtime.RayRt.Consts(bytes)
    if src_code.Len() <= SmallCodeCap && src_consts.Len() <= SmallConstsCap {
        ent.valid = true
        ent.fn_index = fn_idx
        ent.code_addr = c_addr
        ent.strict = info.strict
        ent.code_len = src_code.Len()
        ent.consts_len = src_consts.Len()
        for i in 0..src_code.Len() {
            ent.code_buf[i] = src_code[i]
        }
        for i in 0..src_consts.Len() {
            ent.consts_buf[i] = src_consts[i]
        }
        return FramePrep(has_img: true, is_small: true, at: at, thrown: none)
    }
    return FramePrep(has_img: true, is_small: false, at: at, thrown: none)
}

/// Runs frames starting at `base` from `pc` through `ray_gen.RunFrameEnv` (`E4` `$pnone` threaded `become` with live
/// GlobalCell/Property/Array ICs and inline Ray-to-Ray calls/returns, ``), maintaining exact parity with `Step`
/// (`RY5`, `CT12.5`, `03 2.5` exception unwinding, interrupt polling, and `PerformEnvExit` for slow/native/JIT ops).
export RunInEnv(env: mut runtime.Env, base: u64, pc: u32): word.Value {
    var fp := base
    var at := pc
    caller := Caller(code: env.s.agent_cx.code, pc: Trunc[u32](env.vs.ReadFrameCell(base, stack.CellReturnState)))
    env.s.agent_cx.lumen_pc = pc

    var raising := false
    var raise_term := false
    var raise_fallback := false

    var fast_rets: [64]FastRet = [FastRet(callee_fp: 0, dest_reg: 0, next_pc: 0, caller_loop_limit: 256); 64]
    var fast_top: int = 0

    var cache: [CodeCacheSlots]SmallCodeEntry = [EmptySmallCode; CodeCacheSlots]
    // Shared 256-slot register window reused across all frames in this `RunInEnv` (zero per-call 2 KiB memset!).
    var regs: [256]u64 = [word.Undefined; 256]

    // Entry poll before first frame run (03 4.1.6).
    runtime.SafepointIfDue(env)
    if (env.s.agent_cx.flags & cx.FlagIntegrity) != 0 {
        raising = true
        raise_term = true
    } else if stdrt.Unlikely(env.pk.Pending()) {
        var hp := roots.Heap.NewRunning(mut *env.s.agent_cx, env.pk, &*env.code) else {
            Leave(mut *env.s.agent_cx, &caller)
            return runtime.InternalIn(env)
        }
        polled := EntryPoll(mut hp, &*env.vs, &env.interrupt_hooks, fp, at)
        if word.IsSentinel(polled) {
            raising = true
            raise_term = polled == word.Term
        } else {
            runtime.SafepointIfDue(env)
            if (env.s.agent_cx.flags & cx.FlagIntegrity) != 0 {
                raising = true
                raise_term = true
            }
        }
    }

    var e4 := ray_gen.E4Exit(thrown: 0, action: ray_gen.E4ActionNone, caller_fp: 0, call_fp: 0, call_fn: 0, call_dest: 0, call_next_pc: 0, call_regs: 0, loop_limit: 256)
    for {
        var res := rt.Fallback
        var thrown: ?u32 = none
        if raising {
            raising = false
            res = if raise_term { word.Term } else if raise_fallback { rt.Fallback } else { word.Exc }
            thrown = some(at)
        } else {
            fn_idx := stack.DecodeFrameFnIndex(env.vs.ReadFrameCell(fp, stack.CellCodeRecord))
            slot := Cast[int](fn_idx & u32(CodeCacheSlots - 1))
            var has_img := false
            var is_small := false
            // Fast cache hit in release mode: verified images are immutable, so a matching `fn_index`
            // in our 4-slot L1 cache skips `FrameImage` lookup completely!
            if build.Profile == build.ProfileKind.Release && cache[slot].valid && cache[slot].fn_index == fn_idx {
                has_img = true
                is_small = true
            } else {
                prep := PrepareFrameEnv(mut *env.s.agent_cx, mut *env.vs, &*env.code, fp, fn_idx, at, mut cache[slot])
                at = prep.at
                thrown = prep.thrown
                has_img = prep.has_img
                is_small = prep.is_small
            }
            if has_img && thrown.IsNone() {
                if is_small {
                    env.s.agent_cx.code = cache[slot].code_addr
                    c_slice := cache[slot].code_buf[0..cache[slot].code_len]
                    k_slice := cache[slot].consts_buf[0..cache[slot].consts_len]
                    res = ray_gen.RunFrameEnv(env, fp, fn_idx, cache[slot].strict, k_slice, c_slice, at, mut regs, mut e4)
                } else if r_big := RunLargeFrameEnv(env, fp, fn_idx, at, mut regs, mut e4) {
                    res = r_big
                } else {
                    env.s.agent_cx.lumen_pc = at
                    thrown = some(at)
                }
                if thrown.IsNone() {
                    if rt.IsFallback(res) {
                        if e4.action == ray_gen.E4ActionCall {
                            if fast_top < 64 {
                                fast_rets[fast_top] = FastRet(callee_fp: e4.call_fp, dest_reg: e4.call_dest, next_pc: e4.call_next_pc, caller_loop_limit: e4.loop_limit)
                                fast_top = fast_top + 1
                            }
                            e4.loop_limit = 256
                            fp = e4.call_fp
                            at = 0
                            // Callee entry poll (03 4.1.6): guaranteed forward progress into callee at pc 0.
                            if (env.s.agent_cx.flags & cx.FlagIntegrity) != 0 {
                                raising = true
                                raise_term = true
                                raise_fallback = false
                            } else if stdrt.Unlikely(env.pk.Pending()) {
                                if hp0 := roots.Heap.NewRunning(mut *env.s.agent_cx, env.pk, &*env.code) {
                                    var hp := hp0
                                    polled := EntryPoll(mut hp, &*env.vs, &env.interrupt_hooks, fp, 0)
                                    if word.IsSentinel(polled) {
                                        raising = true
                                        raise_term = polled == word.Term
                                        raise_fallback = false
                                    } else {
                                        runtime.SafepointIfDue(env)
                                    }
                                }
                            }
                            continue
                        }
                        if e4.action == ray_gen.E4ActionPoll {
                            env.s.agent_cx.code = caller.code
                            fp = e4.call_fp
                            poll_pc := e4.thrown
                            at = e4.call_next_pc
                            runtime.SafepointIfDue(env)
                            if (env.s.agent_cx.flags & cx.FlagIntegrity) != 0 {
                                at = poll_pc
                                raising = true
                                raise_term = true
                                raise_fallback = false
                                continue
                            }
                            if env.pk.Pending() {
                                if hp0 := roots.Heap.NewRunning(mut *env.s.agent_cx, env.pk, &*env.code) {
                                    var hp := hp0
                                    polled := EntryPoll(mut hp, &*env.vs, &env.interrupt_hooks, fp, poll_pc)
                                    if word.IsSentinel(polled) {
                                        at = poll_pc
                                        raising = true
                                        raise_term = polled == word.Term
                                        raise_fallback = false
                                    } else {
                                        runtime.SafepointIfDue(env)
                                    }
                                    continue
                                }
                                thrown = some(poll_pc)
                                res = rt.Fallback
                            } else {
                                continue
                            }
                        } else if e4.action == ray_gen.E4ActionOsr {
                            env.s.agent_cx.code = caller.code
                            fp = e4.call_fp
                            osr_pc := e4.call_next_pc
                            var did_osr := false
                            if th := env.tier {
                                // `` + `O12B`: enter OSR from Ray regardless of cluster tier (Ray/Glint/HeliosFn),
                                // triggering `OnHot` compilation when an OSR entry for `osr_pc` is not yet published.
                                if ent := env.code.GetFunction(fn_idx) {
                                    ent_kind := ent.Kind()
                                    if ent_kind == trusted.CodeKindFnGlint || ent_kind == trusted.CodeKindRay ||
                                        ent_kind == trusted.CodeKindFnHeliosO1 || ent_kind == trusted.CodeKindFnHeliosO2 {
                                        var osr_addr := th.OsrEntry(&*env.s.agent_cx, fn_idx, osr_pc)
                                        if osr_addr == 0 {
                                            osr_addr = th.OnHot(env, fn_idx, 64, osr_pc)
                                        }
                                        if osr_addr != 0 {
                                            res = runtime.EnterJitOsr(env, fp, fn_idx, osr_pc, osr_addr)
                                            did_osr = !rt.IsFallback(res)
                                            if word.IsSentinel(res) {
                                                // Exception or TERM escaped the compiled OSR frame: pop Ray frame `fp`
                                                // and unwind in caller (or exit if `fp <= base`).
                                                call_pc := Trunc[u32](env.vs.ReadFrameCell(fp, stack.CellReturnState))
                                                prev := runtime.PopFrame(mut *env.s.agent_cx, &*env.vs, fp)
                                                if fp <= base {
                                                    Leave(mut *env.s.agent_cx, &caller)
                                                    return res
                                                }
                                                if fast_top > 0 && fast_rets[fast_top - 1].callee_fp == fp {
                                                    fast_top = fast_top - 1
                                                }
                                                fp = prev
                                                at = call_pc
                                                raising = true
                                                raise_term = res == word.Term
                                                raise_fallback = false
                                                continue
                                            }
                                        }
                                    }
                                }
                            }
                            if !did_osr {
                                at = osr_pc
                                continue
                            }
                        } else if e4.action == ray_gen.E4ActionEnvExit {
                            env.s.agent_cx.code = caller.code
                            resume := runtime.PerformEnvExit(env, e4.call_fp, e4.thrown)
                            if resume.fp == runtime.SuspendReturnFp {
                                Leave(mut *env.s.agent_cx, &caller)
                                return resume.raise
                            }
                            fp = resume.fp
                            at = resume.pc
                            if word.IsSentinel(resume.raise) {
                                raising = true
                                raise_term = resume.raise == word.Term
                                raise_fallback = rt.IsFallback(resume.raise)
                            } else {
                                runtime.SafepointIfDue(env)
                                if (env.s.agent_cx.flags & cx.FlagIntegrity) != 0 {
                                    raising = true
                                    raise_term = true
                                    raise_fallback = false
                                } else if stdrt.Unlikely(env.pk.Pending()) {
                                    var hp := roots.Heap.NewRunning(mut *env.s.agent_cx, env.pk, &*env.code) else {
                                        Leave(mut *env.s.agent_cx, &caller)
                                        return runtime.InternalIn(env)
                                    }
                                    polled := EntryPoll(mut hp, &*env.vs, &env.interrupt_hooks, fp, at)
                                    if word.IsSentinel(polled) {
                                        raising = true
                                        raise_term = polled == word.Term
                                        raise_fallback = false
                                    } else {
                                        runtime.SafepointIfDue(env)
                                    }
                                }
                            }
                            continue
                        } else {
                            fp = e4.call_fp
                            thrown = some(e4.thrown)
                        }
                    } else if res >= rt.Fallback {
                        fp = e4.call_fp
                        thrown = some(e4.thrown)
                    } else {
                        fp = e4.call_fp
                    }
                }
            }
        }
        if res < rt.Fallback {
            call_pc := Trunc[u32](env.vs.ReadFrameCell(fp, stack.CellReturnState))
            prev := runtime.PopFrame(mut *env.s.agent_cx, &*env.vs, fp)
            if fp <= base {
                Leave(mut *env.s.agent_cx, &caller)
                return res
            }
            if fast_top > 0 && fast_rets[fast_top - 1].callee_fp == fp {
                fast_top = fast_top - 1
                fr_ent := fast_rets[fast_top]
                env.vs.WriteReg(prev, fr_ent.dest_reg, res)
                e4.loop_limit = fr_ent.caller_loop_limit
                fp = prev
                at = fr_ent.next_pc
                continue
            }
            fp = prev
            if img := runtime.FrameImage(&*env.code, &*env.vs, prev) {
                if next := Deliver(mut *env.vs, prev, runtime.CodeOf(img.Bytes()), call_pc, res) {
                    at = next
                    continue
                }
            }
            env.s.agent_cx.lumen_pc = call_pc
            at = call_pc
            raising = true
            raise_term = false
            raise_fallback = true
            continue
        }
        term := res == word.Term || (env.s.agent_cx.flags & cx.FlagIntegrity) != 0
        var hu := roots.Heap.NewRunning(mut *env.s.agent_cx, env.pk, &*env.code) else {
            Leave(mut *env.s.agent_cx, &caller)
            return if term { word.Term } else { word.Exc }
        }
        if rt.IsFallback(res) {
            _ = runtime.InternalError(mut hu)
        }
        to := Unwind(mut hu, &*env.vs, &*env.code, fp, base, term, thrown) else {
            Leave(mut *env.s.agent_cx, &caller)
            return if term { word.Term } else { word.Exc }
        }
        for fast_top > 0 && fast_rets[fast_top - 1].callee_fp > to.fp {
            fast_top = fast_top - 1
        }
        fp = to.fp
        at = to.pc
    }
}

/// Runs the Lumen frame its caller pushed at `base` (PushFrame, then Prologue) from bytecode offset `pc`, with
/// ray_gen's arms; returns the frame's value, or EXC (with `cx.pending` set) or TERM. On return the frame is popped:
/// `vm_sp`, `lumen_fp`, `cx.realm` and the depth are as they were before its push, on the sentinel path too (RY5,
/// CT12.5), and so is `cx.code`.
export Run(h: mut roots.Heap, vs: mut stack.VmStack, ct: &trusted.CodeTable, base: u64, pc: u32): word.Value {
    return RunWith(ray_gen.RunFrame, h, vs, ct, base, base, pc)
}

/// Run with the frame loop `run_frame`, starting in the frame at `start_fp`, which is `base` or a frame pushed above it
/// (its cell-0 chain reaching `base`), at bytecode offset `pc`. Ray's own callers hold no environment, so an op the
/// loop leaves for it (Step's Fallback) is an internal error raised where it stood; the runtime's callers run frames
/// through Step and perform those ops instead (`runtime.RayEntry.RunIn`).
export RunWith(
    run_frame: FrameLoop,
    h: mut roots.Heap,
    vs: mut stack.VmStack,
    ct: &trusted.CodeTable,
    base: u64,
    start_fp: u64,
    pc: u32,
): word.Value {
    var exit := runtime.EnvExit(fp: start_fp, pc: pc)
    var res := Step(run_frame, h, vs, ct, &trusted.NoInterruptHooks, base, start_fp, pc, word.Undefined, mut exit)
    for rt.IsFallback(res) {
        // A Loop's poll exit goes on at the loop's header, where Step's entry poll handles the pending bits (
        // (2)); any other op left for an environment is an internal error here.
        if header := PollExitTarget(ct, &*vs, &exit) {
            res = Step(run_frame, h, vs, ct, &trusted.NoInterruptHooks, base, exit.fp, header, word.Undefined, mut exit)
            continue
        }
        raise := runtime.InternalError(mut *h)
        res = Step(run_frame, h, vs, ct, &trusted.NoInterruptHooks, base, exit.fp, exit.pc, raise, mut exit)
    }
    return res
}

// The header of the Loop at `exit`, when the frame loop left there for a poll (its arm's slow side); none for any other
// op, or a frame or offset that holds no Loop, which only a corrupt frame gives.
PollExitTarget(ct: &trusted.CodeTable, vs: &stack.VmStack, exit: &runtime.EnvExit): ?u32 {
    img := runtime.FrameImage(ct, vs, exit.fp) else {
        return none
    }
    code := runtime.CodeOf(img.Bytes())
    ins := lumen.DecodeInstruction(code, exit.pc) else {
        return none
    }
    if ins.op != ops.Op.Loop {
        return none
    }
    return runtime.RayRt.JumpTarget(code, exit.pc, 0)
}

// Run's entry poll: an interrupt bit is pending as the frame at `fp` starts or resumes at `pc`,
// which covers every function entry, since a call from script resumes Step at its callee's pc 0. Delegates cleanly
// through `rt.PollSlow` with the caller's `InterruptHooks`. TERM or EXC to raise
// at `pc`, or Undefined to go on.
EntryPoll(h: mut roots.Heap, vs: &stack.VmStack, ih: &trusted.InterruptHooks, fp: u64, pc: u32): word.Value {
    stdrt.Cold()
    if (h.Cx().flags & cx.FlagIntegrity) != 0 {
        return word.Term
    }
    fn_index := stack.DecodeFrameFnIndex(vs.ReadFrameCell(fp, stack.CellCodeRecord))
    return rt.PollSlow(h, ih, fn_index, pc)
}

/// Runs frames from the frame at `start_fp` (`base` or one pushed above it) at offset `pc`, as RunWith, until the
/// frame at `base` returns or a sentinel pops it (its value or the sentinel, RY5), or until an op needs the
/// environment: then every frame stays as it is, `exit` names the frame and the op's offset, `cx.code` is the
/// caller's again, and Step returns the Fallback word (runtime/env_exit.mk). `raise`, EXC or TERM (EXC with
/// `cx.pending` set), raises that sentinel at `pc` in the frame at `start_fp` before anything runs: the throw of an op
/// the environment performed, whose handlers are searched from that op (03 2.5); Undefined runs from `pc`.
export Step(
    run_frame: FrameLoop,
    h: mut roots.Heap,
    vs: mut stack.VmStack,
    ct: &trusted.CodeTable,
    ih: &trusted.InterruptHooks,
    base: u64,
    start_fp: u64,
    pc: u32,
    raise: word.Value,
    exit: mut runtime.EnvExit,
): word.Value {
    var fp := start_fp
    var at := pc
    // `cx.code` names the running Lumen frame's code array, so Step gives its caller's back on every
    // exit: 0 after an outermost run, the calling frame's code after one nested in a slow path. Nothing here reads
    // it: the frame-form fallbacks get the code slice itself (03 3.1), so `cx.code` is T4's.
    // `cx.lumen_pc` likewise: `base`'s cell 2 holds the pc of the frame below it (PushFrame), which
    // every exit that leaves `base` restores, and the entry stores `pc` (K3), so a first entry, a resumption and a
    // raise each start with the running frame's pc.
    // The sentinel to raise at `at` before running, consumed by the first turn. `raise` is one of CT9.1's constant
    // words or Undefined, and it is read here, before the first store through `h`, so only flags cross it (CS38's
    // lint site).
    var raising := word.IsSentinel(raise)
    var raise_term := raise == word.Term
    raise_fallback := rt.IsFallback(raise)
    caller := Caller(code: h.Cx().code, pc: Trunc[u32](vs.ReadFrameCell(base, stack.CellReturnState)))
    h.CxMut().lumen_pc = pc
    // Run's entry poll (03 4.1.6): one relaxed load of the poke record and a not-taken branch; a poll's TERM or EXC is
    // raised at `pc` as an op's throw is. A raise already carries its sentinel, and the walk it starts polls nothing.
    if !raising && ((h.Cx().flags & cx.FlagIntegrity) != 0 || stdrt.Unlikely(h.AgentPoke().Pending())) {
        polled := EntryPoll(h, &*vs, ih, start_fp, pc)
        if word.IsSentinel(polled) {
            raising = true
            raise_term = polled == word.Term
        }
    }
    // A callee's value on its way to the caller's call instruction at `call_pc`, which Deliver places once the
    // caller's image is loaded, so each frame change reads one image (CS38's lint site: the value crosses only the
    // pop and that read, neither of which collects).
    var ret: ?word.Value = none
    // Whether a callee just returned into the frame at `fp` (`ret` is set), kept as a flag so the cold branch below
    // does not read the value word again.
    var after_return := false
    var call_pc: u32 = 0
    // The frame loop's abrupt-exit offset, read only after it returned a sentinel, so a stale one never reaches the walk.
    var loop_pc: u32 = 0
    for {
        // A frame whose function has no verified code, which only a corrupt frame names, or a return Deliver cannot
        // place, raises an internal error: the Fallback word, at the offset `thrown` when Run knows it.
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
                if next := Deliver(vs, fp, runtime.CodeOf(img.Bytes()), call_pc, v) {
                    at = next
                } else {
                    // A cold error branch after a return: the walk sees the caller at its call, not the callee's
                    // last store (K3).
                    h.CxMut().lumen_pc = call_pc
                    thrown = some(call_pc)
                }
            }
            if thrown.IsNone() {
                res = Enter(run_frame, h, vs, ct, fp, &img, at, mut loop_pc)
                if rt.IsFallback(res) {
                    // An op that needs the environment (rt.NeedsEnv, the value-form fallbacks): every frame stays,
                    // and the loop's exit stored the op's offset in `cx.lumen_pc`.
                    h.CxMut().code = caller.code
                    *exit = runtime.EnvExit(fp: fp, pc: loop_pc)
                    return rt.Fallback
                }
                if res >= rt.Fallback {
                    thrown = some(loop_pc)
                }
            }
        } else {
            // No verified code for the frame, which only a corrupt frame names: the internal error is raised where the
            // frame stands, its call after a return (K3: `cx.lumen_pc` is the callee's last store then), else `at`.
            h.CxMut().lumen_pc = if after_return { call_pc } else { at }
        }
        if res < rt.Fallback {
            // Return (03 4.1.2): pop the frame; the base hands its value to Run's caller. Frames above `base` have
            // higher offsets, so `<=` also stops a corrupt cell-0 chain that skips `base` at Run's own frames.
            call_pc = Trunc[u32](vs.ReadFrameCell(fp, stack.CellReturnState))
            prev := runtime.PopFrame(h.CxMut(), &*vs, fp)
            if fp <= base {
                Leave(h.CxMut(), &caller)
                return res
            }
            fp = prev
            ret = some(res)
            after_return = true
            continue
        }
        // A sentinel (03 4.1.7): the Fallback word, which no `Rt` function leaves a frame with, becomes an internal
        // error thrown in the running frame's realm, as any error of its ops is; `res` is one of CT9.1's three
        // constant words, so only whether it is TERM crosses the walk's pops (CS38's lint site).
        term := res == word.Term || (h.Cx().flags & cx.FlagIntegrity) != 0
        // A value still on its way to a caller with no verified code dies with that frame.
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

// What Step gives back to its caller when `base` leaves: `cx.code` as Step found it, and `cx.lumen_pc` as
// `base`'s push found it, the pc of the frame below.
struct Caller {
    code: uint
    pc: u32
}

// Restores `caller`'s `cx.code` and `cx.lumen_pc`: `base` has returned or been popped by the walk (RY5).
Leave(c: mut cx.Cx, caller: &Caller) {
    c.code = caller.code
    c.lumen_pc = caller.pc
}

// Runs the frame at `fp`, whose verified image is `img`, from `at` with `run_frame`: entry, a return into a
// caller, or a handler's resumption. The running frame's code array goes to the loop, which hands it to every
// frame-form fallback (03 3.1), and its address into `cx.code`.
Enter(
    run_frame: FrameLoop,
    h: mut roots.Heap,
    vs: mut stack.VmStack,
    ct: &trusted.CodeTable,
    fp: u64,
    img: &trusted.TrustedImage,
    at: u32,
    thrown: mut u32,
): word.Value {
    if build.Profile != build.ProfileKind.Release {
        CheckFrame(h.Cx(), &*vs, ct, fp)
    }
    bytes := img.Bytes()
    h.CxMut().code = img.Ref().Addr() +% Cast[uint](lumen.ImageCodeOffset)
    return run_frame(h, vs, fp, runtime.RayRt.Consts(bytes), runtime.CodeOf(bytes), at, thrown)
}

// LB1 and CT1's frame shape, in the checked build: the frame Ray enters, or returns into, is the top one,
// reserved for its function entry's A and R, which the collector reads (CT1.1), and its own argc, and its prologue
// ran. With Prologue's own check (the fill covers the R it was given), the fill covers the entry's R cells.
CheckFrame(c: &cx.Cx, vs: &stack.VmStack, ct: &trusted.CodeTable, fp: u64) {
    // INVARIANT LB7: runtime.FrameImage found a verified record at this index, at a function entry's index ( (1)).
    e := ct.GetFunction(stack.DecodeFrameFnIndex(vs.ReadFrameCell(fp, stack.CellCodeRecord))).Must()
    // INVARIANT LB1: the prologue clears the args-only bit after its move and fill, before Run (CT1).
    Assert(!stack.IsArgsOnlyCell(vs.ReadFrameCell(fp, stack.CellCodeRecord)))
    // A popped callee leaves `vm_sp` at its caller's end, so the top frame spans what its push reserved:
    // INVARIANT LB1: PushFrame reserved 8 * (8 + R + max(argc, A)) bytes for the entry's A and R.
    Assert(c.vm_sp -% fp == stack.LumenFrameBytes(e.Arity(), e.Regs(), vs.ReadFrameCell(fp, stack.CellArgc)))
}

// Writes `v` to the destination register (operand 0) of the call instruction at `call_pc` in the frame at `fp`
// and returns the offset after it. The instruction is decoded forward from its first byte, its prefix if any, since
// instructions cannot be decoded backward (03 4.1.2). None for an offset that holds no instruction with a register
// destination, which only a corrupt frame gives.
Deliver(vs: mut stack.VmStack, fp: u64, code: []u8, call_pc: u32, v: word.Value): ?u32 {
    ins := lumen.DecodeInstruction(code, call_pc) else {
        return none
    }
    if ins.operand_count == 0 || ins.operands[0].val < 0 {
        return none
    }
    vs.WriteReg(fp, Trunc[u32](ins.operands[0].val), v)
    return some(call_pc +% ins.len)
}
