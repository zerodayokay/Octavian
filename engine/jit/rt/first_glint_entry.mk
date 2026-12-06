// Why: Staged first-Glint native execution needs a scoped synchronous shim dispatcher and frame-state verifier for TierCheck and runtime shims.
// What: FirstGlintScope, FirstGlintShimCall, and live TierCheck, Interrupt, Range, and RunRay dispatch handlers.
// How: Tracks activation phase atomically within a single active task, validates native marker frames and return PCs against installed ranges, and dispatches shims under the Env loan.

import layout
import oct_exec.agents
import oct_exec.runtime
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.exotic
import masm
import std.atomic
import std.raw

const FirstGlintMarkerBytes: u64 = stack.NativeMarkerCells * stack.VmStackCellBytes
const FirstGlintReady: u32 = 1
const FirstGlintEntering: u32 = 2
const FirstGlintRefilled: u32 = 3
const FirstGlintClosed: u32 = 4

// Created only by the live installation owner and lent synchronously through the private tier hook.
struct FirstGlintScope {
    frames: stack.FirstGlintFrames
    phase: atomic.Atomic[u32]
    route: u64
    route_return: u64
    ctx: uint
    env: uint
    table: uint
    cluster: u32
    agent: u32
    function: u32
    atom: u32
    argument: i32
    realm: uint
    pc: u32
}

FirstGlintScopeOf(ctx: uint, env: &runtime.Env): ?&FirstGlintScope {
    return TierHookScopeRef[FirstGlintScope](ctx, env)
}

FirstGlintScope.Pairs(&self, env: &runtime.Env): bool {
    c := &*env.s.agent_cx
    return self.ctx == raw.Addr(raw.Of(c)) && self.env == raw.Addr(raw.Of(env)) &&
        self.table == raw.Addr(raw.Of(&*env.code)) && self.cluster == env.s.c.ClusterId() && self.agent == c.agent_id &&
        env.pk.Pairs(c) && c.realm == self.realm && runtime.RealmMatches(c, &*env.realm) &&
        u64(c.vm_base) == env.vs.Base() && c.code_table == 0 && c.shape_table == 0 && c.hooks == 0
}

FirstGlintNoCollection(env: &runtime.Env): bool {
    return env.s.agent_cx.collect_due == 0 && env.s.agent_cx.stress == 0 &&
        env.after_collect.IsNone()
}

FirstGlintScope.ReadyFrame(&self, env: &runtime.Env, fp: u64): bool {
    c := &*env.s.agent_cx
    if !self.Pairs(env) || !FirstGlintNoCollection(env) || c.pending != word.Undefined || c.entry_top != 0 ||
        c.exit_fp != 0 || c.exit_pc != 0 || c.js_depth != 0 || c.lumen_pc != self.pc ||
        c.lumen_fp != fp || fp != FirstGlintMarkerBytes || c.vm_sp != fp + stack.LumenFrameBytes(1, 1, 1) ||
        c.vm_sp > env.vs.CommittedBytes() {
        return false
    }
    slot := FirstGlintBudgetSlot(env.first_glint_budget, c, self.function)
    if !slot.IsSome() || slot.Load().budget != 0 {
        return false
    }
    marker := env.vs.ReadNativeMarker(0)
    h := env.vs.ReadFrameHeader(fp)
    f := env.realm.GetGlobalBinding(self.atom)
    return marker.caller_vm_sp == 0 && marker.entry_record == 0 &&
        env.vs.ReadFrameCell(0, stack.CellCodeRecord) == stack.EncodeNativeMarkerCell() &&
        h.caller_vm_sp == 0 && h.code_cell == stack.EncodeLumenCodeCell(self.function, true) &&
        h.return_state == u64(self.pc) && h.argc == 1 && h.caller_realm == u64(self.realm) &&
        f.status == exotic.GlobalReadStatus.Ok && f.binding == exotic.GlobalBindingKind.GlobalProperty &&
        word.IsObject(f.val) && runtime.CalleeArg(env, fp) == f.val &&
        runtime.NewTargetArg(env, fp) == word.Undefined && runtime.ThisArg(env, fp) == word.Undefined &&
        runtime.Arg(env, fp, 0) == word.BoxInt32(self.argument)
}

enum FirstGlintShimCall {
    TierCheck(function: u32, pc: u32)
    Interrupt
    Range
    RunRay(fp: u64)
}

FirstGlintLiveTierCheck(c: uint, function: u32, pc: u32): u64 {
    return FirstGlintDispatch(c, FirstGlintShimCall.TierCheck(function: function, pc: pc))
}

FirstGlintLiveInterrupt(c: uint): u64 {
    return FirstGlintDispatch(c, FirstGlintShimCall.Interrupt)
}

FirstGlintLiveRange(c: uint): u64 {
    return FirstGlintDispatch(c, FirstGlintShimCall.Range)
}

FirstGlintLiveRunRay(c: uint, fp: u64): u64 {
    return FirstGlintDispatch(c, FirstGlintShimCall.RunRay(fp: fp))
}

DispatchFirstEntryEnv[Arg](cx_addr: uint, arg: &Arg, body: fn(mut runtime.Env, uint, &Arg): u64): u64 {
    if AlignOf[runtime.Env]() > 8 {
        return word.Exc
    }
    entry := EntEntryAddr(cx_addr)
    env_addr := stack.FirstGlintEntryEnv(u64(entry), Cast[u64](SizeOf[runtime.Env]()))
    return EntWithEnv[Arg](env_addr, cx_addr, arg, body)
}

FirstGlintDispatch(cx_addr: uint, shim: FirstGlintShimCall): u64 {
    return DispatchFirstEntryEnv(cx_addr, &shim, FirstGlintDispatchIn)
}

FirstGlintDispatchIn(env: mut runtime.Env, cx_addr: uint, shim: &FirstGlintShimCall): u64 {
    c := &*env.s.agent_cx
    if raw.Addr(raw.Of(c)) != cx_addr || !env.pk.Pairs(c) {
        return word.Exc
    }
    tier := env.tier else { return EntInternal(env) }
    run := FirstGlintScopeOf(tier.ctx, &*env) else { return EntInternal(env) }
    // relaxed; this shim is called only by the active task.
    phase := run.phase.Load(atomic.Relaxed)
    if phase != FirstGlintEntering || !run.Pairs(&*env) || !FirstGlintNoCollection(&*env) ||
        !run.AllowsShim(u64(c.exit_pc), *shim) {
        return EntInternal(env)
    }
    frames := run.frames
    route_return := run.route_return
    counts := stack.CheckFirstGlintStack(c, mut *env.vs, &*env.code, &frames) else { return EntInternal(env) }
    if counts.frames != 1 || counts.activations != 1 {
        return EntInternal(env)
    }
    match *shim {
        .TierCheck(function, pc) {
            frame := stack.ReadDirectWin64Exit(c, &*env.vs, u64(raw.Addr(raw.Of(&*env))),
                Cast[u64](SizeOf[runtime.Env]()), function, 1, 1, false) else { return EntInternal(env) }
            expected := (u64(layout.FrameKindGlint) << layout.DescriptorKindShift) | u64(frames.glint.code_index)
            if frame.descriptor != expected || frame.route_pc != route_return {
                return EntInternal(env)
            }
            r := FirstGlintTierCheckIn(env, cx_addr, function, pc)
            if r == 0 {
                run_after_walk := FirstGlintScopeOf(tier.ctx, &*env) else { return EntInternal(env) }
                // relaxed; the synchronous caller now observes the same task's completed refill.
                run_after_walk.phase.Store(FirstGlintRefilled, atomic.Relaxed)
            }
            return r
        }
        .Interrupt {
            a := trusted.LendAgent(mut *env.s.agent_cx, env.pk) else { return EntInternal(env) }
            r := agents.HandleAtPoll(0, a)
            return if word.IsSentinel(r) || r == u64(masm.InterruptStep) { r } else { 0 }
        }
        .Range {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Maximum call stack size exceeded")
        }
        .RunRay(fp) {
            if fp != FirstGlintMarkerBytes {
                return EntInternal(env)
            }
            return runtime.AdapterRunRay(env, fp)
        }
    }
}

FirstGlintScope.AllowsShim(&self, pc: u64, shim: FirstGlintShimCall): bool {
    g := self.frames.glint.start
    r := self.frames.ray.start
    gm := self.frames.glint_maps
    rm := self.frames.ray_maps
    return match shim {
        .TierCheck(function, pc: invocation_pc) {
            pc == g + u64(gm[1]) && function == self.function && invocation_pc == masm.TierCheckInvocationPc
        }
        .Interrupt { pc == g + u64(gm[2]) || pc == r + u64(rm[2]) }
        .Range { pc == g + u64(gm[3]) || pc == g + u64(gm[4]) || pc == r + u64(rm[3]) || pc == r + u64(rm[4]) }
        .RunRay { pc == r + u64(rm[1]) }
    }
}
