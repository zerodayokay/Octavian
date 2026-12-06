// Why: Staged first-Helios execution needs a scoped shim dispatcher validating dependency links, native GC markers, and fallback detours to Ray.
// What: FirstHeliosScope, FirstHeliosShimCall, and Validate/Interrupt/Range/RunRay shim handlers.
// How: Verifies the installed frame link and dependency state before releasing the code lock across optional moving GC, and confirms Ray/cold exit frame invariants.

import oct_exec.agents
import oct_exec.runtime
import oct_heap.barrier
import oct_heap.cx
import oct_heap.halo
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.exotic
import masm
import std.atomic
import std.raw

const FirstHeliosMarkerBytes: u64 = stack.NativeMarkerCells * stack.VmStackCellBytes
const FirstHeliosReady: u32 = 1
const FirstHeliosEntering: u32 = 2
const FirstHeliosValidated: u32 = 3
const FirstHeliosBroken: u32 = 4
const FirstHeliosRanRay: u32 = 5
const FirstHeliosClosed: u32 = 6

// Created only by the live witness owner and lent synchronously through the private tier hook.
view struct FirstHeliosScope {
    installed: mut FirstHeliosInstalled
    phase: atomic.Atomic[u32]
    ctx: uint
    env: uint
    table: uint
    cluster: u32
    agent: u32
    function: u32
    atom: u32
    realm: uint
    pc: u32
    epoch: u64
    validate_calls: atomic.Atomic[u32]
    collect_on_validate: bool
    break_on_validate: bool
    moved_before: u32
    moved_after: u32
    collect_ok: bool
}

FirstHeliosScopeOf(ctx: uint, env: &runtime.Env): ?&FirstHeliosScope {
    return TierHookScopeRef[FirstHeliosScope](ctx, env)
}

FirstHeliosScope.Pairs(&self, env: &runtime.Env): bool {
    c := &*env.s.agent_cx
    return self.ctx == raw.Addr(raw.Of(c)) && self.env == raw.Addr(raw.Of(env)) &&
        self.table == raw.Addr(raw.Of(&*env.code)) && self.cluster == env.s.c.ClusterId() && self.agent == c.agent_id &&
        env.pk.Pairs(c) && c.realm == self.realm && runtime.RealmMatches(c, &*env.realm) &&
        u64(c.vm_base) == env.vs.Base() && c.cage_base == env.s.c.ObjBase() &&
        c.code_table == 0 && c.shape_table == 0 && c.hooks == 0 &&
        self.installed.MatchesTable(&*env.code) &&
        self.installed.nodebug.MatchesRealm(&*env.realm, self.installed.published.ranges[2].code_index)
}

FirstHeliosScope.ReadyFrame(&self, env: &runtime.Env, fp: u64): bool {
    c := &*env.s.agent_cx
    if !self.Pairs(env) || c.pending != word.Undefined || c.entry_top != 0 || c.exit_fp != 0 ||
        c.exit_pc != 0 || c.js_depth != 0 || c.lumen_pc != self.pc || c.lumen_fp != fp ||
        fp != FirstHeliosMarkerBytes || env.first_glint_budget.IsSome() || halo.Flagged(c) {
        return false
    }
    fn_entry := env.code.GetFunction(self.function) else { return false }
    if fn_entry.Kind() != trusted.CodeKindFnHeliosO1 ||
        fn_entry.CodeIndex() != self.installed.published.ranges[2].code_index ||
        fn_entry.EntryAddr() != self.installed.published.ranges[2].start ||
        c.vm_sp != fp +% stack.LumenFrameBytes(fn_entry.Arity(), fn_entry.Regs(), 0) ||
        c.vm_sp > env.vs.CommittedBytes() {
        return false
    }
    marker := env.vs.ReadNativeMarker(0)
    h := env.vs.ReadFrameHeader(fp)
    f := env.realm.GetGlobalBinding(self.atom)
    return marker.caller_vm_sp == 0 && marker.entry_record == 0 &&
        env.vs.ReadFrameCell(0, stack.CellCodeRecord) == stack.EncodeNativeMarkerCell() &&
        h.caller_vm_sp == 0 && h.code_cell == stack.EncodeLumenCodeCell(self.function, true) &&
        h.return_state == u64(self.pc) && h.argc == 0 && h.caller_realm == u64(self.realm) &&
        f.status == exotic.GlobalReadStatus.Ok && f.binding == exotic.GlobalBindingKind.GlobalProperty &&
        word.IsObject(f.val) && runtime.CalleeArg(env, fp) == f.val &&
        runtime.NewTargetArg(env, fp) == word.Undefined && runtime.ThisArg(env, fp) == word.Undefined
}

enum FirstHeliosShimCall {
    Validate
    Interrupt
    Range
    RunRay(fp: u64)
}

FirstHeliosLiveValidate(c: uint): u64 {
    return FirstHeliosDispatch(c, FirstHeliosShimCall.Validate)
}

FirstHeliosLiveInterrupt(c: uint): u64 {
    return FirstHeliosDispatch(c, FirstHeliosShimCall.Interrupt)
}

FirstHeliosLiveRange(c: uint): u64 {
    return FirstHeliosDispatch(c, FirstHeliosShimCall.Range)
}

FirstHeliosLiveRunRay(c: uint, fp: u64): u64 {
    return FirstHeliosDispatch(c, FirstHeliosShimCall.RunRay(fp: fp))
}

FirstHeliosDispatch(cx_addr: uint, shim: FirstHeliosShimCall): u64 {
    return DispatchFirstEntryEnv(cx_addr, &shim, FirstHeliosDispatchIn)
}

struct FirstHeliosDispatchArgs {
    cx_addr: uint
    shim: FirstHeliosShimCall
}

FirstHeliosDispatchIn(env: mut runtime.Env, cx_addr: uint, shim: &FirstHeliosShimCall): u64 {
    c := &*env.s.agent_cx
    if raw.Addr(raw.Of(c)) != cx_addr || !env.pk.Pairs(c) {
        return word.Exc
    }
    tier := env.tier else { return EntInternal(env) }
    args := FirstHeliosDispatchArgs(cx_addr: cx_addr, shim: *shim)
    return WithTierHookScopeU64[FirstHeliosScope, FirstHeliosDispatchArgs](tier.ctx, env, &args, fn(e: mut runtime.Env, run: mut FirstHeliosScope, a: &FirstHeliosDispatchArgs): u64 {
        return FirstHeliosDispatchScope(e, run, a.cx_addr, a.shim)
    }) else {
        return EntInternal(env)
    }
}

FirstHeliosDispatchScope(env: mut runtime.Env, run: mut FirstHeliosScope, cx_addr: uint, shim: FirstHeliosShimCall): u64 {
    tier := env.tier else { return EntInternal(env) }
    if tier.ctx != raw.Addr(raw.Of(&*run)) {
        return EntInternal(env)
    }
    // relaxed; this shim is called only by the active task.
    phase := run.phase.Load(atomic.Relaxed)
    if !run.Pairs(&*env) || !run.AllowsShim(u64(env.s.agent_cx.exit_pc), shim) {
        return EntInternal(env)
    }
    valid_phase := match shim {
        .RunRay { phase == FirstHeliosEntering || phase == FirstHeliosBroken }
        _ { phase == FirstHeliosEntering }
    }
    if !valid_phase {
        return EntInternal(env)
    }
    match shim {
        .Validate {
            // relaxed; validate_calls is loaded only by this single active task.
            calls := run.validate_calls.Load(atomic.Relaxed)
            // relaxed; validate_calls is stored only by this single active task.
            run.validate_calls.Store(calls +% 1, atomic.Relaxed)
            // Prove exact link + DepUnvalidated before releasing the CodeTable lock across moving GC.
            link := run.installed.LockInstalledValidateLink(&*env, cx_addr) else { return EntInternal(env) }
            link.Unlock()
            if run.collect_on_validate {
                if !env.s.nursery.Attached() || halo.Flagged(&*env.s.agent_cx) || !barrier.MayCollect(&*env.s.agent_cx) {
                    return EntInternal(env)
                }
                before_word := runtime.CalleeArg(&*env, env.s.agent_cx.lumen_fp)
                before := word.RefIndex(before_word)
                if !word.IsObject(before_word) || before == 0 || !halo.IndexInNursery(&*env.s.bt, before) {
                    return EntInternal(env)
                }
                run.moved_before = before
                if !FirstHeliosCollectAtValidate(env, &run.installed.published) {
                    return EntInternal(env)
                }
                if check := env.after_collect {
                    check(env)
                }
                after_word := runtime.CalleeArg(&*env, env.s.agent_cx.lumen_fp)
                after := word.RefIndex(after_word)
                native_moved := word.IsObject(after_word) && after != 0 &&
                    FirstHeliosNativeClosureEquals(&*env.s.agent_cx, mut *env.vs, &*env.code, &run.installed.published, after_word)
                run.moved_after = after
                run.collect_ok = !halo.Flagged(&*env.s.agent_cx) && native_moved && after != run.moved_before
                if !run.collect_ok {
                    return EntInternal(env)
                }
            }
            link2 := run.installed.LockInstalledValidateLink(&*env, cx_addr) else { return EntInternal(env) }
            validated := run.installed.Validate(&*env.realm, &link2) else {
                link2.Unlock()
                return EntInternal(env)
            }
            if !validated {
                link2.Unlock()
                return EntInternal(env)
            }
            if run.break_on_validate {
                broke := run.installed.Break(&*env.realm, &link2, run.epoch)
                link2.Unlock()
                if !broke {
                    return EntInternal(env)
                }
                // relaxed; the active task observes phase on this synchronous call.
                run.phase.Store(FirstHeliosBroken, atomic.Relaxed)
            } else {
                link2.Unlock()
                // relaxed; the active task observes phase on this synchronous call.
                run.phase.Store(FirstHeliosValidated, atomic.Relaxed)
            }
            return 0
        }
        .Interrupt {
            if !FirstHeliosCheckColdExit(env, &run.installed.published) {
                return EntInternal(env)
            }
            a := trusted.LendAgent(mut *env.s.agent_cx, env.pk) else { return EntInternal(env) }
            r := agents.HandleAtPoll(0, a)
            return if word.IsSentinel(r) || r == u64(masm.InterruptStep) { r } else { 0 }
        }
        .Range {
            if !FirstHeliosCheckColdExit(env, &run.installed.published) {
                return EntInternal(env)
            }
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Maximum call stack size exceeded")
        }
        .RunRay(fp) {
            if fp != FirstHeliosMarkerBytes || !FirstHeliosCheckRayExit(env, &run.installed.published) {
                return EntInternal(env)
            }
            // relaxed; the active task observes phase on this synchronous call.
            run.phase.Store(FirstHeliosRanRay, atomic.Relaxed)
            return runtime.AdapterRunRay(env, fp)
        }
    }
}

struct FirstHeliosNativeSlotCheck {
    expected: word.Value
    matched: bool
}

impl stack.RootVisitor for FirstHeliosNativeSlotCheck {
    VmCells(mut self, vs: mut stack.VmStack, lo: u64, hi: u64) {
        _ = self
        _ = vs
        _ = lo
        _ = hi
    }
}

impl stack.HeliosRootVisitor for FirstHeliosNativeSlotCheck {
    TaggedRoot(mut self, slot: mut word.Value) {
        self.matched = *slot == self.expected
    }
}

FirstHeliosLiveFrames(code: &trusted.CodeTable, pub: &FirstHeliosPublished): ?stack.LiveHeliosFrames from code {
    roots := stack.StageHeliosDefaultRoots(code, pub.ranges[2], pub.helios_maps[..]) else {
        return none
    }
    return some(stack.LiveHeliosFrames(
        roots: roots,
        ray: pub.ranges[0],
        ray_maps: pub.ray_maps,
        entry_return: pub.entry_return,
        stack_bytes: pub.stack_bytes,
        function: pub.function,
    ))
}

FirstHeliosNativeClosureEquals(c: &cx.Cx, vs: mut stack.VmStack, code: &trusted.CodeTable,
    pub: &FirstHeliosPublished, expected: word.Value): bool {
    if !word.IsObject(expected) || word.RefIndex(expected) == 0 {
        return false
    }
    live_frames := FirstHeliosLiveFrames(code, pub) else { return false }
    var check := FirstHeliosNativeSlotCheck(expected: expected, matched: false)
    counts := stack.WalkLiveHeliosRoots(c, vs, code, &live_frames, mut check) else {
        return false
    }
    return check.matched && counts.activations == 1 && counts.frames == 1
}

FirstHeliosCollectAtValidate(env: mut runtime.Env, pub: &FirstHeliosPublished): bool {
    if !env.realm.IsSoleRealm() {
        return false
    }
    var sc := env.scratch.Sub() else { return false }
    defer sc.Free()
    spec := runtime.LiveHeliosCollectSpec(
        range: pub.ranges[2],
        ray: pub.ranges[0],
        ray_maps: pub.ray_maps,
        entry_return: pub.entry_return,
        stack_bytes: pub.stack_bytes,
        function: pub.function,
    )
    stats := runtime.CollectNurseryWithLiveHelios(&sc, env, &spec, pub.helios_maps[..]) else {
        return false
    }
    return !halo.Flagged(&*env.s.agent_cx) && stats.unsized == 0
}

FirstHeliosCheckRayExit(env: mut runtime.Env, pub: &FirstHeliosPublished): bool {
    frames := stack.FirstGlintFrames(
        glint: pub.ranges[2],
        ray: pub.ranges[0],
        glint_maps: [0; 10],
        ray_maps: pub.ray_maps,
    )
    counts := stack.CheckFirstGlintStack(&*env.s.agent_cx, mut *env.vs, &*env.code, &frames) else { return false }
    return counts.frames == 1 && counts.activations == 1
}

FirstHeliosCheckColdExit(env: mut runtime.Env, pub: &FirstHeliosPublished): bool {
    c := &*env.s.agent_cx
    pc := u64(c.exit_pc)
    r := pub.ranges[0]
    if pc >= r.start && pc < r.end {
        return FirstHeliosCheckRayExit(env, pub)
    }
    if c.js_depth != 0 {
        return false
    }
    live_frames := FirstHeliosLiveFrames(&*env.code, pub) else { return false }
    env_addr := u64(raw.Addr(raw.Of(&*env)))
    env_size := Cast[u64](SizeOf[runtime.Env]())
    counts := stack.CheckLiveHeliosColdExit(c, mut *env.vs, &*env.code, &live_frames, env_addr, env_size) else {
        return false
    }
    return counts.activations == 1 && counts.frames == 1
}

FirstHeliosScope.AllowsShim(&self, pc: u64, shim: FirstHeliosShimCall): bool {
    pub := &self.installed.published
    h := pub.ranges[2].start
    r := pub.ranges[0].start
    hm := pub.helios_maps
    rm := pub.ray_maps
    return match shim {
        .Validate { pc == pub.validate_return && pc == h + u64(hm[1]) }
        .Interrupt { pc == h + u64(hm[2]) || pc == r + u64(rm[2]) }
        .Range { pc == h + u64(hm[3]) || pc == h + u64(hm[4]) || pc == r + u64(rm[3]) || pc == r + u64(rm[4]) }
        .RunRay { pc == r + u64(rm[1]) }
    }
}
