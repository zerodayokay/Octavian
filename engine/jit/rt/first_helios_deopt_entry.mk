// Why: Running the staged Helios forced-deoptimization path needs a scoped shim dispatcher driving Validate, Exit, ResumeBaseline, and Ray continuation.
// What: ResumeInRay, RunFirstHeliosDeoptWitness, FirstHeliosDeoptScope, and live deopt shim dispatchers.
// How: Verifies exit link ownership and frame bounds, preserves native exit markers across moving GC, reconstructs the Lumen frame, and resumes Ray at the post-guard PC.

import helios
import helios_ir
import layout
import oct_exec.agents
import oct_exec.runtime
import oct_front.lumen
import oct_heap.barrier
import oct_heap.cx
import oct_heap.halo
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.exotic
import oct_object.protector
import oct_platform.vm
import masm
import std.atomic
import std.raw

const DeoptPhaseReady: u32 = 1
const DeoptPhaseEntering: u32 = 2
const DeoptPhaseValidated: u32 = 3
const DeoptPhaseExited: u32 = 4
const DeoptPhaseBroken: u32 = 5
const DeoptPhaseRanRay: u32 = 6
const DeoptPhaseClosed: u32 = 7

type EntShimExit = fn(uint, u64, u32): u64

view struct FirstHeliosDeoptScope {
    installed: mut FirstHeliosDeoptInstalled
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
    exit_calls: atomic.Atomic[u32]
    resume_calls: atomic.Atomic[u32]
    collect_on_exit: bool
    recon_ok: bool
    collect_ok: bool
    closure_before: u32
    closure_after: u32
    arg_before: u32
    arg_after: u32
    resume_pc: u32
    resume_fp: u64
    resume_ready: bool
}

WithFirstHeliosDeoptScope[Arg](ctx: uint, env: mut runtime.Env, arg: &Arg,
    body: fn(mut runtime.Env, mut FirstHeliosDeoptScope, &Arg): FirstHeliosDeoptAction): ?FirstHeliosDeoptAction {
    return WithTierHookScopeDeopt[FirstHeliosDeoptScope, Arg](ctx, env, arg, body)
}

FirstHeliosDeoptScope.Pairs(&self, env: &runtime.Env): bool {
    c := &*env.s.agent_cx
    return self.ctx == raw.Addr(raw.Of(c)) && self.env == raw.Addr(raw.Of(env)) &&
        self.table == raw.Addr(raw.Of(&*env.code)) && self.cluster == env.s.c.ClusterId() && self.agent == c.agent_id &&
        env.pk.Pairs(c) && c.realm == self.realm && runtime.RealmMatches(c, &*env.realm) &&
        u64(c.vm_base) == env.vs.Base() && c.cage_base == env.s.c.ObjBase() &&
        c.code_table == 0 && c.shape_table == 0 && c.hooks == 0 &&
        self.installed.MatchesTable(&*env.code) &&
        self.installed.nodebug.MatchesRealm(&*env.realm, self.installed.published.ranges[2].code_index)
}

FirstHeliosDeoptScope.ReadyFrame(&self, env: &runtime.Env, fp: u64): bool {
    c := &*env.s.agent_cx
    if !self.Pairs(env) || c.pending != word.Undefined || c.entry_top != 0 || c.exit_fp != 0 ||
        c.exit_pc != 0 || c.js_depth != 0 || c.lumen_pc != self.pc || c.lumen_fp != fp ||
        fp != FirstHeliosMarkerBytes || env.first_glint_budget.IsSome() || halo.Flagged(c) {
        return false
    }
    fn_entry := env.code.GetFunction(self.function) else { return false }
    if fn_entry.Kind() != trusted.CodeKindFnHeliosO1 || fn_entry.Arity() != 1 ||
        fn_entry.CodeIndex() != self.installed.published.ranges[2].code_index ||
        fn_entry.EntryAddr() != self.installed.published.ranges[2].start ||
        c.vm_sp != fp +% stack.LumenFrameBytes(fn_entry.Arity(), fn_entry.Regs(), 1) ||
        c.vm_sp > env.vs.CommittedBytes() {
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
        runtime.NewTargetArg(env, fp) == word.Undefined && runtime.ThisArg(env, fp) == word.Undefined
}

struct DeoptEnterArgs {
    code_addr: uint
    fp: u64
}

FirstHeliosDeoptPrepareEnterBody(env: mut runtime.Env, run: mut FirstHeliosDeoptScope, a: &DeoptEnterArgs): FirstHeliosDeoptAction {
    // relaxed; single active task owns phase.
    phase := run.phase.Load(atomic.Relaxed)
    if Target.os != Os.Windows || Target.arch != Arch.X64 ||
        (phase != DeoptPhaseReady && phase != DeoptPhaseValidated && phase != DeoptPhaseBroken) ||
        a.code_addr != uint(run.installed.published.ranges[2].start) || !run.ReadyFrame(&*env, a.fp) {
        return FirstHeliosDeoptAction.Done(val: 0)
    }
    // relaxed; single active task observes phase across this call.
    run.phase.Store(DeoptPhaseEntering, atomic.Relaxed)
    return FirstHeliosDeoptAction.Done(val: run.installed.published.ranges[1].start)
}

FirstHeliosDeoptEnter(ctx: uint, env: mut runtime.Env, code_addr: uint, fp: u64): word.Value {
    args := DeoptEnterArgs(code_addr: code_addr, fp: fp)
    action := WithFirstHeliosDeoptScope(ctx, env, &args, FirstHeliosDeoptPrepareEnterBody) else { return EntInternal(env) }
    route_addr := match action {
        .Done(val) { Trunc[uint](val) }
        _ { uint(0) }
    }
    if route_addr == 0 {
        return EntInternal(env)
    }
    return CallFirstRouteWin64(route_addr, env, code_addr, fp)
}

enum FirstHeliosDeoptShimCall {
    Validate
    Exit(save_addr: u64, desc_index: u32)
    Resume
    Interrupt
    Range
    RunRay(fp: u64)
}

FirstHeliosDeoptLiveValidate(c: uint): u64 {
    return FirstHeliosDeoptDispatch(c, FirstHeliosDeoptShimCall.Validate)
}

FirstHeliosDeoptLiveExit(c: uint, save_addr: u64, desc_index: u32): u64 {
    return FirstHeliosDeoptDispatch(c, FirstHeliosDeoptShimCall.Exit(save_addr: save_addr, desc_index: desc_index))
}

FirstHeliosDeoptLiveResume(c: uint): u64 {
    return FirstHeliosDeoptDispatch(c, FirstHeliosDeoptShimCall.Resume)
}

FirstHeliosDeoptLiveInterrupt(c: uint): u64 {
    return FirstHeliosDeoptDispatch(c, FirstHeliosDeoptShimCall.Interrupt)
}

FirstHeliosDeoptLiveRange(c: uint): u64 {
    return FirstHeliosDeoptDispatch(c, FirstHeliosDeoptShimCall.Range)
}

FirstHeliosDeoptLiveRunRay(c: uint, fp: u64): u64 {
    return FirstHeliosDeoptDispatch(c, FirstHeliosDeoptShimCall.RunRay(fp: fp))
}

BuildFirstHeliosDeoptShimTable(): layout.CompileError![masm.ShimCount]u64 {
    var addrs: [masm.ShimCount]u64 = [0; masm.ShimCount]
    intr: EntShimOne = FirstHeliosDeoptLiveInterrupt
    range: EntShimOne = FirstHeliosDeoptLiveRange
    val: EntShimOne = FirstHeliosDeoptLiveValidate
    exit: EntShimExit = FirstHeliosDeoptLiveExit
    resume: EntShimOne = FirstHeliosDeoptLiveResume
    ray: EntShimTwo = FirstHeliosDeoptLiveRunRay
    addrs[masm.ShimId.Interrupt.Slot()] = EntBodyAddr(&intr)
    addrs[masm.ShimId.StackRangeError.Slot()] = EntBodyAddr(&range)
    addrs[masm.ShimId.DepthRangeError.Slot()] = EntBodyAddr(&range)
    addrs[masm.ShimId.Validate.Slot()] = EntBodyAddr(&val)
    addrs[masm.ShimId.Exit.Slot()] = EntBodyAddr(&exit)
    addrs[masm.ShimId.ResumeBaseline.Slot()] = EntBodyAddr(&resume)
    addrs[masm.ShimId.RunRay.Slot()] = EntBodyAddr(&ray)
    var selected: [masm.ShimCount]u64 = [0; masm.ShimCount]
    for id in DeoptShimIds {
        slot := id.Slot()
        addr := addrs[slot]
        if addr == 0 {
            fail layout.CompileError.Internal()
        }
        selected[slot] = addr
    }
    return selected
}

NewFirstHeliosDeoptInstaller(a: &Alloc): layout.CompileError!CodeInstaller from a {
    shims := try BuildFirstHeliosDeoptShimTable()
    var inst := CodeInstaller.NewFresh(a, 1) else err { fail InstSpaceError(err) }
    onerr inst.Release()
    try inst.SetShims(shims[..])
    return inst
}

enum FirstHeliosDeoptAction {
    Done(val: u64)
    Resume(fp: u64, pc: u32)
    FailResume(fp: u64)
    RunRay(fp: u64)
}

struct DeoptDispatchArgs {
    cx_addr: uint
    shim: FirstHeliosDeoptShimCall
}

FirstHeliosDeoptDispatch(cx_addr: uint, shim: FirstHeliosDeoptShimCall): u64 {
    return DispatchFirstEntryEnv(cx_addr, &shim, FirstHeliosDeoptDispatchIn)
}

FirstHeliosDeoptDispatchIn(env: mut runtime.Env, cx_addr: uint, shim: &FirstHeliosDeoptShimCall): u64 {
    c := &*env.s.agent_cx
    if raw.Addr(raw.Of(c)) != cx_addr || !env.pk.Pairs(c) {
        return word.Exc
    }
    tier := env.tier else { return EntInternal(env) }
    args := DeoptDispatchArgs(cx_addr: cx_addr, shim: *shim)
    action := WithFirstHeliosDeoptScope(tier.ctx, env, &args, FirstHeliosDeoptDispatchScope) else {
        return EntInternal(env)
    }
    return match action {
        .Done(val) { val }
        .Resume(fp, pc) { ResumeInRay(env, fp, pc) }
        .FailResume(fp) { FailResumeInRay(env, fp) }
        .RunRay(fp) { runtime.AdapterRunRay(env, fp) }
    }
}

FirstHeliosDeoptLiveFrames(code: &trusted.CodeTable, pub: &FirstHeliosDeoptPublished): ?stack.LiveHeliosFrames from code {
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

FirstHeliosDeoptCheckRayExit(env: mut runtime.Env, pub: &FirstHeliosDeoptPublished): bool {
    frames := stack.FirstGlintFrames(
        glint: pub.ranges[2],
        ray: pub.ranges[0],
        glint_maps: [0; 10],
        ray_maps: pub.ray_maps,
    )
    counts := stack.CheckFirstGlintStack(&*env.s.agent_cx, mut *env.vs, &*env.code, &frames) else { return false }
    return counts.frames == 1 && counts.activations == 1
}

FirstHeliosDeoptCheckColdExit(env: mut runtime.Env, pub: &FirstHeliosDeoptPublished): bool {
    c := &*env.s.agent_cx
    pc := u64(c.exit_pc)
    r := pub.ranges[0]
    if pc >= r.start && pc < r.end {
        return FirstHeliosDeoptCheckRayExit(env, pub)
    }
    if c.js_depth != 0 {
        return false
    }
    live_frames := FirstHeliosDeoptLiveFrames(&*env.code, pub) else { return false }
    env_addr := u64(raw.Addr(raw.Of(&*env)))
    env_size := Cast[u64](SizeOf[runtime.Env]())
    counts := stack.CheckLiveHeliosColdExit(c, mut *env.vs, &*env.code, &live_frames, env_addr, env_size) else {
        return false
    }
    return counts.activations == 1 && counts.frames == 1
}

FirstHeliosDeoptScope.AllowsShim(&self, pc: u64, shim: FirstHeliosDeoptShimCall): bool {
    pub := &self.installed.published
    h := pub.ranges[2].start
    r := pub.ranges[0].start
    hm := pub.helios_maps
    rm := pub.ray_maps
    return match shim {
        .Validate { pc == pub.validate_return && pc == h + u64(hm[1]) }
        .Exit { pc == pub.exit_return }
        .Resume { pc == pub.resume_return }
        .Interrupt { pc == h + u64(hm[2]) || pc == r + u64(rm[2]) }
        .Range { pc == h + u64(hm[3]) || pc == h + u64(hm[4]) || pc == r + u64(rm[3]) || pc == r + u64(rm[4]) }
        .RunRay { pc == r + u64(rm[1]) }
    }
}

FirstHeliosDeoptReadSave(c: &cx.Cx, save_addr: u64, out_save: mut [helios.ExitSaveAreaBytes / 8]u64): ?word.Value {
    var empty_spill: [0]u64 = []
    return LiveReadExitSave(c, DeoptSaveOffset, 0, save_addr, out_save, mut empty_spill[0..0])
}

FirstHeliosDeoptDispatchScope(env: mut runtime.Env, run: mut FirstHeliosDeoptScope, args: &DeoptDispatchArgs): FirstHeliosDeoptAction {
    cx_addr := args.cx_addr
    shim := args.shim
    // relaxed; single active task owns phase.
    phase := run.phase.Load(atomic.Relaxed)
    if !run.Pairs(&*env) || !run.AllowsShim(u64(env.s.agent_cx.exit_pc), shim) {
        return FirstHeliosDeoptAction.Done(val: EntInternal(env))
    }
    valid_phase := match shim {
        .RunRay { phase == DeoptPhaseEntering || phase == DeoptPhaseBroken }
        .Resume { phase == DeoptPhaseExited }
        _ { phase == DeoptPhaseEntering }
    }
    if !valid_phase {
        return FirstHeliosDeoptAction.Done(val: EntInternal(env))
    }
    match shim {
        .Validate {
            // relaxed; single active task owns validate_calls.
            calls := run.validate_calls.Load(atomic.Relaxed)
            // relaxed; single active task owns validate_calls.
            run.validate_calls.Store(calls +% 1, atomic.Relaxed)
            link := run.installed.LockInstalledValidateLink(&*env, &*env.code, cx_addr) else {
                return FirstHeliosDeoptAction.Done(val: EntInternal(env))
            }
            validated := run.installed.Validate(&*env.realm, &link) else {
                link.Unlock()
                return FirstHeliosDeoptAction.Done(val: EntInternal(env))
            }
            link.Unlock()
            if !validated {
                return FirstHeliosDeoptAction.Done(val: EntInternal(env))
            }
            // relaxed; single active task owns phase.
            run.phase.Store(DeoptPhaseValidated, atomic.Relaxed)
            return FirstHeliosDeoptAction.Done(val: 0)
        }
        .Exit(save_addr, desc_index) {
            // relaxed; single active task owns exit_calls.
            exits_n := run.exit_calls.Load(atomic.Relaxed)
            // relaxed; single active task owns exit_calls.
            run.exit_calls.Store(exits_n +% 1, atomic.Relaxed)
            if desc_index != 0 {
                return FirstHeliosDeoptAction.Done(val: EntInternal(env))
            }
            if run.collect_on_exit &&
                (!env.s.nursery.Attached() || halo.Flagged(&*env.s.agent_cx) || !barrier.MayCollect(&*env.s.agent_cx)) {
                return FirstHeliosDeoptAction.Done(val: EntInternal(env))
            }
            var recon := ExitReconstruction(fn_index: 0, resume_pc: 0, fp: 0, vm_sp: 0, js_depth: 0, ledger: none)
            if !FirstHeliosDeoptAdmitAndReconstruct(env, run, cx_addr, save_addr, desc_index, mut recon) {
                return FirstHeliosDeoptAction.Done(val: EntInternal(env))
            }
            if run.collect_on_exit {
                c_word := env.vs.ReadFrameCell(recon.fp, stack.CellCallee)
                a_word := env.vs.ReadFrameCell(recon.fp, stack.CellArgsBase)
                c_idx := word.RefIndex(c_word)
                a_idx := word.RefIndex(a_word)
                if !word.IsObject(c_word) || c_idx == 0 || !halo.IndexInNursery(&*env.s.bt, c_idx) ||
                    !word.IsObject(a_word) || a_idx == 0 || !halo.IndexInNursery(&*env.s.bt, a_idx) {
                    return FirstHeliosDeoptAction.Done(val: EntInternal(env))
                }
                run.closure_before = c_idx
                run.arg_before = a_idx
                if !FirstHeliosDeoptCollect(env) {
                    return FirstHeliosDeoptAction.Done(val: EntInternal(env))
                }
                if check := env.after_collect {
                    check(env)
                }
                c_after := env.vs.ReadFrameCell(recon.fp, stack.CellCallee)
                a_after := env.vs.ReadFrameCell(recon.fp, stack.CellArgsBase)
                c_after_idx := word.RefIndex(c_after)
                a_after_idx := word.RefIndex(a_after)
                run.closure_after = c_after_idx
                run.arg_after = a_after_idx
                run.collect_ok = !halo.Flagged(&*env.s.agent_cx) && env.s.agent_cx.lumen_fp == recon.fp &&
                    word.IsObject(c_after) && c_after_idx != 0 && c_after_idx != run.closure_before &&
                    word.IsObject(a_after) && a_after_idx != 0 && a_after_idx != run.arg_before
                if !run.collect_ok {
                    return FirstHeliosDeoptAction.Done(val: EntInternal(env))
                }
            }
            run.resume_pc = recon.resume_pc
            run.resume_fp = recon.fp
            run.resume_ready = true
            run.recon_ok = true
            // relaxed; single active task owns phase.
            run.phase.Store(DeoptPhaseExited, atomic.Relaxed)
            return FirstHeliosDeoptAction.Done(val: 0)
        }
        .Resume {
            // relaxed; single active task owns resume_calls.
            resumes_n := run.resume_calls.Load(atomic.Relaxed)
            // relaxed; single active task owns resume_calls.
            run.resume_calls.Store(resumes_n +% 1, atomic.Relaxed)
            if !run.resume_ready {
                return FirstHeliosDeoptAction.FailResume(fp: env.s.agent_cx.lumen_fp)
            }
            fp := run.resume_fp
            pc := run.resume_pc
            run.resume_ready = false
            // relaxed; single active task owns phase.
            run.phase.Store(DeoptPhaseRanRay, atomic.Relaxed)
            return FirstHeliosDeoptAction.Resume(fp: fp, pc: pc)
        }
        .Interrupt {
            if !FirstHeliosDeoptCheckColdExit(env, &run.installed.published) {
                return FirstHeliosDeoptAction.Done(val: EntInternal(env))
            }
            a := trusted.LendAgent(mut *env.s.agent_cx, env.pk) else {
                return FirstHeliosDeoptAction.Done(val: EntInternal(env))
            }
            r := agents.HandleAtPoll(0, a)
            val := if word.IsSentinel(r) || r == u64(masm.InterruptStep) { r } else { 0 }
            return FirstHeliosDeoptAction.Done(val: val)
        }
        .Range {
            if !FirstHeliosDeoptCheckColdExit(env, &run.installed.published) {
                return FirstHeliosDeoptAction.Done(val: EntInternal(env))
            }
            return FirstHeliosDeoptAction.Done(val: runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Maximum call stack size exceeded"))
        }
        .RunRay(fp) {
            if fp != FirstHeliosMarkerBytes || !FirstHeliosDeoptCheckRayExit(env, &run.installed.published) {
                return FirstHeliosDeoptAction.Done(val: EntInternal(env))
            }
            // relaxed; single active task owns phase.
            run.phase.Store(DeoptPhaseRanRay, atomic.Relaxed)
            return FirstHeliosDeoptAction.RunRay(fp: fp)
        }
    }
}

FirstHeliosDeoptAdmitAndReconstruct(env: mut runtime.Env, run: mut FirstHeliosDeoptScope,
    cx_addr: uint, save_addr: u64, desc_index: u32, out: mut ExitReconstruction): bool {
    // Prove installed exit ownership BEFORE touching saved stack memory or staging the CodeTable borrow.
    link := run.installed.LockInstalledExitLink(&*env, &*env.code, cx_addr) else { return false }
    defer link.Unlock()
    var save: [helios.ExitSaveAreaBytes / 8]u64 = [0; helios.ExitSaveAreaBytes / 8]
    closure_word := FirstHeliosDeoptReadSave(&*env.s.agent_cx, save_addr, mut save) else {
        return false
    }
    var sc := env.scratch.Sub() else { return false }
    defer sc.Free()
    exits := DeoptStageExitRecords(&sc, &sc, &*env.code, &run.installed.published.exit_plan) else { return false }
    empty_spill: [0]u64 = []
    saved := ExitSavedWords(closure: closure_word, spill: empty_spill[..], save: save[..])
    recon := exits.ReconstructExitFrame(desc_index, &saved, ExitFrameForm.ArgsOnly,
        mut *env.s.agent_cx, mut *env.vs) else { return false }
    if recon.fn_index != run.function || recon.resume_pc != run.installed.published.exit_plan.slow_pc {
        return false
    }
    ledger := recon.ledger else { return false }
    if ledger.fn_index != run.function ||
        ledger.offset != run.installed.published.exit_plan.guard_pc ||
        ledger.kind != helios_ir.CheckKind.Int32 {
        return false
    }
    *out = recon
    return true
}

FirstHeliosDeoptCollect(env: mut runtime.Env): bool {
    if !env.realm.IsSoleRealm() {
        return false
    }
    var sc := env.scratch.Sub() else { return false }
    defer sc.Free()
    stats := runtime.CollectNursery(&sc, env) else { return false }
    return !halo.Flagged(&*env.s.agent_cx) && stats.unsized == 0
}

IsValidDeoptResumePc(code_table: &trusted.CodeTable, scratch: &Arena, idx: u32, resume_pc: u32): bool {
    img := code_table.States().Verified(idx) else { return false }
    var sc := scratch.Sub() else { return false }
    defer sc.Free()
    rec := lumen.ReadImage(&sc, img.Bytes()) else { return false }
    code := rec.code[..]
    var pc: u32 = 0
    for int(pc) < code.Len() {
        ins := lumen.DecodeInstruction(code, pc) else { return false }
        if pc == resume_pc {
            return true
        }
        pc += ins.len
    }
    return false
}

FailResumeInRay(env: mut runtime.Env, fp: u64): word.Value {
    c := mut *env.s.agent_cx
    if fp > 0 && fp == c.lumen_fp && fp % stack.VmStackCellBytes == 0 && c.js_depth > 0 &&
        fp < c.vm_sp && c.vm_sp <= env.vs.CommittedBytes() &&
        c.vm_sp - fp >= stack.LumenHeaderFixedCells * stack.VmStackCellBytes {
        h := env.vs.ReadFrameHeader(fp)
        if h.caller_vm_sp < fp && h.caller_vm_sp % stack.VmStackCellBytes == 0 {
            _ = runtime.PopFrame(c, &*env.vs, fp)
        } else {
            c.js_depth -= 1
        }
    } else if c.js_depth > 0 {
        c.js_depth -= 1
    }
    return EntInternal(env)
}

/// Resumes a reconstructed full Lumen frame at `fp` from exact bytecode offset `resume_pc` in Ray.
export ResumeInRay(env: mut runtime.Env, fp: u64, resume_pc: u32): word.Value {
    return ResumeFramesInRay(env, fp, fp, resume_pc)
}

ResumeFramesInRay(env: mut runtime.Env, base: u64, fp: u64, resume_pc: u32): word.Value {
    // If Ray fails before popping its base, unwind only the admitted reconstructed chain.
    defer {
        if base != 0 && base < fp {
            c := mut *env.s.agent_cx
            for c.lumen_fp >= base && c.js_depth > 0 && c.vm_sp <= env.vs.CommittedBytes() {
                at := c.lumen_fp
                if at % stack.VmStackCellBytes != 0 || at >= c.vm_sp ||
                    c.vm_sp - at < stack.LumenHeaderFixedCells * stack.VmStackCellBytes { break }
                prev := env.vs.ReadFrameCell(at, stack.CellCallerVmSp)
                if prev >= at || prev % stack.VmStackCellBytes != 0 { break }
                _ = runtime.PopFrame(c, &*env.vs, at)
            }
        }
    }
    c := &*env.s.agent_cx
    if base == 0 || base > fp || fp != c.lumen_fp || fp % stack.VmStackCellBytes != 0 || c.js_depth == 0 ||
        u64(c.vm_base) != env.vs.Base() || c.vm_sp > c.vm_limit ||
        c.vm_sp > env.vs.CommittedBytes() || fp >= c.vm_sp ||
        c.vm_sp - fp < stack.LumenHeaderFixedCells * stack.VmStackCellBytes ||
        c.pending != word.Undefined || halo.Flagged(c) {
        return FailResumeInRay(env, fp)
    }
    h := env.vs.ReadFrameHeader(fp)
    idx := stack.DecodeFrameFnIndex(h.code_cell)
    if h.caller_vm_sp >= fp || h.caller_vm_sp % stack.VmStackCellBytes != 0 ||
        h.argc > ExitMaxArgc || h.code_cell != stack.EncodeLumenCodeCell(idx, false) ||
        idx >= env.code.CommittedLen() {
        return FailResumeInRay(env, fp)
    }
    fn_entry := env.code.GetFunction(idx) else { return FailResumeInRay(env, fp) }
    if fn_entry.Kind() == trusted.CodeKindNative || fn_entry.Kind() == trusted.CodeKindFnWasm ||
        stack.LumenFrameBytes(fn_entry.Arity(), fn_entry.Regs(), h.argc) != c.vm_sp - fp {
        return FailResumeInRay(env, fp)
    }
    if !IsValidDeoptResumePc(&*env.code, env.scratch, idx, resume_pc) {
        return FailResumeInRay(env, fp)
    }
    ray := env.ray else { return FailResumeInRay(env, fp) }
    caller_pc := env.s.agent_cx.lumen_pc
    env.s.agent_cx.lumen_pc = resume_pc
    // Preserve live `cx.exit_fp`/`cx.exit_pc` (`resume_ret`, registered in `smap_words`) while `cx.entry_top != 0`
    // so any GC safepoint or nested JIT activation inside `ray.RunIn` walks the native Helios frame chain cleanly.
    res := if base == fp { ray.RunIn(env, fp, resume_pc) } else { ray.DriveFrames(env, base, fp, resume_pc, word.Undefined) }
    if env.s.agent_cx.lumen_fp == fp && env.s.agent_cx.vm_sp > fp {
        _ = runtime.PopFrame(mut *env.s.agent_cx, &*env.vs, fp)
    }
    env.s.agent_cx.lumen_pc = caller_pc
    return res
}

/// Runs the blinded Helios forced-deoptimization witness on Win64:
/// 1) Validate + guard-pass fast path (`17` -> `36`)
/// 2) VALID fast path re-call (`17` -> `36`, Validate not re-entered)
/// 3) Guard-fail forced deopt on `deopt_arg_atom` (`deopt_arg` in nursery) -> Exit admission +
///    root-first args-only reconstruction + moving nursery GC (`Collect` + heap verification) + post-guard Ray continuation
/// 4) NoDebug invalidation -> RunRay detour (`17` -> `36`)
/// 5) Ordered retirement (`Close`) -> CodeRegionCount() == 0 -> post-retirement Ray execution.
export RunFirstHeliosDeoptWitness(env: mut runtime.Env, alloc: &Alloc, index: u32, atom: u32,
    deopt_arg_atom: u32, retain: fn(): never): bool {
    if Target.os != Os.Windows || Target.arch != Arch.X64 ||
        !FirstHeliosDeoptWitnessReady(&*env, index) {
        return false
    }
    callee0 := FirstGlintCallee(env, atom, index) else { return false }
    if !halo.IndexInNursery(&*env.s.bt, word.RefIndex(callee0)) {
        return false
    }
    arg_b := env.realm.GetGlobalBinding(deopt_arg_atom)
    if arg_b.status != exotic.GlobalReadStatus.Ok || !word.IsObject(arg_b.val) ||
        !halo.IndexInNursery(&*env.s.bt, word.RefIndex(arg_b.val)) {
        return false
    }
    if !FirstHeliosDeoptInstallAndRun(env, alloc, index, atom, deopt_arg_atom, retain) {
        return false
    }
    if vm.CodeRegionCount() != 0 || !FirstGlintWitnessAtBase(&*env) || env.tier.IsSome() || halo.Flagged(&*env.s.agent_cx) {
        return false
    }
    restored := env.code.GetFunction(index) else { return false }
    if restored.Kind() != trusted.CodeKindRay || restored.EntryAddr() != 0 || restored.CodeIndex() != 0 {
        return false
    }
    callee_final := FirstGlintCallee(env, atom, index) else { return false }
    return runtime.Call(env, callee_final, word.Undefined, [word.BoxInt32(DeoptGuardTarget)][..]) == word.BoxInt32(DeoptFoldResult) &&
        env.s.agent_cx.pending == word.Undefined && vm.CodeRegionCount() == 0 && !halo.Flagged(&*env.s.agent_cx)
}

FirstHeliosDeoptWitnessReady(env: &runtime.Env, index: u32): bool {
    c := &*env.s.agent_cx
    if !env.tier.IsNone() || env.ray.IsNone() || !env.pk.Pairs(c) || env.pk.Pending() ||
        !env.first_glint_budget.IsNone() || halo.Flagged(c) || !FirstGlintWitnessAtBase(env) ||
        !runtime.RealmMatches(c, &*env.realm) || c.pending != word.Undefined ||
        c.agent_id == 0 || c.stack_limit == 0 || c.js_depth_limit == 0 ||
        c.code_table != 0 || c.shape_table != 0 || c.hooks != 0 || u64(c.vm_base) != env.vs.Base() ||
        !env.s.nursery.Attached() {
        return false
    }
    if index >= env.code.CommittedLen() {
        return false
    }
    fn_entry := env.code.GetFunction(index) else { return false }
    return fn_entry.Kind() == trusted.CodeKindRay && fn_entry.Arity() == 1 &&
        fn_entry.CodeIndex() == 0 && fn_entry.EntryAddr() == 0 &&
        c.vm_limit >= FirstHeliosMarkerBytes + stack.LumenFrameBytes(fn_entry.Arity(), fn_entry.Regs(), 1)
}

FirstHeliosDeoptInstallAndRun(env: mut runtime.Env, alloc: &Alloc, index: u32, atom: u32,
    deopt_arg_atom: u32, retain: fn(): never): bool {
    inst := NewFirstHeliosDeoptInstaller(alloc) else { return false }
    defer inst.Release()
    var cluster := ClusterCode.New(alloc, env.s.c.ClusterId()) else { return false }
    defer cluster.Release()
    fn_entry := env.code.GetFunction(index) else { return false }
    verified := env.code.States().Verified(index) else { return false }
    image := verified.Ref()
    img_bytes := verified.Bytes()
    scratch := env.scratch
    exit_plan := PrepareFirstHeliosDeoptExitPlan(scratch, scratch, &*env.code, index, image, img_bytes, &fn_entry) else { return false }
    env.realm.EnsureCodeDepCommitted(env.code.AllocatedCount()) else { return false }
    owner := StageActiveHeliosRealmDep(scratch, mut *env, index, image) else { return false }
    (owner: installed_opt, refusal: _) := InstallFirstHeliosDeopt(scratch, scratch,
        mut cluster, &inst, owner, exit_plan, 1)
    var installed := installed_opt else { return false }
    if !installed.MatchesTable(&*env.code) ||
        installed.published.ranges[2].cluster_id != env.s.c.ClusterId() {
        installed.Close(&*env.code, &*env.realm, 2, retain)
        return false
    }

    c := &*env.s.agent_cx
    cluster_id := installed.published.ranges[2].cluster_id
    function := installed.published.function
    helios_idx := installed.published.ranges[2].code_index
    collections_before := runtime.CollectionCount(&*env)
    stack_limit := c.stack_limit
    vm_limit := c.vm_limit
    saved_pc := c.lumen_pc
    marker_caller := env.vs.ReadFrameCell(0, stack.CellCallerVmSp)
    marker_code := env.vs.ReadFrameCell(0, stack.CellCodeRecord)
    marker_entry := env.vs.ReadFrameCell(0, stack.CellReturnState)

    var run := FirstHeliosDeoptScope(
        installed: mut installed,
        phase: atomic.Atomic[u32].New(DeoptPhaseReady),
        ctx: raw.Addr(raw.Of(c)),
        env: raw.Addr(raw.Of(&*env)),
        table: raw.Addr(raw.Of(&*env.code)),
        cluster: cluster_id,
        agent: c.agent_id,
        function: function,
        atom: atom,
        realm: c.realm,
        pc: saved_pc,
        epoch: 2,
        validate_calls: atomic.Atomic[u32].New(0),
        exit_calls: atomic.Atomic[u32].New(0),
        resume_calls: atomic.Atomic[u32].New(0),
        collect_on_exit: true,
        recon_ok: false,
        collect_ok: false,
        closure_before: 0,
        closure_after: 0,
        arg_before: 0,
        arg_after: 0,
        resume_pc: 0,
        resume_fp: 0,
        resume_ready: false,
    )
    var hooks := runtime.TierHooks.Default()
    hooks.ctx = raw.Addr(raw.OfMut(mut run))
    hooks.enter_fn = FirstHeliosDeoptEnter
    env.tier = some(hooks)

    var ok := false
    var quiescent := true

    // Call #1: UNVALIDATED -> Validate -> guard-pass (17 -> 36).
    if callee1 := FirstGlintCallee(env, atom, function) {
        r1_ok := runtime.Call(env, callee1, word.Undefined, [word.BoxInt32(DeoptGuardTarget)][..]) == word.BoxInt32(DeoptFoldResult)
        if !FirstGlintWitnessAtBase(&*env) {
            quiescent = false
        } else {
            FirstHeliosRestoreMarker(mut *env.vs, marker_caller, marker_code, marker_entry)
            if FirstHeliosDeoptCheckCall1(&run, &*env, helios_idx, collections_before, r1_ok) {
                // Call #2: VALID fast path -> guard-pass (17 -> 36, Validate must NOT run again).
                if callee2 := FirstGlintCallee(env, atom, function) {
                    r2_ok := runtime.Call(env, callee2, word.Undefined, [word.BoxInt32(DeoptGuardTarget)][..]) == word.BoxInt32(DeoptFoldResult)
                    if !FirstGlintWitnessAtBase(&*env) {
                        quiescent = false
                    } else {
                        FirstHeliosRestoreMarker(mut *env.vs, marker_caller, marker_code, marker_entry)
                        if FirstHeliosDeoptCheckCall2(&run, &*env, collections_before, r2_ok) {
                            // Call #3: Guard-fail forced deopt with nursery object -> Exit + moving GC + heap verification + Ray at slow_pc.
                            // relaxed; single active task.
                            run.phase.Store(DeoptPhaseValidated, atomic.Relaxed)
                            if callee3 := FirstGlintCallee(env, atom, function) {
                                arg_b := env.realm.GetGlobalBinding(deopt_arg_atom)
                                if arg_b.status == exotic.GlobalReadStatus.Ok && word.IsObject(arg_b.val) {
                                    r3 := runtime.Call(env, callee3, word.Undefined, [arg_b.val][..])
                                    if !FirstGlintWitnessAtBase(&*env) {
                                        quiescent = false
                                    } else {
                                        FirstHeliosRestoreMarker(mut *env.vs, marker_caller, marker_code, marker_entry)
                                        if FirstHeliosDeoptCheckCall3(&run, env, atom, function, deopt_arg_atom, collections_before, r3) &&
                                            FirstHeliosDeoptBreakInstalled(mut run, env, 2) {
                                            // Call #4: Break NoDebug cell, then verify DepInvalid detours to RunRay -> 36.
                                            // relaxed; single active task.
                                            run.phase.Store(DeoptPhaseBroken, atomic.Relaxed)
                                            if callee4 := FirstGlintCallee(env, atom, function) {
                                                r4_ok := runtime.Call(env, callee4, word.Undefined, [word.BoxInt32(DeoptGuardTarget)][..]) == word.BoxInt32(DeoptFoldResult)
                                                if !FirstGlintWitnessAtBase(&*env) {
                                                    quiescent = false
                                                } else {
                                                    FirstHeliosRestoreMarker(mut *env.vs, marker_caller, marker_code, marker_entry)
                                                    ok = FirstHeliosDeoptCheckCall4(&run, &*env, collections_before, saved_pc, stack_limit, vm_limit, r4_ok)
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    // relaxed; all active calls have returned on this task and the tier hook is cleared.
    _ = run.phase.Swap(DeoptPhaseClosed, atomic.Relaxed)
    env.tier = none
    if !quiescent {
        retain()
    }
    installed.Close(&*env.code, &*env.realm, 3, retain)
    return ok
}

FirstHeliosDeoptCheckCall1(run: &FirstHeliosDeoptScope, env: &runtime.Env, helios_idx: u32,
    collections_before: u32, r1_ok: bool): bool {
    // relaxed; single active task.
    phase1 := run.phase.Load(atomic.Relaxed)
    // relaxed; single active task.
    val1 := run.validate_calls.Load(atomic.Relaxed)
    dep1 := env.realm.ReadCommittedCodeDep(helios_idx) else { protector.DepInvalid }
    return r1_ok && phase1 == DeoptPhaseValidated && val1 == 1 && dep1 == protector.DepValid &&
        env.s.agent_cx.pending == word.Undefined && !env.pk.Pending() &&
        runtime.CollectionCount(env) == collections_before && !halo.Flagged(&*env.s.agent_cx)
}

FirstHeliosDeoptCheckCall2(run: &FirstHeliosDeoptScope, env: &runtime.Env,
    collections_before: u32, r2_ok: bool): bool {
    // relaxed; single active task.
    phase2 := run.phase.Load(atomic.Relaxed)
    // relaxed; single active task.
    val2 := run.validate_calls.Load(atomic.Relaxed)
    return r2_ok && phase2 == DeoptPhaseEntering && val2 == 1 &&
        env.s.agent_cx.pending == word.Undefined &&
        runtime.CollectionCount(env) == collections_before && !halo.Flagged(&*env.s.agent_cx)
}

FirstHeliosDeoptCheckCall3(run: &FirstHeliosDeoptScope, env: mut runtime.Env, atom: u32, function: u32,
    deopt_arg_atom: u32, collections_before: u32, r3: word.Value): bool {
    // relaxed; single active task.
    phase3 := run.phase.Load(atomic.Relaxed)
    // relaxed; single active task.
    exits3 := run.exit_calls.Load(atomic.Relaxed)
    // relaxed; single active task.
    resumes3 := run.resume_calls.Load(atomic.Relaxed)
    if r3 != word.BoxInt32(44) || phase3 != DeoptPhaseRanRay || exits3 != 1 || resumes3 != 1 ||
        !run.recon_ok || !run.collect_ok || run.closure_before == 0 || run.closure_after == 0 ||
        run.closure_before == run.closure_after || run.arg_before == 0 || run.arg_after == 0 ||
        run.arg_before == run.arg_after ||
        runtime.CollectionCount(&*env) != collections_before +% 1 ||
        env.s.agent_cx.pending != word.Undefined || halo.Flagged(&*env.s.agent_cx) {
        return false
    }
    callee_moved := FirstGlintCallee(env, atom, function) else { return false }
    arg_moved := env.realm.GetGlobalBinding(deopt_arg_atom)
    return word.RefIndex(callee_moved) == run.closure_after &&
        arg_moved.status == exotic.GlobalReadStatus.Ok && word.RefIndex(arg_moved.val) == run.arg_after
}

FirstHeliosDeoptCheckCall4(run: &FirstHeliosDeoptScope, env: &runtime.Env, collections_before: u32,
    saved_pc: u32, stack_limit: u64, vm_limit: u64, r4_ok: bool): bool {
    // relaxed; single active task.
    phase4 := run.phase.Load(atomic.Relaxed)
    // relaxed; single active task.
    val4 := run.validate_calls.Load(atomic.Relaxed)
    // relaxed; single active task.
    exits4 := run.exit_calls.Load(atomic.Relaxed)
    // relaxed; single active task.
    resumes4 := run.resume_calls.Load(atomic.Relaxed)
    return r4_ok && phase4 == DeoptPhaseRanRay && val4 == 1 && exits4 == 1 && resumes4 == 1 &&
        env.s.agent_cx.pending == word.Undefined && !env.pk.Pending() && !halo.Flagged(&*env.s.agent_cx) &&
        env.s.agent_cx.lumen_pc == saved_pc && env.s.agent_cx.stack_limit == stack_limit &&
        env.s.agent_cx.vm_limit == vm_limit && runtime.CollectionCount(env) == collections_before +% 1
}

FirstHeliosDeoptBreakInstalled(run: mut FirstHeliosDeoptScope, env: mut runtime.Env, epoch: u64): bool {
    helios_idx := run.installed.published.ranges[2].code_index
    guard := run.installed.published.code.LockInstalled(&*env.code) else { return false }
    link := FirstHeliosValidateLink(guard: guard, realm_record: run.installed.nodebug.RealmRecord())
    broke := run.installed.Break(&*env.realm, &link, epoch)
    link.Unlock()
    return broke && (env.realm.ReadCommittedCodeDep(helios_idx) else { protector.DepValid }) == protector.DepInvalid
}
