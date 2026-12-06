// Why: Validating the staged first-Helios lifecycle requires exercising Validate (with optional moving GC), VALID fast path, NoDebug break, and retirement.
// What: RunFirstHeliosWitness.
// How: Installs the blinded Helios fold on Win64 x64, runs three sequenced calls across dependency state transitions, and enforces ordered cleanup or retention.

import oct_exec.runtime
import oct_heap.halo
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.protector
import oct_platform.vm
import std.atomic
import std.raw

/// Installs and activates the blinded Helios fold for the dedicated Win64 child.
/// Exercises Validate (with optional live nursery collection + heap verification), VALID fast path, NoDebug invalidation
/// detour to EnterRay, ordered Close/retirement, and final Ray execution.
/// On unconfirmed retirement or non-quiescent return, calls `retain` before any backing is released.
export RunFirstHeliosWitness(env: mut runtime.Env, alloc: &Alloc, index: u32, atom: u32,
    collect_on_validate: bool, break_on_validate: bool, retain: fn(): never): bool {
    if Target.os != Os.Windows || Target.arch != Arch.X64 ||
        !FirstHeliosWitnessReady(&*env, index, collect_on_validate) {
        return false
    }
    callee0 := FirstGlintCallee(env, atom, index) else { return false }
    if collect_on_validate && !halo.IndexInNursery(&*env.s.bt, word.RefIndex(callee0)) {
        return false
    }
    if !FirstHeliosInstallAndRun(env, alloc, index, atom, collect_on_validate, break_on_validate, retain) {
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
    var no_args: [0]word.Value = []
    return runtime.Call(env, callee_final, word.Undefined, no_args[..]) == word.BoxInt32(36) &&
        env.s.agent_cx.pending == word.Undefined && vm.CodeRegionCount() == 0 && !halo.Flagged(&*env.s.agent_cx)
}

FirstHeliosInstallAndRun(env: mut runtime.Env, alloc: &Alloc, index: u32, atom: u32,
    collect_on_validate: bool, break_on_validate: bool, retain: fn(): never): bool {
    inst := NewFirstHeliosInstaller(alloc) else { return false }
    defer inst.Release()
    var cluster := ClusterCode.New(alloc, env.s.c.ClusterId()) else { return false }
    defer cluster.Release()
    verified := env.code.States().Verified(index) else { return false }
    image := verified.Ref()
    env.realm.EnsureCodeDepCommitted(env.code.AllocatedCount()) else { return false }
    scratch := env.scratch
    owner := StageActiveHeliosRealmDep(scratch, mut *env, index, image) else { return false }
    (owner: installed_opt, refusal: _) := InstallFirstHelios(scratch, mut cluster, &inst, owner, 1)
    var installed := installed_opt else { return false }
    if !installed.MatchesTable(&*env.code) ||
        installed.published.ranges[2].cluster_id != env.s.c.ClusterId() {
        installed.Close(&*env.code, &*env.realm, 2, retain)
        return false
    }
    (ok, quiescent) := FirstHeliosRunCalls(env, mut installed, atom, collect_on_validate, break_on_validate)
    if !quiescent {
        retain()
    }
    installed.Close(&*env.code, &*env.realm, 3, retain)
    return ok
}

FirstHeliosWitnessReady(env: &runtime.Env, index: u32, collect_on_validate: bool): bool {
    c := &*env.s.agent_cx
    if !env.tier.IsNone() || env.ray.IsNone() || !env.pk.Pairs(c) || env.pk.Pending() ||
        !env.first_glint_budget.IsNone() || halo.Flagged(c) || !FirstGlintWitnessAtBase(env) ||
        !runtime.RealmMatches(c, &*env.realm) || c.pending != word.Undefined ||
        c.agent_id == 0 || c.stack_limit == 0 || c.js_depth_limit == 0 ||
        c.code_table != 0 || c.shape_table != 0 || c.hooks != 0 || u64(c.vm_base) != env.vs.Base() {
        return false
    }
    if collect_on_validate && !env.s.nursery.Attached() {
        return false
    }
    if index >= env.code.CommittedLen() {
        return false
    }
    fn_entry := env.code.GetFunction(index) else { return false }
    return fn_entry.Kind() == trusted.CodeKindRay && fn_entry.Arity() == 0 &&
        fn_entry.CodeIndex() == 0 && fn_entry.EntryAddr() == 0 &&
        c.vm_limit >= FirstHeliosMarkerBytes + stack.LumenFrameBytes(fn_entry.Arity(), fn_entry.Regs(), 0)
}

FirstHeliosRunCalls(env: mut runtime.Env, installed: mut FirstHeliosInstalled, atom: u32,
    collect_on_validate: bool, break_on_validate: bool): (ok: bool, quiescent: bool) {
    c := &*env.s.agent_cx
    cluster_id := installed.published.ranges[2].cluster_id
    function := installed.published.function
    var run := FirstHeliosScope(
        installed: mut *installed,
        phase: atomic.Atomic[u32].New(FirstHeliosReady),
        ctx: raw.Addr(raw.Of(c)),
        env: raw.Addr(raw.Of(&*env)),
        table: raw.Addr(raw.Of(&*env.code)),
        cluster: cluster_id,
        agent: c.agent_id,
        function: function,
        atom: atom,
        realm: c.realm,
        pc: c.lumen_pc,
        epoch: 2,
        validate_calls: atomic.Atomic[u32].New(0),
        collect_on_validate: collect_on_validate,
        break_on_validate: break_on_validate,
        moved_before: 0,
        moved_after: 0,
        collect_ok: false,
    )
    var hooks := runtime.TierHooks.Default()
    hooks.ctx = raw.Addr(raw.OfMut(mut run))
    hooks.enter_fn = FirstHeliosEnter
    env.tier = some(hooks)
    res := FirstHeliosExecuteCalls(env, mut run, atom, collect_on_validate, break_on_validate)
    // relaxed; all active calls have returned on this task and the tier hook is cleared.
    _ = run.phase.Swap(FirstHeliosClosed, atomic.Relaxed)
    env.tier = none
    return res
}

FirstHeliosExecuteCalls(env: mut runtime.Env, run: mut FirstHeliosScope, atom: u32,
    collect_on_validate: bool, break_on_validate: bool): (ok: bool, quiescent: bool) {
    c := &*env.s.agent_cx
    function := run.function
    helios_idx := run.installed.published.ranges[2].code_index
    collections_before := runtime.CollectionCount(&*env)
    stack_limit := c.stack_limit
    vm_limit := c.vm_limit
    saved_pc := run.pc
    marker_caller := env.vs.ReadFrameCell(0, stack.CellCallerVmSp)
    marker_code := env.vs.ReadFrameCell(0, stack.CellCodeRecord)
    marker_entry := env.vs.ReadFrameCell(0, stack.CellReturnState)

    // Call #1: UNVALIDATED -> Validate (+ optional moving GC) -> VALID fast body (or DepInvalid detour).
    callee0 := FirstGlintCallee(env, atom, function) else { return (ok: false, quiescent: true) }
    callee0_idx := word.RefIndex(callee0)
    var no_args: [0]word.Value = []
    r1_ok := runtime.Call(env, callee0, word.Undefined, no_args[..]) == word.BoxInt32(36)
    if !FirstGlintWitnessAtBase(&*env) {
        return (ok: false, quiescent: false)
    }
    FirstHeliosRestoreMarker(mut *env.vs, marker_caller, marker_code, marker_entry)
    expected_collections := if collect_on_validate { collections_before +% 1 } else { collections_before }
    dep1 := env.realm.ReadCommittedCodeDep(helios_idx) else { protector.DepInvalid }
    // relaxed; Call #1 returned on this single active task.
    calls1 := run.validate_calls.Load(atomic.Relaxed)
    if !r1_ok || calls1 != 1 ||
        env.s.agent_cx.pending != word.Undefined || env.pk.Pending() ||
        env.s.agent_cx.lumen_pc != saved_pc || runtime.CollectionCount(&*env) != expected_collections ||
        halo.Flagged(&*env.s.agent_cx) || !run.Pairs(&*env) {
        return (ok: false, quiescent: true)
    }
    callee1 := FirstGlintCallee(env, atom, function) else { return (ok: false, quiescent: true) }
    if collect_on_validate {
        if !run.collect_ok || run.moved_after == 0 || run.moved_after == run.moved_before ||
            word.RefIndex(callee1) != run.moved_after {
            return (ok: false, quiescent: true)
        }
    } else if word.RefIndex(callee1) != callee0_idx {
        return (ok: false, quiescent: true)
    }
    if break_on_validate {
        // relaxed; Call #1 returned on this single active task.
        phase_after := run.phase.Load(atomic.Relaxed)
        ok := phase_after == FirstHeliosRanRay && dep1 == protector.DepInvalid &&
            env.s.agent_cx.stack_limit == stack_limit && env.s.agent_cx.vm_limit == vm_limit
        return (ok: ok, quiescent: true)
    }
    // relaxed; Call #1 returned on this single active task.
    phase1 := run.phase.Load(atomic.Relaxed)
    if phase1 != FirstHeliosValidated || dep1 != protector.DepValid {
        return (ok: false, quiescent: true)
    }

    // Call #2: VALID fast path (Validate must NOT run again).
    r2_ok := runtime.Call(env, callee1, word.Undefined, no_args[..]) == word.BoxInt32(36)
    if !FirstGlintWitnessAtBase(&*env) {
        return (ok: false, quiescent: false)
    }
    FirstHeliosRestoreMarker(mut *env.vs, marker_caller, marker_code, marker_entry)
    // relaxed; Call #2 returned on this single active task.
    phase2 := run.phase.Load(atomic.Relaxed)
    // relaxed; Call #2 returned on this single active task.
    calls2 := run.validate_calls.Load(atomic.Relaxed)
    if !r2_ok || phase2 != FirstHeliosEntering || calls2 != 1 || env.s.agent_cx.pending != word.Undefined ||
        runtime.CollectionCount(&*env) != expected_collections || halo.Flagged(&*env.s.agent_cx) {
        return (ok: false, quiescent: true)
    }

    // Break the NoDebug cell, then Call #3: prologue detours to EnterRay -> RunRay -> 36.
    if !FirstHeliosBreakInstalled(run, env, 2) {
        return (ok: false, quiescent: true)
    }
    // relaxed; synchronous setup before Call #3 on this single active task.
    run.phase.Store(FirstHeliosBroken, atomic.Relaxed)
    callee2 := FirstGlintCallee(env, atom, function) else { return (ok: false, quiescent: true) }
    r3_ok := runtime.Call(env, callee2, word.Undefined, no_args[..]) == word.BoxInt32(36)
    if !FirstGlintWitnessAtBase(&*env) {
        return (ok: false, quiescent: false)
    }
    FirstHeliosRestoreMarker(mut *env.vs, marker_caller, marker_code, marker_entry)
    // relaxed; Call #3 returned on this single active task.
    phase3 := run.phase.Load(atomic.Relaxed)
    // relaxed; Call #3 returned on this single active task.
    calls3 := run.validate_calls.Load(atomic.Relaxed)
    ok := r3_ok && phase3 == FirstHeliosRanRay && calls3 == 1 &&
        env.s.agent_cx.pending == word.Undefined && !env.pk.Pending() && !halo.Flagged(&*env.s.agent_cx) &&
        env.s.agent_cx.lumen_pc == saved_pc && env.s.agent_cx.stack_limit == stack_limit &&
        env.s.agent_cx.vm_limit == vm_limit && runtime.CollectionCount(&*env) == expected_collections
    return (ok: ok, quiescent: true)
}

FirstHeliosRestoreMarker(vs: mut stack.VmStack, caller: u64, code: u64, entry: u64) {
    vs.WriteFrameCell(0, stack.CellCallerVmSp, caller)
    vs.WriteFrameCell(0, stack.CellCodeRecord, code)
    vs.WriteFrameCell(0, stack.CellReturnState, entry)
}

FirstHeliosBreakInstalled(run: mut FirstHeliosScope, env: mut runtime.Env, epoch: u64): bool {
    helios_idx := run.installed.published.ranges[2].code_index
    guard := run.installed.published.code.LockInstalled(&*env.code) else { return false }
    link := FirstHeliosValidateLink(guard: guard, realm_record: run.installed.nodebug.RealmRecord())
    broke := run.installed.Break(&*env.realm, &link, epoch)
    link.Unlock()
    return broke && (env.realm.ReadCommittedCodeDep(helios_idx) else { protector.DepValid }) == protector.DepInvalid
}
