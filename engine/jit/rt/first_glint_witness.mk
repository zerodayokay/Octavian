// Why: End-to-end validation of the first Glint path requires installing, calling once, checking native quiescence, and retiring cleanly.
// What: RunFirstGlintWitness.
// How: Installs the staged first-Glint bundle on Win64 x64, executes a single witness call through the private tier hook, and enforces quiescence or calls retain before teardown.

import oct_exec.runtime
import oct_heap.stack
import oct_heap.word
import oct_object.closure
import oct_object.exotic
import oct_object.shape
import oct_platform.cpu
import std.atomic
import std.raw
import tuning

/// Runs the exact installed identity for the dedicated Windows child with no other native readers.
/// On an unconfirmed deletion or return without quiescence, the retention callback exits before backing is released.
export RunFirstGlintWitness(env: mut runtime.Env, alloc: &Alloc, index: u32, atom: u32,
    argument: i32, features: cpu.FeatureSet, retain: fn(): never): bool {
    if Target.os != Os.Windows || Target.arch != Arch.X64 || !FirstGlintWitnessReady(&*env, index) ||
        FirstGlintCallee(env, atom, index).IsNone() {
        return false
    }
    inst := NewFirstGlintInstaller(alloc) else { return false }
    defer inst.Release()
    var cluster := ClusterCode.New(alloc, env.s.c.ClusterId()) else { return false }
    defer cluster.Release()
    bundle := StageFirstGlintBundle(env.scratch, &*env.code, index, features) else { return false }
    (owner, refusal: _) := InstallFirstGlint(mut cluster, &inst, bundle)
    installed := owner else { return false }
    return installed.CallWitness(env, atom, argument, retain)
}

FirstGlintCallee(env: mut runtime.Env, atom: u32, index: u32): ?word.Value {
    binding := env.realm.GetGlobalBinding(atom)
    if binding.status != exotic.GlobalReadStatus.Ok || binding.binding != exotic.GlobalBindingKind.GlobalProperty ||
        !word.IsObject(binding.val) {
        return none
    }
    obj := word.RefIndex(binding.val)
    h := runtime.HeapOf(mut *env.s)
    shape_ref := env.ss.Table().RefExact(h.ShapeId(obj)) else { return none }
    rec := shape_ref.Record()
    if rec.instance_type != shape.InstanceFunction || (rec.flags & shape.ShapeFlagCallable) == 0 ||
        u32(rec.internal_words) != closure.FunctionFixedWords || closure.CaptureCount(&h, obj) != 0 ||
        closure.HomeObject(&h, obj) != word.Undefined || closure.FunctionIndex(&h, obj) != index {
        return none
    }
    return some(binding.val)
}

FirstGlintWitnessReady(env: &runtime.Env, index: u32): bool {
    c := &*env.s.agent_cx
    if !env.tier.IsNone() || env.ray.IsNone() || !env.pk.Pairs(c) || env.pk.Pending() ||
        !FirstGlintNoCollection(env) || !FirstGlintWitnessAtBase(env) || !runtime.RealmMatches(c, &*env.realm) ||
        c.pending != word.Undefined || c.agent_id == 0 || c.stack_limit == 0 || c.js_depth_limit == 0 ||
        c.code_table != 0 || c.shape_table != 0 || c.hooks != 0 ||
        u64(c.vm_base) != env.vs.Base() || c.vm_limit < FirstGlintMarkerBytes + stack.LumenFrameBytes(1, 1, 1) {
        return false
    }
    slot := FirstGlintBudgetSlot(env.first_glint_budget, c, index)
    return slot.IsSome() && slot.Load().budget == 0
}

FirstGlintWitnessAtBase(env: &runtime.Env): bool {
    c := &*env.s.agent_cx
    return c.entry_top == 0 && c.exit_fp == 0 && c.exit_pc == 0 && c.vm_sp == 0 && c.lumen_fp == 0 && c.js_depth == 0
}

FirstGlintInstalled.CallWitness(self, env: mut runtime.Env, atom: u32, argument: i32, retain: fn(): never): bool {
    proof := self.published
    (ok, quiescent) := if self.MatchesTable(&*env.code) {
        FirstGlintCallOnce(env, &proof, atom, argument)
    } else {
        (ok: false, quiescent: true)
    }
    if !quiescent {
        retain()
    }
    // The child's same-thread native readers return before Call does and the hook has already closed.
    // Keep the map and regions through confirmed deletion, even if retirement must end the child.
    self.Close(&*env.code, retain)
    return ok
}

FirstGlintCallOnce(env: mut runtime.Env, proof: &FirstGlintPublished, atom: u32, argument: i32): (ok: bool, quiescent: bool) {
    callee := FirstGlintCallee(env, atom, proof.function) else { return (ok: false, quiescent: true) }
    c := &*env.s.agent_cx
    if proof.ranges[2].cluster_id != env.s.c.ClusterId() {
        return (ok: false, quiescent: true)
    }
    before := runtime.CollectionCount(&*env)
    stack_limit := c.stack_limit
    vm_limit := c.vm_limit
    quick_fails_before: u16 = FirstGlintBudgetSlot(env.first_glint_budget, c, proof.function).Load().quick_fails
    marker_caller := env.vs.ReadFrameCell(0, stack.CellCallerVmSp)
    marker_code := env.vs.ReadFrameCell(0, stack.CellCodeRecord)
    marker_entry := env.vs.ReadFrameCell(0, stack.CellReturnState)
    run := FirstGlintScope(
        frames: stack.FirstGlintFrames(glint: proof.ranges[2], ray: proof.ranges[0],
            glint_maps: proof.glint_maps, ray_maps: proof.ray_maps),
        phase: atomic.Atomic[u32].New(FirstGlintReady), route: proof.ranges[1].start, route_return: proof.entry_return,
        ctx: raw.Addr(raw.Of(c)), env: raw.Addr(raw.Of(&*env)), table: raw.Addr(raw.Of(&*env.code)),
        cluster: proof.ranges[2].cluster_id, agent: c.agent_id,
        function: proof.function, atom: atom, argument: argument, realm: c.realm, pc: c.lumen_pc,
    )
    var hooks := runtime.TierHooks.Default()
    hooks.ctx = raw.Addr(raw.Of(&run))
    hooks.enter_fn = FirstGlintEnter
    env.tier = some(hooks)
    r := runtime.Call(env, callee, word.Undefined, [word.BoxInt32(argument)][..])
    // relaxed; the call has returned on this same task and only it ever sees the scope.
    phase := run.phase.Swap(FirstGlintClosed, atomic.Relaxed)
    env.tier = none
    if !FirstGlintWitnessAtBase(&*env) {
        return (ok: false, quiescent: false)
    }
    env.vs.WriteFrameCell(0, stack.CellCallerVmSp, marker_caller)
    env.vs.WriteFrameCell(0, stack.CellCodeRecord, marker_code)
    env.vs.WriteFrameCell(0, stack.CellReturnState, marker_entry)
    after := &*env.s.agent_cx
    slot := FirstGlintBudgetSlot(env.first_glint_budget, after, proof.function)
    ok := phase == FirstGlintRefilled && r == word.BoxInt32(argument) && run.Pairs(&*env) &&
        after.lumen_pc == run.pc && after.pending == word.Undefined && !env.pk.Pending() &&
        after.stack_limit == stack_limit && after.vm_limit == vm_limit &&
        FirstGlintNoCollection(&*env) && runtime.CollectionCount(&*env) == before && slot.IsSome()
    return (ok: ok && slot.Load().budget == tuning.TierBudgetRefill - 1 &&
        slot.Load().quick_fails == quick_fails_before, quiescent: true)
}
