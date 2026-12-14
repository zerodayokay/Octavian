// Why: Tier 1 Glint preparation, installation, execution, and tier-budget accounting need child-process integration tests.
// What: child-process tests verifying verified Ray identity, owned TierBudgetTable accounting, Glint execution, and budget underflow.
// How: launches controlled child modes that compile JS functions to Glint and inspect code-table states and budget counters.

import oct_base.sync
import oct_exec.runtime
import oct_front.lumen
import oct_front.spectrum.ops
import oct_heap.trusted
import oct_heap.word
import oct_jit.rt
import oct_object.cell
import oct_object.closure
import oct_object.exotic
import oct_object.shape
import oct_platform.cpu
import oct_platform.vm
import std.proc

const FirstGlintChildMode: str = "first-glint-child"
const FirstGlintChildRetainMode: str = "first-glint-child-retain"
const FirstGlintChildUnrestoredMode: str = "first-glint-child-unrestored"
const FirstGlintChildInstalledMode: str = "first-glint-child-installed"
const FirstGlintChildSpuriousMode: str = "first-glint-child-spurious-limit"
const FirstGlintChildRetained: int = 24

plain view struct FirstGlintChildInput {
    alloc: &Alloc
    cluster_id: u32
    features: cpu.FeatureSet
    function_index: u32
    // The realm roots the closure. Reload it by this atom if a later stage needs its value.
    atom: u32
}

type FirstGlintChildBody = fn(mut runtime.Env, FirstGlintChildInput): bool

view struct FirstGlintChildState {
    a: &Arena
    alloc: &Alloc
    body: FirstGlintChildBody
    status: int
}

view struct FirstGlintChildEntry {
    alloc: &Alloc
    cluster_id: u32
    features: cpu.FeatureSet
    body: FirstGlintChildBody
    ok: bool
}

// The registration owner calls this while it still holds the exact region, map and metadata.
// Exit directly so normal agent, cluster and engine cleanup cannot run before the OS ends the child.
FirstGlintChildExitRetainingNativeState(): never {
    proc.Exit(FirstGlintChildRetained)
}

FirstGlintChildRoot(e: mut Engine, sc: &Scope, st: mut FirstGlintChildState) {
    _ = sc
    before := e.LiveReservations()
    var cl := e.NewClusterWithTable(st.a, ClusterOptions.Default(), true) else { return }
    if cl.Lockdown() {
        cl.Close(e)
        return
    }
    var entry := FirstGlintChildEntry(alloc: st.alloc, cluster_id: cl.Id(), features: cl.Features(), body: st.body, ok: false)
    leak := cl.Enter(&*e, st.a, none, mut entry, FirstGlintChildEnter) else {
        cl.Close(e)
        return
    }
    cl.Close(e)
    if entry.ok && leak.leaked_blocks == 0 && leak.leaked_bytes == 0 && e.LiveReservations() == before {
        st.status = 0
    }
}

FirstGlintChildEnter(w: mut Inside, st: mut FirstGlintChildEntry) {
    if w.env.ray.IsNone() || w.env.tier.IsNone() || w.env.first_glint_budget.IsSome() {
        return
    }
    reference := w.Eval("first-glint-child.js", "function id(x) { return x; } id(73);") else { return }
    if reference != word.BoxInt32(73) || w.TakeException() != word.Undefined {
        return
    }
    atom := Atom(mut w.env, "id") else { return }
    index := FirstGlintChildFunction(mut w.env, atom) else { return }
    input := FirstGlintChildInput(alloc: st.alloc, cluster_id: st.cluster_id, features: st.features, function_index: index, atom: atom)
    st.ok = FirstGlintChildWithBudget(mut w.env, input, st.body)
}

FirstGlintChildFunction(env: mut runtime.Env, atom: u32): ?u32 {
    binding := env.realm.GetGlobalBinding(atom)
    if binding.status != exotic.GlobalReadStatus.Ok || binding.binding != exotic.GlobalBindingKind.GlobalProperty ||
        !word.IsObject(binding.val) {
        return none
    }
    idx := word.RefIndex(binding.val)
    h := runtime.HeapOf(mut *env.s)
    shape_ref := env.ss.Table().RefExact(h.ShapeId(idx)) else { return none }
    rec := shape_ref.Record()
    if rec.instance_type != cell.InstanceFunction || (rec.flags & shape.ShapeFlagCallable) == 0 ||
        u32(rec.internal_words) != closure.FunctionFixedWords || closure.CaptureCount(&h, idx) != 0 ||
        closure.HomeObject(&h, idx) != word.Undefined {
        return none
    }
    index := closure.FunctionIndex(&h, idx)
    // GetFunction masks its index. Check the exact allocated bound before using it.
    if index >= env.code.AllocatedCount() || index > trusted.CodeIndexMask {
        return none
    }
    entry := env.code.GetFunction(index) else { return none }
    if entry.Kind() != trusted.CodeKindRay || entry.EntryAddr() != 0 || entry.CodeIndex() != 0 ||
        entry.Arity() != 1 || entry.Regs() != 1 {
        return none
    }
    verified := env.code.States().Verified(index) else { return none }
    image := lumen.ReadImage(env.scratch, verified.Bytes()) else { return none }
    bytes := image.code.Items()
    ret := ops.OpCode(ops.Op.Return)
    if image.name_atom != atom || image.kind != lumen.FunctionKind.Normal || image.flags != lumen.FlagSimpleParams ||
        image.param_count != 1 || image.reg_count != 1 || image.local_count != 0 || image.length != 1 ||
        image.handlers.Len() != 0 || image.captures.Len() != 0 || image.slots.Len() != 0 || image.consts.Len() != 0 ||
        image.suspends.Len() != 0 || image.IsTdzReg(2) || bytes.Len() != 6 ||
        bytes[0] != ret || bytes[1] != 1 || bytes[2] != ops.OpCode(ops.Op.LdUndef) ||
        bytes[3] != 2 || bytes[4] != ret || bytes[5] != 2 {
        return none
    }
    return some(index)
}

FirstGlintChildWithBudget(env: mut runtime.Env, input: FirstGlintChildInput, body: FirstGlintChildBody): bool {
    budgets := trusted.TierBudgetTable.New(env.pk, env.code.MaxLen(), env.code.CommittedLen()) else { return false }
    defer budgets.Release()
    if !budgets.Install(mut *env.s.agent_cx) {
        return false
    }
    ok := FirstGlintChildRunBound(env, &budgets, input, body)
    if !FirstGlintChildAtBase(&*env, input.cluster_id) {
        // An outstanding activation cannot go through normal agent or cluster teardown.
        FirstGlintChildExitRetainingNativeState()
    }
    if !budgets.Uninstall(mut *env.s.agent_cx) {
        proc.Exit(4)
    }
    return ok
}

FirstGlintChildAtBase(env: &runtime.Env, cluster_id: u32): bool {
    c := &*env.s.agent_cx
    return env.pk.Pairs(c) && c.agent_id == InsideAgent && env.s.c.ClusterId() == cluster_id &&
        env.realm.Id() == FirstRealm && runtime.RealmMatches(c, &*env.realm) && u64(c.vm_base) == env.vs.Base() &&
        c.stack_limit != 0 && c.vm_sp == 0 && c.lumen_fp == 0 && c.js_depth == 0 &&
        c.entry_top == 0 && c.exit_fp == 0 && c.exit_pc == 0
}

FirstGlintChildRunBound(env: mut runtime.Env, table: &trusted.TierBudgetTable, input: FirstGlintChildInput, body: FirstGlintChildBody): bool {
    c := &*env.s.agent_cx
    slot := table.SlotOf(c, input.function_index)
    if !FirstGlintChildAtBase(&*env, input.cluster_id) || !slot.IsSome() || slot.Load().budget != 0 ||
        c.collect_due != 0 || c.stress != 0 || env.pk.Pending() {
        return false
    }
    // Keep the budget loan in a shorter view, over the same agent and table as Cluster.Enter.
    var bound := runtime.Env(
        s: mut *env.s, pk: env.pk, cycle: mut *env.cycle, ss: env.ss, agent: env.agent, atoms: env.atoms,
        realm: mut *env.realm, names: env.names, call: env.call, vs: mut *env.vs, code: mut *env.code,
        ray: env.ray, tier: env.tier, first_glint_budget: some(runtime.FirstGlintBudget(table: table, function_index: input.function_index)),
        natives: env.natives, out: mut *env.out, embed_buf: mut *env.embed_buf, script: env.script, scratch: env.scratch, jobs: mut *env.jobs,
        trusted_rem: mut *env.trusted_rem, types: env.types, after_collect: env.after_collect, proxy: env.proxy,
        clock: env.clock, symbol_reg: env.symbol_reg, hash_gen: env.hash_gen, pinned_syms: none,
        random_state: env.random_state, global_object: env.global_object, root_scope: env.root_scope,
        interrupt_hooks: env.interrupt_hooks, host_event_loop: env.host_event_loop, module_hooks: env.module_hooks,
    )
    return body(mut bound, input)
}

FirstGlintChildCheck(env: mut runtime.Env, input: FirstGlintChildInput): bool {
    bound := env.first_glint_budget else { return false }
    slot := bound.table.SlotOf(&*env.s.agent_cx, input.function_index)
    if bound.function_index != input.function_index || !slot.IsSome() || slot.Load().budget != 0 {
        return false
    }
    table := &*env.code
    pending := table.ReservePreparedCodeObject(trusted.CodeKindGlintFn) else { return false }
    ready := table.CanPlacePreparedGlint(&pending, input.function_index)
    return table.CancelPreparedCodeObjectReservation(&pending) && ready
}

FirstGlintChildCheckRetain(env: mut runtime.Env, input: FirstGlintChildInput): bool {
    table := &*env.code
    pending := table.ReservePreparedCodeObject(trusted.CodeKindGlintFn) else { return false }
    if !table.CanPlacePreparedGlint(&pending, input.function_index) {
        _ = table.CancelPreparedCodeObjectReservation(&pending)
        return false
    }
    FirstGlintChildExitRetainingNativeState()
}

FirstGlintChildCheckUnrestored(env: mut runtime.Env, input: FirstGlintChildInput): bool {
    if !FirstGlintChildCheck(env, input) {
        return false
    }
    // Nothing follows this dummy link. The outer Env must see the write and refuse normal teardown.
    env.s.agent_cx.exit_pc = 1
    return true
}

FirstGlintChildCheckInstalled(env: mut runtime.Env, input: FirstGlintChildInput): bool {
    saved_tier := env.tier
    env.tier = none
    ok := FirstGlintChildCheckInstalledInner(env, input)
    env.tier = saved_tier
    return ok
}

FirstGlintChildCheckInstalledInner(env: mut runtime.Env, input: FirstGlintChildInput): bool {
    before := vm.CodeRegionCount()
    if before != 0 {
        return false
    }
    allocated := env.code.AllocatedCount()
    wrong_atom := Atom(env, "Object") else { return false }
    wrong := env.realm.GetGlobalBinding(wrong_atom)
    if wrong.status != exotic.GlobalReadStatus.Ok || !word.IsObject(wrong.val) ||
        rt.RunFirstGlintWitness(env, input.alloc, input.function_index, wrong_atom, 617, input.features,
            FirstGlintChildExitRetainingNativeState) {
        return false
    }
    if rt.RunFirstGlintWitness(env, input.alloc, input.function_index + 1, input.atom, 617, input.features,
        FirstGlintChildExitRetainingNativeState) || vm.CodeRegionCount() != before || env.code.AllocatedCount() != allocated {
        return false
    }
    saved_pc := env.s.agent_cx.lumen_pc
    env.s.agent_cx.lumen_pc = 17
    // Pass a value different from the preceding Ray reference call.
    ok := rt.RunFirstGlintWitness(env, input.alloc, input.function_index, input.atom, 617, input.features,
        FirstGlintChildExitRetainingNativeState)
    restored_pc := env.s.agent_cx.lumen_pc == 17
    env.s.agent_cx.lumen_pc = saved_pc
    selected := env.code.GetFunction(input.function_index) else { return false }
    if !ok || !restored_pc || env.tier.IsSome() || selected.Kind() != trusted.CodeKindRay ||
        selected.EntryAddr() != 0 || selected.CodeIndex() != 0 || selected.Arity() != 1 || selected.Regs() != 1 ||
        env.code.AllocatedCount() != allocated + 3 || vm.CodeRegionCount() != before {
        return false
    }
    for i in allocated..env.code.AllocatedCount() {
        if env.code.GetCodeObject(i).IsSome() {
            return false
        }
    }
    binding := env.realm.GetGlobalBinding(input.atom)
    if binding.status != exotic.GlobalReadStatus.Ok || !word.IsObject(binding.val) {
        return false
    }
    return runtime.Call(env, binding.val, word.Undefined, &[word.BoxInt32(251)]) == word.BoxInt32(251) &&
        env.s.agent_cx.pending == word.Undefined && vm.CodeRegionCount() == before
}

FirstGlintChildCheckSpurious(env: mut runtime.Env, input: FirstGlintChildInput): bool {
    var s := sync.EngineSync.New()
    a := trusted.LendAgent(mut *env.s.agent_cx, env.pk) else { return false }
    // CT11.7 permits the final all-ones store to arrive after a take has handled the bits.
    if a.Defer(mut s, 0) != 0 || a.Pending() || a.NativeLimit() != trusted.PokedNativeLimit {
        return false
    }
    if !FirstGlintChildCheckInstalled(env, input) {
        return false
    }
    after := trusted.LendAgent(mut *env.s.agent_cx, env.pk) else { return false }
    return !after.Pending() && after.NativeLimit() == after.Cx().stack_limit
}

test "L-450 dedicated Windows child prepares the verified Ray identity and its owned budget" (sys: &System) {
    if Target.os != Os.Windows || Target.arch != Arch.X64 {
        return
    }
    if sys.args.Len() == 3 {
        body := match sys.args[2] {
            FirstGlintChildMode { some(FirstGlintChildCheck) }
            FirstGlintChildRetainMode { some(FirstGlintChildCheckRetain) }
            FirstGlintChildUnrestoredMode { some(FirstGlintChildCheckUnrestored) }
            _ { none }
        }
        if child := body {
            var st := FirstGlintChildState(a: sys.arena, alloc: sys.heap.Alloc(), body: child, status: 3)
            Run(sys.arena, sys.io, Options.Default(), mut st, FirstGlintChildRoot) else { proc.Exit(2) }
            proc.Exit(st.status)
        }
    }
    out := try proc.Run(sys.arena, sys.io, &[sys.args[0], sys.args[1], FirstGlintChildMode], b"", 1 << 20)
    if out.code != 0 {
        sys.Print("first Glint child exit {code}\n", (code: out.code)) else {}
    }
    Assert(out.code == 0)
    retained := try proc.Run(sys.arena, sys.io, &[sys.args[0], sys.args[1], FirstGlintChildRetainMode], b"", 1 << 20)
    Assert(retained.code == FirstGlintChildRetained)
    unrestored := try proc.Run(sys.arena, sys.io, &[sys.args[0], sys.args[1], FirstGlintChildUnrestoredMode], b"", 1 << 20)
    Assert(unrestored.code == FirstGlintChildRetained)
}

test "L-450 installed Windows Glint identity returns through CT2.3 and proves budget underflow" (sys: &System) {
    if Target.os != Os.Windows || Target.arch != Arch.X64 {
        return
    }
    if sys.args.Len() == 3 {
        body := match sys.args[2] {
            FirstGlintChildInstalledMode { some(FirstGlintChildCheckInstalled) }
            FirstGlintChildSpuriousMode { some(FirstGlintChildCheckSpurious) }
            _ { none }
        }
        if child := body {
            var st := FirstGlintChildState(a: sys.arena, alloc: sys.heap.Alloc(), body: child, status: 3)
            Run(sys.arena, sys.io, Options.Default(), mut st, FirstGlintChildRoot) else { proc.Exit(2) }
            proc.Exit(st.status)
        }
    }
    for mode in [FirstGlintChildInstalledMode, FirstGlintChildSpuriousMode] {
        out := try proc.Run(sys.arena, sys.io, &[sys.args[0], sys.args[1], mode], b"", 1 << 20)
        if out.code != 0 {
            sys.Print("installed Glint child {mode} exit {code}\n", (mode: mode, code: out.code)) else {}
        }
        Assert(out.code == 0)
    }
}
