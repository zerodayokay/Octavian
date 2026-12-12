// Why: Tier 2 Helios activation, blinded code, moving GC, fast paths, and code retirement need isolated child verification.
// What: child-process test exercising blinded Helios execution with live moving GC, detour, and retirement.
// How: runs dedicated child submodes validating code blinding, moving-GC stack maps, and clean budget restoration.

import oct_base.sync
import oct_exec.runtime
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.halo
import oct_heap.trusted
import oct_heap.word
import oct_jit.rt
import oct_object.cell
import oct_object.closure
import oct_object.exotic
import oct_object.shape
import oct_platform.vm
import std.proc

const FirstHeliosChildLiveMode: str = "first-helios-child-live"
const FirstHeliosChildNoCollectMode: str = "first-helios-child-no-collect"
const FirstHeliosChildBreakValidateMode: str = "first-helios-child-break-on-validate"
const FirstHeliosChildSpuriousMode: str = "first-helios-child-spurious-limit"
const FirstHeliosChildUnrestoredMode: str = "first-helios-child-unrestored"
const FirstHeliosChildRetained: int = 24

plain view struct FirstHeliosChildInput {
    alloc: &Alloc
    cluster_id: u32
    function_index: u32
    atom: u32
}

type FirstHeliosChildBody = fn(mut runtime.Env, FirstHeliosChildInput): bool

view struct FirstHeliosChildState {
    a: &Arena
    alloc: &Alloc
    body: FirstHeliosChildBody
    status: int
}

view struct FirstHeliosChildEntry {
    alloc: &Alloc
    cluster_id: u32
    body: FirstHeliosChildBody
    ok: bool
}

// The registration owner calls this while it still holds the exact region, map and metadata.
// Exit directly so normal agent, cluster and engine cleanup cannot run before the OS ends the child.
FirstHeliosChildExitRetainingNativeState(): never {
    proc.Exit(FirstHeliosChildRetained)
}

FirstHeliosChildOptions(): Options {
    return Options(
        simulated: false,
        checks: ChecksRecord(slot: 0, stress: halo.StressVerifyHeap),
        coverage: 0,
        nursery_blocks: 8,
        cluster_inbox_slots: 0,
    )
}

FirstHeliosChildRoot(e: mut Engine, sc: &Scope, st: mut FirstHeliosChildState) {
    _ = sc
    before := e.LiveReservations()
    var cl := e.NewClusterWithTable(st.a, ClusterOptions.Default(), true) else { return }
    if cl.Lockdown() {
        cl.Close(e)
        return
    }
    var entry := FirstHeliosChildEntry(alloc: st.alloc, cluster_id: cl.Id(), body: st.body, ok: false)
    leak := cl.Enter(&*e, st.a, none, mut entry, FirstHeliosChildEnter) else {
        cl.Close(e)
        return
    }
    cl.Close(e)
    if entry.ok && leak.leaked_blocks == 0 && leak.leaked_bytes == 0 && e.LiveReservations() == before {
        st.status = 0
    }
}

FirstHeliosChildEnter(w: mut Inside, st: mut FirstHeliosChildEntry) {
    if w.env.ray.IsNone() || w.env.tier.IsNone() || w.env.first_glint_budget.IsSome() || !w.env.s.nursery.Attached() {
        return
    }
    reference := w.Eval("first-helios-child.js", "'use strict'; function fold() { return 17 + 19; } fold();") else { return }
    if reference != word.BoxInt32(36) || w.TakeException() != word.Undefined || w.HeapLost() {
        return
    }
    atom := Atom(mut w.env, "fold") else { return }
    index := FirstHeliosChildFunction(mut w.env, atom) else { return }
    input := FirstHeliosChildInput(alloc: st.alloc, cluster_id: st.cluster_id, function_index: index, atom: atom)
    ok := st.body(mut w.env, input)
    if !FirstHeliosChildAtBase(&w.env, input.cluster_id) {
        FirstHeliosChildExitRetainingNativeState()
    }
    st.ok = ok && !w.HeapLost()
}

FirstHeliosChildFunction(env: mut runtime.Env, atom: u32): ?u32 {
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
    if index >= env.code.AllocatedCount() || index > trusted.CodeIndexMask {
        return none
    }
    entry := env.code.GetFunction(index) else { return none }
    if entry.Kind() != trusted.CodeKindRay || entry.EntryAddr() != 0 || entry.CodeIndex() != 0 ||
        entry.Arity() != 0 {
        return none
    }
    verified := env.code.States().Verified(index) else { return none }
    image := lumen.ReadImage(env.scratch, verified.Bytes()) else { return none }
    if image.name_atom != atom || image.kind != lumen.FunctionKind.Normal ||
        image.flags != (lumen.FlagStrict | lumen.FlagSimpleParams) || image.param_count != 0 ||
        image.local_count != 0 || image.length != 0 || image.handlers.Len() != 0 ||
        image.captures.Len() != 0 || image.consts.Len() != 0 || image.suspends.Len() != 0 ||
        image.slots.Len() != 1 || image.slots[0] != sem.SlotKind.Arith {
        return none
    }
    code := image.code.Items()
    load := lumen.DecodeInstruction(code, 0) else { return none }
    add := lumen.DecodeInstruction(code, load.len) else { return none }
    ret := lumen.DecodeInstruction(code, add.pc + add.len) else { return none }
    undef := lumen.DecodeInstruction(code, ret.pc + ret.len) else { return none }
    end := lumen.DecodeInstruction(code, undef.pc + undef.len) else { return none }
    if load.op != ops.Op.LdInt || add.op != ops.Op.AddImm || ret.op != ops.Op.Return ||
        undef.op != ops.Op.LdUndef || end.op != ops.Op.Return || int(end.pc + end.len) != code.Len() {
        return none
    }
    return some(index)
}

FirstHeliosChildAtBase(env: &runtime.Env, cluster_id: u32): bool {
    c := &*env.s.agent_cx
    return env.pk.Pairs(c) && c.agent_id == 1 && env.s.c.ClusterId() == cluster_id &&
        env.realm.Id() == 1 && runtime.RealmMatches(c, &*env.realm) && u64(c.vm_base) == env.vs.Base() &&
        c.stack_limit != 0 && c.vm_sp == 0 && c.lumen_fp == 0 && c.js_depth == 0 &&
        c.entry_top == 0 && c.exit_fp == 0 && c.exit_pc == 0
}

FirstHeliosChildCheckMode(env: mut runtime.Env, input: FirstHeliosChildInput,
    collect_on_validate: bool, break_on_validate: bool): bool {
    saved_tier := env.tier
    env.tier = none
    ok := FirstHeliosChildCheckModeInner(env, input, collect_on_validate, break_on_validate)
    env.tier = saved_tier
    return ok
}

FirstHeliosChildCheckModeInner(env: mut runtime.Env, input: FirstHeliosChildInput,
    collect_on_validate: bool, break_on_validate: bool): bool {
    before_regions := vm.CodeRegionCount()
    if before_regions != 0 {
        return false
    }
    allocated := env.code.AllocatedCount()
    collections := runtime.CollectionCount(&*env)
    wrong_atom := Atom(env, "Object") else { return false }
    if rt.RunFirstHeliosWitness(env, input.alloc, input.function_index, wrong_atom, collect_on_validate,
        break_on_validate, FirstHeliosChildExitRetainingNativeState) {
        return false
    }
    if rt.RunFirstHeliosWitness(env, input.alloc, input.function_index + 1, input.atom, collect_on_validate,
        break_on_validate, FirstHeliosChildExitRetainingNativeState) ||
        vm.CodeRegionCount() != before_regions || env.code.AllocatedCount() != allocated {
        return false
    }
    saved_pc := env.s.agent_cx.lumen_pc
    env.s.agent_cx.lumen_pc = 17
    ok := rt.RunFirstHeliosWitness(env, input.alloc, input.function_index, input.atom, collect_on_validate,
        break_on_validate, FirstHeliosChildExitRetainingNativeState)
    restored_pc := env.s.agent_cx.lumen_pc == 17
    env.s.agent_cx.lumen_pc = saved_pc
    selected := env.code.GetFunction(input.function_index) else { return false }
    expected_collections := if collect_on_validate { collections + 1 } else { collections }
    if !ok || !restored_pc || env.tier.IsSome() || selected.Kind() != trusted.CodeKindRay ||
        selected.EntryAddr() != 0 || selected.CodeIndex() != 0 || selected.Arity() != 0 ||
        env.code.AllocatedCount() != allocated + 3 || vm.CodeRegionCount() != before_regions ||
        runtime.CollectionCount(&*env) != expected_collections {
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
    var no_args: [0]word.Value = []
    return runtime.Call(env, binding.val, word.Undefined, &no_args) == word.BoxInt32(36) &&
        env.s.agent_cx.pending == word.Undefined && vm.CodeRegionCount() == before_regions
}

FirstHeliosChildCheckLive(env: mut runtime.Env, input: FirstHeliosChildInput): bool {
    return FirstHeliosChildCheckMode(env, input, true, false)
}

FirstHeliosChildCheckNoCollect(env: mut runtime.Env, input: FirstHeliosChildInput): bool {
    return FirstHeliosChildCheckMode(env, input, false, false)
}

FirstHeliosChildCheckBreakValidate(env: mut runtime.Env, input: FirstHeliosChildInput): bool {
    return FirstHeliosChildCheckMode(env, input, true, true)
}

FirstHeliosChildCheckSpurious(env: mut runtime.Env, input: FirstHeliosChildInput): bool {
    var s := sync.EngineSync.New()
    a := trusted.LendAgent(mut *env.s.agent_cx, env.pk) else { return false }
    if a.Defer(mut s, 0) != 0 || a.Pending() || a.NativeLimit() != trusted.PokedNativeLimit {
        return false
    }
    if !FirstHeliosChildCheckLive(env, input) {
        return false
    }
    after := trusted.LendAgent(mut *env.s.agent_cx, env.pk) else { return false }
    return !after.Pending() && after.NativeLimit() == after.Cx().stack_limit
}

FirstHeliosChildCheckUnrestored(env: mut runtime.Env, input: FirstHeliosChildInput): bool {
    _ = input
    // Nothing follows this dummy link. The outer Env check must see unrestored native state and retain.
    env.s.agent_cx.exit_pc = 1
    return true
}

test "L-507 dedicated Windows child activates blinded Helios with live moving GC, fast path, detour, and retirement" (sys: &System) {
    if Target.os != Os.Windows || Target.arch != Arch.X64 {
        return
    }
    if sys.args.Len() == 3 {
        body := match sys.args[2] {
            FirstHeliosChildLiveMode { some(FirstHeliosChildCheckLive) }
            FirstHeliosChildNoCollectMode { some(FirstHeliosChildCheckNoCollect) }
            FirstHeliosChildBreakValidateMode { some(FirstHeliosChildCheckBreakValidate) }
            FirstHeliosChildSpuriousMode { some(FirstHeliosChildCheckSpurious) }
            FirstHeliosChildUnrestoredMode { some(FirstHeliosChildCheckUnrestored) }
            _ { none }
        }
        if child := body {
            var st := FirstHeliosChildState(a: sys.arena, alloc: sys.heap.Alloc(), body: child, status: 3)
            Run(sys.arena, sys.io, FirstHeliosChildOptions(), mut st, FirstHeliosChildRoot) else { proc.Exit(2) }
            proc.Exit(st.status)
        }
    }
    for mode in [FirstHeliosChildLiveMode, FirstHeliosChildNoCollectMode, FirstHeliosChildBreakValidateMode, FirstHeliosChildSpuriousMode] {
        out := try proc.Run(sys.arena, sys.io, &[sys.args[0], sys.args[1], mode], b"", 1 << 20)
        if out.code != 0 {
            err_msg := str.From(out.stderr) else { "" }
            sys.Print("installed Helios child {mode} exit {code}: {err_msg}\n", (mode: mode, code: out.code, err_msg)) else {}
        }
        Assert(out.code == 0)
    }
    unrestored := try proc.Run(sys.arena, sys.io, &[sys.args[0], sys.args[1], FirstHeliosChildUnrestoredMode], b"", 1 << 20)
    Assert(unrestored.code == FirstHeliosChildRetained)
}
