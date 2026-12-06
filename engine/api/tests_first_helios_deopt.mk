// Why: Helios forced deoptimization must reconstruct interpreter frames cleanly across guard failures and moving GC.
// What: child-process test exercising guard-pass, guard-fail exit, moving GC, Ray resume, and parity.
// How: compiles guardedFold to Helios, triggers a deopt exit on non-17 input, and checks side effects and Ray parity.

import oct_base.sync
import oct_exec.runtime
import oct_heap.trusted
import oct_heap.word
import oct_jit.rt
import oct_object.cell
import oct_object.closure
import oct_object.exotic
import oct_object.shape
import oct_platform.vm
import std.proc

const FirstHeliosDeoptChildLiveMode: str = "first-helios-deopt-child-live"
const FirstHeliosDeoptChildParityMode: str = "first-helios-deopt-child-parity"
const FirstHeliosDeoptChildSpuriousMode: str = "first-helios-deopt-child-spurious-limit"
const FirstHeliosDeoptChildUnrestoredMode: str = "first-helios-deopt-child-unrestored"

const FirstHeliosDeoptChildScript: str = "'use strict'; var side = 0; var captured = null; var deopt_arg = { v: 25 }; function guardedFold(x) { if (x === 17) { return 17 + 19; } side = side + 1; captured = x; return x.v + 19; }"

type FirstHeliosDeoptChildBody = fn(mut runtime.Env, FirstHeliosChildInput, u32): bool

view struct FirstHeliosDeoptChildState {
    a: &Arena
    alloc: &Alloc
    body: FirstHeliosDeoptChildBody
    status: int
}

view struct FirstHeliosDeoptChildEntry {
    alloc: &Alloc
    cluster_id: u32
    body: FirstHeliosDeoptChildBody
    ok: bool
}

FirstHeliosDeoptChildExitRetaining(): never {
    proc.Exit(FirstHeliosChildRetained)
}

FirstHeliosDeoptChildRoot(e: mut Engine, sc: &Scope, st: mut FirstHeliosDeoptChildState) {
    _ = sc
    before := e.LiveReservations()
    var cl := e.NewClusterWithTable(st.a, ClusterOptions.Default(), true) else { return }
    if cl.Lockdown() {
        cl.Close(e)
        return
    }
    var entry := FirstHeliosDeoptChildEntry(alloc: st.alloc, cluster_id: cl.Id(), body: st.body, ok: false)
    leak := cl.Enter(&*e, st.a, none, mut entry, FirstHeliosDeoptChildEnter) else {
        cl.Close(e)
        return
    }
    cl.Close(e)
    if entry.ok && leak.leaked_blocks == 0 && leak.leaked_bytes == 0 && e.LiveReservations() == before {
        st.status = 0
    }
}

FirstHeliosDeoptChildEnter(w: mut Inside, st: mut FirstHeliosDeoptChildEntry) {
    if w.env.ray.IsNone() || w.env.tier.IsNone() || w.env.first_glint_budget.IsSome() || !w.env.s.nursery.Attached() {
        return
    }
    _ = w.Eval("first-helios-deopt-child.js", FirstHeliosDeoptChildScript) else { return }
    if w.TakeException() != word.Undefined || w.HeapLost() {
        return
    }
    fn_atom := Atom(mut w.env, "guardedFold") else { return }
    arg_atom := Atom(mut w.env, "deopt_arg") else { return }
    index := FirstHeliosDeoptChildFunction(mut w.env, fn_atom) else { return }
    input := FirstHeliosChildInput(alloc: st.alloc, cluster_id: st.cluster_id, function_index: index, atom: fn_atom)
    ok := st.body(mut w.env, input, arg_atom)
    if !FirstHeliosChildAtBase(&w.env, input.cluster_id) {
        FirstHeliosDeoptChildExitRetaining()
    }
    st.ok = ok && !w.HeapLost()
}

FirstHeliosDeoptChildFunction(env: mut runtime.Env, atom: u32): ?u32 {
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
        entry.Arity() != 1 {
        return none
    }
    return some(index)
}

FirstHeliosDeoptChildCheckLive(env: mut runtime.Env, input: FirstHeliosChildInput, arg_atom: u32): bool {
    saved_tier := env.tier
    env.tier = none
    ok := FirstHeliosDeoptChildCheckLiveInner(env, input, arg_atom)
    env.tier = saved_tier
    return ok
}

FirstHeliosDeoptChildCheckLiveInner(env: mut runtime.Env, input: FirstHeliosChildInput, arg_atom: u32): bool {
    before_regions := vm.CodeRegionCount()
    if before_regions != 0 {
        return false
    }
    allocated := env.code.AllocatedCount()
    collections := runtime.CollectionCount(&*env)
    wrong_atom := Atom(env, "Object") else { return false }
    if rt.RunFirstHeliosDeoptWitness(env, input.alloc, input.function_index, wrong_atom, arg_atom,
        FirstHeliosDeoptChildExitRetaining) {
        return false
    }
    if rt.RunFirstHeliosDeoptWitness(env, input.alloc, input.function_index + 1, input.atom, arg_atom,
        FirstHeliosDeoptChildExitRetaining) ||
        vm.CodeRegionCount() != before_regions || env.code.AllocatedCount() != allocated {
        return false
    }

    saved_pc := env.s.agent_cx.lumen_pc
    env.s.agent_cx.lumen_pc = 17
    ok := rt.RunFirstHeliosDeoptWitness(env, input.alloc, input.function_index, input.atom, arg_atom,
        FirstHeliosDeoptChildExitRetaining)
    restored_pc := env.s.agent_cx.lumen_pc == 17
    env.s.agent_cx.lumen_pc = saved_pc

    selected := env.code.GetFunction(input.function_index) else { return false }
    if !ok || !restored_pc || env.tier.IsSome() || selected.Kind() != trusted.CodeKindRay ||
        selected.EntryAddr() != 0 || selected.CodeIndex() != 0 || selected.Arity() != 1 ||
        env.code.AllocatedCount() != allocated + 3 || vm.CodeRegionCount() != before_regions ||
        runtime.CollectionCount(&*env) != collections + 1 {
        return false
    }
    for i in allocated..env.code.AllocatedCount() {
        if env.code.GetCodeObject(i).IsSome() {
            return false
        }
    }

    // Re-read post-GC side and captured globals and compare against expected Ray parity.
    side_atom := Atom(env, "side") else { return false }
    cap_atom := Atom(env, "captured") else { return false }
    side_b := env.realm.GetGlobalBinding(side_atom)
    cap_b := env.realm.GetGlobalBinding(cap_atom)
    arg_b := env.realm.GetGlobalBinding(arg_atom)
    if side_b.status != exotic.GlobalReadStatus.Ok || side_b.val != word.BoxInt32(1) ||
        cap_b.status != exotic.GlobalReadStatus.Ok || arg_b.status != exotic.GlobalReadStatus.Ok ||
        cap_b.val != arg_b.val || !word.IsObject(cap_b.val) {
        return false
    }

    // Post-retirement Ray execution must run cleanly on both guard-pass and guard-fail inputs.
    fn_b := env.realm.GetGlobalBinding(input.atom)
    if fn_b.status != exotic.GlobalReadStatus.Ok || !word.IsObject(fn_b.val) {
        return false
    }
    var arg_pass := [word.BoxInt32(17)]
    if runtime.Call(env, fn_b.val, word.Undefined, arg_pass[..]) != word.BoxInt32(36) ||
        env.s.agent_cx.pending != word.Undefined {
        return false
    }
    arg_now := env.realm.GetGlobalBinding(arg_atom)
    fn_now := env.realm.GetGlobalBinding(input.atom)
    if arg_now.status != exotic.GlobalReadStatus.Ok || fn_now.status != exotic.GlobalReadStatus.Ok {
        return false
    }
    var arg_fail := [arg_now.val]
    if runtime.Call(env, fn_now.val, word.Undefined, arg_fail[..]) != word.BoxInt32(44) ||
        env.s.agent_cx.pending != word.Undefined {
        return false
    }
    side_after := env.realm.GetGlobalBinding(side_atom)
    if side_after.status != exotic.GlobalReadStatus.Ok || side_after.val != word.BoxInt32(2) {
        return false
    }
    fn_throw := env.realm.GetGlobalBinding(input.atom)
    if fn_throw.status != exotic.GlobalReadStatus.Ok {
        return false
    }
    var arg_null := [word.Null]
    if runtime.Call(env, fn_throw.val, word.Undefined, arg_null[..]) != word.Exc ||
        env.s.agent_cx.pending == word.Undefined {
        return false
    }
    env.s.agent_cx.pending = word.Undefined
    side_throw := env.realm.GetGlobalBinding(side_atom)
    cap_throw := env.realm.GetGlobalBinding(cap_atom)
    return side_throw.status == exotic.GlobalReadStatus.Ok && side_throw.val == word.BoxInt32(3) &&
        cap_throw.status == exotic.GlobalReadStatus.Ok && cap_throw.val == word.Null &&
        vm.CodeRegionCount() == before_regions
}

FirstHeliosDeoptChildCheckParity(env: mut runtime.Env, input: FirstHeliosChildInput, arg_atom: u32): bool {
    fn_atom := input.atom
    side_atom := Atom(env, "side") else { return false }
    cap_atom := Atom(env, "captured") else { return false }

    // Run identical 4-call sequence in pure Ray: (17), (17), (deopt_arg), (17).
    var a17 := [word.BoxInt32(17)]
    fn_b1 := env.realm.GetGlobalBinding(fn_atom)
    if fn_b1.status != exotic.GlobalReadStatus.Ok ||
        runtime.Call(env, fn_b1.val, word.Undefined, a17[..]) != word.BoxInt32(36) {
        return false
    }
    fn_b2 := env.realm.GetGlobalBinding(fn_atom)
    if fn_b2.status != exotic.GlobalReadStatus.Ok ||
        runtime.Call(env, fn_b2.val, word.Undefined, a17[..]) != word.BoxInt32(36) {
        return false
    }
    side_mid := env.realm.GetGlobalBinding(side_atom)
    if side_mid.status != exotic.GlobalReadStatus.Ok || side_mid.val != word.BoxInt32(0) {
        return false
    }
    fn_b3 := env.realm.GetGlobalBinding(fn_atom)
    arg_b3 := env.realm.GetGlobalBinding(arg_atom)
    if fn_b3.status != exotic.GlobalReadStatus.Ok || arg_b3.status != exotic.GlobalReadStatus.Ok {
        return false
    }
    var a_deopt := [arg_b3.val]
    if runtime.Call(env, fn_b3.val, word.Undefined, a_deopt[..]) != word.BoxInt32(44) ||
        env.s.agent_cx.pending != word.Undefined {
        return false
    }
    fn_b4 := env.realm.GetGlobalBinding(fn_atom)
    if fn_b4.status != exotic.GlobalReadStatus.Ok ||
        runtime.Call(env, fn_b4.val, word.Undefined, a17[..]) != word.BoxInt32(36) {
        return false
    }
    side_end := env.realm.GetGlobalBinding(side_atom)
    cap_end := env.realm.GetGlobalBinding(cap_atom)
    arg_end := env.realm.GetGlobalBinding(arg_atom)
    if side_end.status != exotic.GlobalReadStatus.Ok || side_end.val != word.BoxInt32(1) ||
        cap_end.status != exotic.GlobalReadStatus.Ok || arg_end.status != exotic.GlobalReadStatus.Ok ||
        cap_end.val != arg_end.val {
        return false
    }
    fn_b5 := env.realm.GetGlobalBinding(fn_atom)
    if fn_b5.status != exotic.GlobalReadStatus.Ok {
        return false
    }
    var arg_null := [word.Null]
    if runtime.Call(env, fn_b5.val, word.Undefined, arg_null[..]) != word.Exc ||
        env.s.agent_cx.pending == word.Undefined {
        return false
    }
    env.s.agent_cx.pending = word.Undefined
    side_throw := env.realm.GetGlobalBinding(side_atom)
    cap_throw := env.realm.GetGlobalBinding(cap_atom)
    return side_throw.status == exotic.GlobalReadStatus.Ok && side_throw.val == word.BoxInt32(2) &&
        cap_throw.status == exotic.GlobalReadStatus.Ok && cap_throw.val == word.Null &&
        vm.CodeRegionCount() == 0
}

FirstHeliosDeoptChildCheckSpurious(env: mut runtime.Env, input: FirstHeliosChildInput, arg_atom: u32): bool {
    var s := sync.EngineSync.New()
    a := trusted.LendAgent(mut *env.s.agent_cx, env.pk) else { return false }
    if a.Defer(mut s, 0) != 0 || a.Pending() || a.NativeLimit() != trusted.PokedNativeLimit {
        return false
    }
    if !FirstHeliosDeoptChildCheckLive(env, input, arg_atom) {
        return false
    }
    after := trusted.LendAgent(mut *env.s.agent_cx, env.pk) else { return false }
    return !after.Pending() && after.NativeLimit() == after.Cx().stack_limit
}

FirstHeliosDeoptChildCheckUnrestored(env: mut runtime.Env, input: FirstHeliosChildInput, arg_atom: u32): bool {
    _ = input
    _ = arg_atom
    env.s.agent_cx.exit_pc = 1
    return true
}

test "L3 Wave C FirstHeliosDeopt forced deoptimization witness runs guard-pass, guard-fail exit, moving GC, Ray resume and matches Ray parity" (sys: &System) {
    if Target.os != Os.Windows || Target.arch != Arch.X64 {
        return
    }
    if sys.args.Len() == 3 {
        body := match sys.args[2] {
            FirstHeliosDeoptChildLiveMode { some(FirstHeliosDeoptChildCheckLive) }
            FirstHeliosDeoptChildParityMode { some(FirstHeliosDeoptChildCheckParity) }
            FirstHeliosDeoptChildSpuriousMode { some(FirstHeliosDeoptChildCheckSpurious) }
            FirstHeliosDeoptChildUnrestoredMode { some(FirstHeliosDeoptChildCheckUnrestored) }
            _ { none }
        }
        if child := body {
            var st := FirstHeliosDeoptChildState(a: sys.arena, alloc: sys.heap.Alloc(), body: child, status: 3)
            Run(sys.arena, sys.io, FirstHeliosChildOptions(), mut st, FirstHeliosDeoptChildRoot) else { proc.Exit(2) }
            proc.Exit(st.status)
        }
    }
    for mode in [FirstHeliosDeoptChildLiveMode, FirstHeliosDeoptChildParityMode, FirstHeliosDeoptChildSpuriousMode] {
        out := try proc.Run(sys.arena, sys.io, [sys.args[0], sys.args[1], mode][..], b"", 1 << 20)
        if out.code != 0 {
            err_msg := str.From(out.stderr) else { "" }
            sys.Print("first Helios deopt child {mode} exit {code}: {err_msg}\n", (mode: mode, code: out.code, err_msg)) else {}
        }
        Assert(out.code == 0)
    }
    unrestored := try proc.Run(sys.arena, sys.io, [sys.args[0], sys.args[1], FirstHeliosDeoptChildUnrestoredMode][..], b"", 1 << 20)
    Assert(unrestored.code == FirstHeliosChildRetained)
}
