// Why: Ray must invoke typed compiled-entry hooks and resume cleanly across nested values, exceptions, and termination.
// What: test installing a synthetic TierHooks compiled-entry fixture and exercising normal return, throw, and termination.
// How: publishes synthetic CodeTable entries and checks Ray resume and stack unwind across nested JS calls.

import oct_exec.runtime
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.closure

const RjeOuterAddr: uint = 0x1000
const RjeInnerAddr: uint = 0x2000

RjeFunctionIndex(env: mut runtime.Env, name: u32): ?u32 {
    f := env.realm.GetGlobalBinding(name).val
    if !word.IsObject(f) {
        return none
    }
    h := runtime.HeapOf(mut *env.s)
    return some(closure.FunctionIndex(&h, word.RefIndex(f)))
}

// The fixture publishes a synthetic table record. The typed hook receives the address as a token.
RjeTierFunction(env: mut runtime.Env, name: str, addr: uint): bool {
    atom := Atom(env, name) else { return false }
    idx := RjeFunctionIndex(env, atom) else { return false }
    obj := env.code.AllocCodeObject(trusted.CodeKindGlintFn, u64(addr)) else { return false }
    return env.code.UpdateFunctionTier(idx, trusted.CodeKindFnGlint, u64(addr), obj)
}

// Models the generated leg without executable pages. It runs only with no collection requested.
RjeEnterHook(ctx: uint, env: mut runtime.Env, addr: uint, fp: u64): word.Value {
    bytes := stack.NativeMarkerCells * stack.VmStackCellBytes
    if fp < bytes || fp != env.s.agent_cx.lumen_fp || env.s.agent_cx.collect_due != 0 {
        return runtime.InternalIn(env)
    }
    marker := fp - bytes
    h := env.vs.ReadFrameHeader(fp)
    fn_entry := env.code.GetFunction(stack.DecodeFrameFnIndex(h.code_cell)) else { return runtime.InternalIn(env) }
    if h.caller_vm_sp != marker || !stack.IsArgsOnlyCell(h.code_cell) ||
        !stack.IsNativeMarkerCell(env.vs.ReadFrameCell(marker, stack.CellCodeRecord)) ||
        h.argc > 1 || env.s.agent_cx.vm_sp != fp + stack.LumenFrameBytes(fn_entry.Arity(), fn_entry.Regs(), h.argc) {
        return runtime.InternalIn(env)
    }
    depth := env.s.agent_cx.js_depth
    env.s.agent_cx.js_depth = depth + 1
    defer { env.s.agent_cx.js_depth = depth }
    mode := runtime.Arg(&*env, fp, 0)
    if addr == RjeInnerAddr {
        env.out.Push(55) else { return runtime.InternalIn(env) }
        if mode == word.BoxInt32(1) {
            env.s.agent_cx.pending = word.BoxInt32(707)
            return word.Exc
        }
        if mode == word.BoxInt32(3) {
            // The suspended Ray frame keeps its Lumen body when its function is tiered.
            if !RjeTierFunction(env, "rjeRay", RjeInnerAddr) {
                return runtime.InternalIn(env)
            }
            env.tier = none
            env.ray = none
        }
        return if mode == word.BoxInt32(2) { word.Term } else { word.BoxInt32(42) }
    }
    if addr != RjeOuterAddr {
        return runtime.InternalIn(env)
    }
    sp := env.s.agent_cx.vm_sp
    pc := env.s.agent_cx.lumen_pc
    out := env.out.Len()
    f := env.realm.GetGlobalBinding(Trunc[u32](ctx)).val
    value := runtime.Call(env, f, word.Undefined, [mode][..])
    if env.s.agent_cx.lumen_fp != fp || env.s.agent_cx.vm_sp != sp || env.s.agent_cx.js_depth != depth + 1 ||
        env.s.agent_cx.lumen_pc != pc || env.out.Len() != out + 1 {
        return runtime.InternalIn(env)
    }
    if value == word.Exc && env.s.agent_cx.pending != word.BoxInt32(707) {
        return runtime.InternalIn(env)
    }
    return value
}

RjeApiBody(w: mut Inside, p: mut &Probe) {
    _ = w.Eval("g03a-fixture.js",
        "function rjeOuter(n) { return -101; } function rjeInner(n) { return -102; } function rjeRay(n) { return rjeInner(n); }") else {
        p.That(false)
        return
    }
    if !RjeTierFunction(mut w.env, "rjeOuter", RjeOuterAddr) || !RjeTierFunction(mut w.env, "rjeInner", RjeInnerAddr) {
        p.That(false)
        return
    }
    // Live cluster startup installs TierHooks on Env; clear them to verify Ray ignores the function-entry record alone.
    p.That(w.env.tier.IsSome())
    w.env.tier = none
    p.That((w.Eval("g03a-fixture.js", "rjeOuter(0)") else { word.Exc }) == word.BoxInt32(-101))
    ray_atom := Atom(mut w.env, "rjeRay") else {
        p.That(false)
        return
    }
    var hooks := runtime.TierHooks.Default()
    hooks.ctx = Cast[uint](ray_atom)
    hooks.enter_fn = RjeEnterHook
    w.env.tier = some(hooks)
    realm := w.env.s.agent_cx.realm
    p.That((w.Eval("g03a-fixture.js", "rjeOuter(0)") else { word.Exc }) == word.BoxInt32(42))
    p.That((w.Eval("g03a-fixture.js", "rjeOuter.bind(undefined, 9)(0)") else { word.Exc }) == word.BoxInt32(-101))
    p.That(word.IsObject(w.Eval("g03a-fixture.js", "new rjeOuter(0)") else { word.Exc }))
    p.That((w.Eval("g03a-fixture.js", "try { rjeOuter(1); } catch (e) { e; }") else { word.Exc }) == word.BoxInt32(707))
    p.That(IsPhase(ThrowPhase(w, "rjeOuter(1)"), Phase.Runtime))
    p.That(w.TakeException() == word.BoxInt32(707))
    terminated := w.Eval("g03a-fixture.js", "try { rjeOuter(2); } catch (e) { 99; }") else err {
        match err {
            runtime.ScriptTerminated { word.Term }
            _ { word.Exc }
        }
    }
    p.That(terminated == word.Term && w.TakeException() == word.Undefined && w.env.out.Len() == 4)
    p.That((w.Eval("g03a-fixture.js", "$262.evalScript('rjeOuter(0)')") else { word.Exc }) == word.BoxInt32(42))
    job_atom := Atom(mut w.env, "rjeOuter") else {
        p.That(false)
        return
    }
    job := w.env.realm.GetGlobalBinding(job_atom).val
    w.EnqueueJob(job) else {
        p.That(false)
        return
    }
    p.That(Drained(w) && w.env.out.Len() == 6)
    // The running Ray loop can call a verified body after the hook disappears without a fresh RayEntry.
    p.That((w.Eval("g03a-fixture.js", "rjeOuter(3); rjeInner(0)") else { word.Exc }) == word.BoxInt32(-102))
    p.That(w.env.tier.IsNone() && w.env.ray.IsNone() && w.env.out.Len() == 7)
    p.That(w.env.s.agent_cx.vm_sp == 0 && w.env.s.agent_cx.lumen_fp == 0 &&
        w.env.s.agent_cx.js_depth == 0 && w.env.s.agent_cx.realm == realm)
}

test "G03a Ray calls a typed compiled-entry hook and resumes across nested value, EXC and TERM" (sys: &System) {
    Assert(RunInside(sys, RjeApiBody))
}
