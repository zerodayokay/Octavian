// Why: host Promise APIs, rejection tracking, event-loop hooks, AsyncContext, ES/TS/JSON modules, and CSP string-compile hooks need E2E tests.
// What: tests for Inside.NewPromise/Resolve/Reject, HostPromiseRejectionTracker, Cluster.EnterWithHooks, HostEventLoopHooks, AsyncContext, EvalModule, dynamic import(), and CSP eval rejection.
// How: wires dyn.SharedRef host telemetry into EnterHooks and verifies promise settlements, context preservation, and CSP errors.

import oct_exec.runtime
import oct_heap.word
import std.atomic
import std.dyn

// ---- Shared host telemetry state recovered safely via `dyn.SharedRef` (zero unsafe!) ----

struct O13AsyncHost {
    reject_events: atomic.Atomic[u32]
    handle_events: atomic.Atomic[u32]
    enqueue_events: atomic.Atomic[u32]
    wake_events: atomic.Atomic[u32]
    drain_hook_calls: atomic.Atomic[u32]
    current_ctx: atomic.Atomic[u64]
    entered_tokens: atomic.Atomic[u64]
    leave_events: atomic.Atomic[u32]
    csp_blocks: atomic.Atomic[u32]
    allow_eval: atomic.Atomic[u32]
    meta_inits: atomic.Atomic[u32]
    dyn_imports: atomic.Atomic[u32]
}

O13OnPromiseRejection(host: ?dyn.SharedRef, ctx: u64, promise_idx: u32, reason: word.Value, op: u8) {
    _ = ctx
    _ = promise_idx
    _ = reason
    if h := host {
        st := h.Get[O13AsyncHost]()
        if op == RejectionOpReject {
            _ = st.reject_events.FetchAdd(1, atomic.AcqRel)
        } else if op == RejectionOpHandle {
            _ = st.handle_events.FetchAdd(1, atomic.AcqRel)
        }
    }
}

O13OnWake(host: ?dyn.SharedRef, ctx: u64) {
    _ = ctx
    if h := host {
        _ = h.Get[O13AsyncHost]().wake_events.FetchAdd(1, atomic.AcqRel)
    }
}

O13OnEnqueue(host: ?dyn.SharedRef, ctx: u64) {
    _ = ctx
    if h := host {
        _ = h.Get[O13AsyncHost]().enqueue_events.FetchAdd(1, atomic.AcqRel)
    }
}

O13OnDrain(host: ?dyn.SharedRef, ctx: u64, env: mut runtime.Env): bool {
    _ = ctx
    if h := host {
        _ = h.Get[O13AsyncHost]().drain_hook_calls.FetchAdd(1, atomic.AcqRel)
    }
    // Delegate back to engine DrainJobs (recursion-guarded by `draining_host`).
    _ = runtime.DrainJobs(env) else {}
    return true
}

O13AsyncSnapshot(host: ?dyn.SharedRef, ctx: u64): u64 {
    _ = ctx
    if h := host {
        return h.Get[O13AsyncHost]().current_ctx.Load(atomic.Acquire)
    }
    return 0
}

O13AsyncEnter(host: ?dyn.SharedRef, ctx: u64, token: u64): u64 {
    _ = ctx
    if h := host {
        st := h.Get[O13AsyncHost]()
        if token != 0 {
            _ = st.entered_tokens.FetchAdd(token, atomic.AcqRel)
        }
        return st.current_ctx.Swap(token, atomic.AcqRel)
    }
    return 0
}

O13AsyncLeave(host: ?dyn.SharedRef, ctx: u64, prior: u64) {
    _ = ctx
    if h := host {
        st := h.Get[O13AsyncHost]()
        st.current_ctx.Store(prior, atomic.Release)
        _ = st.leave_events.FetchAdd(1, atomic.AcqRel)
    }
}

// ---- HostModuleHooks (ESM + TS + JSON + import.meta + dynamic import + CSP) ----

O13ReadWordStr(env: mut runtime.Env, a: &Arena, val: word.Value): ?str from a {
    if !word.IsString(val) {
        return none
    }
    flat := env.s.Flatten(word.RefIndex(val)) else { return none }
    cl := env.s.Cells()
    span := cl.SpanOf(flat) else { return none }
    var buf := a.Slice[u8](Cast[int](span.len)) else { return none }
    cl.ReadBytes(span.idx, span.size, span.off, mut buf[..])
    s := str.From(buf[..]) else { return none }
    return some(s)
}

O13HostResolve(
    host: ?dyn.SharedRef,
    ctx: u64,
    env: mut runtime.Env,
    referrer_id: u32,
    spec_word: word.Value,
    attrs_word: word.Value,
    out_id: mut u32,
): HostModuleStatus {
    _ = host
    _ = ctx
    _ = referrer_id
    _ = attrs_word
    var sc := env.scratch.Sub() else { return HostModuleStatus.Unsupported }
    defer sc.Free()
    spec := O13ReadWordStr(env, &sc, spec_word) else { return HostModuleStatus.Unsupported }
    if spec == "./math.ts" {
        *out_id = 101
        return HostModuleStatus.Ok
    }
    if spec == "./config.json" {
        *out_id = 102
        return HostModuleStatus.Ok
    }
    if spec == "./dyn.js" {
        *out_id = 103
        return HostModuleStatus.Ok
    }
    return HostModuleStatus.Unsupported
}

O13HostLoad(
    host: ?dyn.SharedRef,
    ctx: u64,
    env: mut runtime.Env,
    module_id: u32,
    payload: mut HostModuleSource,
): HostModuleStatus {
    _ = host
    _ = ctx
    _ = env
    var src: str = ""
    if module_id == 101 {
        src = "export const baseVal: number = 7; export function getTypedVal(): number { return baseVal; }"
        payload.kind = HostModuleKind.Ts
    } else if module_id == 102 {
        src = "{\"factor\": 10, \"label\": \"oct\"}"
        payload.kind = HostModuleKind.Json
    } else if module_id == 103 {
        src = "export const dynVal = 77;"
        payload.kind = HostModuleKind.Js
    } else {
        return HostModuleStatus.Unsupported
    }
    for b in src.AsBytes() {
        payload.bytes.Push(b) else { return HostModuleStatus.Unsupported }
    }
    return HostModuleStatus.Ok
}

O13HostInitImportMeta(
    host: ?dyn.SharedRef,
    ctx: u64,
    env: mut runtime.Env,
    module_id: u32,
    meta_obj: word.Value,
): HostModuleStatus {
    _ = ctx
    _ = module_id
    if h := host {
        _ = h.Get[O13AsyncHost]().meta_inits.FetchAdd(1, atomic.AcqRel)
    }
    url_atom := env.s.InternBytes(env.atoms, "url".AsBytes()) else { return HostModuleStatus.Unsupported }
    url_str := SyncBoxStr(env, "octavian:///entry.mjs")
    if !word.IsString(url_str) { return HostModuleStatus.Unsupported }
    _ = runtime.GenericDefineNamed(env, meta_obj, url_atom, url_str)
    return HostModuleStatus.Ok
}

O13HostImportDynamic(
    host: ?dyn.SharedRef,
    ctx: u64,
    env: mut runtime.Env,
    referrer_id: u32,
    spec_word: word.Value,
    options_word: word.Value,
): word.Value {
    _ = ctx
    _ = referrer_id
    _ = options_word
    if h := host {
        _ = h.Get[O13AsyncHost]().dyn_imports.FetchAdd(1, atomic.AcqRel)
    }
    // Resolve dynamic import('., dyn.js') by creating a Promise capability first (slots 0..2),
    // then loading the real module namespace via `ResolveModuleNamespace` into slot 3 and settling it!
    var sc := env.scratch.Sub() else { return word.Exc }
    defer sc.Free()
    spec_s := O13ReadWordStr(env, &sc, spec_word) else { return word.Exc }
    t := runtime.ReserveTop(env, 4) else { return word.Exc }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.PromiseConstructorOf(&*env))
    if runtime.NewPromiseCapability(env, &t, 0, true) != word.Undefined {
        return word.Exc
    }
    ns := runtime.ResolveModuleNamespace(env, spec_s)
    if word.IsSentinel(ns) {
        return ns
    }
    t.Store(mut *env.vs, 3, ns)
    var args: [1]word.Value = [t.Load(&*env.vs, 3)]
    _ = runtime.CallFunction(env, t.Load(&*env.vs, 1), word.Undefined, &args)
    return t.Load(&*env.vs, 0)
}

O13HostEnsureCanCompileStrings(
    host: ?dyn.SharedRef,
    ctx: u64,
    env: mut runtime.Env,
    code_str: word.Value,
    is_function: bool,
): HostModuleStatus {
    _ = ctx
    _ = code_str
    _ = is_function
    if h := host {
        st := h.Get[O13AsyncHost]()
        if st.allow_eval.Load(atomic.Acquire) == 0 {
            _ = st.csp_blocks.FetchAdd(1, atomic.AcqRel)
            _ = runtime.ThrowIn(env, runtime.ErrorKind.EvalError, "CSP: unsafe-eval disallowed")
            return HostModuleStatus.Throw
        }
    }
    return HostModuleStatus.Ok
}

// ---- Test runner using `Cluster.EnterWithHooks` ----

view struct O13AsyncCase {
    sys: &System
    a: &Arena
    probe: &O13Probe
    host: &O13AsyncHost
    body: InsideBody[&O13AsyncCase]
}

O13AsyncEngineBody(e: mut Engine, sc: &Scope, c: &O13AsyncCase into sc) {
    _ = sc
    var cl := e.NewCluster(c.a, ClusterOptions.Default()) else {
        c.probe.Check(false)
        return
    }
    href := dyn.SharedRef.Of(c.host)
    hooks := EnterHooks(
        event_loop: some(HostEventLoopHooks(
            host: some(href),
            ctx: 0xA51C,
            wake: some(O13OnWake),
            on_enqueue_microtask: some(O13OnEnqueue),
            drain_microtasks: some(O13OnDrain),
            async_context_snapshot: some(O13AsyncSnapshot),
            async_context_enter: some(O13AsyncEnter),
            async_context_leave: some(O13AsyncLeave),
        )),
        module_hooks: some(HostModuleHooks(
            host: some(href),
            ctx: 0xA51C,
            resolve_module: some(O13HostResolve),
            load_module: some(O13HostLoad),
            init_import_meta: some(O13HostInitImportMeta),
            import_dynamic: some(O13HostImportDynamic),
            ensure_can_compile_strings: some(O13HostEnsureCanCompileStrings),
        )),
        promise_rejection: some(PromiseRejectionHooks(
            host: some(href),
            ctx: 0xA51C,
            track: some(O13OnPromiseRejection),
        )),
        buffer_host: none,
    )
    var cr := c
    census := cl.EnterWithHooks(&*e, c.a, some(13), hooks, mut cr, c.body) else {
        c.probe.Check(false)
        cl.Close(e)
        return
    }
    c.probe.census_blocks.Store(census.leaked_blocks, atomic.Relaxed)
    cl.Close(e)
}

RunO13Async(sys: &System, host: &O13AsyncHost, body: InsideBody[&O13AsyncCase]): bool {
    probe := O13Probe(
        seen: atomic.Atomic[u32].New(0),
        failed: atomic.Atomic[u32].New(0),
        first_fail: atomic.Atomic[u32].New(0),
        census_blocks: atomic.Atomic[u64].New(99),
    )
    c := O13AsyncCase(sys: sys, a: sys.arena, probe: &probe, host: host, body: body)
    opts := Options.Default()
    Run[&O13AsyncCase](sys.arena, sys.io, opts, &c, O13AsyncEngineBody) else {
        return false
    }
    ok := probe.Passed() && probe.census_blocks.Load(atomic.Relaxed) == 0
    if !ok {
        sys.PrintErr("O13Async FAIL: seen={s} failed={f} first_fail={ff} census={cb}\n", (
            s: probe.seen.Load(atomic.Relaxed),
            f: probe.failed.Load(atomic.Relaxed),
            ff: probe.first_fail.Load(atomic.Relaxed),
            cb: probe.census_blocks.Load(atomic.Relaxed),
        )) else {}
    }
    return ok
}

// ---- Test 1: Promises + HostPromiseRejectionTracker + EventLoopHooks + AsyncContext ----

BodyPromisesEventLoopAsyncCtx(w: mut Inside, c_ref: mut &O13AsyncCase) {
    c := *c_ref
    p := c.probe

    // 1. Host creates Promise p1, exposes as global `hostP1`, JS attaches `.then` while AsyncContext = 42.
    c.host.current_ctx.Store(42, atomic.Release)
    h1 := w.NewPromise() else {
        p.Check(false)
        return
    }
    st0 := w.PromiseState(w.PromiseValue(&h1)) else { PromiseState.Rejected }
    p.Check(st0 == PromiseState.Pending)
    w.SetGlobal("hostP1", w.PromiseValue(&h1)) else {
        w.ReleasePromise(h1)
        p.Check(false)
        return
    }
    _ = w.Eval("p1.js", "globalThis.got1 = 0; hostP1.then(v => { globalThis.got1 = v + 1; });") else {
        w.ReleasePromise(h1)
        p.Check(false)
        return
    }
    // Resolve from host while current_ctx switched to 0; AsyncContext token 42 was snapshotted at enqueue!
    w.ResolvePromise(&h1, word.BoxInt32(99)) else {
        w.ReleasePromise(h1)
        p.Check(false)
        return
    }
    p.Check(w.HasPendingMicrotasks())
    st1 := w.PromiseState(w.PromiseValue(&h1)) else { PromiseState.Pending }
    p.Check(st1 == PromiseState.Fulfilled)
    res1 := w.PromiseResult(w.PromiseValue(&h1))
    p.Check(word.IsInt32(res1) && word.UnboxInt32(res1) == 99)
    w.ReleasePromise(h1)

    c.host.current_ctx.Store(0, atomic.Release)
    w.MicrotaskCheckpoint() else {
        p.Check(false)
        return
    }
    p.Check(!w.HasPendingMicrotasks())
    g1 := w.Eval("check1.js", "globalThis.got1") else {
        p.Check(false)
        return
    }
    p.Check(word.IsInt32(g1) && word.UnboxInt32(g1) == 100)

    // Verify HostEventLoopHooks fired (enqueue, wake, drain_microtasks) and AsyncContext 42 was entered & left!
    p.Check(c.host.enqueue_events.Load(atomic.Acquire) >= 1)
    p.Check(c.host.wake_events.Load(atomic.Acquire) >= 1)
    p.Check(c.host.drain_hook_calls.Load(atomic.Acquire) >= 1)
    p.Check(c.host.entered_tokens.Load(atomic.Acquire) >= 42)
    p.Check(c.host.leave_events.Load(atomic.Acquire) >= 1)

    // 2. Host creates Promise p2, rejects BEFORE handler -> HostPromiseRejectionTracker sees RejectionOpReject,
    // then JS attaches `.catch` -> HostPromiseRejectionTracker sees RejectionOpHandle!
    h2 := w.NewPromise() else {
        p.Check(false)
        return
    }
    w.SetGlobal("hostP2", w.PromiseValue(&h2)) else {
        w.ReleasePromise(h2)
        p.Check(false)
        return
    }
    err_s := w.NewJsString("boom") else {
        w.ReleasePromise(h2)
        p.Check(false)
        return
    }
    w.RejectPromise(&h2, err_s) else {
        w.ReleasePromise(h2)
        p.Check(false)
        return
    }
    st2 := w.PromiseState(w.PromiseValue(&h2)) else { PromiseState.Pending }
    p.Check(st2 == PromiseState.Rejected)
    p.Check(c.host.reject_events.Load(atomic.Acquire) >= 1)
    w.ReleasePromise(h2)

    _ = w.Eval("p2.js", "globalThis.caught2 = ''; hostP2.catch(e => { globalThis.caught2 = String(e); });") else {
        p.Check(false)
        return
    }
    w.MicrotaskCheckpoint() else {
        p.Check(false)
        return
    }
    p.Check(c.host.handle_events.Load(atomic.Acquire) >= 1)
    g2 := w.Eval("check2.js", "globalThis.caught2 === 'boom' ? 1 : 0") else {
        p.Check(false)
        return
    }
    p.Check(word.IsInt32(g2) && word.UnboxInt32(g2) == 1)
}

test "O13 Pillar 3: Promises, HostPromiseRejectionTracker, EnterWithHooks, HostEventLoopHooks, AsyncContext" (sys: &System) {
    host := O13AsyncHost(
        reject_events: atomic.Atomic[u32].New(0),
        handle_events: atomic.Atomic[u32].New(0),
        enqueue_events: atomic.Atomic[u32].New(0),
        wake_events: atomic.Atomic[u32].New(0),
        drain_hook_calls: atomic.Atomic[u32].New(0),
        current_ctx: atomic.Atomic[u64].New(0),
        entered_tokens: atomic.Atomic[u64].New(0),
        leave_events: atomic.Atomic[u32].New(0),
        csp_blocks: atomic.Atomic[u32].New(0),
        allow_eval: atomic.Atomic[u32].New(1),
        meta_inits: atomic.Atomic[u32].New(0),
        dyn_imports: atomic.Atomic[u32].New(0),
    )
    Assert(RunO13Async(sys, &host, BodyPromisesEventLoopAsyncCtx))
}

// ---- Test 2: EvalModule + HostModuleHooks (ESM + TS + JSON + import.meta + import) + CSP ----

BodyModulesAndCsp(w: mut Inside, c_ref: mut &O13AsyncCase) {
    c := *c_ref
    p := c.probe

    // 1. Evaluate an ESM entry importing a `.ts` module, a `.json` module, `import.meta.url`, and dynamic `import`.
    mod_src := "import { getTypedVal } from './math.ts';\nimport cfg from './config.json' with { type: 'json' };\nglobalThis.modRes = getTypedVal() * cfg.factor;\nglobalThis.metaUrl = import.meta.url;\nglobalThis.dynP = import('./dyn.js');\n"

    _ = w.EvalModule("entry.mjs", mod_src, 0) else {
        p.Check(false)
        return
    }
    _ = w.Eval("dyn_then.js", "globalThis.dynRes = 0; globalThis.dynP.then(ns => { globalThis.dynRes = ns.dynVal; });") else {
        p.Check(false)
        return
    }
    w.MicrotaskCheckpoint() else {
        p.Check(false)
        return
    }
    v_mod := w.Eval("verify_mod1.js", "globalThis.modRes === 70 ? 1 : 0") else {
        p.Check(false)
        return
    }
    v_meta := w.Eval("verify_mod2.js", "globalThis.metaUrl === 'octavian:///entry.mjs' ? 1 : 0") else {
        p.Check(false)
        return
    }
    v_dyn := w.Eval("verify_mod3.js", "globalThis.dynRes === 77 ? 1 : 0") else {
        p.Check(false)
        return
    }
    p.Check(word.IsInt32(v_mod) && word.UnboxInt32(v_mod) == 1)
    p.Check(word.IsInt32(v_meta) && word.UnboxInt32(v_meta) == 1)
    p.Check(word.IsInt32(v_dyn) && word.UnboxInt32(v_dyn) == 1)
    p.Check(c.host.meta_inits.Load(atomic.Acquire) >= 1)
    p.Check(c.host.dyn_imports.Load(atomic.Acquire) >= 1)

    // 2. HostEnsureCanCompileStrings CSP: disallow eval and new Function!
    c.host.allow_eval.Store(0, atomic.Release)
    csp_v := w.Eval(
        "csp.js",
        "let e1 = false, e2 = false; try { eval('1 + 1'); } catch (e) { e1 = (e instanceof EvalError); } try { new Function('return 1'); } catch (e) { e2 = (e instanceof EvalError); } (e1 && e2) ? 1 : 0",
    ) else {
        p.Check(false)
        return
    }
    p.Check(word.IsInt32(csp_v) && word.UnboxInt32(csp_v) == 1)
    p.Check(c.host.csp_blocks.Load(atomic.Acquire) == 2)
}

test "O13 Pillar 3: EvalModule + HostModuleHooks (ESM/TS/JSON/import.meta/import()) + CSP eval rejection" (sys: &System) {
    host := O13AsyncHost(
        reject_events: atomic.Atomic[u32].New(0),
        handle_events: atomic.Atomic[u32].New(0),
        enqueue_events: atomic.Atomic[u32].New(0),
        wake_events: atomic.Atomic[u32].New(0),
        drain_hook_calls: atomic.Atomic[u32].New(0),
        current_ctx: atomic.Atomic[u64].New(0),
        entered_tokens: atomic.Atomic[u64].New(0),
        leave_events: atomic.Atomic[u32].New(0),
        csp_blocks: atomic.Atomic[u32].New(0),
        allow_eval: atomic.Atomic[u32].New(1),
        meta_inits: atomic.Atomic[u32].New(0),
        dyn_imports: atomic.Atomic[u32].New(0),
    )
    Assert(RunO13Async(sys, &host, BodyModulesAndCsp))
}
