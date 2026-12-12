// Comprehensive E2E & regression tests for Octavian Wave 1A:
// 1. `ClusterOptions.velox_schema_lowering` E2E execution (`schema<T>()`, `route.*<Req, Res>`),
//    `CompileTsSchemaToVxsp` / `CompileTsSchemaToVxspBase64`, `"LUMA"` round-trip, default erasure parity,
//    and compile-time rejection of unsupported conditional/unresolved types.
// 2. Real caller `referrer_id` in dynamic `import()` (module top-level, exported async fn,
//    fallback `resolve_module`, script/`eval`/`new Function` -> `0`) AND native JSON module parser
//    (`"__proto__"` own data property without prototype pollution + `SyntaxError` on JS injection payloads).
// 3. Cluster-shared `boot_secret` on seeded worker agents (`new Error("boom").message === "boom"`,
//    `String(new Error("boom")) === "Error: boom"`, AND deterministic `Math.random()` per seed).
// 4. `InstanceGenerator` `OffGenState` HV1 `V7` fix across `async function`, `function*`,
//    `async function*` (with queued `.next()` requests), and suspended `await` across evacuating GC
//    (`w.VerifyHeap() == 0`, `!w.HeapLost()`, AND spawned-agent `cl.AllHv1Ok(&*e) == true` under `StressVerifyHeap`).

import oct_exec.runtime
import oct_heap.halo
import oct_heap.word
import std.atomic
import std.dyn

W1aNewProbe(): O13Probe {
    return O13Probe(
        seen: atomic.Atomic[u32].New(0),
        failed: atomic.Atomic[u32].New(0),
        first_fail: atomic.Atomic[u32].New(0),
        census_blocks: atomic.Atomic[u64].New(0),
    )
}

W1aStrEq(w: mut Inside, a: &Arena, val: word.Value, want: str): bool {
    opt := w.ReadJsString(a, val) else { return false }
    got := opt else { return false }
    return got == want
}

// ===========================================================================
// Deliverable 1: E2E Tests
// ===========================================================================

view struct W1aSchemaCase {
    a: &Arena
    probe: &O13Probe
    lowering: bool
}

W1aSchemaEngineBody(e: mut Engine, sc: &Scope, c: &W1aSchemaCase into sc) {
    _ = sc
    var copts := ClusterOptions.Default()
    copts.velox_schema_lowering = c.lowering
    var cl := e.NewCluster(c.a, copts) else {
        c.probe.Check(false)
        return
    }
    var ctx := c
    _ = cl.Enter(&*e, c.a, none, mut ctx, W1aSchemaInsideBody) else {
        c.probe.Check(false)
    }
    cl.Close(e)
}

W1aSchemaInsideBody(w: mut Inside, ctx: mut &W1aSchemaCase) {
    c := *ctx
    p := c.probe
    p.Check(w.VeloxSchemaLowering() == c.lowering)

    ts_src := """
        interface OrderItem {
            sku: MinLen<2> & MaxLen<32>;
            qty: IntRange<1, 500>;
        }
        interface CreateOrder {
            customerId: Uuid;
            currency: "USD" | "EUR" | "GBP";
            items: OrderItem[] & MinLen<1> & MaxLen<100>;
        }
        interface OrderReceipt {
            orderId: Uuid;
            status: "accepted" | "queued";
        }

        function schema(desc) { return desc; }
        const route = {
            post(path, opts, handler) { return { path, opts, ok: typeof handler === "function" }; },
            get(path, opts, handler) { return { path, opts, ok: typeof handler === "function" }; },
        };

        export const s0 = schema<CreateOrder>();
        export const s1 = schema<CreateOrder>({ strictMeta: 7 });
        export const rPost = route.post<CreateOrder, OrderReceipt>("/orders", { status: 201 }, (x) => x);
        export const rGet = route.get<OrderReceipt>("/orders/:id", { auth: "read" }, () => null);
        export const rBare = route.get<OrderReceipt>("/bare", () => null);
    """

    ns := w.EvalModule("orders.ts", ts_src) else {
        p.Check(false)
        return
    }
    _ = ns

    if !c.lowering {
        // Default (`velox_schema_lowering == false`): type args are erased, so `schema<CreateOrder>()` gets `undefined`!
        _ = w.Eval("check_off.js", "globalThis.__w1a_ok = true;") else {
            p.Check(false)
            return
        }
        // Verify via direct module evaluation expression:
        ts_check := """
            interface Req { id: Uuid; }
            let sawArgs = -1;
            function schema(...a) { sawArgs = a.length; }
            schema<Req>();
            globalThis.__w1a_erased_len = sawArgs;
        """
        _ = w.EvalModule("erased.ts", ts_check) else {
            p.Check(false)
            return
        }
        v := w.Eval("read_off.js", "globalThis.__w1a_erased_len") else {
            p.Check(false)
            return
        }
        p.Check(word.IsInt32(v) && word.UnboxInt32(v) == 0)
        return
    }

    // Lowered (`velox_schema_lowering == true`): verify exact Base64 `"VXSP"` v1 payloads match `CompileTsSchemaToVxspBase64`!
    exp_req_b64 := CompileTsSchemaToVxspBase64(c.a, ts_src, "CreateOrder") else {
        p.Check(false)
        return
    }
    exp_res_b64 := CompileTsSchemaToVxspBase64(c.a, ts_src, "OrderReceipt") else {
        p.Check(false)
        return
    }
    // Also verify `CompileTsSchemaToVxsp` produces valid `"VXSP"` v1 header bytes.
    raw_req := CompileTsSchemaToVxsp(c.a, ts_src, "CreateOrder") else {
        p.Check(false)
        return
    }
    p.Check(raw_req.Len() >= 8 && raw_req[0] == 0x56 && raw_req[1] == 0x58 && raw_req[2] == 0x53 && raw_req[3] == 0x50)

    // Re-evaluate a module capturing lowered objects onto `globalThis` for exact property assertions.
    e2e_src := """
        interface OrderItem {
            sku: MinLen<2> & MaxLen<32>;
            qty: IntRange<1, 500>;
        }
        interface CreateOrder {
            customerId: Uuid;
            currency: "USD" | "EUR" | "GBP";
            items: OrderItem[] & MinLen<1> & MaxLen<100>;
        }
        interface OrderReceipt {
            orderId: Uuid;
            status: "accepted" | "queued";
        }
        function schema(desc) { return desc; }
        const route = {
            post(path, opts, handler) { return { path, opts, hasHandler: typeof handler === "function" }; },
            get(path, opts, handler) { return { path, opts, hasHandler: typeof handler === "function" }; },
        };
        globalThis.__s0 = schema<CreateOrder>();
        globalThis.__s1 = schema<CreateOrder>({ extra: 7 });
        globalThis.__rPost = route.post<CreateOrder, OrderReceipt>("/orders", { status: 201 }, (x) => x);
        globalThis.__rGet = route.get<OrderReceipt>("/orders/:id", { auth: "read" }, () => null);
        globalThis.__rBare = route.get<OrderReceipt>("/bare", () => null);
    """
    _ = w.EvalModule("e2e_orders.ts", e2e_src) else {
        p.Check(false)
        return
    }

    s0_b64 := w.Eval("r1.js", "globalThis.__s0.__vxsp_b64") else {
        p.Check(false)
        return
    }
    s0_name := w.Eval("r2.js", "globalThis.__s0.name") else {
        p.Check(false)
        return
    }
    s1_extra := w.Eval("r3.js", "globalThis.__s1.extra") else {
        p.Check(false)
        return
    }
    s1_b64 := w.Eval("r4.js", "globalThis.__s1.__vxsp_b64") else {
        p.Check(false)
        return
    }
    p.Check(W1aStrEq(w, c.a, s0_b64, exp_req_b64))
    p.Check(W1aStrEq(w, c.a, s0_name, "CreateOrder"))
    p.Check(word.IsInt32(s1_extra) && word.UnboxInt32(s1_extra) == 7)
    p.Check(W1aStrEq(w, c.a, s1_b64, exp_req_b64))

    rp_req := w.Eval("r5.js", "globalThis.__rPost.opts.__req_vxsp_b64") else {
        p.Check(false)
        return
    }
    rp_res := w.Eval("r6.js", "globalThis.__rPost.opts.__res_vxsp_b64") else {
        p.Check(false)
        return
    }
    rp_ok := w.Eval("r7.js", "globalThis.__rPost.path === '/orders' && globalThis.__rPost.opts.status === 201 && globalThis.__rPost.opts.__req_name === 'CreateOrder' && globalThis.__rPost.opts.__res_name === 'OrderReceipt' && globalThis.__rPost.hasHandler") else {
        p.Check(false)
        return
    }
    p.Check(W1aStrEq(w, c.a, rp_req, exp_req_b64))
    p.Check(W1aStrEq(w, c.a, rp_res, exp_res_b64))
    p.Check(rp_ok == word.True)

    rg_res := w.Eval("r8.js", "globalThis.__rGet.opts.__res_vxsp_b64") else {
        p.Check(false)
        return
    }
    rg_ok := w.Eval("r9.js", "globalThis.__rGet.opts.auth === 'read' && globalThis.__rGet.opts.__req_vxsp_b64 === undefined && globalThis.__rGet.opts.__res_name === 'OrderReceipt' && globalThis.__rGet.hasHandler") else {
        p.Check(false)
        return
    }
    p.Check(W1aStrEq(w, c.a, rg_res, exp_res_b64))
    p.Check(rg_ok == word.True)

    rb_res := w.Eval("r10.js", "globalThis.__rBare.opts.__res_vxsp_b64") else {
        p.Check(false)
        return
    }
    rb_ok := w.Eval("r11.js", "globalThis.__rBare.path === '/bare' && globalThis.__rBare.hasHandler") else {
        p.Check(false)
        return
    }
    p.Check(W1aStrEq(w, c.a, rb_res, exp_res_b64))
    p.Check(rb_ok == word.True)

    // Verify `"LUMA"` round-trip via `CompileToLumaWithSchemaLowering(..., true)` executes identically!
    luma_src := """
        interface Ping { id: Uuid; }
        function schema(d) { return d; }
        globalThis.__luma_s = schema<Ping>();
    """
    luma_bytes := CompileToLumaWithSchemaLowering(c.a, "ping.ts", luma_src, true, JsxOptions.Default(), true) else {
        p.Check(false)
        return
    }
    exp_ping_b64 := CompileTsSchemaToVxspBase64(c.a, luma_src, "Ping") else {
        p.Check(false)
        return
    }
    _ = w.LoadLumaModule("ping.ts", luma_bytes) else {
        p.Check(false)
        return
    }
    lp_b64 := w.Eval("r12.js", "globalThis.__luma_s.__vxsp_b64") else {
        p.Check(false)
        return
    }
    lp_name := w.Eval("r13.js", "globalThis.__luma_s.name") else {
        p.Check(false)
        return
    }
    p.Check(W1aStrEq(w, c.a, lp_b64, exp_ping_b64))
    p.Check(W1aStrEq(w, c.a, lp_name, "Ping"))

    // Verify unsupported conditional type fails loudly at compile time inside `EvalModule`!
    var rejected := false
    _ = w.EvalModule("bad_cond.ts", "function schema(d){return d;} const x = schema<string extends number ? boolean : string>();") else {
        rejected = true
    }
    p.Check(rejected)
    _ = w.TakeException()

    // B-3 regression: `schema < x >= 0` MUST evaluate as `(schema < x) >= 0` (`true`) without corrupting `schema`!
    _ = w.EvalModule("cmp_ge.ts", "let schema = 5, x = 10; const r = schema < x >= 0; globalThis.__b3_ok = (r === true && schema === 5);") else {
        p.Check(false)
        return
    }
    b3_ok := w.Eval("chk_b3.js", "globalThis.__b3_ok === true") else {
        p.Check(false)
        return
    }
    p.Check(b3_ok == word.True)
}

test "E2E: Cluster schema<T>() and route.*<Req, Res> lowering, LUMA round-trip, and default erasure" (sys: &System) {
    // 1. Default (`velox_schema_lowering == false`) preserves standard erasure.
    p_off := W1aNewProbe()
    c_off := W1aSchemaCase(a: sys.arena, probe: &p_off, lowering: false)
    Run[&W1aSchemaCase](sys.arena, sys.io, Options.Default(), &c_off, W1aSchemaEngineBody) else {
        Assert(false)
        return
    }
    Assert(p_off.Passed())

    // 2. Enabled (`velox_schema_lowering == true`) lowers exact `"VXSP"` v1 payloads end-to-end.
    p_on := W1aNewProbe()
    c_on := W1aSchemaCase(a: sys.arena, probe: &p_on, lowering: true)
    Run[&W1aSchemaCase](sys.arena, sys.io, Options.Default(), &c_on, W1aSchemaEngineBody) else {
        Assert(false)
        return
    }
    Assert(p_on.Passed())
}

// ===========================================================================
// Deliverable 2: Dynamic `import()` Referrer ID + Native JSON Modules
// ===========================================================================

const W1aModIdAlpha: u32 = 501
const W1aModIdBeta: u32 = 777
const W1aModIdFallback: u32 = 602
const W1aModIdDep: u32 = 901
const W1aModIdJsonProto: u32 = 910
const W1aModIdJsonInject1: u32 = 911
const W1aModIdJsonInject2: u32 = 912
const W1aModIdJsonInject3: u32 = 913

struct W1aModHost {
    dyn_count: atomic.Atomic[u32]
    dyn_refs: [8]atomic.Atomic[u32]
    res_count: atomic.Atomic[u32]
    res_last_ref: atomic.Atomic[u32]
    use_dyn_hook: bool
}

W1aModHost.New(use_dyn_hook: bool): W1aModHost {
    return W1aModHost(
        dyn_count: atomic.Atomic[u32].New(0),
        dyn_refs: [
            atomic.Atomic[u32].New(0xFFFF_FFFF),
            atomic.Atomic[u32].New(0xFFFF_FFFF),
            atomic.Atomic[u32].New(0xFFFF_FFFF),
            atomic.Atomic[u32].New(0xFFFF_FFFF),
            atomic.Atomic[u32].New(0xFFFF_FFFF),
            atomic.Atomic[u32].New(0xFFFF_FFFF),
            atomic.Atomic[u32].New(0xFFFF_FFFF),
            atomic.Atomic[u32].New(0xFFFF_FFFF),
        ],
        res_count: atomic.Atomic[u32].New(0),
        res_last_ref: atomic.Atomic[u32].New(0xFFFF_FFFF),
        use_dyn_hook: use_dyn_hook,
    )
}

W1aHostResolve(
    host: ?dyn.SharedRef,
    ctx: u64,
    env: mut runtime.Env,
    referrer_id: u32,
    spec_word: word.Value,
    attrs_word: word.Value,
    out_id: mut u32,
): HostModuleStatus {
    _ = ctx
    _ = attrs_word
    if h := host {
        st := h.Get[W1aModHost]()
        _ = st.res_count.FetchAdd(1, atomic.AcqRel)
        st.res_last_ref.Store(referrer_id, atomic.Release)
    }
    var sc := env.scratch.Sub() else { return HostModuleStatus.Unsupported }
    defer sc.Free()
    spec := O13ReadWordStr(env, &sc, spec_word) else { return HostModuleStatus.Unsupported }
    if spec == "./dep.js" {
        *out_id = W1aModIdDep
        return HostModuleStatus.Ok
    }
    if spec == "./proto.json" {
        *out_id = W1aModIdJsonProto
        return HostModuleStatus.Ok
    }
    if spec == "./bad_expr.json" {
        *out_id = W1aModIdJsonInject1
        return HostModuleStatus.Ok
    }
    if spec == "./bad_obj.json" {
        *out_id = W1aModIdJsonInject2
        return HostModuleStatus.Ok
    }
    if spec == "./bad_pwn.json" {
        *out_id = W1aModIdJsonInject3
        return HostModuleStatus.Ok
    }
    return HostModuleStatus.Unsupported
}

W1aHostLoad(
    host: ?dyn.SharedRef,
    ctx: u64,
    env: mut runtime.Env,
    module_id: u32,
    out_source: mut List[u8],
    out_kind: mut u8,
): HostModuleStatus {
    _ = host
    _ = ctx
    _ = env
    var src: str = ""
    if module_id == W1aModIdDep {
        src = "export const tag = 'dep-ok';"
        *out_kind = HostModuleKindJs
    } else if module_id == W1aModIdJsonProto {
        src = "{\"__proto__\":{\"polluted\":true},\"ok\":42,\"nested\":{\"arr\":[1,2,3]}}"
        *out_kind = HostModuleKindJson
    } else if module_id == W1aModIdJsonInject1 {
        src = "1 + 1"
        *out_kind = HostModuleKindJson
    } else if module_id == W1aModIdJsonInject2 {
        src = "({ a: 1 })"
        *out_kind = HostModuleKindJson
    } else if module_id == W1aModIdJsonInject3 {
        src = "(globalThis.__json_pwned = true, 42)"
        *out_kind = HostModuleKindJson
    } else {
        return HostModuleStatus.Unsupported
    }
    for b in src.AsBytes() {
        out_source.Push(b) else { return HostModuleStatus.Unsupported }
    }
    return HostModuleStatus.Ok
}

W1aHostImportDynamic(
    host: ?dyn.SharedRef,
    ctx: u64,
    env: mut runtime.Env,
    referrer_id: u32,
    spec_word: word.Value,
    options_word: word.Value,
): word.Value {
    _ = ctx
    _ = options_word
    if h := host {
        st := h.Get[W1aModHost]()
        slot := st.dyn_count.FetchAdd(1, atomic.AcqRel)
        if Cast[int](slot) < 8 {
            st.dyn_refs[Cast[int](slot)].Store(referrer_id, atomic.Release)
        }
    }
    var sc := env.scratch.Sub() else { return word.Exc }
    defer sc.Free()
    spec_s := O13ReadWordStr(env, &sc, spec_word) else { return word.Exc }
    t := runtime.ReserveTop(env, 4) else { return word.Exc }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.PromiseConstructorOf(&*env))
    if runtime.NewPromiseCapability(env, &t, 0, true) != word.Undefined {
        return word.Exc
    }
    ns := runtime.ResolveModuleNamespaceFrom(env, referrer_id, spec_s)
    if ns == word.Term {
        return word.Term
    }
    if ns == word.Exc {
        exc := env.s.agent_cx.pending
        env.s.agent_cx.pending = word.Undefined
        t.Store(mut *env.vs, 3, exc)
        var rargs: [1]word.Value = [t.Load(&*env.vs, 3)]
        _ = runtime.CallFunction(env, t.Load(&*env.vs, 2), word.Undefined, &rargs)
        return t.Load(&*env.vs, 0)
    }
    t.Store(mut *env.vs, 3, ns)
    var args: [1]word.Value = [t.Load(&*env.vs, 3)]
    _ = runtime.CallFunction(env, t.Load(&*env.vs, 1), word.Undefined, &args)
    return t.Load(&*env.vs, 0)
}

view struct W1aModCase {
    a: &Arena
    probe: &O13Probe
    host: &W1aModHost
}

W1aModEngineBody(e: mut Engine, sc: &Scope, c: &W1aModCase into sc) {
    _ = sc
    var cl := e.NewCluster(c.a, ClusterOptions.Default()) else {
        c.probe.Check(false)
        return
    }
    href := dyn.SharedRef.Of(c.host)
    hooks := EnterHooks(
        event_loop: none,
        module_hooks: some(HostModuleHooks(
            host: some(href),
            ctx: 0x14,
            resolve_module: some(W1aHostResolve),
            load_module: some(W1aHostLoad),
            init_import_meta: none,
            import_dynamic: if c.host.use_dyn_hook { some(W1aHostImportDynamic) } else { none },
            ensure_can_compile_strings: none,
        )),
        promise_rejection: none,
        buffer_host: none,
    )
    var ctx := c
    _ = cl.EnterWithHooks(&*e, c.a, none, hooks, mut ctx, W1aModInsideBody) else {
        c.probe.Check(false)
    }
    cl.Close(e)
}

W1aModInsideBody(w: mut Inside, ctx: mut &W1aModCase) {
    c := *ctx
    p := c.probe

    if c.host.use_dyn_hook {
        // 1. Module 501: top-level dynamic import AND exported async function dynamic import -> both MUST pass referrer_id == 501!
        _ = w.EvalModuleWithId("alpha.mjs", """
            const topNs = await import("./dep.js");
            globalThis.__alpha_top = topNs.tag;
            export async function loadLater() {
                const fnNs = await import("./dep.js");
                return fnNs.tag;
            }
            globalThis.__alpha_load = loadLater;
        """, W1aModIdAlpha) else {
            p.Check(false)
            return
        }
        _ = w.MicrotaskCheckpoint() else {
            p.Check(false)
            return
        }

        _ = w.Eval("call_alpha.js", "globalThis.__alpha_load().then(v => { globalThis.__alpha_fn = v; });") else {
            p.Check(false)
            return
        }
        _ = w.MicrotaskCheckpoint() else {
            p.Check(false)
            return
        }

        // 2. Module 777: dynamic import -> MUST pass referrer_id == 777!
        _ = w.EvalModuleWithId("beta.mjs", "const b = await import('./dep.js'); globalThis.__beta = b.tag;", W1aModIdBeta) else {
            p.Check(false)
            return
        }
        _ = w.MicrotaskCheckpoint() else {
            p.Check(false)
            return
        }

        // 3. Non-module classic script, eval(), and new Function() -> ALL MUST pass referrer_id == 0!
        _ = w.Eval("classic.js", """
            import("./dep.js").then(m => { globalThis.__script_ok = m.tag; });
            eval("import('./dep.js')").then(m => { globalThis.__eval_ok = m.tag; });
            (new Function("return import('./dep.js')"))().then(m => { globalThis.__fn_ok = m.tag; });
        """) else {
            p.Check(false)
            return
        }
        _ = w.MicrotaskCheckpoint() else {
            p.Check(false)
            return
        }

        // 3b. B-4 regression: anonymous module (`EvalModule`, `mod_id == 0`) MUST pass `referrer_id == 0` (NOT `cm.root_fn`)!
        _ = w.EvalModule("anon.mjs", "const m = await import('./dep.js'); globalThis.__anon_ok = m.tag;") else {
            p.Check(false)
            return
        }
        _ = w.MicrotaskCheckpoint() else {
            p.Check(false)
            return
        }

        ok_res := w.Eval("chk_refs.js", "globalThis.__alpha_top === 'dep-ok' && globalThis.__alpha_fn === 'dep-ok' && globalThis.__beta === 'dep-ok' && globalThis.__script_ok === 'dep-ok' && globalThis.__eval_ok === 'dep-ok' && globalThis.__fn_ok === 'dep-ok' && globalThis.__anon_ok === 'dep-ok'") else {
            p.Check(false)
            return
        }
        p.Check(ok_res == word.True)
        p.Check(c.host.dyn_count.Load(atomic.Acquire) == 7)
        p.Check(c.host.dyn_refs[0].Load(atomic.Acquire) == W1aModIdAlpha)
        p.Check(c.host.dyn_refs[1].Load(atomic.Acquire) == W1aModIdAlpha)
        p.Check(c.host.dyn_refs[2].Load(atomic.Acquire) == W1aModIdBeta)
        p.Check(c.host.dyn_refs[3].Load(atomic.Acquire) == 0)
        p.Check(c.host.dyn_refs[4].Load(atomic.Acquire) == 0)
        p.Check(c.host.dyn_refs[5].Load(atomic.Acquire) == 0)
        p.Check(c.host.dyn_refs[6].Load(atomic.Acquire) == 0)

        // 4. Native JSON module: own `"__proto__"` data property, ZERO prototype pollution, and SyntaxError on JS injections!
        _ = w.EvalModuleWithId("json_check.mjs", """
            import cfg from "./proto.json" with { type: "json" };
            globalThis.__json_own_proto = Object.prototype.hasOwnProperty.call(cfg, "__proto__");
            globalThis.__json_proto_val = cfg["__proto__"].polluted === true;
            globalThis.__json_clean_proto = Object.getPrototypeOf(cfg) === Object.prototype;
            globalThis.__json_no_pollute = ({}).polluted === undefined;
            globalThis.__json_fields = cfg.ok === 42 && cfg.nested.arr.length === 3 && cfg.nested.arr[2] === 3;
        """, 555) else {
            p.Check(false)
            return
        }
        j_ok := w.Eval("chk_json.js", "globalThis.__json_own_proto && globalThis.__json_proto_val && globalThis.__json_clean_proto && globalThis.__json_no_pollute && globalThis.__json_fields") else {
            p.Check(false)
            return
        }
        p.Check(j_ok == word.True)

        // 5. Reject JS-injection payloads loaded as `HostModuleKindJson` cleanly with SyntaxError and ZERO JS execution!
        _ = w.Eval("bad_json.js", """
            globalThis.__bad_results = [];
            Promise.all([
                import("./bad_expr.json").then(() => "ok", e => e.name),
                import("./bad_obj.json").then(() => "ok", e => e.name),
                import("./bad_pwn.json").then(() => "ok", e => e.name),
            ]).then(r => { globalThis.__bad_results = r; });
        """) else {
            p.Check(false)
            return
        }
        _ = w.MicrotaskCheckpoint() else {
            p.Check(false)
            return
        }
        bad_ok := w.Eval("chk_bad_json.js", "globalThis.__bad_results.length === 3 && globalThis.__bad_results[0] === 'SyntaxError' && globalThis.__bad_results[1] === 'SyntaxError' && globalThis.__bad_results[2] === 'SyntaxError' && globalThis.__json_pwned === undefined") else {
            p.Check(false)
            return
        }
        p.Check(bad_ok == word.True)
        return
    }

    // Fallback path (`import_dynamic == none`): `ResolveModuleNamespaceFrom` MUST forward caller `referrer_id == 602` to `resolve_module`!
    _ = w.EvalModuleWithId("fallback.mjs", "const m = await import('./dep.js'); globalThis.__fb_ok = m.tag;", W1aModIdFallback) else {
        p.Check(false)
        return
    }
    _ = w.MicrotaskCheckpoint() else {
        p.Check(false)
        return
    }
    fb_ok := w.Eval("chk_fb.js", "globalThis.__fb_ok === 'dep-ok'") else {
        p.Check(false)
        return
    }
    p.Check(fb_ok == word.True)
    p.Check(c.host.res_count.Load(atomic.Acquire) >= 1)
    p.Check(c.host.res_last_ref.Load(atomic.Acquire) == W1aModIdFallback)
}

test "E2E: real caller referrer_id in dynamic import() and native JSON module parser" (sys: &System) {
    // 1. With `import_dynamic` hook + native JSON module security tests.
    p1 := W1aNewProbe()
    h1 := W1aModHost.New(true)
    c1 := W1aModCase(a: sys.arena, probe: &p1, host: &h1)
    Run[&W1aModCase](sys.arena, sys.io, Options.Default(), &c1, W1aModEngineBody) else {
        Assert(false)
        return
    }
    Assert(p1.Passed())

    // 2. Without `import_dynamic` hook (`resolve_module` fallback receives real `referrer_id`).
    p2 := W1aNewProbe()
    h2 := W1aModHost.New(false)
    c2 := W1aModCase(a: sys.arena, probe: &p2, host: &h2)
    Run[&W1aModCase](sys.arena, sys.io, Options.Default(), &c2, W1aModEngineBody) else {
        Assert(false)
        return
    }
    Assert(p2.Passed())
}

// ===========================================================================
// Deliverable 3: Cluster-Shared `boot_secret` on Seeded Worker Agents
// ===========================================================================

const W1aSeedAlpha: u64 = 12345
const W1aSeedBeta: u64 = 99999

view struct W1aSeededCase {
    a: &Arena
    probe: &O13Probe
}

W1aSeededEngineBody(e: mut Engine, sc: &Scope, c: &W1aSeededCase into sc) {
    _ = sc
    var cl := e.NewCluster(c.a, ClusterOptions.Default()) else {
        c.probe.Check(false)
        return
    }
    defer cl.Close(e)

    err_script := """
        const e1 = new Error("boom");
        const e2 = new TypeError("bad");
        let caughtOk = false;
        try { null.prop; } catch (ex) { caughtOk = typeof ex.message === "string" && ex.message.length > 0; }
        (e1.message === "boom" && String(e1) === "Error: boom" && e2.message === "bad" && caughtOk) ? 1 : 0
    """
    var opts1 := AgentSpawnOptions.Default()
    opts1.seed = some(W1aSeedAlpha)
    opts1.verify_hv1 = true
    ag_err := cl.SpawnEval(&*e, opts1, err_script) else {
        c.probe.Check(false)
        return
    }
    defer ag_err.Close()
    var no_ex: ?AgentExitEntry = none
    ex_err := ag_err.Wait(&*e, e.Io()) else { no_ex }
    if entry := ex_err {
        c.probe.Check(OptI32Eq(DecodeIntWord(entry.result_word), 1))
    } else {
        c.probe.Check(false)
    }

    // Verify deterministic `Math.random()` across two agents with identical seed, and distinct output for a different seed.
    rng_script := "Math.floor((Math.random() + Math.random() * 0.5) * 1000000)"
    var opts_r1 := AgentSpawnOptions.Default()
    opts_r1.seed = some(W1aSeedAlpha)
    var opts_r2 := AgentSpawnOptions.Default()
    opts_r2.seed = some(W1aSeedAlpha)
    var opts_r3 := AgentSpawnOptions.Default()
    opts_r3.seed = some(W1aSeedBeta)

    ag_r1 := cl.SpawnEval(&*e, opts_r1, rng_script) else {
        c.probe.Check(false)
        return
    }
    defer ag_r1.Close()
    ag_r2 := cl.SpawnEval(&*e, opts_r2, rng_script) else {
        c.probe.Check(false)
        return
    }
    defer ag_r2.Close()
    ag_r3 := cl.SpawnEval(&*e, opts_r3, rng_script) else {
        c.probe.Check(false)
        return
    }
    defer ag_r3.Close()

    ex1 := ag_r1.Wait(&*e, e.Io()) else { no_ex }
    ex2 := ag_r2.Wait(&*e, e.Io()) else { no_ex }
    ex3 := ag_r3.Wait(&*e, e.Io()) else { no_ex }
    if e1 := ex1 {
        if e2 := ex2 {
            if e3 := ex3 {
                v1 := DecodeIntWord(e1.result_word)
                v2 := DecodeIntWord(e2.result_word)
                v3 := DecodeIntWord(e3.result_word)
                c.probe.Check(v1.IsSome() && v2.IsSome() && v3.IsSome())
                if n1 := v1 {
                    if n2 := v2 {
                        if n3 := v3 {
                            c.probe.Check(n1 == n2)
                            c.probe.Check(n1 != n3)
                        }
                    }
                }
            } else { c.probe.Check(false) }
        } else { c.probe.Check(false) }
    } else { c.probe.Check(false) }

    c.probe.Check(cl.AllHv1Ok(&*e))
}

test "E2E: seeded worker agents share boot_secret (Error.message intact) while keeping deterministic PRNG" (sys: &System) {
    p := W1aNewProbe()
    c := W1aSeededCase(a: sys.arena, probe: &p)
    RunWithHeap[&W1aSeededCase](sys.arena, sys.heap, sys.io, GcOptions(0), &c, W1aSeededEngineBody) else {
        Assert(false)
        return
    }
    Assert(p.Passed())
}

// ===========================================================================
// Deliverable 4: `InstanceGenerator` `OffGenState` HV1 `V7` Fix
// ===========================================================================

view struct W1aGenHv1Case {
    a: &Arena
    probe: &O13Probe
}

W1aGenHv1EngineBody(e: mut Engine, sc: &Scope, c: &W1aGenHv1Case into sc) {
    _ = sc
    var cl := e.NewCluster(c.a, ClusterOptions.Default()) else {
        c.probe.Check(false)
        return
    }
    defer cl.Close(e)

    // 1. Direct `Cluster.Enter` with `StressVerifyHeap | StressEvacuateAll` across async, sync generator,
    //    suspended await across full GC, and async generator with multiple queued `.next()` requests.
    var ctx := c
    _ = cl.Enter(&*e, c.a, none, mut ctx, W1aGenHv1InsideBody) else {
        c.probe.Check(false)
    }

    // 2. Spawned agent executing async function, generator, and async generator under `verify_hv1 = true`,
    //    verifying `cl.AllHv1Ok(&*e) == true`!
    spawn_script := """
        async function foo() { return 42; }
        function* g() { yield { k: "a" }; yield 7; }
        async function* ag() { yield await Promise.resolve(10); yield 20; }
        const gi = g();
        const r1 = gi.next().value.k;
        const r2 = gi.next().value;
        const agi = ag();
        const p1 = agi.next();
        const p2 = agi.next();
        globalThis.__done = 0;
        Promise.all([foo(), p1, p2]).then(([f, a, b]) => {
            globalThis.__done = (f === 42 && r1 === "a" && r2 === 7 && a.value === 10 && b.value === 20) ? 1 : 0;
        });
        1
    """
    var sopts := AgentSpawnOptions.Default()
    sopts.verify_hv1 = true
    ag_gen := cl.SpawnEval(&*e, sopts, spawn_script) else {
        c.probe.Check(false)
        return
    }
    defer ag_gen.Close()
    var no_ex: ?AgentExitEntry = none
    ex_gen := ag_gen.Wait(&*e, e.Io()) else { no_ex }
    if entry := ex_gen {
        c.probe.Check(OptI32Eq(DecodeIntWord(entry.result_word), 1))
    } else {
        c.probe.Check(false)
    }
    c.probe.Check(cl.AllHv1Ok(&*e))
}

W1aGenHv1InsideBody(w: mut Inside, ctx: mut &W1aGenHv1Case) {
    p := (*ctx).probe

    // 1. `async function foo() { return 42; }; await foo()` (exact reproducer from )
    _ = w.EvalModule("async_repro.mjs", """
        async function foo() { return 42; }
        globalThis.__foo_res = await foo();
    """) else {
        p.Check(false)
        return
    }
    _ = w.MicrotaskCheckpoint() else {
        p.Check(false)
        return
    }
    p.Check((w.VerifyHeap() else { 99 }) == 0)
    p.Check(!w.HeapLost())

    // 2. Sync generator suspended mid-yield + async function suspended at `await` + async generator
    //    with 2 concurrently queued `.next()` requests -> force evacuating GC while suspended!
    _ = w.Eval("gen_suspend.js", """
        let wake;
        const gate = new Promise(r => { wake = r; });
        async function waitAndAdd(x) {
            const y = await gate;
            return x + y;
        }
        function* stepper() {
            const obj = { tag: "alive-" + 1 };
            yield obj.tag;
            yield obj.tag + "-end";
        }
        async function* asyncGen() {
            const first = await gate;
            yield first * 2;
            yield first * 3;
        }
        globalThis.__wake = wake;
        globalThis.__waitP = waitAndAdd(10);
        globalThis.__step = stepper();
        globalThis.__s1 = globalThis.__step.next().value;
        globalThis.__ag = asyncGen();
        globalThis.__agP1 = globalThis.__ag.next();
        globalThis.__agP2 = globalThis.__ag.next();
    """) else {
        p.Check(false)
        return
    }
    // Force full evacuating GC while generator, async function, AND async generator queue are ALL live & suspended!
    w.RequestFullCollection()
    _ = w.Eval("churn_gc.js", "let tmp = ''; for (let i = 0; i < 600; i++) { tmp = 'alloc_' + i; } tmp.length") else {
        p.Check(false)
        return
    }
    p.Check((w.VerifyHeap() else { 99 }) == 0)
    p.Check(!w.HeapLost())

    // Resume all suspended generators/async functions and verify exact values + clean HV1!
    _ = w.Eval("gen_resume.js", """
        globalThis.__s2 = globalThis.__step.next().value;
        globalThis.__wake(32);
        Promise.all([globalThis.__waitP, globalThis.__agP1, globalThis.__agP2]).then(([wVal, r1, r2]) => {
            globalThis.__all_ok = (
                globalThis.__foo_res === 42 &&
                globalThis.__s1 === "alive-1" &&
                globalThis.__s2 === "alive-1-end" &&
                wVal === 42 &&
                r1.value === 64 &&
                r2.value === 96
            );
        });
    """) else {
        p.Check(false)
        return
    }
    _ = w.MicrotaskCheckpoint() else {
        p.Check(false)
        return
    }
    w.RequestFullCollection()
    _ = w.Eval("churn_gc2.js", "let z = ''; for (let i = 0; i < 400; i++) { z = 'post_' + i; } z.length") else {
        p.Check(false)
        return
    }
    ok_v := w.Eval("chk_gen.js", "globalThis.__all_ok === true") else {
        p.Check(false)
        return
    }
    p.Check(ok_v == word.True)

    // 3. B-5 E2E: drain 80 sequential `.next()` calls on an `async function*` under evacuating GC,
    //    exercising queue compaction and verifying zero HV1 faults.
    _ = w.Eval("ag_drain.js", """
        async function* counter(n) {
            for (let i = 0; i < n; i++) {
                yield await Promise.resolve(i);
            }
        }
        (async () => {
            let sum = 0;
            const it = counter(80);
            for (let i = 0; i < 80; i++) {
                const r = await it.next();
                if (r.done) { globalThis.__drain_sum = -1; return; }
                sum += r.value;
            }
            const end = await it.next();
            globalThis.__drain_sum = end.done ? sum : -2;
        })();
    """) else {
        p.Check(false)
        return
    }
    _ = w.MicrotaskCheckpoint() else {
        p.Check(false)
        return
    }
    drain_v := w.Eval("chk_drain.js", "globalThis.__drain_sum === 3160") else {
        p.Check(false)
        return
    }
    p.Check(drain_v == word.True)
    p.Check((w.VerifyHeap() else { 99 }) == 0)
    p.Check(!w.HeapLost())
}

test "E2E: async function, generator, and async generator pass VerifyHeap==0 and AllHv1Ok under evacuating GC" (sys: &System) {
    p := W1aNewProbe()
    c := W1aGenHv1Case(a: sys.arena, probe: &p)
    RunWithHeap[&W1aGenHv1Case](sys.arena, sys.heap, sys.io, GcOptions(halo.StressEvacuateAll), &c, W1aGenHv1EngineBody) else {
        Assert(false)
        return
    }
    Assert(p.Passed())
}
