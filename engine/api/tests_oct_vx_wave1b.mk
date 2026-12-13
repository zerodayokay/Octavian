// Comprehensive End-to-End tests for Octavian Wave 1B.1:
// 1. Offline public `octavian` API: `CompileToLumaWithSchemaLowering` -> `ExtractLumaTypeSummary` ->
//    `TypeSummaryIndex` -> `CompileToLumaWithTypeIndex` & `CompileTsSchemaToVxspWithIndex` -> `LoadLumaModule`.
// 2. Live `HostModuleHooks` ESM evaluation (`ClusterOptions.velox_schema_lowering: true`) with ZERO
//    pre-built index across a 4-file TypeScript + barrel + generic + namespace + mixed value/type +
//    precompiled `"LUMA"` module graph, plus adversarial live cycle/missing-symbol/missing-module rejections.

import oct_exec.runtime
import oct_heap.word
import std.atomic
import std.dyn
import std.simd

const W1bModRoute: u32 = 100
const W1bModBarrel: u32 = 101
const W1bModOrder: u32 = 102
const W1bModMoney: u32 = 103
const W1bModPage: u32 = 104
const W1bModPrecompiled: u32 = 105
const W1bModDynamic: u32 = 106
const W1bModCycleA: u32 = 201
const W1bModCycleB: u32 = 202

const W1bMoneySrc: str = """
    export interface Money {
        cents: IntRange<1, 1000000>;
        label?: MinLen<1> & MaxLen<16>;
    }
    export function formatCents(n: number): string {
        return "$" + String(n);
    }
"""

const W1bOrderSrc: str = """
    import type { Money } from "./money.ts";
    type Currency = "USD" | "EUR" | "GBP";
    type PrivateUnused = { hidden: number };

    export interface OrderItem {
        sku: MinLen<2> & MaxLen<32>;
        qty: IntRange<1, 500>;
    }
    export interface CreateOrder {
        customerId: Uuid;
        currency: Currency;
        total: Money;
        couponCode?: MinLen<3> & MaxLen<12>;
        items: OrderItem[] & MinLen<1> & MaxLen<100>;
    }
    export interface OrderReceipt {
        orderId: Uuid;
        status: "accepted" | "queued";
        createdAt: IsoDate;
    }
"""

const W1bBarrelSrc: str = """
    export type { OrderReceipt } from "./order.ts";
    export type * from "./order.ts";
"""

const W1bPageSrc: str = """
    export type Page<T> = {
        items: T[];
        total: Int;
    };
"""

const W1bPrecompiledDtoSrc: str = """
    export interface PrecompiledDto {
        traceId: Uuid;
        retries: IntRange<0, 5>;
    }
"""

const W1bInlineEquivSrc: str = """
    interface Money {
        cents: IntRange<1, 1000000>;
        label?: MinLen<1> & MaxLen<16>;
    }
    type Currency = "USD" | "EUR" | "GBP";
    interface OrderItem {
        sku: MinLen<2> & MaxLen<32>;
        qty: IntRange<1, 500>;
    }
    interface CreateOrder {
        customerId: Uuid;
        currency: Currency;
        total: Money;
        couponCode?: MinLen<3> & MaxLen<12>;
        items: OrderItem[] & MinLen<1> & MaxLen<100>;
    }
    interface OrderReceipt {
        orderId: Uuid;
        status: "accepted" | "queued";
        createdAt: IsoDate;
    }
    type Page<T> = {
        items: T[];
        total: Int;
    };
    interface PrecompiledDto {
        traceId: Uuid;
        retries: IntRange<0, 5>;
    }
"""

const W1bLiveRouteSrc: str = """
    import type { CreateOrder, OrderReceipt } from "../dto/index.ts";
    import type { Page } from "../dto/page.ts";
    import type * as Dto from "../dto/order.ts";
    import { type Money, formatCents } from "../dto/money.ts";
    import type { PrecompiledDto } from "../dto/precompiled.luma";

    function schema(desc) { return desc; }
    const route = {
        post(path, opts, handler) {
            return { path, opts, hasHandler: typeof handler === "function" };
        },
    };

    export const sOrder = schema<CreateOrder>();
    export const sNsOrder = schema<Dto.CreateOrder>();
    export const sPage = schema<Page<CreateOrder>>();
    export const sMoney = schema<Money>();
    export const sPre = schema<PrecompiledDto>();
    export const rPost = route.post<CreateOrder, OrderReceipt>("/orders", { status: 201 }, (x) => x);
    export const formatted = formatCents(42);
    globalThis.__w1b_live = { sOrder, sNsOrder, sPage, sMoney, sPre, rPost, formatted };
"""

struct W1bHostState {
    order_loads: atomic.Atomic[u32]
    cycle_a_loads: atomic.Atomic[u32]
    cycle_b_loads: atomic.Atomic[u32]
    dyn_version: atomic.Atomic[u32]
    precompiled_luma: []u8
}

W1bResolve(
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
    _ = attrs_word
    var sc := env.scratch.Sub() else { return HostModuleStatus.Unsupported }
    defer sc.Free()
    spec := O13ReadWordStr(env, &sc, spec_word) else { return HostModuleStatus.Unsupported }

    if spec == "./routes/orders.ts" {
        *out_id = W1bModRoute
        return HostModuleStatus.Ok
    }
    if spec == "../dto/index.ts" {
        *out_id = W1bModBarrel
        return HostModuleStatus.Ok
    }
    if spec == "../dto/order.ts" || (referrer_id == W1bModBarrel && spec == "./order.ts") {
        *out_id = W1bModOrder
        return HostModuleStatus.Ok
    }
    if spec == "../dto/money.ts" || (referrer_id == W1bModOrder && spec == "./money.ts") {
        *out_id = W1bModMoney
        return HostModuleStatus.Ok
    }
    if spec == "../dto/page.ts" {
        *out_id = W1bModPage
        return HostModuleStatus.Ok
    }
    if spec == "../dto/precompiled.luma" {
        *out_id = W1bModPrecompiled
        return HostModuleStatus.Ok
    }
    if spec == "../dto/dynamic.ts" {
        *out_id = W1bModDynamic
        return HostModuleStatus.Ok
    }
    if spec == "./cycle_a.ts" {
        *out_id = W1bModCycleA
        return HostModuleStatus.Ok
    }
    if spec == "./cycle_b.ts" {
        *out_id = W1bModCycleB
        return HostModuleStatus.Ok
    }
    return HostModuleStatus.Unsupported
}

W1bLoad(
    host: ?dyn.SharedRef,
    ctx: u64,
    env: mut runtime.Env,
    module_id: u32,
    payload: mut HostModuleSource,
): HostModuleStatus {
    _ = ctx
    _ = env
    if module_id == W1bModPrecompiled {
        h := host else { return HostModuleStatus.Unsupported }
        st := h.Get[W1bHostState]()
        payload.kind = HostModuleKind.Luma
        for b in st.precompiled_luma {
            payload.bytes.Push(b) else { return HostModuleStatus.Unsupported }
        }
        return HostModuleStatus.Ok
    }
    var src: str = ""
    if module_id == W1bModRoute {
        src = W1bLiveRouteSrc
        payload.kind = HostModuleKind.Ts
    } else if module_id == W1bModBarrel {
        src = W1bBarrelSrc
        payload.kind = HostModuleKind.Ts
    } else if module_id == W1bModOrder {
        if h := host {
            st := h.Get[W1bHostState]()
            _ = st.order_loads.FetchAdd(1, atomic.AcqRel)
        }
        src = W1bOrderSrc
        payload.kind = HostModuleKind.Ts
    } else if module_id == W1bModMoney {
        src = W1bMoneySrc
        payload.kind = HostModuleKind.Ts
    } else if module_id == W1bModPage {
        src = W1bPageSrc
        payload.kind = HostModuleKind.Ts
    } else if module_id == W1bModDynamic {
        var ver: u32 = 1
        if h := host {
            st := h.Get[W1bHostState]()
            ver = st.dyn_version.Load(atomic.Acquire)
        }
        src = if ver == 2 {
            "export interface DynDto { ver: \"v2\"; label: Uuid; }"
        } else {
            "export interface DynDto { ver: \"v1\"; count: Int; }"
        }
        payload.kind = HostModuleKind.Ts
    } else if module_id == W1bModCycleA {
        if h := host {
            st := h.Get[W1bHostState]()
            _ = st.cycle_a_loads.FetchAdd(1, atomic.AcqRel)
        }
        src = "import type { B } from \"./cycle_b.ts\"; export interface A { b: B; }"
        payload.kind = HostModuleKind.Ts
    } else if module_id == W1bModCycleB {
        if h := host {
            st := h.Get[W1bHostState]()
            _ = st.cycle_b_loads.FetchAdd(1, atomic.AcqRel)
        }
        src = "import type { A } from \"./cycle_a.ts\"; export interface B { a: A; }"
        payload.kind = HostModuleKind.Ts
    } else {
        return HostModuleStatus.Unsupported
    }
    for b in src.AsBytes() {
        payload.bytes.Push(b) else { return HostModuleStatus.Unsupported }
    }
    return HostModuleStatus.Ok
}

view struct W1bCase {
    a: &Arena
    probe: &O13Probe
    host: &W1bHostState
}

W1bEngineBody(e: mut Engine, sc: &Scope, c: &W1bCase into sc) {
    _ = sc
    var copts := ClusterOptions.Default()
    copts.velox_schema_lowering = true
    var cl := e.NewCluster(c.a, copts) else {
        c.probe.Check(false)
        return
    }
    href := dyn.SharedRef.Of(c.host)
    hooks := EnterHooks(
        event_loop: none,
        module_hooks: some(HostModuleHooks(
            host: some(href),
            ctx: 0x1B,
            resolve_module: some(W1bResolve),
            load_module: some(W1bLoad),
            init_import_meta: none,
            import_dynamic: none,
            ensure_can_compile_strings: none,
        )),
        promise_rejection: none,
        buffer_host: none,
    )
    var ctx := c
    _ = cl.EnterWithHooks(&*e, c.a, none, hooks, mut ctx, W1bInsideBody) else {
        c.probe.Check(false)
    }
    cl.Close(e)
}

W1bInsideBody(w: mut Inside, ctx: mut &W1bCase) {
    c := *ctx
    p := c.probe

    exp_order_b64 := CompileTsSchemaToVxspBase64(c.a, W1bInlineEquivSrc, "CreateOrder") else {
        p.Check(false)
        return
    }
    exp_rcpt_b64 := CompileTsSchemaToVxspBase64(c.a, W1bInlineEquivSrc, "OrderReceipt") else {
        p.Check(false)
        return
    }
    exp_page_b64 := CompileTsSchemaToVxspBase64(c.a, W1bInlineEquivSrc, "Page<CreateOrder>") else {
        p.Check(false)
        return
    }
    exp_money_b64 := CompileTsSchemaToVxspBase64(c.a, W1bInlineEquivSrc, "Money") else {
        p.Check(false)
        return
    }
    exp_pre_b64 := CompileTsSchemaToVxspBase64(c.a, W1bInlineEquivSrc, "PrecompiledDto") else {
        p.Check(false)
        return
    }

    // 1. Live `ImportModule("./routes/orders.ts")` (`CompileAndEvalModuleWithId` path) with ZERO pre-built index!
    _ = w.ImportModule("./routes/orders.ts") else {
        p.Check(false)
        return
    }
    // Memoization check: `dto/order.ts` was referenced via `sOrder`, `sNsOrder`, `sPage`, AND `rPost`,
    // yet `load_module` MUST only have been invoked ONCE during the parse session!
    p.Check(c.host.order_loads.Load(atomic.Acquire) == 1)

    v_order := w.Eval("c1.js", "globalThis.__w1b_live.sOrder.__vxsp_b64") else {
        p.Check(false)
        return
    }
    v_ns := w.Eval("c2.js", "globalThis.__w1b_live.sNsOrder.__vxsp_b64") else {
        p.Check(false)
        return
    }
    v_page := w.Eval("c3.js", "globalThis.__w1b_live.sPage.__vxsp_b64") else {
        p.Check(false)
        return
    }
    v_money := w.Eval("c4.js", "globalThis.__w1b_live.sMoney.__vxsp_b64") else {
        p.Check(false)
        return
    }
    v_pre := w.Eval("c5.js", "globalThis.__w1b_live.sPre.__vxsp_b64") else {
        p.Check(false)
        return
    }
    v_req := w.Eval("c6.js", "globalThis.__w1b_live.rPost.opts.__req_vxsp_b64") else {
        p.Check(false)
        return
    }
    v_res := w.Eval("c7.js", "globalThis.__w1b_live.rPost.opts.__res_vxsp_b64") else {
        p.Check(false)
        return
    }
    v_fmt := w.Eval("c8.js", "globalThis.__w1b_live.formatted") else {
        p.Check(false)
        return
    }
    v_meta := w.Eval("c9.js", "globalThis.__w1b_live.sOrder.name === 'CreateOrder' && globalThis.__w1b_live.sNsOrder.name === 'CreateOrder' && globalThis.__w1b_live.rPost.opts.status === 201 && globalThis.__w1b_live.rPost.hasHandler") else {
        p.Check(false)
        return
    }

    p.Check(W1aStrEq(w, c.a, v_order, exp_order_b64))
    p.Check(W1aStrEq(w, c.a, v_ns, exp_order_b64))
    p.Check(W1aStrEq(w, c.a, v_page, exp_page_b64))
    p.Check(W1aStrEq(w, c.a, v_money, exp_money_b64))
    p.Check(W1aStrEq(w, c.a, v_pre, exp_pre_b64))
    p.Check(W1aStrEq(w, c.a, v_req, exp_order_b64))
    p.Check(W1aStrEq(w, c.a, v_res, exp_rcpt_b64))
    p.Check(W1aStrEq(w, c.a, v_fmt, "$42"))
    p.Check(v_meta == word.True)

    // 2. Direct `EvalModule` (`ModuleEvaluation` path) also resolves live cross-file `import type`!
    eval_src := """
        import type { CreateOrder } from "../dto/index.ts";
        function schema(d) { return d; }
        globalThis.__w1b_eval_b64 = schema<CreateOrder>().__vxsp_b64;
    """
    _ = w.EvalModule("routes/direct.ts", eval_src, W1bModRoute) else {
        p.Check(false)
        return
    }
    v_ev := w.Eval("c10.js", "globalThis.__w1b_eval_b64") else {
        p.Check(false)
        return
    }
    p.Check(W1aStrEq(w, c.a, v_ev, exp_order_b64))

    // 2b. B-2: Anonymous root `w.EvalModule` (`mod_id == 0`) MUST ALSO resolve live cross-file `import type`!
    anon_src := """
        import type { CreateOrder } from "../dto/index.ts";
        function schema(d) { return d; }
        globalThis.__w1b_anon_b64 = schema<CreateOrder>().__vxsp_b64;
    """
    _ = w.EvalModule("routes/anon.ts", anon_src, 0) else {
        p.Check(false)
        return
    }
    v_anon := w.Eval("c10b.js", "globalThis.__w1b_anon_b64") else {
        p.Check(false)
        return
    }
    p.Check(W1aStrEq(w, c.a, v_anon, exp_order_b64))

    // 2c. B-3: `ScriptEvaluationWithCache` under live `HostModuleHooks` MUST NOT serve stale cached schemas
    //     when an imported DTO changes between evaluations on the same `BytecodeCache`!
    dyn_v1_b64 := CompileTsSchemaToVxspBase64(c.a, "interface DynDto { ver: \"v1\"; count: Int; }", "DynDto") else {
        p.Check(false)
        return
    }
    dyn_v2_b64 := CompileTsSchemaToVxspBase64(c.a, "interface DynDto { ver: \"v2\"; label: Uuid; }", "DynDto") else {
        p.Check(false)
        return
    }
    dyn_route_src := """
        import type { DynDto } from "../dto/dynamic.ts";
        function schema(d) { return d; }
        globalThis.__w1b_dyn_b64 = schema<DynDto>().__vxsp_b64;
    """
    var live_store := runtime.MemoryBytecodeCache.New(w.a)
    live_build := runtime.DefaultCacheBuildId()
    c.host.dyn_version.Store(1, atomic.Release)
    _ = runtime.ScriptEvaluationWithCache(mut w.env, &w.code, w.a, "routes/live_cache.mts", dyn_route_src, mut live_store, &live_build) else {
        p.Check(false)
        return
    }
    v_dyn1 := w.Eval("c10c.js", "globalThis.__w1b_dyn_b64") else {
        p.Check(false)
        return
    }
    p.Check(W1aStrEq(w, c.a, v_dyn1, dyn_v1_b64))

    c.host.dyn_version.Store(2, atomic.Release)
    _ = runtime.ScriptEvaluationWithCache(mut w.env, &w.code, w.a, "routes/live_cache.mts", dyn_route_src, mut live_store, &live_build) else {
        p.Check(false)
        return
    }
    v_dyn2 := w.Eval("c10d.js", "globalThis.__w1b_dyn_b64") else {
        p.Check(false)
        return
    }
    p.Check(W1aStrEq(w, c.a, v_dyn2, dyn_v2_b64))
    p.Check(live_store.hits == 0 && live_store.stores == 0)

    // 3. Offline public `octavian` `"LUMA"` round-trip:
    //    Compile DTOs -> `ExtractLumaTypeSummary` -> `TypeSummaryIndex` -> `CompileToLumaWithTypeIndex` -> `LoadLumaModule`!
    jsx := JsxOptions.Default()
    luma_money := CompileToLumaWithSchemaLowering(c.a, "dto/money.ts", W1bMoneySrc, true, jsx, true) else {
        p.Check(false)
        return
    }
    luma_order := CompileToLumaWithSchemaLowering(c.a, "dto/order.ts", W1bOrderSrc, true, jsx, true) else {
        p.Check(false)
        return
    }
    luma_barrel := CompileToLumaWithSchemaLowering(c.a, "dto/index.ts", W1bBarrelSrc, true, jsx, true) else {
        p.Check(false)
        return
    }

    vxts_money_opt := ExtractLumaTypeSummary(luma_money) else {
        p.Check(false)
        return
    }
    vxts_money := vxts_money_opt else {
        p.Check(false)
        return
    }
    vxts_order_opt := ExtractLumaTypeSummary(luma_order) else {
        p.Check(false)
        return
    }
    vxts_order := vxts_order_opt else {
        p.Check(false)
        return
    }
    vxts_barrel_opt := ExtractLumaTypeSummary(luma_barrel) else {
        p.Check(false)
        return
    }
    vxts_barrel := vxts_barrel_opt else {
        p.Check(false)
        return
    }

    var idx := TypeSummaryIndex.New(c.a)
    idx.AddVxts("dto/money.ts", vxts_money) else {
        p.Check(false)
        return
    }
    idx.AddVxts("dto/order.ts", vxts_order) else {
        p.Check(false)
        return
    }
    idx.AddVxts("dto/index.ts", vxts_barrel) else {
        p.Check(false)
        return
    }

    // Verify `CompileTsSchemaToVxspWithIndex` matches inline `CompileTsSchemaToVxsp` byte-for-byte!
    off_route := """
        import type { CreateOrder, OrderReceipt } from "../dto/index.ts";
        function schema(d) { return d; }
        globalThis.__w1b_off_order = schema<CreateOrder>().__vxsp_b64;
        globalThis.__w1b_off_rcpt = schema<OrderReceipt>().__vxsp_b64;
    """
    raw_inline := CompileTsSchemaToVxsp(c.a, W1bInlineEquivSrc, "CreateOrder") else {
        p.Check(false)
        return
    }
    raw_indexed := CompileTsSchemaToVxspWithIndex(c.a, "routes/off.ts", off_route, "CreateOrder", &idx) else {
        p.Check(false)
        return
    }
    p.Check(simd.Equal(raw_inline, raw_indexed))

    luma_off_route := CompileToLumaWithTypeIndex(c.a, "routes/off.ts", off_route, true, jsx, &idx) else {
        p.Check(false)
        return
    }
    _ = w.LoadLumaModule(luma_off_route, 0) else {
        p.Check(false)
        return
    }
    v_off_ord := w.Eval("c11.js", "globalThis.__w1b_off_order") else {
        p.Check(false)
        return
    }
    v_off_rcpt := w.Eval("c12.js", "globalThis.__w1b_off_rcpt") else {
        p.Check(false)
        return
    }
    p.Check(W1aStrEq(w, c.a, v_off_ord, exp_order_b64))
    p.Check(W1aStrEq(w, c.a, v_off_rcpt, exp_rcpt_b64))

    // 4. Adversarial live failures: cross-file cycle, missing export, missing module -> all fail cleanly with JS exception!
    var cyc_rej := false
    _ = w.EvalModule("bad_cyc.ts", "import type { A } from './cycle_a.ts'; function schema(d){return d;} schema<A>();", 0) else {
        cyc_rej = true
    }
    p.Check(cyc_rej)
    // B-2: Prove the live cycle test genuinely loaded BOTH `cycle_a.ts` and `cycle_b.ts` rather than failing on root `mod_id == 0`!
    p.Check(c.host.cycle_a_loads.Load(atomic.Acquire) >= 1)
    p.Check(c.host.cycle_b_loads.Load(atomic.Acquire) >= 1)
    _ = w.TakeException()

    var miss_sym_rej := false
    _ = w.EvalModule("bad_sym.ts", "import type { Ghost } from '../dto/order.ts'; function schema(d){return d;} schema<Ghost>();", 0) else {
        miss_sym_rej = true
    }
    p.Check(miss_sym_rej)
    _ = w.TakeException()

    var miss_mod_rej := false
    _ = w.EvalModule("bad_mod.ts", "import type { Ghost } from '../dto/missing.ts'; function schema(d){return d;} schema<Ghost>();", 0) else {
        miss_mod_rej = true
    }
    p.Check(miss_mod_rej)
    _ = w.TakeException()

    // Agent remains healthy after rejected parses!
    ok_after := w.Eval("after.js", "1 + 2") else {
        p.Check(false)
        return
    }
    p.Check(word.IsInt32(ok_after) && word.UnboxInt32(ok_after) == 3)
}

test "E2E: live HostModuleHooks cross-file schema<T>(), precompiled LUMA VXTS, and offline TypeSummaryIndex" (sys: &System) {
    a := sys.arena
    pre_luma := CompileToLumaWithSchemaLowering(a, "dto/precompiled.ts", W1bPrecompiledDtoSrc, true, JsxOptions.Default(), true).Must()
    Assert(ExtractLumaTypeSummary(pre_luma).Must().IsSome())

    p := W1aNewProbe()
    host := W1bHostState(
        order_loads: atomic.Atomic[u32].New(0),
        cycle_a_loads: atomic.Atomic[u32].New(0),
        cycle_b_loads: atomic.Atomic[u32].New(0),
        dyn_version: atomic.Atomic[u32].New(1),
        precompiled_luma: pre_luma,
    )
    c := W1bCase(a: a, probe: &p, host: &host)
    Run[&W1bCase](a, sys.io, Options.Default(), &c, W1bEngineBody) else {
        Assert(false)
        return
    }
    Assert(p.Passed())
}
