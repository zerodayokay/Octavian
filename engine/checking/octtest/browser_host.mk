// Why: browser-embedding hooks and DOM-style primitives need integrated end-to-end verification under moving GC and concurrency.
// What: tests covering native class BrandSlot hierarchies, AllocOld, TraceNativeGraph, multi-realm WindowProxy, origin checks, CSP, IsHTMLDDA, ES modules, external ArrayBuffers, AsyncContext, incumbent walks, debugger, and watchdog.
// How: drives Engine and Cluster.EnterWithHooks with atomic telemetry counters and StressVerifyHeap to validate browser embedding semantics.

import oct_exec.runtime
import oct_heap.word
import octavian
import std.atomic
import std.dyn

struct BwHostTelemetry {
    csp_calls: atomic.Atomic[u32]
    csp_block: atomic.Atomic[u32]
    ext_fin_count: atomic.Atomic[u32]
    el_wake_count: atomic.Atomic[u32]
    el_enq_count: atomic.Atomic[u32]
    async_cur: atomic.Atomic[u64]
    async_restored: atomic.Atomic[u64]
}

BwHostTelemetry.New(): BwHostTelemetry {
    return BwHostTelemetry(
        csp_calls: atomic.Atomic[u32].New(0),
        csp_block: atomic.Atomic[u32].New(0),
        ext_fin_count: atomic.Atomic[u32].New(0),
        el_wake_count: atomic.Atomic[u32].New(0),
        el_enq_count: atomic.Atomic[u32].New(0),
        async_cur: atomic.Atomic[u64].New(0),
        async_restored: atomic.Atomic[u64].New(0),
    )
}

view struct BwRunCtx {
    a: &Arena
    tel: &BwHostTelemetry
    passed: bool
    detail: u32
}

const EmptyBwMethods: []octavian.NativeClassMethod = []

BwAccessCheck(ctx_w: u64, caller_realm: u32, target_realm: u32, proxy_val: u64, target_val: u64): bool {
    _ = proxy_val
    _ = target_val
    if caller_realm == target_realm {
        return true
    }
    // `ctx_w == 1` explicitly grants cross-origin override; `ctx_w == 0` denies cross-origin access.
    return ctx_w == 1
}

BwCspHook(host: ?dyn.SharedRef, ctx_w: u64, env: mut octavian.NativeEnv, code_val: octavian.Value, is_fn: bool): octavian.HostModuleStatus {
    _ = ctx_w
    _ = code_val
    _ = is_fn
    if h := host {
        st := h.Get[BwHostTelemetry]()
        // acq_rel; pairs with acquire load of csp_calls in Bw67Body.
        _ = st.csp_calls.FetchAdd(1, atomic.AcqRel)
        // acquire; pairs with release store of csp_block in Bw67Body.
        if st.csp_block.Load(atomic.Acquire) != 0 {
            _ = octavian.CapiThrowEvalError(env, "Blocked by browser CSP (BW6)")
            return octavian.HostModuleStatus.Throw
        }
    }
    return octavian.HostModuleStatus.Ok
}

BwResolveModule(
    host: ?dyn.SharedRef,
    ctx_w: u64,
    env: mut octavian.NativeEnv,
    ref_id: u32,
    spec_val: octavian.Value,
    attrs_val: octavian.Value,
    out_id: mut u32,
): octavian.HostModuleStatus {
    _ = host
    _ = ctx_w
    _ = ref_id
    _ = attrs_val
    var sc := env.scratch.Sub() else { return octavian.HostModuleStatus.Unsupported }
    defer sc.Free()
    var sb := List[u8].New(&sc)
    if !octavian.CapiReadStringInEnv(env, spec_val, mut sb) {
        return octavian.HostModuleStatus.Unsupported
    }
    s := str.From(sb.Items()) else { return octavian.HostModuleStatus.Unsupported }
    if s == "browser:entry" {
        *out_id = 1
        return octavian.HostModuleStatus.Ok
    }
    if s == "./dep.mjs" || s == "browser:dep" {
        *out_id = 2
        return octavian.HostModuleStatus.Ok
    }
    return octavian.HostModuleStatus.Unsupported
}

BwLoadModule(
    host: ?dyn.SharedRef,
    ctx_w: u64,
    env: mut octavian.NativeEnv,
    module_id: u32,
    out_src: mut List[u8],
    out_kind: mut u8,
): octavian.HostModuleStatus {
    _ = host
    _ = ctx_w
    _ = env
    src: []u8 = if module_id == 1 {
        b"import { base } from './dep.mjs'; export const url = import.meta.url; export const answer = base + 30;"
    } else if module_id == 2 {
        b"export const base = 12;"
    } else {
        return octavian.HostModuleStatus.Unsupported
    }
    out_src.Clear()
    for b in src {
        out_src.Push(b) else { return octavian.HostModuleStatus.Unsupported }
    }
    *out_kind = octavian.HostModuleKindJs
    return octavian.HostModuleStatus.Ok
}

BwInitImportMeta(
    host: ?dyn.SharedRef,
    ctx_w: u64,
    env: mut octavian.NativeEnv,
    module_id: u32,
    meta_obj: octavian.Value,
): octavian.HostModuleStatus {
    _ = host
    _ = ctx_w
    url_bytes: []u8 = if module_id == 1 { b"https://example.test/entry.mjs" } else { b"https://example.test/dep.mjs" }
    u_val := octavian.CapiNewStringInEnv(env, url_bytes) else { return octavian.HostModuleStatus.Unsupported }
    t := runtime.ReserveTopWith(env, [meta_obj, u_val][..]) else { return octavian.HostModuleStatus.Unsupported }
    defer runtime.Release(env, t)
    k_atom := env.s.InternBytes(env.atoms, b"url") else { return octavian.HostModuleStatus.Unsupported }
    _ = runtime.GenericSetNamed(env, t.Load(&*env.vs, 0), k_atom, t.Load(&*env.vs, 1), true)
    return octavian.HostModuleStatus.Ok
}

BwExtBufFinalizer(host: ?dyn.SharedRef, ctx_w: u64, byte_len: u64) {
    _ = ctx_w
    _ = byte_len
    if h := host {
        // acq_rel; pairs with acquire load of ext_fin_count in Bw67Body.
        _ = h.Get[BwHostTelemetry]().ext_fin_count.FetchAdd(1, atomic.AcqRel)
    }
}

BwElWake(host: ?dyn.SharedRef, ctx_w: u64) {
    _ = ctx_w
    if h := host {
        // acq_rel; pairs with acquire load of el_wake_count in Bw8Body.
        _ = h.Get[BwHostTelemetry]().el_wake_count.FetchAdd(1, atomic.AcqRel)
    }
}

BwElEnqueue(host: ?dyn.SharedRef, ctx_w: u64) {
    _ = ctx_w
    if h := host {
        // acq_rel; pairs with acquire load of el_enq_count in Bw8Body.
        _ = h.Get[BwHostTelemetry]().el_enq_count.FetchAdd(1, atomic.AcqRel)
    }
}

BwAsyncSnap(host: ?dyn.SharedRef, ctx_w: u64): u64 {
    _ = ctx_w
    if h := host {
        // acquire; pairs with release store of async_cur in Bw8Body.
        return h.Get[BwHostTelemetry]().async_cur.Load(atomic.Acquire)
    }
    return 0
}

BwAsyncEnter(host: ?dyn.SharedRef, ctx_w: u64, tok: u64): u64 {
    _ = ctx_w
    if h := host {
        st := h.Get[BwHostTelemetry]()
        // acq_rel; pairs with acquire/release ops on async_cur in Bw8Body.
        prev := st.async_cur.Swap(tok, atomic.AcqRel)
        // release; pairs with acquire load of async_restored in Bw8Body.
        st.async_restored.Store(tok, atomic.Release)
        return prev
    }
    return 0
}

BwAsyncLeave(host: ?dyn.SharedRef, ctx_w: u64, prior: u64) {
    _ = ctx_w
    if h := host {
        // release; pairs with acquire load of async_cur in Bw8Body.
        h.Get[BwHostTelemetry]().async_cur.Store(prior, atomic.Release)
    }
}

BwIncumbentNative(env: mut octavian.NativeEnv, fp: u64): octavian.Value {
    _ = fp
    var frames: [64]runtime.FramePc = [runtime.FramePc(fn_index: 0, pc: runtime.NoPc); 64]
    n := runtime.WalkStack(&*env, mut frames[..])
    var visited: u32 = 0
    for i in 0..n {
        visited = visited +% 1
        if frames[i].pc != runtime.NoPc {
            return word.BoxInt32(Cast[i32](visited))
        }
    }
    return word.BoxInt32(-1)
}

view struct BwEngineState {
    a: &Arena
    tel: &BwHostTelemetry
    body: octavian.InsideBody[BwRunCtx]
    with_hooks: bool
    passed: atomic.Atomic[u32]
    detail: atomic.Atomic[u32]
}

BwEngineMain(e: mut octavian.Engine, sc: &Scope, st: &BwEngineState into sc) {
    _ = sc
    var cl := e.NewCluster(st.a, octavian.ClusterOptions.Default()) else { return }
    defer cl.Close(mut *e)
    var rc := BwRunCtx(a: st.a, tel: st.tel, passed: false, detail: 0)
    if st.with_hooks {
        href := dyn.SharedRef.Of(st.tel)
        hooks := octavian.EnterHooks(
            event_loop: some(octavian.HostEventLoopHooks(
                host: some(href),
                ctx: 0,
                wake: some(BwElWake),
                on_enqueue_microtask: some(BwElEnqueue),
                drain_microtasks: none,
                async_context_snapshot: some(BwAsyncSnap),
                async_context_enter: some(BwAsyncEnter),
                async_context_leave: some(BwAsyncLeave),
            )),
            module_hooks: some(octavian.HostModuleHooks(
                host: some(href),
                ctx: 0,
                resolve_module: some(BwResolveModule),
                load_module: some(BwLoadModule),
                init_import_meta: some(BwInitImportMeta),
                import_dynamic: none,
                ensure_can_compile_strings: some(BwCspHook),
            )),
            promise_rejection: none,
            buffer_host: some(href),
        )
        _ = cl.EnterWithHooks(&*e, st.a, some(0xB005_EA14), hooks, mut rc, st.body) else {}
    } else {
        _ = cl.Enter(&*e, st.a, some(0xB005_EA14), mut rc, st.body) else {}
    }
    // release; pairs with acquire load of detail in BwRunInCluster.
    st.detail.Store(rc.detail, atomic.Release)
    if rc.passed {
        // release; pairs with acquire load of passed in BwRunInCluster.
        st.passed.Store(1, atomic.Release)
    }
}

BwRunInCluster(sys: &System, with_hooks: bool, body: octavian.InsideBody[BwRunCtx]): u32 {
    tel := BwHostTelemetry.New()
    st := BwEngineState(
        a: sys.arena,
        tel: &tel,
        body: body,
        with_hooks: with_hooks,
        passed: atomic.Atomic[u32].New(0),
        detail: atomic.Atomic[u32].New(0),
    )
    octavian.Run[&BwEngineState](sys.arena, sys.io, octavian.Options.Default(), &st, BwEngineMain) else {}
    // acquire; pairs with release store of passed in BwEngineMain.
    if st.passed.Load(atomic.Acquire) != 0 {
        return 0
    }
    // acquire; pairs with release store of detail in BwEngineMain.
    d := st.detail.Load(atomic.Acquire)
    return if d == 0 { 999 } else { d }
}

// =========================================================================
// BW1 & BW4: DOM NativeClass + BrandSlot + AllocOld + Moving-GC Trace + Brand Rejection
// =========================================================================

Bw1AndBw4Body(w: mut octavian.Inside, rc: mut BwRunCtx) {
    et_slots: [1]octavian.BrandSlotDesc = [
        octavian.BrandSlotDesc(
            name: "eventTargetId",
            slot_index: 0,
            member_offset: octavian.NativeMemberSlotOffset(0),
            has_getter: true,
            has_setter: true,
            is_ref_slot: false,
            is_weak_slot: false,
        ),
    ]
    node_slots: [1]octavian.BrandSlotDesc = [
        octavian.BrandSlotDesc(
            name: "parentNode",
            slot_index: 1,
            member_offset: octavian.NativeMemberSlotOffset(1),
            has_getter: true,
            has_setter: true,
            is_ref_slot: true,
            is_weak_slot: false,
        ),
    ]
    elem_slots: [1]octavian.BrandSlotDesc = [
        octavian.BrandSlotDesc(
            name: "tagName",
            slot_index: 2,
            member_offset: octavian.NativeMemberSlotOffset(2),
            has_getter: true,
            has_setter: true,
            is_ref_slot: true,
            is_weak_slot: false,
        ),
    ]
    et_id := w.RegisterNativeClass(octavian.NativeClassDesc(
        name: "EventTarget",
        parent_name: "",
        member_count: 1,
        weak_slot_mask: 0,
        has_external: true,
        ctor: none,
        methods: EmptyBwMethods,
        brand_slots: et_slots[..],
        trace: none,
    )) else { return }
    node_id := w.RegisterNativeClass(octavian.NativeClassDesc(
        name: "Node",
        parent_name: "EventTarget",
        member_count: 2,
        weak_slot_mask: 0,
        has_external: true,
        ctor: none,
        methods: EmptyBwMethods,
        brand_slots: node_slots[..],
        trace: none,
    )) else { return }
    elem_id := w.RegisterNativeClass(octavian.NativeClassDesc(
        name: "Element",
        parent_name: "Node",
        member_count: 3,
        weak_slot_mask: 0,
        has_external: true,
        ctor: none,
        methods: EmptyBwMethods,
        brand_slots: elem_slots[..],
        trace: none,
    )) else { return }

    // Pre-tenure parent Node in old space (`AllocOld`) and allocate child Element in nursery.
    parent := w.AllocOldNativeInstance(node_id, 0x1001) else { return }
    parent_pin := w.PinCapiStrongRoot(parent) else { return }
    defer { _ = w.UnpinCapiRoot(parent_pin) }
    child := w.AllocNativeInstance(elem_id, 0x1002) else { return }
    child_pin := w.PinCapiStrongRoot(child) else { return }
    defer { _ = w.UnpinCapiRoot(child_pin) }

    tag_s := w.NewJsString("DIV") else { return }
    if !w.NativeSetSlot(w.GetCapiStrongRoot(child_pin), 0, word.BoxInt32(42)) { return }
    if !w.NativeSetSlot(w.GetCapiStrongRoot(child_pin), 1, w.GetCapiStrongRoot(parent_pin)) { return }
    if !w.NativeSetSlot(w.GetCapiStrongRoot(child_pin), 2, tag_s) { return }

    // Force full moving GC (StressEvacuateAll) and verify handles + slots + brand checks survive!
    if !w.TriggerGcKind(2) { return }
    moved_child := w.GetCapiStrongRoot(child_pin)
    moved_parent := w.GetCapiStrongRoot(parent_pin)

    // Verify B10 hierarchy brand check: Element is EventTarget, Node, and Element; Node is NOT Element; plain obj fails!
    if !w.NativeIsInstance(moved_child, et_id) { return }
    if !w.NativeIsInstance(moved_child, node_id) { return }
    if !w.NativeIsInstance(moved_child, elem_id) { return }
    if !w.NativeIsInstance(moved_parent, et_id) || !w.NativeIsInstance(moved_parent, node_id) { return }
    if w.NativeIsInstance(moved_parent, elem_id) { return }
    plain_obj := w.NewObjectValue(none) else { return }
    if w.NativeIsInstance(plain_obj, et_id) { return }

    // Verify `BrandSlot` and moved object references survived evacuation intact.
    s0 := w.NativeGetSlot(moved_child, 0) else { return }
    s1 := w.NativeGetSlot(moved_child, 1) else { return }
    s2 := w.NativeGetSlot(moved_child, 2) else { return }
    if s0 != word.BoxInt32(42) || s1 != moved_parent { return }
    tag_read := (w.ReadJsString(rc.a, s2) else { return }) else { return }
    if tag_read != "DIV" { return }

    // Iterative embedder GC graph tracing visits child + parent without recursion.
    stats := w.TraceNativeGraph(moved_child) else { return }
    if stats.visited < 2 || stats.edges < 2 { return }
    rc.passed = true
}

// =========================================================================
// BW2, BW3, & BW5: Multi-Realm WindowProxy Delegation, Navigation Swap, & Cross-Origin Checks
// =========================================================================

Bw235Body(w: mut octavian.Inside, rc: mut BwRunCtx) {
    primary_id := w.ActiveRealmId()
    rc.detail = 201
    realm_a := w.CreateSecondaryRealmFull() else { return }
    rc.detail = 202
    realm_b := w.CreateSecondaryRealmFull() else { return }
    rc.detail = 203
    if !w.SetRealmOriginKey(primary_id, 100) || !w.SetRealmOriginKey(realm_a, 100) || !w.SetRealmOriginKey(realm_b, 200) {
        return
    }
    rc.detail = 204
    ga := w.RealmGlobalObject(realm_a) else { return }
    gb := w.RealmGlobalObject(realm_b) else { return }
    ga_pin := w.PinCapiStrongRoot(ga) else { return }
    defer { _ = w.UnpinCapiRoot(ga_pin) }
    gb_pin := w.PinCapiStrongRoot(gb) else { return }
    defer { _ = w.UnpinCapiRoot(gb_pin) }

    // BW2: populate Realm A and delete `SharedArrayBuffer` on non-COI iframe.
    rc.detail = 205
    k_title := w.NewJsString("pageTitle") else { return }
    k_pin := w.PinCapiStrongRoot(k_title) else { return }
    defer { _ = w.UnpinCapiRoot(k_pin) }
    v_a := w.NewJsString("page-A") else { return }
    _ = w.ObjSetValue(w.GetCapiStrongRoot(ga_pin), w.GetCapiStrongRoot(k_pin), v_a) else { return }
    v_b := w.NewJsString("page-B") else { return }
    _ = w.ObjSetValue(w.GetCapiStrongRoot(gb_pin), w.GetCapiStrongRoot(k_pin), v_b) else { return }
    k_sab := w.NewJsString("SharedArrayBuffer") else { return }
    _ = w.ObjDeleteValue(w.GetCapiStrongRoot(ga_pin), k_sab) else { return }

    // Create WindowProxy targeting Realm A and expose on primary realm.
    rc.detail = 206
    wp_opt := w.NewWindowProxyValue(w.GetCapiStrongRoot(ga_pin)) else { return }
    wp := wp_opt else { return }
    wp_pin := w.PinCapiStrongRoot(wp) else { return }
    defer { _ = w.UnpinCapiRoot(wp_pin) }
    w.SetGlobal("iframeWin", w.GetCapiStrongRoot(wp_pin)) else { return }
    w.SetGlobal("savedProxy", w.GetCapiStrongRoot(wp_pin)) else { return }

    // BW2: proxy delegates reads/writes to Realm A; deleted `SharedArrayBuffer` is undefined.
    rc.detail = 207
    r1 := w.Eval("bw2.js", "iframeWin.pageTitle === 'page-A' && typeof iframeWin.SharedArrayBuffer === 'undefined'") else { return }
    if r1 != word.True { return }

    // BW3: navigation swap WindowProxy from Realm A -> Realm B in place; identity preserved!
    rc.detail = 208
    if !w.SwapWindowProxyTarget(w.GetCapiStrongRoot(wp_pin), w.GetCapiStrongRoot(gb_pin)) { return }
    rc.detail = 209
    // BW5: cross-origin default-deny (`100 != 200`) denies property access while preserving identity.
    r2 := w.Eval("bw3.js", "iframeWin === savedProxy && (function(){ try { void iframeWin.pageTitle; return false; } catch (e) { return true; } })()") else { return }
    if r2 != word.True { return }

    // BW5: install cross-origin access-check hook: `ctx=0` denies cross-origin, `ctx=1` grants override!
    rc.detail = 210
    w.SetRealmAccessCheckHook(some(BwAccessCheck), 0)
    defer w.SetRealmAccessCheckHook(none, 0)
    r2_deny := w.Eval("bw5_deny.js", "(function(){ try { void iframeWin.pageTitle; return false; } catch (e) { return true; } })()") else { return }
    if r2_deny != word.True { return }
    w.SetRealmAccessCheckHook(some(BwAccessCheck), 1)
    r2_allow := w.Eval("bw5_allow.js", "iframeWin.pageTitle === 'page-B'") else { return }
    if r2_allow != word.True { return }
    w.SetRealmAccessCheckHook(some(BwAccessCheck), 0)

    // Verify live origin-key mutation (`document.domain`) unlocks Realm B without hook override.
    rc.detail = 211
    if !w.SetRealmOriginKey(realm_b, 100) { return }
    ok_b2 := w.RealmOriginKey(realm_b) else { return }
    if ok_b2 != 100 { return }
    rc.detail = 212
    r3 := w.Eval("bw5.js", "iframeWin === savedProxy && iframeWin.pageTitle === 'page-B'") else { return }
    if r3 != word.True { return }
    rc.detail = 0
    rc.passed = true
}

// =========================================================================
// BW6 & BW7: CSP eval/Function Block, `[[IsHTMLDDA]]`, ES Module + `import.meta`, External Buffer
// =========================================================================

Bw67Body(w: mut octavian.Inside, rc: mut BwRunCtx) {
    // release; pairs with acquire load of csp_block in BwCspHook.
    rc.tel.csp_block.Store(1, atomic.Release)

    // BW6: direct eval, indirect eval, and `new Function` are all refused with EvalError.
    r_csp := w.Eval(
        "bw6.js",
        "let blocked = 0; try { eval('1+1'); } catch (e) { if (e instanceof EvalError) blocked++; } try { (0, eval)('2+2'); } catch (e) { if (e instanceof EvalError) blocked++; } try { new Function('return 3')(); } catch (e) { if (e instanceof EvalError) blocked++; } blocked;",
    ) else { return }
    // acquire; pairs with acq_rel FetchAdd of csp_calls in BwCspHook.
    if r_csp != word.BoxInt32(3) || rc.tel.csp_calls.Load(atomic.Acquire) < 3 { return }

    // Unblock CSP and verify eval works again.
    // release; pairs with acquire load of csp_block in BwCspHook.
    rc.tel.csp_block.Store(0, atomic.Release)
    r_ok := w.Eval("bw6_ok.js", "eval('20 + 22')") else { return }
    if r_ok != word.BoxInt32(42) { return }

    // BW7a: `[[IsHTMLDDA]]` object (`document.all` semantics).
    dda := w.NewHtmlDdaObject() else { return }
    w.SetGlobal("docAll", dda) else { return }
    r_dda := w.Eval(
        "bw7_dda.js",
        "typeof docAll === 'undefined' && !docAll && (docAll == null) && (docAll == undefined) && (docAll !== null) && (docAll !== undefined)",
    ) else { return }
    if r_dda != word.True { return }

    // BW7b: ES module graph + `import.meta.url` resolved via host hooks.
    ns := w.ImportModule("browser:entry") else { return }
    ans := w.GetPropertyNamed(ns, "answer") else { return }
    url_v := w.GetPropertyNamed(ns, "url") else { return }
    url_s := (w.ReadJsString(rc.a, url_v) else { return }) else { return }
    if ans != word.BoxInt32(42) || url_s != "https://example.test/entry.mjs" { return }

    // BW7c: External ArrayBuffer zero-copy view + detach exact-once finalizer (uses EnterHooks.buffer_host!).
    ab := w.NewExternalArrayBuffer(b"RGBA", none, 1, some(BwExtBufFinalizer)) else { return }
    bv := w.BytesView(ab) else { return }
    if bv.Len() != 4 || bv[0] != 82 || bv[3] != 65 { return }
    if !w.DetachArrayBuffer(ab) { return }
    if w.BytesView(ab).IsSome() { return }
    // acquire; pairs with acq_rel FetchAdd of ext_fin_count in BwExtBufFinalizer.
    if rc.tel.ext_fin_count.Load(atomic.Acquire) != 1 { return }
    // Repeated poll must NOT double-fire finalizer!
    _ = w.PollBufferFinalizers()
    // acquire; pairs with acq_rel FetchAdd of ext_fin_count in BwExtBufFinalizer.
    if rc.tel.ext_fin_count.Load(atomic.Acquire) != 1 { return }

    rc.passed = true
}

// =========================================================================
// BW8: Microtasks + AsyncContext + Bounded O(1) Incumbent Walk + Debugger Breakpoints
// =========================================================================

Bw8Body(w: mut octavian.Inside, rc: mut BwRunCtx) {
    // release; pairs with acquire load of async_cur in BwAsyncSnap.
    rc.tel.async_cur.Store(0xCAFE_0001, atomic.Release)

    // Schedule Promise reaction while AsyncContext == 0xCAFE_0001, switch context away, then drain microtasks.
    rc.detail = 801
    _ = w.Eval("bw8_p.js", "globalThis.pRes = 0; Promise.resolve(99).then(v => { globalThis.pRes = v; });") else { return }
    rc.detail = 802
    if !w.HasPendingMicrotasks() { return }
    rc.detail = 803
    // acquire; pairs with acq_rel FetchAdd of el_enq_count in BwElEnqueue.
    if rc.tel.el_enq_count.Load(atomic.Acquire) == 0 { return }
    // release; pairs with acq_rel Swap of async_cur in BwAsyncEnter.
    rc.tel.async_cur.Store(0xDEAD_0002, atomic.Release)
    rc.detail = 804
    w.DrainMicrotasks() else { return }
    rc.detail = 805
    p_res := w.GetGlobal("pRes") else { return }
    if p_res != word.BoxInt32(99) { return }
    rc.detail = 806
    // acquire; pairs with release store of async_restored in BwAsyncEnter.
    if rc.tel.async_restored.Load(atomic.Acquire) != 0xCAFE_0001 { return }
    // After microtask finishes, prior AsyncContext 0xDEAD_0002 is restored!
    rc.detail = 807
    // acquire; pairs with release store of async_cur in BwAsyncLeave.
    if rc.tel.async_cur.Load(atomic.Acquire) != 0xDEAD_0002 { return }

    // BW8: deep JS recursion calling native host function; incumbent walk stops at FIRST script frame (`visited <= 2`).
    rc.detail = 808
    made := w.NewCapiHostFunction("probeIncumbent", 0, false, BwIncumbentNative) else { return }
    w.SetGlobal("probeIncumbent", made.val) else { return }
    rc.detail = 809
    r_walk := w.Eval("bw8_depth.js", "function dive(n) { if (n <= 0) return probeIncumbent(); return dive(n - 1); } dive(200);") else { return }
    rc.detail = 810
    if !word.IsInt32(r_walk) { return }
    vis := word.UnboxInt32(r_walk)
    if vis <= 0 || vis > 2 { return }

    // Debugger script compile + breakpoint set/remove lifecycle.
    rc.detail = 811
    var dbg := octavian.DebuggerSession.New(rc.a, 1)
    dbg.SetEnabled(true)
    _ = w.CompileScriptDebug(mut dbg, "https://example.test/app.js", "function app() {\n  let x = 1;\n  return x + 2;\n}\napp();\n") else { return }
    rc.detail = 812
    bp := w.SetBreakpointByUrl(mut dbg, "https://example.test/app.js", 2, 1) else { return }
    rc.detail = 813
    if !w.RemoveBreakpoint(mut dbg, bp.id) { return }

    rc.detail = 0
    rc.passed = true
}

// =========================================================================
// Watchdog Hard Termination Test (Browser Infinite-Loop Tab Kill)
// =========================================================================

BwWatchdogBody(w: mut octavian.Inside, rc: mut BwRunCtx) {
    match w.Eval("infinite.js", "for (;;) {}") {
        ok(_) {}
        err(e) {
            if octavian.EvalErrorToCapiStatus(e) == 2 {
                rc.passed = true
            }
        }
    }
}

view struct BwTimeoutState {
    a: &Arena
    tel: &BwHostTelemetry
    passed: atomic.Atomic[u32]
}

BwTimeoutEngineMain(e: mut octavian.Engine, sc: &Scope, st: &BwTimeoutState) {
    _ = sc
    var cl := e.NewCluster(st.a, octavian.ClusterOptions.Default()) else { return }
    defer cl.Close(mut *e)
    var rc := BwRunCtx(a: st.a, tel: st.tel, passed: false, detail: 0)
    _ = cl.EnterWithTimeout(&*e, st.a, some(0x71AE), 40, mut rc, BwWatchdogBody) else {}
    if rc.passed {
        // release; pairs with acquire load of passed in watchdog test.
        st.passed.Store(1, atomic.Release)
    }
}

test "BW1 & BW4: DOM NativeClass BrandSlot hierarchy, AllocOld pre-tenuring, moving-GC TraceNativeGraph, and brand rejection" (sys: &System) {
    Assert(BwRunInCluster(sys, false, Bw1AndBw4Body) == 0)
}

test "BW2, BW3, & BW5: multi-realm WindowProxy delegation, navigation swap, SharedArrayBuffer removal, and origin-key access checks" (sys: &System) {
    d := BwRunInCluster(sys, false, Bw235Body)
    if d != 0 {
        sys.PrintErr("BW235 failed at step {d}\n", (d: d)) else {}
    }
    Assert(d == 0)
}

test "BW6 & BW7: CSP HostEnsureCanCompileStrings, IsHTMLDDA, ES module graph + import.meta, and external ArrayBuffer detach finalizer" (sys: &System) {
    Assert(BwRunInCluster(sys, true, Bw67Body) == 0)
}

test "BW8: microtask checkpoint, AsyncContext preservation, bounded O(1) incumbent walk at depth 200, and debugger breakpoints" (sys: &System) {
    d := BwRunInCluster(sys, true, Bw8Body)
    if d != 0 {
        sys.PrintErr("BW8 failed at step {d}\n", (d: d)) else {}
    }
    Assert(d == 0)
}

test "BW8 watchdog: hard timeout cleanly terminates runaway browser script without hanging or leaking" (sys: &System) {
    tel := BwHostTelemetry.New()
    st := BwTimeoutState(a: sys.arena, tel: &tel, passed: atomic.Atomic[u32].New(0))
    octavian.Run[&BwTimeoutState](sys.arena, sys.io, octavian.Options.Default(), &st, BwTimeoutEngineMain).Must()
    // acquire; pairs with release store of passed in BwTimeoutEngineMain.
    Assert(st.passed.Load(atomic.Acquire) != 0)
}
