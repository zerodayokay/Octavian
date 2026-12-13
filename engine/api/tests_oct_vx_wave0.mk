// End-to-end integration tests for Octavian Wave 0 Velox Dogfood items:
//   - App snapshot capture (`CaptureAppSnapshot`, `CaptureAppSnapshotWith`, `Cluster.*`),
//                hooked snapshot restore (`EnterFromPreparedSnapshotWithHooks`, `EnterFromSnapshotWithHooks`),
//                host functions, ES module live bindings (`mod_rec`), `NativeClass` + `RebindNativeClasses`,
//                Map/Set/Dictionary rehashing across distinct hash seeds (`IMG3`),
//                and concurrent snapshot-backed agent spawning (`InstallSnapshot`, `SpawnAgentFromSnapshot*`,
//                `SpawnEvalFromSnapshot*`) with HV1 teardown verification.
//   - `MaxEngineClusters >= 64` (64 simultaneous Compact clusters in a single `Engine`).
//   - `ClusterOptions.jsx` (`JsxMode.Automatic` + custom `import_source: "velox"`),
//                `Inside.SetJsxOptions` / `Inside.JsxOptions`, offline `CompileToLuma`, `VerifyLuma`,
//                `Inside.EvalLuma`, `Inside.LoadLumaModule`, `HostModuleKind.Luma`, ES module cache hit,
//                and G1 panic-free adversarial fuzzing.

import oct_exec.agents
import oct_exec.runtime
import oct_heap.halo
import oct_heap.image
import oct_heap.word
import oct_object.realm
import std.atomic
import std.dyn
import std.simd

// ---- Shared Probe Helper ----

struct Wave0Probe {
    seen: atomic.Atomic[u32]
    failed: atomic.Atomic[u32]
    first_fail: atomic.Atomic[u32]
}

Wave0Probe.New(): Wave0Probe {
    return Wave0Probe(
        seen: atomic.Atomic[u32].New(0),
        failed: atomic.Atomic[u32].New(0),
        first_fail: atomic.Atomic[u32].New(0),
    )
}

Wave0Probe.Check(&self, ok: bool) {
    idx := self.seen.FetchAdd(1, atomic.Relaxed) +% 1
    if !ok {
        _ = self.failed.FetchAdd(1, atomic.Relaxed)
        _ = self.first_fail.CompareExchange(0, idx, atomic.AcqRel, atomic.Relaxed)
    }
}

Wave0Probe.Passed(&self): bool {
    return self.failed.Load(atomic.Relaxed) == 0 && self.seen.Load(atomic.Relaxed) > 0
}

// ---- Shared Host Functions & NativeClass for ----

Wave0HostAdd(env: mut runtime.Env, fp: u64): word.Value {
    (sent: e0, val: a) := BlockingEvalI32(env, fp, 0)
    if e0 != word.Undefined { return e0 }
    (sent: e1, val: b) := BlockingEvalI32(env, fp, 1)
    if e1 != word.Undefined { return e1 }
    return SyncBoxI32(a +% b)
}

Wave0HostMul(env: mut runtime.Env, fp: u64): word.Value {
    (sent: e0, val: a) := BlockingEvalI32(env, fp, 0)
    if e0 != word.Undefined { return e0 }
    (sent: e1, val: b) := BlockingEvalI32(env, fp, 1)
    if e1 != word.Undefined { return e1 }
    return SyncBoxI32(a *% b)
}

Wave0WidgetDoubleScore(env: mut runtime.Env, fp: u64): word.Value {
    recv := runtime.ThisArg(&*env, fp)
    if !word.IsObject(recv) {
        return word.BoxInt32(-1)
    }
    idx := word.RefIndex(recv)
    v := env.s.bt.CellLoadValue(env.s.c, idx, NativeMemberSlotOffset(0) +% 8, NativeMemberSlotOffset(0))
    if !word.IsInt32(v) {
        return word.BoxInt32(-2)
    }
    return word.BoxInt32(word.UnboxInt32(v) *% 2)
}

const Wave0WidgetSlots: []BrandSlotDesc = [
    BrandSlotDesc(
        name: "score",
        slot_index: 0,
        member_offset: NativeMemberSlotOffset(0),
        has_getter: true,
        has_setter: true,
        is_ref_slot: false,
        is_weak_slot: false,
    ),
]

const Wave0WidgetMethods: []NativeClassMethod = [
    NativeClassMethod(
        name: "doubleScore",
        arity: 0,
        native_fn: Wave0WidgetDoubleScore,
    ),
]

Wave0WidgetClassDesc(): NativeClassDesc {
    return NativeClassDesc(
        name: "VxWidget",
        parent_name: "",
        member_count: 1,
        weak_slot_mask: 0,
        has_external: false,
        brand_slots: Wave0WidgetSlots,
        methods: Wave0WidgetMethods,
        ctor: none,
        trace: none,
    )
}

// ---- Shared HostModuleHooks & EventLoopHooks for & ----

struct Wave0HooksHost {
    luma_ptr: atomic.Atomic[u64]
    luma_len: atomic.Atomic[u64]
    enqueue_events: atomic.Atomic[u32]
    drain_calls: atomic.Atomic[u32]
    reject_events: atomic.Atomic[u32]
    resolve_calls: atomic.Atomic[u32]
}

Wave0HooksHost.New(): Wave0HooksHost {
    return Wave0HooksHost(
        luma_ptr: atomic.Atomic[u64].New(0),
        luma_len: atomic.Atomic[u64].New(0),
        enqueue_events: atomic.Atomic[u32].New(0),
        drain_calls: atomic.Atomic[u32].New(0),
        reject_events: atomic.Atomic[u32].New(0),
        resolve_calls: atomic.Atomic[u32].New(0),
    )
}

Wave0OnEnqueue(host: ?dyn.SharedRef, ctx: u64) {
    _ = ctx
    if h := host {
        _ = h.Get[Wave0HooksHost]().enqueue_events.FetchAdd(1, atomic.AcqRel)
    }
}

Wave0OnDrain(host: ?dyn.SharedRef, ctx: u64, env: mut runtime.Env): bool {
    _ = ctx
    if h := host {
        _ = h.Get[Wave0HooksHost]().drain_calls.FetchAdd(1, atomic.AcqRel)
    }
    _ = runtime.DrainJobs(env) else {}
    return true
}

Wave0OnRejection(host: ?dyn.SharedRef, ctx: u64, promise_idx: u32, reason: word.Value, op: u8) {
    _ = ctx
    _ = promise_idx
    _ = reason
    if op == RejectionOpReject {
        if h := host {
            _ = h.Get[Wave0HooksHost]().reject_events.FetchAdd(1, atomic.AcqRel)
        }
    }
}

Wave0ReadWordStr(env: mut runtime.Env, a: &Arena, val: word.Value): ?str from a {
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

Wave0HostResolve(
    host: ?dyn.SharedRef,
    ctx: u64,
    env: mut runtime.Env,
    referrer_id: u32,
    spec_word: word.Value,
    attrs_word: word.Value,
    out_id: mut u32,
): HostModuleStatus {
    _ = ctx
    _ = referrer_id
    _ = attrs_word
    if h := host {
        _ = h.Get[Wave0HooksHost]().resolve_calls.FetchAdd(1, atomic.AcqRel)
    }
    var sc := env.scratch.Sub() else { return HostModuleStatus.Unsupported }
    defer sc.Free()
    spec := Wave0ReadWordStr(env, &sc, spec_word) else { return HostModuleStatus.Unsupported }
    if spec == "velox/jsx-runtime" {
        *out_id = 201
        return HostModuleStatus.Ok
    }
    if spec == "./counter.ts" {
        *out_id = 202
        return HostModuleStatus.Ok
    }
    if spec == "./view.tsx" {
        *out_id = 203
        return HostModuleStatus.Ok
    }
    if spec == "./cached.luma" {
        *out_id = 204
        return HostModuleStatus.Ok
    }
    return HostModuleStatus.Unsupported
}

const VeloxJsxRuntimeSrc: str = """
export const Fragment = "FRAG";
export function jsx(type, props, key) {
    return { kind: "jsx", type, props, key: key === undefined ? null : key };
}
export function jsxs(type, props, key) {
    return { kind: "jsxs", type, props, key: key === undefined ? null : key };
}
"""

const CounterTsSrc: str = """
export let count: number = 10;
export function inc(step: number): number {
    count += step;
    return count;
}
export function getCount(): number {
    return count;
}
"""

const ViewTsxSrc: str = """
import { inc, getCount } from "./counter.ts";
export function renderBadge(label: string) {
    const n = inc(1);
    return <section id={label}><span>{label}</span><span>{n}</span></section>;
}
export { inc, getCount };
"""

Wave0HostLoad(
    host: ?dyn.SharedRef,
    ctx: u64,
    env: mut runtime.Env,
    module_id: u32,
    payload: mut HostModuleSource,
): HostModuleStatus {
    _ = host
    _ = ctx
    var src: str = ""
    if module_id == 201 {
        src = VeloxJsxRuntimeSrc
        payload.kind = HostModuleKind.Js
    } else if module_id == 202 {
        src = CounterTsSrc
        payload.kind = HostModuleKind.Ts
    } else if module_id == 203 {
        src = ViewTsxSrc
        payload.kind = HostModuleKind.Tsx
    } else if module_id == 204 {
        // Precompile on demand inside loader using `CompileToLuma` so zero raw pointers are needed!
        var sc := env.scratch.Sub() else { return HostModuleStatus.Unsupported }
        defer sc.Free()
        luma := CompileToLuma(&sc, "cached.ts", "export const magic: number = 1337; export function triple(x: number): number { return x * 3; }", true, JsxOptions.Default()) else {
            return HostModuleStatus.Unsupported
        }
        payload.bytes.Extend(luma) else { return HostModuleStatus.Unsupported }
        payload.kind = HostModuleKind.Luma
        return HostModuleStatus.Ok
    } else {
        return HostModuleStatus.Unsupported
    }
    payload.bytes.Extend(src.AsBytes()) else { return HostModuleStatus.Unsupported }
    return HostModuleStatus.Ok
}

Wave0BuildHooks(host_ref: dyn.SharedRef): EnterHooks from host_ref {
    return EnterHooks(
        event_loop: some(HostEventLoopHooks(
            host: some(host_ref),
            ctx: 0,
            wake: none,
            on_enqueue_microtask: some(Wave0OnEnqueue),
            drain_microtasks: some(Wave0OnDrain),
            async_context_snapshot: none,
            async_context_enter: none,
            async_context_leave: none,
        )),
        module_hooks: some(HostModuleHooks(
            host: some(host_ref),
            ctx: 0,
            resolve_module: some(Wave0HostResolve),
            load_module: some(Wave0HostLoad),
            init_import_meta: none,
            import_dynamic: none,
            ensure_can_compile_strings: none,
        )),
        promise_rejection: some(realm.PromiseRejectionHooks(
            host: some(host_ref),
            ctx: 0,
            track: some(Wave0OnRejection),
        )),
        buffer_host: none,
    )
}

// ===========================================================================
// Test 1: CaptureAppSnapshot + Rehash (Map/Set/Dict) + Symbols + Determinism
// ===========================================================================

const AppSnapPreEvalSrc: str = """
function makeCounter(start) {
    let n = start;
    return function (delta) {
        n += delta;
        return n;
    };
}
globalThis.counter = makeCounter(100);
globalThis.keyObj = { tag: "obj-key" };
globalThis.appMap = new Map();
globalThis.appMap.set("alpha", 11);
globalThis.appMap.set(42, "forty-two");
globalThis.appMap.set(globalThis.keyObj, 999);
globalThis.appSet = new Set(["red", "green", 7]);
globalThis.appEntries = appMap.entries();
appEntries.next();
// The cursor is the sole remaining reference to this Set.
globalThis.appValues = new Set([10, 11, 12]).values();
appValues.next();

globalThis.dictObj = { a: 1, b: 2, c: 3, d: 4 };
delete globalThis.dictObj.a;
delete globalThis.dictObj.c;
globalThis.dictObj.e = 50;

globalThis.sealedDict = { p: 10, q: 20, r: 30 };
delete globalThis.sealedDict.p;
Object.seal(globalThis.sealedDict);

globalThis.sharedSym = Symbol.for("ag.wave0.shared");
globalThis.privSym = Symbol("ag.wave0.priv");
globalThis.symHolder = {};
globalThis.symHolder[globalThis.sharedSym] = 77;
globalThis.symHolder[globalThis.privSym] = 88;
"""

const AppSnapCheckSrc: str = """
const ok1 = counter(5) === 105 && counter(10) === 115;
const ok2 = appMap.get("alpha") === 11 && appMap.get(42) === "forty-two" && appMap.get(keyObj) === 999 && appMap.size === 3;
const ok3 = appSet.has("red") && appSet.has("green") && appSet.has(7) && !appSet.has("blue") && appSet.size === 3;
const ok4 = dictObj.b === 2 && dictObj.d === 4 && dictObj.e === 50 && dictObj.a === undefined;
const ok5 = sealedDict.q === 20 && sealedDict.r === 30 && Object.isSealed(sealedDict) && !Object.isExtensible(sealedDict);
const ok6 = symHolder[Symbol.for("ag.wave0.shared")] === 77 && symHolder[privSym] === 88;
// Mutate restored Map/Set/dict after restore under the fresh seed to confirm table integrity:
appMap.set("beta", 22);
dictObj.f = 60;
const ok7 = appMap.get("beta") === 22 && appMap.size === 4 && dictObj.f === 60;
const first = appEntries.next().value;
const cursorOk = first[0] === 42 && first[1] === "forty-two" && appEntries.next().value[0] === keyObj &&
    appEntries.next().value[0] === "beta" && appEntries.next().done &&
    appValues.next().value === 11 && appValues.next().value === 12 && appValues.next().done;
(ok1 && ok2 && ok3 && ok4 && ok5 && ok6 && ok7 && cursorOk) ? 1 : 0;
"""

struct Wave0Ctx {
    a: &Arena
    alloc: &Alloc
    probe: &Wave0Probe
}

BodyCheckAppSnapBasic(w: mut Inside, p_ref: mut &Wave0Probe) {
    p := *p_ref
    res := w.Eval("check-app.js", AppSnapCheckSrc) else {
        p.Check(false)
        return
    }
    p.Check(word.IsInt32(res) && word.UnboxInt32(res) == 1)
    p.Check(!w.HeapLost())
}

EngineTestAppSnapBasic(e: mut Engine, sc: &Scope, ctx: &Wave0Ctx into sc) {
    _ = sc
    a := ctx.a
    p := ctx.probe
    opts := ClusterOptions.Default()

    snap1 := CaptureAppSnapshot(mut *e, a, opts, some(AppSnapPreEvalSrc)) else {
        p.Check(false)
        return
    }
    snap2 := CaptureAppSnapshot(mut *e, a, opts, some(AppSnapPreEvalSrc)) else {
        p.Check(false)
        return
    }
    // Deterministic capture with a BLAKE3 checksum.
    p.Check(simd.Equal(snap1, snap2))

    info := VerifyAppSnapshot(snap1, opts) else {
        p.Check(false)
        return
    }
    p.Check(info.cell_count > 100 && info.global_count > 20)

    prep := PrepareAppSnapshot(a, snap1, opts) else {
        p.Check(false)
        return
    }

    var cl := e.NewCluster(a, opts) else {
        p.Check(false)
        return
    }
    defer cl.Close(mut *e)

    // Restore twice under TWO distinct hash seeds to prove IMG3 Map/Set/Dict rehashing!
    var p1 := p
    c1 := cl.EnterFromPreparedSnapshot(&*e, a, &prep, some(0x1111_2222_3333_4444), mut p1, BodyCheckAppSnapBasic) else {
        p.Check(false)
        return
    }
    p.Check(c1.leaked_blocks == 0)

    var p2 := p
    c2 := cl.EnterFromPreparedSnapshot(&*e, a, &prep, some(0xCAFE_BABE_DEAD_BEEF), mut p2, BodyCheckAppSnapBasic) else {
        p.Check(false)
        return
    }
    p.Check(c2.leaked_blocks == 0)
}

test "CaptureAppSnapshot determinism, closures, Map/Set/Dict rehash across seeds, and Symbols" (sys: &System) {
    probe := Wave0Probe.New()
    ctx := Wave0Ctx(a: sys.arena, alloc: sys.heap.Alloc(), probe: &probe)
    opts := Options(
        simulated: false,
        checks: ChecksRecord(slot: 0, stress: halo.StressVerifyHeap),
        coverage: 0,
        nursery_blocks: 8,
        cluster_inbox_slots: 0,
    )
    Run[&Wave0Ctx](sys.arena, sys.io, opts, &ctx, EngineTestAppSnapBasic).Must()
    if !probe.Passed() {
        sys.PrintErr("FAIL: seen={s} failed={f} first_fail={ff}\n", (
            s: probe.seen.Load(atomic.Relaxed),
            f: probe.failed.Load(atomic.Relaxed),
            ff: probe.first_fail.Load(atomic.Relaxed),
        )) else {}
    }
    Assert(probe.Passed())
}

// ===========================================================================
// Test 2: CaptureAppSnapshotWith + EnterFromPreparedSnapshotWithHooks
//   + Cluster HostFns + ES Module live bindings + TSX auto JSX + NativeClass Rebind
// ===========================================================================

BodyCaptureAppRichInit(w: mut Inside, p_ref: mut &Wave0Probe) {
    p := *p_ref
    // 1. Verify cluster host function works during capture phase.
    add_res := w.Eval("cap-host.js", "vxAdd(2, 3)") else {
        p.Check(false)
        return
    }
    p.Check(word.IsInt32(add_res) && word.UnboxInt32(add_res) == 5)

    // 2. Register NativeClass + allocate pre-tenured instance + pin on globalThis.widget.
    wid_cid := w.RegisterNativeClass(Wave0WidgetClassDesc()) else {
        p.Check(false)
        return
    }
    w.SealNativeClassHierarchy()
    inst := w.AllocOldNativeInstance(wid_cid, 0) else {
        p.Check(false)
        return
    }
    p.Check(w.NativeSetSlot(inst, 0, word.BoxInt32(21)))
    w.SetGlobal("widget", inst) else {
        p.Check(false)
        return
    }

    // 3. Evaluate TSX automatic JSX module importing live mutable bindings from `./counter.ts` & `velox/jsx-runtime`.
    ns := w.ImportModule("./view.tsx") else {
        p.Check(false)
        return
    }
    w.SetGlobal("viewNs", ns) else {
        p.Check(false)
        return
    }
    p.Check(!w.HeapLost())
}

BodyRestoreAppRichCheck(w: mut Inside, p_ref: mut &Wave0Probe) {
    p := *p_ref
    // 1. BrandSlot getter works IMMEDIATELY after restore before RebindNativeClasses!
    pre_score := w.Eval("pre-rebind.js", "widget.score") else {
        p.Check(false)
        return
    }
    p.Check(word.IsInt32(pre_score) && word.UnboxInt32(pre_score) == 21)

    // 2. Rebind native class method pointers and test method + BrandSlot setter.
    var descs: [1]NativeClassDesc = [Wave0WidgetClassDesc()]
    w.RebindNativeClasses(&descs) else {
        p.Check(false)
        return
    }

    check_js := """
    const hOk = vxAdd(19, 23) === 42;
    const m1 = viewNs.getCount() === 10 && viewNs.inc(5) === 15 && viewNs.getCount() === 15;
    const el = viewNs.renderBadge("ag");
    const jsxOk = el.kind === "jsxs" && el.type === "section" && el.props.id === "ag"
        && el.props.children.length === 2
        && el.props.children[0].props.children === "ag"
        && el.props.children[1].props.children === 16
        && viewNs.getCount() === 16;
    const w1 = widget.doubleScore() === 42;
    widget.score = 30;
    const w2 = widget.score === 30 && widget.doubleScore() === 60;
    Promise.resolve(1).then(() => {});
    Promise.reject(new Error("expected-unhandled"));
    (hOk && m1 && jsxOk && w1 && w2) ? 1 : 0;
    """
    res := w.Eval("restore-rich.js", check_js) else {
        p.Check(false)
        return
    }
    p.Check(word.IsInt32(res) && word.UnboxInt32(res) == 1)
    w.MicrotaskCheckpoint() else {
        p.Check(false)
        return
    }
    p.Check(!w.HeapLost())
}

VerifySnapshotExpectFpMismatch(cl: &Cluster, bytes: []u8): bool {
    _ = cl.VerifySnapshot(bytes) else err {
        return match err {
            image.FingerprintMismatch { true }
            _ { false }
        }
    }
    return false
}

EngineTestAppSnapHooksRich(e: mut Engine, sc: &Scope, ctx: &Wave0Ctx into sc) {
    _ = sc
    a := ctx.a
    p := ctx.probe
    var opts := ClusterOptions.Default()
    opts.jsx = AutoVeloxJsx(false, false)

    host_box := Wave0HooksHost.New()
    host_ref := dyn.SharedRef.Of(&host_box)
    hooks := Wave0BuildHooks(host_ref)
    var run_a := a.Sub() else {
        p.Check(false)
        return
    }
    defer run_a.Free()

    // Phase 1: Capture cluster with registered `vxAdd` host function + BuildPure module hooks.
    var c1 := e.NewCluster(&run_a, opts) else {
        p.Check(false)
        return
    }
    add_desc := MakeSyncHostFnDesc("vxAdd", 2, false, false, false, true)
    p.Check(c1.RegisterHostFunction(MakeSyncHostFnBindingRaw(add_desc, Wave0HostAdd)))

    var p_cap := p
    app_snap := c1.CaptureAppSnapshotWith(&*e, &run_a, hooks, mut p_cap, BodyCaptureAppRichInit) else {
        c1.Close(mut *e)
        p.Check(false)
        return
    }
    boot_snap := c1.CaptureBootSnapshot(&*e, &run_a, opts) else {
        c1.Close(mut *e)
        p.Check(false)
        return
    }
    // Verify fingerprint checks: matching cluster accepts both app_snap and boot_snap.
    _ = c1.VerifySnapshot(app_snap) else {
        c1.Close(mut *e)
        p.Check(false)
        return
    }
    _ = c1.VerifySnapshot(boot_snap) else {
        c1.Close(mut *e)
        p.Check(false)
        return
    }
    c1.Close(mut *e)

    // Mismatched cluster (different host function name) MUST reject app_snap with FingerprintMismatch!
    var c_bad := e.NewCluster(&run_a, opts) else {
        p.Check(false)
        return
    }
    mul_desc := MakeSyncHostFnDesc("vxMul", 2, false, false, false, true)
    p.Check(c_bad.RegisterHostFunction(MakeSyncHostFnBindingRaw(mul_desc, Wave0HostMul)))
    p.Check(VerifySnapshotExpectFpMismatch(&c_bad, app_snap))
    c_bad.Close(mut *e)

    // Phase 2: Fresh cluster with matching `vxAdd` restores with LIVE EnterHooks!
    var c2 := e.NewCluster(&run_a, opts) else {
        p.Check(false)
        return
    }
    defer c2.Close(mut *e)
    p.Check(c2.RegisterHostFunction(MakeSyncHostFnBindingRaw(add_desc, Wave0HostAdd)))

    prep := c2.PrepareSnapshot(&run_a, app_snap) else {
        p.Check(false)
        return
    }

    var p_res := p
    census := c2.EnterFromPreparedSnapshotWithHooks(&*e, &run_a, &prep, some(0x9988_7766_5544_3322), hooks, mut p_res, BodyRestoreAppRichCheck) else {
        p.Check(false)
        return
    }
    p.Check(census.leaked_blocks == 0)
    // Verify EnterHooks actually fired during restored session!
    p.Check(host_box.enqueue_events.Load(atomic.Acquire) > 0)
    p.Check(host_box.drain_calls.Load(atomic.Acquire) > 0)
    p.Check(host_box.reject_events.Load(atomic.Acquire) > 0)
}

test "CaptureAppSnapshotWith + EnterFromPreparedSnapshotWithHooks + HostFns + ESM + TSX + NativeClass" (sys: &System) {
    probe := Wave0Probe.New()
    ctx := Wave0Ctx(a: sys.arena, alloc: sys.heap.Alloc(), probe: &probe)
    opts := Options(
        simulated: false,
        checks: ChecksRecord(slot: 0, stress: halo.StressVerifyHeap),
        coverage: 0,
        nursery_blocks: 8,
        cluster_inbox_slots: 0,
    )
    Run[&Wave0Ctx](sys.arena, sys.io, opts, &ctx, EngineTestAppSnapHooksRich).Must()
    if !probe.Passed() {
        sys.PrintErr("FAIL: seen={s} failed={f} first_fail={ff}\n", (
            s: probe.seen.Load(atomic.Relaxed),
            f: probe.failed.Load(atomic.Relaxed),
            ff: probe.first_fail.Load(atomic.Relaxed),
        )) else {}
    }
    Assert(probe.Passed())
}

// ===========================================================================
// Test 3: Concurrent SpawnAgentFromSnapshot + SpawnEvalFromSnapshot + HV1
// ===========================================================================

const SpawnSnapASrc: str = """
globalThis.base = 10;
globalThis.m = new Map([["k", 7]]);
globalThis.compute = function (x) {
    globalThis.base += x;
    globalThis.m.set("x", x);
    return vxMul(globalThis.base, 2) + globalThis.m.get("k") + globalThis.m.get("x");
};
"""

const SpawnSnapBSrc: str = """
globalThis.snapTag = 2026;
"""

Wave0SpawnSnapBody(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    var sc := w.a.Sub() else { return }
    defer sc.Free()
    src := sc.Fmt("compute({n})", (n: arg)) else { return }
    res := w.Eval("spawn-body.js", src) else { return }
    sess.SetResult(res)
}

EngineTestSpawnFromSnapshot(e: mut Engine, sc: &Scope, ctx: &Wave0Ctx into sc) {
    _ = sc
    a := ctx.a
    p := ctx.probe
    before_res := e.LiveReservations()

    var opts := ClusterOptions.Default()
    opts.preset = ClusterPreset.Compact
    var cl := e.NewCluster(a, opts) else {
        p.Check(false)
        return
    }
    mul_desc := MakeSyncHostFnDesc("vxMul", 2, false, false, false, true)
    p.Check(cl.RegisterHostFunction(MakeSyncHostFnBindingRaw(mul_desc, Wave0HostMul)))

    snap_a := cl.CaptureAppSnapshot(&*e, a, opts, some(SpawnSnapASrc)) else {
        cl.Close(mut *e)
        p.Check(false)
        return
    }
    snap_b := cl.CaptureAppSnapshot(&*e, a, opts, some(SpawnSnapBSrc)) else {
        cl.Close(mut *e)
        p.Check(false)
        return
    }

    // Install snap_a BEFORE EnsureSupervisor so snap_id == 1 uses zero-copy `sup.boot_snap` fast path!
    sid1 := cl.InstallSnapshot(&*e, snap_a) else {
        cl.Close(mut *e)
        p.Check(false)
        return
    }
    // Re-installing identical bytes deduplicates by BLAKE3 checksum to the same snap_id == 1.
    sid1_dup := cl.InstallSnapshot(&*e, snap_a) else {
        cl.Close(mut *e)
        p.Check(false)
        return
    }
    p.Check(sid1 == 1 && sid1_dup == 1)

    var sopts := AgentSpawnOptions.Default()
    sopts.verify_hv1 = true

    // Spawn 8 concurrent agents from snap_a (4 via SpawnEvalFromSnapshot*, 4 via SpawnAgentFromSnapshot*).
    alloc := ctx.alloc
    var spawned := HeapList[Agent].New(alloc)
    defer spawned.FreeEmpty(alloc)
    var expected := List[i32].New(a)
    for i in 0..8 {
        x := i + 1
        // compute(x) = (10 + x) * 2 + 7 + x = 27 + 3*x
        exp_val := Cast[i32](27 + 3 * x)
        expected.Push(exp_val) else {
            p.Check(false)
            break
        }
        ag := if i == 0 {
            cl.SpawnEvalFromSnapshot(&*e, sopts, snap_a, "compute(1)") else {
                p.Check(false)
                break
            }
        } else if i < 4 {
            src := a.Fmt("compute({n})", (n: x)) else {
                p.Check(false)
                break
            }
            cl.SpawnEvalFromSnapshotId(&*e, sopts, sid1, src) else {
                p.Check(false)
                break
            }
        } else if i == 4 {
            cl.SpawnAgentFromSnapshot(&*e, sopts, snap_a, Cast[u64](x), Wave0SpawnSnapBody) else {
                p.Check(false)
                break
            }
        } else {
            cl.SpawnAgentFromSnapshotId(&*e, sopts, sid1, Cast[u64](x), Wave0SpawnSnapBody) else {
                p.Check(false)
                break
            }
        }
        spawned.Push(alloc, ag) else {
            _ = ag.Wait(&*e, e.Io()) else { none }
            ag.Close()
            p.Check(false)
            break
        }
    }

    // Drain all 8 agents (LIFO from HeapList.Pop) and verify exact per-agent isolated results!
    var waited := 0
    for spawned.Len() > 0 {
        idx := spawned.Len() - 1
        ag := spawned.Pop() else { break }
        ex_opt := ag.Wait(&*e, e.Io()) else { none }
        ag.Close()
        if entry := ex_opt {
            p.Check(entry.exit.reason == agents.ExitReason.Returned)
            p.Check(word.IsInt32(entry.result_word) && word.UnboxInt32(entry.result_word) == expected.Items()[idx])
        } else {
            p.Check(false)
        }
        waited += 1
    }
    p.Check(waited == 8)

    // Now install snap_b AFTER supervisor is running (snap_id == 2 -> slow CopySnapshot + local decode path)
    // and spawn 2 concurrent agents from snap_b!
    sid2 := cl.InstallSnapshot(&*e, snap_b) else {
        cl.Close(mut *e)
        p.Check(false)
        return
    }
    p.Check(sid2 == 2)

    ag_b1 := cl.SpawnEvalFromSnapshotId(&*e, sopts, sid2, "snapTag + 1") else {
        cl.Close(mut *e)
        p.Check(false)
        return
    }
    ag_b2 := cl.SpawnEvalFromSnapshot(&*e, sopts, snap_b, "snapTag + 2") else {
        _ = ag_b1.Wait(&*e, e.Io()) else { none }
        ag_b1.Close()
        cl.Close(mut *e)
        p.Check(false)
        return
    }
    e1_opt := ag_b1.Wait(&*e, e.Io()) else { none }
    ag_b1.Close()
    if e1 := e1_opt {
        p.Check(e1.exit.reason == agents.ExitReason.Returned && word.IsInt32(e1.result_word) && word.UnboxInt32(e1.result_word) == 2027)
    } else {
        p.Check(false)
    }
    e2_opt := ag_b2.Wait(&*e, e.Io()) else { none }
    ag_b2.Close()
    if e2 := e2_opt {
        p.Check(e2.exit.reason == agents.ExitReason.Returned && word.IsInt32(e2.result_word) && word.UnboxInt32(e2.result_word) == 2028)
    } else {
        p.Check(false)
    }

    p.Check(cl.AllHv1Ok(&*e))
    cl.Close(mut *e)
    p.Check(e.LiveReservations() == before_res)
}

test "SpawnAgentFromSnapshot & SpawnEvalFromSnapshot (8 concurrent + fast/slow path + HV1)" (sys: &System) {
    probe := Wave0Probe.New()
    ctx := Wave0Ctx(a: sys.arena, alloc: sys.heap.Alloc(), probe: &probe)
    opts := Options.Default()
    RunWithHeap[&Wave0Ctx](sys.arena, sys.heap, sys.io, opts, &ctx, EngineTestSpawnFromSnapshot).Must()
    if !probe.Passed() {
        sys.PrintErr("FAIL: seen={s} failed={f} first_fail={ff}\n", (
            s: probe.seen.Load(atomic.Relaxed),
            f: probe.failed.Load(atomic.Relaxed),
            ff: probe.first_fail.Load(atomic.Relaxed),
        )) else {}
    }
    Assert(probe.Passed())
}

// ===========================================================================
// Test 4: Lift MaxEngineClusters >= 64 (64 Simultaneous Clusters)
// ===========================================================================

BodyEvalClusterSlot(w: mut Inside, out_val: mut i32) {
    res := w.Eval("c.js", "20 + 22") else {
        *out_val = -1
        return
    }
    *out_val = if word.IsInt32(res) { word.UnboxInt32(res) } else { -2 }
}

EngineTest64Clusters(e: mut Engine, sc: &Scope, ctx: &Wave0Ctx into sc) {
    _ = sc
    a := ctx.a
    p := ctx.probe
    p.Check(MaxEngineClusters >= 64)
    before_res := e.LiveReservations()

    var opts := ClusterOptions.Default()
    opts.preset = ClusterPreset.Compact

    alloc := ctx.alloc
    var clusters := HeapList[Cluster].New(alloc)
    defer clusters.FreeEmpty(alloc)
    for _ in 0..64 {
        cl := e.NewCluster(a, opts) else {
            p.Check(false)
            break
        }
        clusters.Push(alloc, cl) else {
            cl.Close(mut *e)
            p.Check(false)
            break
        }
    }
    p.Check(clusters.Len() == 64)

    // 65th cluster must fail cleanly with Unsupported (never panic or corrupt slot table).
    p.Check(TryNewClusterExpectCap(mut *e, a, opts))

    // Run JS across 16 live clusters while all 64 remain simultaneously open.
    items := clusters.ItemsMut()
    for i in 0..16 {
        var got: i32 = 0
        c := items[i].Enter(&*e, a, some(Cast[u64](i + 1)), mut got, BodyEvalClusterSlot) else {
            p.Check(false)
            continue
        }
        p.Check(got == 42 && c.leaked_blocks == 0)
    }

    // Close all 64 clusters, verify replacement cluster opens cleanly, then assert zero leaked reservations!
    for clusters.Len() > 0 {
        cl := clusters.Pop() else { break }
        cl.Close(mut *e)
    }
    p.Check(e.LiveReservations() == before_res)

    var repl := e.NewCluster(a, opts) else {
        p.Check(false)
        return
    }
    var repl_out: i32 = 0
    _ = repl.Enter(&*e, a, some(99), mut repl_out, BodyEvalClusterSlot) else {
        repl.Close(mut *e)
        p.Check(false)
        return
    }
    p.Check(repl_out == 42)
    repl.Close(mut *e)
    p.Check(e.LiveReservations() == before_res)
}

TryNewClusterExpectCap(e: mut Engine, a: &Arena, opts: ClusterOptions): bool {
    var cl := e.NewCluster(a, opts) else err {
        return match err {
            Unsupported { true }
            _ { false }
        }
    }
    cl.Close(e)
    return false
}

// ===========================================================================
// Test 5: JsxOptions Automatic + LUMA Module Cache + G1 Fuzzing
// ===========================================================================

BodyTestJsxAndLuma(w: mut Inside, p_ref: mut &Wave0Probe) {
    p := *p_ref

    // 1. Verify ClusterOptions.jsx plumbed into Inside.JsxOptions + Inside.SetJsxOptions roundtrip.
    cur_jsx := w.JsxOptions(w.a) else {
        p.Check(false)
        return
    }
    p.Check(cur_jsx.mode == JsxMode.Automatic && cur_jsx.import_source == "velox")

    // 2. Direct TSX Automatic JSX ES module evaluation via `Inside.EvalModule`.
    tsx_src := """
    export const single = <div id="hero">hi</div>;
    export const frag = <><p>one</p><p>two</p></>;
    """
    ns_tsx := w.EvalModule("hero.tsx", tsx_src, 0) else {
        p.Check(false)
        return
    }
    w.SetGlobal("heroNs", ns_tsx) else {
        p.Check(false)
        return
    }
    tsx_ok := w.Eval("check-tsx.js", """
        (heroNs.single.kind === "jsx" && heroNs.single.type === "div"
         && heroNs.single.props.id === "hero" && heroNs.single.props.children === "hi"
         && heroNs.frag.kind === "jsxs" && heroNs.frag.type === "FRAG"
         && heroNs.frag.props.children.length === 2
         && heroNs.frag.props.children[0].props.children === "one"
         && heroNs.frag.props.children[1].props.children === "two") ? 1 : 0;
    """) else {
        p.Check(false)
        return
    }
    p.Check(word.IsInt32(tsx_ok) && word.UnboxInt32(tsx_ok) == 1)

    // 3. Offline `CompileToLuma` (script + TSX automatic module) -> determinism + `VerifyLuma` + `EvalLuma` + `LoadLumaModule`.
    scr_luma_1 := CompileToLuma(w.a, "calc.js", "function sq(n) { return n * n; } sq(9);", false, JsxOptions.Default()) else {
        p.Check(false)
        return
    }
    scr_luma_2 := CompileToLuma(w.a, "calc.js", "function sq(n) { return n * n; } sq(9);", false, JsxOptions.Default()) else {
        p.Check(false)
        return
    }
    p.Check(simd.Equal(scr_luma_1, scr_luma_2))
    scr_hdr := VerifyLuma(scr_luma_1) else {
        p.Check(false)
        return
    }
    p.Check(scr_hdr.magic == LumaMagic && !scr_hdr.is_module && scr_hdr.function_count == 2)
    scr_val := w.EvalLuma(scr_luma_1) else {
        p.Check(false)
        return
    }
    p.Check(word.IsInt32(scr_val) && word.UnboxInt32(scr_val) == 81)

    mod_luma := CompileToLuma(w.a, "widget.tsx", "export const el = <article>ok</article>; export const answer: number = 42;", true, cur_jsx) else {
        p.Check(false)
        return
    }
    mod_hdr := VerifyLuma(mod_luma) else {
        p.Check(false)
        return
    }
    p.Check(mod_hdr.magic == LumaMagic && mod_hdr.is_module && mod_hdr.module_section_bytes > 0)

    luma_ns := w.LoadLumaModule(mod_luma, 0) else {
        p.Check(false)
        return
    }
    w.SetGlobal("lumaNs", luma_ns) else {
        p.Check(false)
        return
    }
    luma_mod_ok := w.Eval("check-luma-mod.js", """
        (lumaNs.answer === 42 && lumaNs.el.kind === "jsx" && lumaNs.el.type === "article" && lumaNs.el.props.children === "ok") ? 1 : 0;
    """) else {
        p.Check(false)
        return
    }
    p.Check(word.IsInt32(luma_mod_ok) && word.UnboxInt32(luma_mod_ok) == 1)

    // 4. `HostModuleKind.Luma` via `HostModuleHooks` (`./cached.luma`).
    host_luma_ns := w.ImportModule("./cached.luma") else {
        p.Check(false)
        return
    }
    w.SetGlobal("hostLumaNs", host_luma_ns) else {
        p.Check(false)
        return
    }
    hl_ok := w.Eval("check-hl.js", "(hostLumaNs.magic === 1337 && hostLumaNs.triple(14) === 42) ? 1 : 0") else {
        p.Check(false)
        return
    }
    p.Check(word.IsInt32(hl_ok) && word.UnboxInt32(hl_ok) == 1)

    // 5. `ScriptEvaluationWithCache` ES module caching hit (`TECH_DEBT.md:24`).
    var store := runtime.MemoryBytecodeCache.New(w.a)
    build := runtime.DefaultCacheBuildId()
    mod_cache_src := "export const cachedVal: number = 55; export function plusTen(x: number): number { return x + 10; } globalThis.mcSum = (globalThis.mcSum || 0) + plusTen(cachedVal);"
    _ = runtime.ScriptEvaluationWithCache(mut w.env, &w.code, w.a, "cached_mod.mts", mod_cache_src, mut store, &build) else {
        p.Check(false)
        return
    }
    p.Check(store.misses == 1 && store.hits == 0 && store.stores == 1)
    _ = runtime.ScriptEvaluationWithCache(mut w.env, &w.code, w.a, "cached_mod.mts", mod_cache_src, mut store, &build) else {
        p.Check(false)
        return
    }
    p.Check(store.hits == 1)
    mc_ok := w.Eval("check-mc.js", "globalThis.mcSum === 130 ? 1 : 0") else {
        p.Check(false)
        return
    }
    p.Check(word.IsInt32(mc_ok) && word.UnboxInt32(mc_ok) == 1)

    // 6. G1 panic-free rejection of malformed/truncated/corrupted bytes in `VerifyLuma`, `EvalLuma`, and `LoadLumaModule`.
    var empty_b: [0]u8 = []
    var rej_empty := false
    _ = VerifyLuma(&empty_b) else {
        rej_empty = true
        mod_hdr
    }
    p.Check(rej_empty)

    var rej_wrong_kind := false
    _ = w.LoadLumaModule(scr_luma_1, 0) else {
        rej_wrong_kind = true
        word.Undefined
    }
    p.Check(rej_wrong_kind)

    var corrupt := w.a.Slice[u8](mod_luma.Len()) else {
        p.Check(false)
        return
    }
    corrupt.CopyFrom(mod_luma)
    corrupt[0] ^= 0xFF
    var rej_magic := false
    _ = w.EvalLuma(corrupt[..]) else {
        rej_magic = true
        word.Undefined
    }
    p.Check(rej_magic)

    corrupt.CopyFrom(mod_luma)
    corrupt[mod_luma.Len() - 1] ^= 0x55
    var rej_cksum := false
    _ = w.LoadLumaModule(corrupt[..], 0) else {
        rej_cksum = true
        word.Undefined
    }
    p.Check(rej_cksum)

    // Truncated at header boundary must fail cleanly.
    var rej_trunc := false
    _ = w.EvalLuma(mod_luma[0..80]) else {
        rej_trunc = true
        word.Undefined
    }
    p.Check(rej_trunc)
    p.Check(!w.HeapLost())
}

EngineTestJsxAndLuma(e: mut Engine, sc: &Scope, ctx: &Wave0Ctx into sc) {
    _ = sc
    a := ctx.a
    p := ctx.probe
    var opts := ClusterOptions.Default()
    opts.jsx = AutoVeloxJsx(false, false)
    host_box := Wave0HooksHost.New()
    host_ref := dyn.SharedRef.Of(&host_box)
    hooks := Wave0BuildHooks(host_ref)
    var run_a := a.Sub() else {
        p.Check(false)
        return
    }
    defer run_a.Free()

    var cl := e.NewCluster(&run_a, opts) else {
        p.Check(false)
        return
    }
    defer cl.Close(mut *e)

    var p_body := p
    census := cl.EnterWithHooks(&*e, &run_a, some(0xABCD_1234_5678_90EF), hooks, mut p_body, BodyTestJsxAndLuma) else {
        p.Check(false)
        return
    }
    p.Check(census.leaked_blocks == 0)
}

test "MaxEngineClusters >= 64 (64 simultaneous Compact clusters + slot cap + zero leak)" (sys: &System) {
    probe := Wave0Probe.New()
    ctx := Wave0Ctx(a: sys.arena, alloc: sys.heap.Alloc(), probe: &probe)
    opts := Options.Default()
    RunWithHeap[&Wave0Ctx](sys.arena, sys.heap, sys.io, opts, &ctx, EngineTest64Clusters).Must()
    if !probe.Passed() {
        sys.PrintErr("FAIL: seen={s} failed={f} first_fail={ff}\n", (
            s: probe.seen.Load(atomic.Relaxed),
            f: probe.failed.Load(atomic.Relaxed),
            ff: probe.first_fail.Load(atomic.Relaxed),
        )) else {}
    }
    Assert(probe.Passed())
}

test "ClusterOptions.jsx Automatic + LUMA offline compile/verify/eval/module + G1 fuzzing" (sys: &System) {
    probe := Wave0Probe.New()
    ctx := Wave0Ctx(a: sys.arena, alloc: sys.heap.Alloc(), probe: &probe)
    opts := Options(
        simulated: false,
        checks: ChecksRecord(slot: 0, stress: halo.StressVerifyHeap),
        coverage: 0,
        nursery_blocks: 8,
        cluster_inbox_slots: 0,
    )
    Run[&Wave0Ctx](sys.arena, sys.io, opts, &ctx, EngineTestJsxAndLuma).Must()
    if !probe.Passed() {
        sys.PrintErr("FAIL: seen={s} failed={f} first_fail={ff}\n", (
            s: probe.seen.Load(atomic.Relaxed),
            f: probe.failed.Load(atomic.Relaxed),
            ff: probe.first_fail.Load(atomic.Relaxed),
        )) else {}
    }
    Assert(probe.Passed())
}
