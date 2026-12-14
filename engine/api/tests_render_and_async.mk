// Why: Exercise invoice SSR helpers, 150 KiB JSON stringify, and async/await + Promise.all routes.
// What: Measures and verifies `NativeAppendStringBytesToEmbedBuf` / `NativePackedArrayCopyInEnv` / `NativeAllocInstance2InEnv`, `StringifyJsonUtf8To`, and `async`/`await`/`Promise.all` with `HostEventLoopHooks`.
// How: Drives real Cluster + Inside workloads with timing output and heap verification across Ray/Glint/Helios tiers.

import oct_heap.halo
import oct_heap.word
import oct_platform.native
import std.atomic
import std.dyn

const W7Shift32: u64 = 32
const W7Mask32: u64 = 0xFFFF_FFFF
const W7PairMembers: u32 = 2
const W7NoBrandSlots: []BrandSlotDesc = []

const W7SlotPlanIds: u32 = 0
const W7SlotPlanCell: u32 = 1
const W7SlotPlanCap: u32 = 2
const W7DirectCap: int = 16

W7LoadPairPlan(env: &NativeEnv): NativeAllocPlan {
    ids := NativeEmbedderSlotInEnv(env, W7SlotPlanIds)
    return NativeAllocPlan(
        class_id: Trunc[u32](ids & W7Mask32),
        shape_id: Trunc[u32](ids >> W7Shift32),
        cell_size: NativeEmbedderSlotInEnv(env, W7SlotPlanCell),
        member_count: W7PairMembers,
        inline_cap: Trunc[u32](NativeEmbedderSlotInEnv(env, W7SlotPlanCap)),
    )
}

HostW7SsrRow(env: mut NativeEnv, fp: u64): word.Value {
    argc := CapiFrameArgCount(&*env, fp)
    if argc < 1 {
        return CapiThrowTypeError(env, "w7: missing chunks")
    }
    nvals := argc - 1
    chunks := CapiFrameArg(&*env, fp, 0)
    var chunk_words: [W7DirectCap]word.Value = [0; W7DirectCap]
    clen := NativePackedArrayCopyInEnv(env, chunks, mut chunk_words[..]) else {
        return CapiThrowTypeError(env, "w7: bad chunks")
    }
    if clen != nvals +% 1 {
        return CapiThrowTypeError(env, "w7: chunk mismatch")
    }
    env.embed_buf.Clear()
    for i in 0..clen {
        if NativeAppendStringBytesToEmbedBuf(env, chunk_words[Cast[int](i)], false) != EmbedBufOk {
            return CapiThrowRangeError(env, "w7: chunk append failed")
        }
        if i < nvals {
            v := CapiFrameArg(&*env, fp, i +% 1)
            if word.IsString(v) {
                if NativeAppendStringBytesToEmbedBuf(env, v, true) != EmbedBufOk {
                    return CapiThrowRangeError(env, "w7: val append failed")
                }
            } else if word.IsInt32(v) {
                env.embed_buf.Push(0x30 +% Trunc[u8](word.UnboxInt32(v) % 10)) else {
                    return CapiThrowRangeError(env, "w7: oom")
                }
            }
        }
    }
    var sc := env.scratch.Sub() else {
        return CapiThrowRangeError(env, "w7: scratch oom")
    }
    defer sc.Free()
    snap := sc.Slice[u8](env.embed_buf.Len()) else {
        return CapiThrowRangeError(env, "w7: snap oom")
    }
    (mut snap[..]).CopyFrom(env.embed_buf.Items())
    sv := NativeBoxUtf8BytesInEnv(env, snap[..])
    if !word.IsString(sv) {
        return sv
    }
    plan := W7LoadPairPlan(&*env)
    inst := NativeAllocInstance2InEnv(env, &plan, 1, sv, word.Undefined) else {
        return CapiThrowRangeError(env, "w7: alloc failed")
    }
    return inst
}

struct W7PerfState {
    a: &Arena
    ok: bool
    invoice_ns: u64
    catalog_ns: u64
    aggregate_ns: u64
    catalog_bytes: int
}

W7EventWake(host: ?dyn.SharedRef, ctx: u64) {
    _ = host
    _ = ctx
}

W7CtxSnapshot(host: ?dyn.SharedRef, ctx: u64): u64 {
    _ = host
    _ = ctx
    return 7
}

W7CtxEnter(host: ?dyn.SharedRef, ctx: u64, token: u64): u64 {
    _ = host
    _ = ctx
    _ = token
    return 0
}

W7CtxLeave(host: ?dyn.SharedRef, ctx: u64, prior: u64) {
    _ = host
    _ = ctx
    _ = prior
}

W7PerfBody(w: mut Inside, st: mut W7PerfState) {
    var sc := st.a.Sub() else { return }
    defer sc.Free()

    var descs: [1]NativeClassDesc = [
        NativeClassDesc(
            name: "__w7_ssr_html",
            parent_name: "",
            member_count: W7PairMembers,
            weak_slot_mask: 0,
            has_external: true,
            brand_slots: W7NoBrandSlots,
            methods: EmptyNativeClassMethods,
            ctor: none,
            trace: none,
        ),
    ]
    var ids: [1]u32 = [0; 1]
    w.RegisterNativeClassesInto(&descs, mut ids) else { return }
    plan := w.PrepareNativeAlloc(ids[0]) else { return }
    _ = w.SetEmbedderSlot(W7SlotPlanIds, u64(plan.class_id) | (u64(plan.shape_id) << W7Shift32))
    _ = w.SetEmbedderSlot(W7SlotPlanCell, plan.cell_size)
    _ = w.SetEmbedderSlot(W7SlotPlanCap, u64(plan.inline_cap))

    row_desc := MakeSyncHostFnDesc("__w7_ssr_row", 1, true, true, false, false)
    w.DefineHostFunction("__w7_ssr_row", MakeSyncHostFnBindingRaw(row_desc, HostW7SsrRow)) else { return }

    // 1. Invoice 200-row SSR simulation.
    inv_src := """
    const chunks = Object.freeze(["<tr><td>", "</td><td>", "</td><td>", "</td><td>", "</td><td>", "</td><td>", "</td></tr>"]);
    const rowsData = [];
    for (let i = 0; i < 200; i++) {
        rowsData.push({
            id: "INV-" + (1000 + i),
            customer: "Acme Corp #" + (i & 31),
            status: (i & 1) === 0 ? "Paid" : "Pending",
            amount: "$" + ((i + 1) * 19) + ".99",
            currency: "USD",
            note: "Q4 item " + i,
        });
    }
    function renderInvoice() {
        const out = [];
        for (let i = 0; i < rowsData.length; i++) {
            const r = rowsData[i];
            out.push(__w7_ssr_row(chunks, r.id, r.customer, r.status, r.amount, r.currency, r.note));
        }
        return out.length;
    }
    for (let w = 0; w < 5; w++) renderInvoice();
    """
    _ = w.Eval("w7_inv_setup.js", inv_src) else { return }
    inv_t0 := native.MonotonicNowNs()
    inv_res := w.Eval("w7_inv_run.js", "let acc = 0; for (let k = 0; k < 400; k++) acc += renderInvoice(); acc;") else { return }
    st.invoice_ns = native.MonotonicNowNs() -% inv_t0
    if !word.IsInt32(inv_res) || word.UnboxInt32(inv_res) != 80000 { return }

    // 2. Catalog ~150 KiB nested JSON stringify simulation.
    cat_src := """
    const catalog = {
        page: 1,
        total: 550,
        currency: "USD",
        items: [],
    };
    for (let i = 0; i < 550; i++) {
        catalog.items.push({
            id: 100000 + i,
            sku: "SKU-CAT-" + (10000 + i),
            name: "Precision Mechanical Component Model " + i,
            category: (i & 1) === 0 ? "Hardware" : "Electronics",
            price: 19.95 + (i % 97) * 0.25,
            rating: 4.5,
            inStock: (i & 3) !== 0,
            description: "High-tolerance industrial component with ISO certification and extended warranty #" + i,
            tags: ["industrial", "certified", "fast-ship"],
        });
    }
    catalog;
    """
    cat_val := w.Eval("w7_cat_setup.js", cat_src) else { return }
    var jout := List[u8].New(&sc)
    // Warm stringify cache once.
    _ = w.StringifyJsonUtf8To(cat_val, mut jout) else { return }
    st.catalog_bytes = jout.Len()
    cat_t0 := native.MonotonicNowNs()
    for _ in 0..200 {
        jout.Clear()
        wrote := w.StringifyJsonUtf8To(cat_val, mut jout) else { return }
        if !wrote { return }
    }
    st.catalog_ns = native.MonotonicNowNs() -% cat_t0

    // 3. Aggregate async/await + Promise.all + HostEventLoopHooks (Velox bridge profile).
    w.SetHostEventLoopHooks(some(HostEventLoopHooks(
        host: none,
        ctx: 1,
        wake: some(W7EventWake),
        on_enqueue_microtask: none,
        drain_microtasks: none,
        async_context_snapshot: some(W7CtxSnapshot),
        async_context_enter: some(W7CtxEnter),
        async_context_leave: some(W7CtxLeave),
    )))
    defer w.SetHostEventLoopHooks(none)
    agg_src := """
    async function upstreamJson(id, tag) {
        const raw = await Promise.resolve('{"id":' + id + ',"tag":"' + tag + '","ok":true,"val":42.5}');
        return JSON.parse(raw);
    }
    async function aggregateHandler(id) {
        const [profile, inventory, pricing] = await Promise.all([
            upstreamJson(id, "profile"),
            upstreamJson(id, "inventory"),
            upstreamJson(id, "pricing"),
        ]);
        return JSON.stringify({ id, profile, inventory, pricing });
    }
    async function runAgg(iters) {
        let total = 0;
        for (let i = 0; i < iters; i++) {
            const s = await aggregateHandler(i + 1);
            total += s.length;
        }
        return total;
    }
    """
    _ = w.Eval("w7_agg_setup.js", agg_src) else { return }
    _ = w.Eval("w7_agg_warm.js", "runAgg(10);") else { return }
    w.MicrotaskCheckpoint() else { return }
    agg_t0 := native.MonotonicNowNs()
    agg_p := w.Eval("w7_agg_run.js", "runAgg(1000);") else { return }
    w.MicrotaskCheckpoint() else { return }
    st.aggregate_ns = native.MonotonicNowNs() -% agg_t0
    if !word.IsObject(agg_p) { return }

    hv := w.VerifyHeap() else { return }
    st.ok = hv == 0
}

W7PerfRunBody(e: mut Engine, sc: &Scope, st: mut W7PerfState) {
    _ = sc
    var c := e.NewCluster(st.a, ClusterOptions.Default()) else { return }
    _ = c.Enter(&*e, st.a, none, st, W7PerfBody) else {
        c.Close(e)
        return
    }
    c.Close(e)
}

test "invoice, catalog JSON stringify, and aggregate async/Promise.all perf baseline" (sys: &System) {
    var st := W7PerfState(a: sys.arena, ok: false, invoice_ns: 0, catalog_ns: 0, aggregate_ns: 0, catalog_bytes: 0)
    RunWithHeap[mut W7PerfState](sys.arena, sys.heap, sys.io, Options.Default(), mut st, W7PerfRunBody) else {
        Assert(false)
        return
    }
    Assert(st.ok)
    Assert(st.catalog_bytes > 100000)
    msg := sys.arena.Fmt("W7_BENCH invoice_us={inv} catalog_bytes={bytes} catalog_us={cat} aggregate_us={agg}\n", (
        inv: st.invoice_ns / 1_000,
        bytes: st.catalog_bytes,
        cat: st.catalog_ns / 1_000,
        agg: st.aggregate_ns / 1_000,
    )) else { "" }
    sys.Stdout().Str(msg) else {}
}

// ---- Regression & GC-stress tests ----

HostW7EmbedAlloc2(env: mut NativeEnv, fp: u64): word.Value {
    argc := CapiFrameArgCount(&*env, fp)
    if argc < 2 {
        return CapiThrowTypeError(env, "w7: expected 2 args")
    }
    s := CapiFrameArg(&*env, fp, 0)
    tail := CapiFrameArg(&*env, fp, 1)
    env.embed_buf.Clear()
    rc := NativeAppendStringBytesToEmbedBuf(env, s, true)
    if rc != EmbedBufOk {
        return CapiThrowTypeError(env, "w7: bad string arg")
    }
    plan := W7LoadPairPlan(&*env)
    inst := NativeAllocInstance2FromEmbedBufInEnv(env, &plan, 42, tail) else {
        return CapiThrowRangeError(env, "w7: alloc2 failed")
    }
    // Verify NativeInstanceHandleInEnv & NativeReadMemberInEnv single-ReadCell paths!
    h := NativeInstanceHandleInEnv(&*env, inst, plan.class_id) else {
        return CapiThrowRangeError(env, "w7: handle lookup failed")
    }
    if h != 42 {
        return CapiThrowRangeError(env, "w7: handle mismatch")
    }
    m1 := NativeReadMemberInEnv(&*env, inst, 1)
    if m1 != tail {
        return CapiThrowRangeError(env, "w7: member1 mismatch")
    }
    return NativeReadMemberInEnv(&*env, inst, 0)
}

W7EmbedAlloc2Body(w: mut Inside, st: mut W7PerfState) {
    var descs: [1]NativeClassDesc = [
        NativeClassDesc(
            name: "__w7_pair",
            parent_name: "",
            member_count: W7PairMembers,
            weak_slot_mask: 0,
            has_external: true,
            brand_slots: W7NoBrandSlots,
            methods: EmptyNativeClassMethods,
            ctor: none,
            trace: none,
        ),
    ]
    var ids: [1]u32 = [0; 1]
    w.RegisterNativeClassesInto(&descs, mut ids) else { return }
    plan := w.PrepareNativeAlloc(ids[0]) else { return }
    _ = w.SetEmbedderSlot(W7SlotPlanIds, u64(plan.class_id) | (u64(plan.shape_id) << W7Shift32))
    _ = w.SetEmbedderSlot(W7SlotPlanCell, plan.cell_size)
    _ = w.SetEmbedderSlot(W7SlotPlanCap, u64(plan.inline_cap))

    desc := MakeSyncHostFnDesc("__w7_embed_alloc2", 2, true, true, false, false)
    w.DefineHostFunction("__w7_embed_alloc2", MakeSyncHostFnBindingRaw(desc, HostW7EmbedAlloc2)) else { return }

    // Cover: empty, <=8 flat, 9..16 flat, >16 flat, HTML escapes, lone surrogates (\uD800),
    // FormSlice (both un-interned and thin-parent after interning as object key), FormThin (interned rope),
    // and FormRope (concat). Also exercises NativeReadMemberInEnv & NativeInstanceHandleInEnv under StressGcEveryAlloc!
    src := """
    const flatParent = "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ";
    const slice1 = flatParent.slice(5, 25);
    const sliceThinSrc = ("abcdef_" + "ghijklmnop_0123456789_xyz").slice(3, 24);
    const sliceParentObj = { [sliceThinSrc]: 1 };
    const rope = ("hello-" + "world-" + "from-" + "rope-" + "<tag attr=\\"x\\">&'test'");
    const thinTarget = ("thin-" + "rope-" + "value-" + "0123456789");
    const thinObj = { [thinTarget]: 1 };
    const surr = "pre-\\uD800-<post>";
    const cases = [
        [__w7_embed_alloc2("", { k: 1 }), ""],
        [__w7_embed_alloc2("a&b", { k: 2 }), "a&amp;b"],
        [__w7_embed_alloc2("0123456789", { k: 3 }), "0123456789"],
        [__w7_embed_alloc2("<script>'\\"</script>", { k: 4 }), "&lt;script&gt;&#39;&quot;&lt;/script&gt;"],
        [__w7_embed_alloc2(slice1, { k: 5 }), "56789abcdefghijklmno"],
        [__w7_embed_alloc2(sliceThinSrc, { k: 6 }), sliceThinSrc],
        [__w7_embed_alloc2(thinTarget, { k: 7 }), thinTarget],
        [__w7_embed_alloc2(rope, { k: 8 }), "hello-world-from-rope-&lt;tag attr=&quot;x&quot;&gt;&amp;&#39;test&#39;"],
        [__w7_embed_alloc2(surr, { k: 9 }), "pre-\\uFFFD-&lt;post&gt;"],
    ];
    let ok = sliceParentObj[sliceThinSrc] === 1 && thinObj[thinTarget] === 1;
    for (let i = 0; i < cases.length; i++) {
        if (cases[i][0] !== cases[i][1]) ok = false;
    }
    ok;
    """
    res := w.Eval("w7_embed_gc.js", src) else { return }
    hv := w.VerifyHeap() else { return }
    st.ok = res == word.True && hv == 0
}

W7EmbedAlloc2EngineBody(e: mut Engine, sc: &Scope, st: mut W7PerfState) {
    _ = sc
    var c := e.NewCluster(st.a, ClusterOptions.Default()) else { return }
    _ = c.Enter(&*e, st.a, none, st, W7EmbedAlloc2Body) else {
        c.Close(e)
        return
    }
    c.Close(e)
}

test "NativeAppendStringBytesToEmbedBuf and NativeAllocInstance2FromEmbedBufInEnv under StressGcEveryAlloc" (sys: &System) {
    var st := W7PerfState(a: sys.arena, ok: false, invoice_ns: 0, catalog_ns: 0, aggregate_ns: 0, catalog_bytes: 0)
    var opts := Options.Default()
    opts.checks.stress = halo.StressGcEveryAlloc | halo.StressVerifyHeap
    RunWithHeap[mut W7PerfState](sys.arena, sys.heap, sys.io, opts, mut st, W7EmbedAlloc2EngineBody) else {
        Assert(false)
        return
    }
    Assert(st.ok)
}

W7JsonParityBody(w: mut Inside, st: mut W7PerfState) {
    var sc := st.a.Sub() else { return }
    defer sc.Free()

    js_src := """
    const thinKeyStr = ("thin-" + "json-" + "str-" + "0123456789abcdef");
    const keepThin = { [thinKeyStr]: 1 };
    const payload = {
        longBefore: "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ",
        s8: "ok123456",
        s9: "123456789",
        s15: "123456789012345",
        s16: "1234567890123456",
        s16Esc: '12345678"0123456',
        s9Ctrl: "\\n23456789",
        thinStr: thinKeyStr,
        iNegMin: -2147483648,
        iMax: 2147483647,
        iMed: 1234567,
        dNegZero: -0,
        dFrac: 3.141592653589793,
        dTiny: 1e-7,
        dBig: 1e25,
        dNaN: NaN,
        dInf: Infinity,
        bT: true,
        bF: false,
        nNull: null,
        nested: { inner: "after-nested", tail: 99 },
        afterLong: "tail-still-ok",
        arrInt: [1, -2, 100000, -2147483648, 2147483647],
        arrAny: ["industrial", 42, true, false, null, undefined, "1234567890123456", { a: 1 }],
    };
    const cyc = ["leaf"];
    cyc.push(cyc);
    let cycThrew = false;
    try { JSON.stringify(cyc); } catch (e) { cycThrew = e instanceof TypeError; }
    ({ payload, cycThrew, keepThin });
    """
    bundle := w.Eval("w7_json_parity.js", js_src) else { return }
    payload := w.Eval("w7_json_p2.js", "payload;") else { return }
    _ = bundle
    js_str_w := w.Eval("w7_json_str.js", "JSON.stringify(payload);") else { return }
    var wire_bytes := List[u8].New(&sc)
    wrote := w.StringifyJsonUtf8To(payload, mut wire_bytes) else { return }
    if !wrote { return }
    js_opt := w.StringViewBytes(js_str_w, &sc) else { return }
    js_view := js_opt else { return }
    js_raw := match js_view {
        CapiStrView.Borrowed(bytes: b) { b }
        CapiStrView.Copied(bytes: b) { b }
    }
    if wire_bytes.Len() != js_raw.Len() { return }
    for i in 0..wire_bytes.Len() {
        if wire_bytes.Items()[i] != js_raw[i] { return }
    }
    cyc_ok := w.Eval("w7_json_cyc.js", "cycThrew;") else { return }
    // Verify expected substrings for boundary numbers and 9..16B strings.
    wire_str := str.From(wire_bytes.Items()) else { return }
    if !wire_str.Has("\"iNegMin\":-2147483648") ||
        !wire_str.Has("\"s16\":\"1234567890123456\"") ||
        !wire_str.Has("\"s16Esc\":\"12345678\\\"0123456\"") ||
        !wire_str.Has("\"dNegZero\":0") ||
        !wire_str.Has("\"dNaN\":null") ||
        !wire_str.Has("\"arrAny\":[\"industrial\",42,true,false,null,null,\"1234567890123456\",{\"a\":1}]") {
        return
    }
    hv := w.VerifyHeap() else { return }
    st.ok = cyc_ok == word.True && hv == 0
}

W7JsonParityEngineBody(e: mut Engine, sc: &Scope, st: mut W7PerfState) {
    _ = sc
    var c := e.NewCluster(st.a, ClusterOptions.Default()) else { return }
    _ = c.Enter(&*e, st.a, none, st, W7JsonParityBody) else {
        c.Close(e)
        return
    }
    c.Close(e)
}

test "JSON stringify fast-room recovery, 9..16B SWAR, FormThin, AppendDouble/AppendU32, and KindPackedAny" (sys: &System) {
    var st := W7PerfState(a: sys.arena, ok: false, invoice_ns: 0, catalog_ns: 0, aggregate_ns: 0, catalog_bytes: 0)
    var opts := Options.Default()
    opts.checks.stress = halo.StressVerifyHeap
    RunWithHeap[mut W7PerfState](sys.arena, sys.heap, sys.io, opts, mut st, W7JsonParityEngineBody) else {
        Assert(false)
        return
    }
    Assert(st.ok)
}

struct W7CtxTracker {
    active_tok: atomic.Atomic[u64]
    wakes: atomic.Atomic[u32]
    snapshots: atomic.Atomic[u32]
    enters: atomic.Atomic[u32]
    leaves: atomic.Atomic[u32]
    seen_mask: atomic.Atomic[u64]
}

W7TrackWake(host: ?dyn.SharedRef, ctx: u64) {
    _ = ctx
    if h := host {
        _ = h.Get[W7CtxTracker]().wakes.FetchAdd(1, atomic.AcqRel)
    }
}

W7TrackSnapshot(host: ?dyn.SharedRef, ctx: u64): u64 {
    _ = ctx
    if h := host {
        tr := h.Get[W7CtxTracker]()
        _ = tr.snapshots.FetchAdd(1, atomic.AcqRel)
        return tr.active_tok.Load(atomic.Acquire)
    }
    return 0
}

W7TrackEnter(host: ?dyn.SharedRef, ctx: u64, tok: u64): u64 {
    _ = ctx
    if h := host {
        tr := h.Get[W7CtxTracker]()
        _ = tr.enters.FetchAdd(1, atomic.AcqRel)
        _ = tr.seen_mask.FetchOr(tok, atomic.AcqRel)
        return tr.active_tok.Swap(tok, atomic.AcqRel)
    }
    return 0
}

W7TrackLeave(host: ?dyn.SharedRef, ctx: u64, prior: u64) {
    _ = ctx
    if h := host {
        tr := h.Get[W7CtxTracker]()
        _ = tr.leaves.FetchAdd(1, atomic.AcqRel)
        tr.active_tok.Store(prior, atomic.Release)
    }
}

view struct W7CtxCase {
    a: &Arena
    tr: &W7CtxTracker
    ok: bool
}

W7CtxBody(w: mut Inside, c: mut W7CtxCase) {
    _ = w.Eval("w7_ctx_setup.js", """
    let log = [];
    async function step(tag, p) {
        const v = await p;
        log.push(tag + ":" + v + ":" + __w7_cur_tok());
        return v * 2;
    }
    async function bundle(tag) {
        const [a, b] = await Promise.all([step(tag + "A", 10), step(tag + "B", Promise.resolve(20))]);
        return a + b;
    }
    """) else { return }

    // Set distinct AsyncContext tokens across enqueues, then clear active token to 0 before draining.
    c.tr.active_tok.Store(0x0100, atomic.Release)
    _ = w.Eval("w7_ctx_1.js", "var r1 = bundle('first');") else { return }
    c.tr.active_tok.Store(0x0200, atomic.Release)
    _ = w.Eval("w7_ctx_2.js", "var r2 = bundle('second');") else { return }
    c.tr.active_tok.Store(0x9999, atomic.Release)
    w.MicrotaskCheckpoint() else { return }

    // Active token must be restored to 0x9999 after draining, and each step observed its captured token!
    if c.tr.active_tok.Load(atomic.Acquire) != 0x9999 { return }
    ok := w.Eval("w7_ctx_verify.js", """
    (async () => {
        const v1 = await r1;
        const v2 = await r2;
        return v1 === 60 && v2 === 60 &&
            log.includes("firstA:10:256") && log.includes("firstB:20:256") &&
            log.includes("secondA:10:512") && log.includes("secondB:20:512");
    })();
    """) else { return }
    w.MicrotaskCheckpoint() else { return }
    // Read settled property via JS sync check.
    _ = ok
    _ = w.Eval("w7_ctx_done.js", "var finalOk = false; Promise.all([r1, r2]).then(([v1, v2]) => { finalOk = v1 === 60 && v2 === 60 && log.includes('firstA:10:256') && log.includes('secondB:20:512'); });") else { return }
    w.MicrotaskCheckpoint() else { return }
    final_ok := w.Eval("w7_ctx_final.js", "finalOk;") else { return }
    hv := w.VerifyHeap() else { return }
    c.ok = final_ok == word.True &&
        hv == 0 &&
        c.tr.wakes.Load(atomic.Acquire) > 0 &&
        c.tr.snapshots.Load(atomic.Acquire) > 0 &&
        c.tr.enters.Load(atomic.Acquire) == c.tr.leaves.Load(atomic.Acquire) &&
        (c.tr.seen_mask.Load(atomic.Acquire) & 0x0300) == 0x0300
}

W7HostCurTok(env: mut NativeEnv, fp: u64): word.Value {
    _ = fp
    if hel := env.host_event_loop {
        if h := hel.host {
            return word.BoxInt32(Trunc[i32](h.Get[W7CtxTracker]().active_tok.Load(atomic.Acquire)))
        }
    }
    return word.BoxInt32(-1)
}

W7CtxBodyWithFn(w: mut Inside, c: mut W7CtxCase) {
    desc := MakeSyncHostFnDesc("__w7_cur_tok", 0, true, true, false, false)
    w.DefineHostFunction("__w7_cur_tok", MakeSyncHostFnBindingRaw(desc, W7HostCurTok)) else { return }
    W7CtxBody(w, c)
}

W7CtxEngineBody(e: mut Engine, sc: &Scope, c: mut W7CtxCase into sc) {
    _ = sc
    var cl := e.NewCluster(c.a, ClusterOptions.Default()) else { return }
    href := dyn.SharedRef.Of(c.tr)
    hooks := EnterHooks(
        event_loop: some(HostEventLoopHooks(
            host: some(href),
            ctx: 1,
            wake: some(W7TrackWake),
            on_enqueue_microtask: none,
            drain_microtasks: none,
            async_context_snapshot: some(W7TrackSnapshot),
            async_context_enter: some(W7TrackEnter),
            async_context_leave: some(W7TrackLeave),
        )),
        module_hooks: none,
        promise_rejection: none,
        buffer_host: none,
    )
    _ = cl.EnterWithHooks(&*e, c.a, none, hooks, c, W7CtxBodyWithFn) else {
        cl.Close(e)
        return
    }
    cl.Close(e)
}

test "async/await, Promise.all, and HostEventLoopHooks AsyncContext token propagation under StressVerifyHeap" (sys: &System) {
    var tr := W7CtxTracker(
        active_tok: atomic.Atomic[u64].New(0),
        wakes: atomic.Atomic[u32].New(0),
        snapshots: atomic.Atomic[u32].New(0),
        enters: atomic.Atomic[u32].New(0),
        leaves: atomic.Atomic[u32].New(0),
        seen_mask: atomic.Atomic[u64].New(0),
    )
    var c := W7CtxCase(a: sys.arena, tr: &tr, ok: false)
    var opts := Options.Default()
    opts.checks.stress = halo.StressVerifyHeap
    RunWithHeap[mut W7CtxCase](sys.arena, sys.heap, sys.io, opts, mut c, W7CtxEngineBody) else {
        Assert(false)
        return
    }
    Assert(c.ok)
}
