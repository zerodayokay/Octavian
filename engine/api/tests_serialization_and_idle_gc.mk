// Why: Check 3-mask HTML SIMD/SWAR escaping, Array.prototype.push grow/widen, uniform JSON array serialization, and idle memory/GC behavior.
// What: Verifies edge cases, GC moving soundness (`StressGcEveryAlloc` / `StressVerifyHeap`), and RSS trim bounds across `Inside` and `Cluster`.
// How: Drives real JS workloads and `NativeAppendStringBytesToEmbedBuf` / `StringifyJsonUtf8To` / `NewArrayBufferFromBytes` / `TrimIdle` with `VerifyHeap() == 0`.

import oct_heap.halo
import oct_heap.word

const W8HalfMega: int = 512 * 1024
const W8TwoMega: u64 = 2 * 1024 * 1024
const W8ChunkCount: int = 12

struct W8TestCase {
    a: &Arena
    ok: bool
}

HostW8Escape(env: mut NativeEnv, fp: u64): word.Value {
    v := CapiFrameArg(&*env, fp, 0)
    env.embed_buf.Clear()
    rc := NativeAppendStringBytesToEmbedBuf(env, v, true)
    if rc != EmbedBufOk {
        return word.Undefined
    }
    var sc := env.scratch.Sub() else {
        return word.Undefined
    }
    defer sc.Free()
    snap := sc.Slice[u8](env.embed_buf.Len()) else {
        return word.Undefined
    }
    (mut snap[..]).CopyFrom(env.embed_buf.Items())
    return NativeBoxUtf8BytesInEnv(env, snap[..])
}

W8HtmlEscapingBody(w: mut Inside, c: mut W8TestCase) {
    desc := MakeSyncHostFnDesc("__w8_esc", 1, true, true, false, false)
    w.DefineHostFunction("__w8_esc", MakeSyncHostFnBindingRaw(desc, HostW8Escape)) else { return }

    // Exercise 0B, 1..8B (SWAR), 9..16B, 17..32B (16B SIMD), 33..64B (32B SIMD),
    // boundary ASCII bytes around `"`, `&`, `'`, `<`, `>`, and WTF-8 lone surrogates.
    js := """
    const cases = [
        ["", ""],
        ["a", "a"],
        ["SKU-1234", "SKU-1234"],
        ["a&b", "a&amp;b"],
        ["a'b", "a&#39;b"],
        ["a\\"b", "a&quot;b"],
        ["a<b", "a&lt;b"],
        ["a>b", "a&gt;b"],
        ["!#%(=?;@", "!#%(=?;@"],
        ["0123456789abcdef", "0123456789abcdef"],
        ["0123456789abcde<", "0123456789abcde&lt;"],
        ["0123456789abcdef0123456789abcdef", "0123456789abcdef0123456789abcdef"],
        ["0123456789abcdef0123456789abcde&0123", "0123456789abcdef0123456789abcde&amp;0123"],
        ["\\"&'<>0123456789abcdef0123456789abcdef", "&quot;&amp;&#39;&lt;&gt;0123456789abcdef0123456789abcdef"],
        ["hi\\uD800<x>", "hi\\uFFFD&lt;x&gt;"],
    ];
    let ok = true;
    for (let i = 0; i < cases.length; i++) {
        if (__w8_esc(cases[i][0]) !== cases[i][1]) ok = false;
    }
    ok;
    """
    res := w.Eval("w8_html_escape.js", js) else { return }
    hv := w.VerifyHeap() else { return }
    c.ok = res == word.True && hv == 0
}

W8HtmlEscapingEngine(e: mut Engine, sc: &Scope, c: mut W8TestCase into sc) {
    _ = sc
    var cl := e.NewCluster(c.a, ClusterOptions.Default()) else { return }
    _ = cl.Enter(&*e, c.a, none, c, W8HtmlEscapingBody) else {
        cl.Close(e)
        return
    }
    cl.Close(e)
}

test "3-mask 32B/16B SIMD + 8B SWAR HTML escaping boundaries under StressGcEveryAlloc" (sys: &System) {
    var c := W8TestCase(a: sys.arena, ok: false)
    var opts := Options.Default()
    opts.checks.stress = halo.StressGcEveryAlloc
    RunWithHeap[mut W8TestCase](sys.arena, sys.heap, sys.io, opts, mut c, W8HtmlEscapingEngine) else {
        Assert(false)
        return
    }
    Assert(c.ok)
}

W8PushAndStringBody(w: mut Inside, c: mut W8TestCase) {
    js := """
    function buildRows(n) {
        const objs = [];
        const strs = [];
        const ints = [];
        const mixed = [];
        for (let i = 0; i < n; i++) {
            ints.push(i);
            objs.push({ idx: i, tag: String("row-" + i) });
            strs.push(String(i));
            mixed.push((i & 1) === 0 ? i : { k: i });
        }
        return ints.length === n && objs.length === n && strs.length === n && mixed.length === n &&
            objs[n - 1].tag === ("row-" + (n - 1)) && strs[n - 1] === String(n - 1) &&
            String("direct") === "direct";
    }
    let ok = true;
    for (let r = 0; r < 60; r++) {
        if (!buildRows(250)) ok = false;
    }
    // Verify Array.prototype[idx] guard stays intact after warm push loops.
    const guarded = [];
    Object.defineProperty(Array.prototype, 0, {
        set(v) { this._hooked = v * 2; },
        configurable: true,
    });
    guarded.push(21);
    delete Array.prototype[0];
    ok && guarded._hooked === 42;
    """
    res := w.Eval("w8_push_string.js", js) else { return }
    hv := w.VerifyHeap() else { return }
    c.ok = res == word.True && hv == 0
}

W8PushAndStringEngine(e: mut Engine, sc: &Scope, c: mut W8TestCase into sc) {
    _ = sc
    var cl := e.NewCluster(c.a, ClusterOptions.Default()) else { return }
    _ = cl.Enter(&*e, c.a, none, c, W8PushAndStringBody) else {
        cl.Close(e)
        return
    }
    cl.Close(e)
}

test "Helios Array.prototype.push multi-kind grow, String(x) fast path, and setter safety under StressVerifyHeap" (sys: &System) {
    var c := W8TestCase(a: sys.arena, ok: false)
    var opts := Options.Default()
    opts.checks.stress = halo.StressVerifyHeap
    RunWithHeap[mut W8TestCase](sys.arena, sys.heap, sys.io, opts, mut c, W8PushAndStringEngine) else {
        Assert(false)
        return
    }
    Assert(c.ok)
}

W8JsonUniformArrayBody(w: mut Inside, c: mut W8TestCase) {
    // Nested sub-object (`meta`) has a distinct shape from the array element itself (`item`),
    // verifying `u_sid` stays pinned to the outer array element's shape and handles heterogeneous fallback.
    js := """
    const items = [];
    for (let i = 0; i < 400; i++) {
        items.push({
            id: i,
            sku: "SKU-" + i,
            meta: { w: i + 1, ok: (i & 1) === 0 },
        });
    }
    const mixed = [
        { id: 1, sku: "a", meta: { w: 2, ok: true } },
        { id: 2, sku: "b", meta: { w: 3, ok: false } },
        null,
        { id: 3, sku: "c", extra: 99, meta: { w: 4, ok: true } },
        { id: 4, sku: "d", meta: { w: 5, ok: true } },
    ];
    const obj = { items, mixed };
    const expect = JSON.stringify(obj);
    globalThis.__w8_obj = obj;
    globalThis.__w8_exp = expect;
    """
    _ = w.Eval("w8_json_uniform.js", js) else { return }
    obj := w.Eval("w8_json_obj.js", "globalThis.__w8_obj") else { return }
    exp := w.Eval("w8_json_exp.js", "globalThis.__w8_exp") else { return }
    var sc := w.env.scratch.Sub() else { return }
    defer sc.Free()
    var out := List[u8].New(&sc)
    if !(w.StringifyJsonUtf8To(obj, mut out) else { return }) { return }
    var out2 := List[u8].New(&sc)
    if !(w.StringifyJsonUtf8To(obj, mut out2) else { return }) { return }
    exp_opt := w.StringViewBytes(exp, &sc) else { return }
    exp_view := exp_opt else { return }
    exp_bytes := match exp_view {
        CapiStrView.Borrowed(bytes: b) { b }
        CapiStrView.Copied(bytes: b) { b }
    }
    if out.Len() != exp_bytes.Len() || out2.Len() != exp_bytes.Len() { return }
    for i in 0..exp_bytes.Len() {
        if out.Items()[i] != exp_bytes[i] || out2.Items()[i] != exp_bytes[i] { return }
    }
    hv := w.VerifyHeap() else { return }
    c.ok = hv == 0
}

W8JsonUniformArrayEngine(e: mut Engine, sc: &Scope, c: mut W8TestCase into sc) {
    _ = sc
    var cl := e.NewCluster(c.a, ClusterOptions.Default()) else { return }
    _ = cl.Enter(&*e, c.a, none, c, W8JsonUniformArrayBody) else {
        cl.Close(e)
        return
    }
    cl.Close(e)
}

test "uniform KindPackedRef32 JSON stringify with nested shapes and heterogeneous elements" (sys: &System) {
    var c := W8TestCase(a: sys.arena, ok: false)
    RunWithHeap[mut W8TestCase](sys.arena, sys.heap, sys.io, Options.Default(), mut c, W8JsonUniformArrayEngine) else {
        Assert(false)
        return
    }
    Assert(c.ok)
}

W8LargeAndAggregateBody(w: mut Inside, c: mut W8TestCase) {
    var sc := w.env.scratch.Sub() else { return }
    defer sc.Free()
    payload := sc.Slice[u8](W8HalfMega) else { return }
    for _ in 0..W8ChunkCount {
        ab := w.NewArrayBufferFromBytes(payload[..]) else { return }
        if !word.IsObject(ab) { return }
    }
    res := w.Eval("w8_agg.js", """
    async function runAgg() {
        const [a, b, c] = await Promise.all([
            Promise.resolve({ id: 1 }),
            Promise.resolve({ stock: 9 }),
            Promise.resolve({ price: 42 }),
        ]);
        return JSON.stringify({ profile: a, inventory: b, pricing: c, total: 1 });
    }
    var w8AggOut = "";
    runAgg().then((s) => { w8AggOut = s; });
    """) else { return }
    _ = res
    w.MicrotaskCheckpoint() else { return }
    out := w.Eval("w8_agg_check.js", "w8AggOut === '{\"profile\":{\"id\":1},\"inventory\":{\"stock\":9},\"pricing\":{\"price\":42},\"total\":1}'") else { return }
    tr := w.TrimIdle() else { return }
    hv := w.VerifyHeap() else { return }
    c.ok = out == word.True && tr.held_after == 0 && w.env.s.large.CommittedFreeBytes() <= W8TwoMega && hv == 0
}

W8LargeAndAggregateEngine(e: mut Engine, sc: &Scope, c: mut W8TestCase into sc) {
    _ = sc
    var cl := e.NewCluster(c.a, ClusterOptions.Default()) else { return }
    _ = cl.Enter(&*e, c.a, none, c, W8LargeAndAggregateBody) else {
        cl.Close(e)
        return
    }
    cl.Close(e)
}

test "512 KiB ArrayBuffer GC IsPointerFree, 2 MiB runtime large cache bound, Promise.all + DefineNamed, and TrimIdle" (sys: &System) {
    var c := W8TestCase(a: sys.arena, ok: false)
    var opts := Options.Default()
    opts.checks.stress = halo.StressVerifyHeap
    RunWithHeap[mut W8TestCase](sys.arena, sys.heap, sys.io, opts, mut c, W8LargeAndAggregateEngine) else {
        Assert(false)
        return
    }
    Assert(c.ok)
}
