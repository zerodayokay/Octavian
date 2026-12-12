// Comprehensive native tests for Wave 1 deliverable
// 1. Zero-copy `ExternalMem`-backed `AdoptBuffer` / `NewExternalArrayBuffer` / `NewExternalArrayBufferMut` /
//    `NewExternalArrayBufferWithHost` + full JS/Wasm/Lockdown interop + detach/transfer exact-once finalization.
// 2. 20,000-cycle O(1) free-list slot compaction (`ExternalBufferTable` + `ExternalBytesTable` + `HostExtCbTable`)
//    + Halo GC-driven finalization under `StressVerifyHeap | StressEvacuateAll` (closing TECH_DEBT.md:63,67,70).
// 3. Direct-to-wire `Inside.StringifyJsonUtf8To`: full ECMA-262 parity + ZERO Halo JS string/heap allocation proof.
// 4. `PrebuildObjectShape` / `AllocShapedObject` / monomorphic JS IC reads / moving-GC stress (`StressEvacuateAll`)
//    + `V-042` shape inspection & named projection (`ObjectShapeId`, `InspectObjectShapeLayout`, `ReadObjectSlotDirect`,
//    `ReadObjectOwnDataPropertyFast`, `ReadObjectOwnPropertyByName`) across inline, overflow, getter, dict, Proxy.

import oct_exec.agents
import oct_exec.runtime
import oct_heap.halo
import oct_heap.word
import std.atomic
import std.dyn

struct Vx06Probe {
    seen: atomic.Atomic[u32]
    failed: atomic.Atomic[u32]
    first_fail: atomic.Atomic[u32]
    census_blocks: atomic.Atomic[u64]
}

Vx06Probe.Check(&self, ok: bool) {
    idx := self.seen.FetchAdd(1, atomic.Relaxed) +% 1
    if !ok {
        _ = self.failed.FetchAdd(1, atomic.Relaxed)
        _ = self.first_fail.CompareExchange(0, idx, atomic.AcqRel, atomic.Relaxed)
    }
}

Vx06Probe.Passed(&self): bool {
    return self.failed.Load(atomic.Relaxed) == 0 && self.seen.Load(atomic.Relaxed) > 0
}

Vx06NewProbe(): Vx06Probe {
    return Vx06Probe(
        seen: atomic.Atomic[u32].New(0),
        failed: atomic.Atomic[u32].New(0),
        first_fail: atomic.Atomic[u32].New(0),
        census_blocks: atomic.Atomic[u64].New(99),
    )
}

Vx06BytesEq(a: []u8, b: []u8): bool {
    if a.Len() != b.Len() {
        return false
    }
    for i in 0..a.Len() {
        if a[i] != b[i] {
            return false
        }
    }
    return true
}

Vx06Eval(w: mut Inside, p: &Vx06Probe, name: str, src: str): word.Value {
    return w.Eval(name, src) else {
        p.Check(false)
        word.Undefined
    }
}

// ============================================================================
// Test 1: Zero-copy ExternalMem buffers (AdoptBuffer, Mut, WithHost, Wasm, Lockdown)
// ============================================================================

struct Vx06HostState {
    fin_calls: atomic.Atomic[u32]
    fin_bytes: atomic.Atomic[u64]
    fin_ctx_xor: atomic.Atomic[u64]
    cb_reads: atomic.Atomic[u32]
    cb_writes: atomic.Atomic[u32]
    cb_data: atomic.Spin[[32]u8]
}

Vx06OnFin(host: ?dyn.SharedRef, ctx: u64, byte_len: u64) {
    if h := host {
        st := h.Get[Vx06HostState]()
        _ = st.fin_calls.FetchAdd(1, atomic.AcqRel)
        _ = st.fin_bytes.FetchAdd(byte_len, atomic.AcqRel)
        _ = st.fin_ctx_xor.FetchXor(ctx, atomic.AcqRel)
    }
}

Vx06HostRead(host: ?dyn.SharedRef, ctx: u64, off: u64, dst: mut []u8): bool {
    _ = ctx
    h := host else { return false }
    st := h.Get[Vx06HostState]()
    n := Cast[u64](dst.Len())
    if off > 32 || n > (32 -% off) {
        return false
    }
    _ = st.cb_reads.FetchAdd(1, atomic.AcqRel)
    {
        var g := st.cb_data.Lock()
        defer g.Unlock()
        buf := g.Ref()
        for i in 0..dst.Len() {
            dst[i] = (*buf)[Cast[int](off) + i]
        }
    }
    return true
}

Vx06HostWrite(host: ?dyn.SharedRef, ctx: u64, off: u64, src: []u8): bool {
    _ = ctx
    h := host else { return false }
    st := h.Get[Vx06HostState]()
    n := Cast[u64](src.Len())
    if off > 32 || n > (32 -% off) {
        return false
    }
    _ = st.cb_writes.FetchAdd(1, atomic.AcqRel)
    {
        var g := st.cb_data.Lock()
        defer g.Unlock()
        buf := g.Mut()
        for i in 0..src.Len() {
            (*buf)[Cast[int](off) + i] = src[i]
        }
    }
    return true
}

// Minimal valid WebAssembly module exporting `add(a: i32, b: i32): i32 => a + b`.
const Vx06AddWasmBytes: [41]u8 = [
    0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00,
    0x01, 0x07, 0x01, 0x60, 0x02, 0x7F, 0x7F, 0x01, 0x7F,
    0x03, 0x02, 0x01, 0x00,
    0x07, 0x07, 0x01, 0x03, 0x61, 0x64, 0x64, 0x00, 0x00,
    0x0A, 0x09, 0x01, 0x07, 0x00, 0x20, 0x00, 0x20, 0x01, 0x6A, 0x0B,
]

view struct Vx06ExtCase {
    a: &Arena
    heap: &agents.ProcessHeap
    probe: &Vx06Probe
    host: &Vx06HostState
    lockdown: bool
}

Vx06ExtInside(w: mut Inside, c_ref: mut &Vx06ExtCase) {
    c := *c_ref
    p := c.probe
    h_alloc := c.heap.Alloc()

    // 1. Zero-copy AdoptBuffer(256 KiB HeapList[u8]): ZERO Halo Large-space bytes allocated + live JS mutation!
    big_n := 256 * 1024
    var hl := HeapList[u8].New(h_alloc)
    for i in 0..big_n {
        hl.Push(h_alloc, Trunc[u8]((i + 10) & 0xFF)) else {
            hl.Free(h_alloc)
            p.Check(false)
            return
        }
    }
    large_before := w.env.s.large.LiveBytes()
    ab1 := w.AdoptBuffer(hl, h_alloc, none, 0x101, some(Vx06OnFin)) else {
        hl.Free(h_alloc)
        p.Check(false)
        return
    }
    // Zero-copy proof: 256 KiB payload did NOT allocate any Halo large-space cell!
    p.Check(w.env.s.large.LiveBytes() == large_before)
    if bv1 := w.BytesView(ab1) {
        p.Check(bv1.Len() == big_n && bv1[0] == 10 && bv1[63] == 73 && bv1[big_n - 1] == Trunc[u8]((big_n + 9) & 0xFF))
    } else {
        p.Check(false)
    }
    w.SetGlobal("extAb1", ab1) else {
        p.Check(false)
        return
    }
    r1 := Vx06Eval(
        w,
        p,
        "ext1.js",
        "(() => { const u8 = new Uint8Array(extAb1); const dv = new DataView(extAb1); const okLen = extAb1.byteLength === 262144 && !extAb1.detached; const okRead = u8[0] === 10 && u8[63] === 73; u8[0] = 0xAA; dv.setUint32(4, 0x11223344, true); u8.copyWithin(16, 4, 8); u8[262143] = 0x77; const sl = new Uint8Array(extAb1.slice(16, 20)); const okSlice = sl[0] === 0x44 && sl[1] === 0x33 && sl[2] === 0x22 && sl[3] === 0x11; return (okLen && okRead && okSlice) ? 1 : 0; })()",
    )
    p.Check(word.IsInt32(r1) && word.UnboxInt32(r1) == 1)

    // Verify in-place JS mutations are directly visible through BytesView!
    ab1_live := w.GetGlobal("extAb1") else {
        p.Check(false)
        return
    }
    if bv1b := w.BytesView(ab1_live) {
        p.Check(bv1b[0] == 0xAA && bv1b[4] == 0x44 && bv1b[7] == 0x11 && bv1b[16] == 0x44 && bv1b[big_n - 1] == 0x77)
    } else {
        p.Check(false)
    }

    // Verify JS `ArrayBuffer.prototype.transfer()` copies bytes, detaches original, and fires finalizer ONCE!
    r_tr := Vx06Eval(
        w,
        p,
        "ext_tr.js",
        "(() => { const moved = extAb1.transfer(); const m8 = new Uint8Array(moved); return (extAb1.detached && extAb1.byteLength === 0 && moved.byteLength === 262144 && m8[0] === 0xAA && m8[262143] === 0x77) ? 1 : 0; })()",
    )
    p.Check(word.IsInt32(r_tr) && word.UnboxInt32(r_tr) == 1)
    ab1_det := w.GetGlobal("extAb1") else {
        p.Check(false)
        return
    }
    p.Check(w.BytesView(ab1_det).IsNone())
    p.Check(w.PollBufferFinalizers() == 1)
    p.Check(w.PollBufferFinalizers() == 0)
    p.Check(c.host.fin_calls.Load(atomic.Acquire) == 1)
    p.Check(w.LiveExternalBufferCount() == 0)

    // 2. Callback-backed zero-copy ExternalBufferHost (`NewExternalArrayBufferWithHost`)!
    backing := ExternalBufferHost(
        read_fn: some(Vx06HostRead),
        write_fn: some(Vx06HostWrite),
        on_finalize: some(Vx06OnFin),
    )
    ab_cb := w.NewExternalArrayBufferWithHost(32, backing, 0x202) else {
        p.Check(false)
        return
    }
    p.Check(w.BytesView(ab_cb).IsNone())
    patch: [4]u8 = [0xDE, 0xAD, 0xBE, 0xEF]
    p.Check(w.WriteBufferBytes(ab_cb, 0, &patch))
    w.SetGlobal("cbAb", ab_cb) else {
        p.Check(false)
        return
    }
    r_cb := Vx06Eval(
        w,
        p,
        "ext_cb.js",
        "(() => { const dv = new DataView(cbAb); const u8 = new Uint8Array(cbAb); const ok0 = u8[0] === 0xDE && u8[3] === 0xEF; dv.setUint32(8, 0xCAFEBABE, true); const ok1 = dv.getUint32(8, true) === 0xCAFEBABE; return (ok0 && ok1 && cbAb.byteLength === 32) ? 1 : 0; })()",
    )
    p.Check(word.IsInt32(r_cb) && word.UnboxInt32(r_cb) == 1)
    p.Check(c.host.cb_reads.Load(atomic.Acquire) >= 2 && c.host.cb_writes.Load(atomic.Acquire) >= 2)
    cb_live := w.GetGlobal("cbAb") else {
        p.Check(false)
        return
    }
    p.Check(w.DetachArrayBuffer(cb_live))
    p.Check(c.host.fin_calls.Load(atomic.Acquire) == 2)
    // Second detach must be idempotent (no double finalizer).
    _ = w.DetachArrayBuffer(cb_live)
    p.Check(c.host.fin_calls.Load(atomic.Acquire) == 2)

    // 3. WebAssembly interop on zero-copy AdoptBuffer (skipped in lockdown where Wasm JIT is off).
    if !c.lockdown {
        var whl := HeapList[u8].New(h_alloc)
        whl.Extend(h_alloc, &Vx06AddWasmBytes) else {
            whl.Free(h_alloc)
            p.Check(false)
            return
        }
        wab := w.AdoptBuffer(whl, h_alloc, none, 0x303, some(Vx06OnFin)) else {
            whl.Free(h_alloc)
            p.Check(false)
            return
        }
        w.SetGlobal("wasmAb", wab) else {
            p.Check(false)
            return
        }
        r_wasm := Vx06Eval(
            w,
            p,
            "ext_wasm.js",
            "(() => { const okV = WebAssembly.validate(wasmAb); const mod = new WebAssembly.Module(wasmAb); const inst = new WebAssembly.Instance(mod); return (okV && inst.exports.add(20, 22) === 42) ? 1 : 0; })()",
        )
        p.Check(word.IsInt32(r_wasm) && word.UnboxInt32(r_wasm) == 1)
        // Leave `wasmAb` live until agent teardown so FinalizeAll fires finalizer #3 once!
    }
    hv := w.VerifyHeap() else { u32(1) }
    p.Check(hv == 0 && !w.HeapLost())
}

Vx06ExtEngine(e: mut Engine, sc: &Scope, c: &Vx06ExtCase into sc) {
    _ = sc
    var cl_opts := ClusterOptions.Default()
    cl_opts.lockdown = c.lockdown
    var cl := e.NewCluster(c.a, cl_opts) else {
        c.probe.Check(false)
        return
    }
    hooks := EnterHooks(
        event_loop: none,
        module_hooks: none,
        promise_rejection: none,
        buffer_host: some(dyn.SharedRef.Of(c.host)),
    )
    var cr := c
    census := cl.EnterWithHooks(&*e, c.a, some(601), hooks, mut cr, Vx06ExtInside) else {
        c.probe.Check(false)
        cl.Close(e)
        return
    }
    c.probe.census_blocks.Store(census.leaked_blocks, atomic.Relaxed)
    cl.Close(e)
}

test "OCT-VX-06.1: zero-copy ExternalMem AdoptBuffer, WithHost, Wasm, and lockdown parity" (sys: &System) {
    for mode in 0..2 {
        is_lockdown := mode == 1
        probe := Vx06NewProbe()
        host := Vx06HostState(
            fin_calls: atomic.Atomic[u32].New(0),
            fin_bytes: atomic.Atomic[u64].New(0),
            fin_ctx_xor: atomic.Atomic[u64].New(0),
            cb_reads: atomic.Atomic[u32].New(0),
            cb_writes: atomic.Atomic[u32].New(0),
            cb_data: atomic.Spin[[32]u8].New([0; 32]),
        )
        rc := Vx06ExtCase(a: sys.arena, heap: sys.heap, probe: &probe, host: &host, lockdown: is_lockdown)
        Run[&Vx06ExtCase](sys.arena, sys.io, Options.Default(), &rc, Vx06ExtEngine) else {
            Assert(false)
            return
        }
        if !probe.Passed() {
            sys.PrintErr("OCT-VX-06.1 FAIL (lockdown={l}): seen={s} failed={f} first_fail={ff}\n", (
                l: is_lockdown,
                s: probe.seen.Load(atomic.Relaxed),
                f: probe.failed.Load(atomic.Relaxed),
                ff: probe.first_fail.Load(atomic.Relaxed),
            )) else {}
        }
        Assert(probe.Passed())
        Assert(probe.census_blocks.Load(atomic.Relaxed) == 0)
        if !is_lockdown {
            Assert(host.fin_calls.Load(atomic.Acquire) == 3)
            Assert(host.fin_bytes.Load(atomic.Acquire) == 262144 + 32 + 41)
            Assert(host.fin_ctx_xor.Load(atomic.Acquire) == (0x101 ^ 0x202 ^ 0x303))
        } else {
            Assert(host.fin_calls.Load(atomic.Acquire) == 2)
            Assert(host.fin_bytes.Load(atomic.Acquire) == 262144 + 32)
            Assert(host.fin_ctx_xor.Load(atomic.Acquire) == (0x101 ^ 0x202))
        }
    }
}

// ============================================================================
// Test 2: 20,000-cycle slot compaction + GC-driven finalization under moving-GC stress
// ============================================================================

view struct Vx06CompactCase {
    a: &Arena
    heap: &agents.ProcessHeap
    probe: &Vx06Probe
    host: &Vx06HostState
}

Vx06CompactInside(w: mut Inside, c_ref: mut &Vx06CompactCase) {
    c := *c_ref
    p := c.probe
    h_alloc := c.heap.Alloc()
    backing := ExternalBufferHost(
        read_fn: some(Vx06HostRead),
        write_fn: some(Vx06HostWrite),
        on_finalize: some(Vx06OnFin),
    )

    // 1. 20,000 create/detach cycles across AdoptBuffer, NewExternalArrayBuffer, and NewExternalArrayBufferWithHost.
    var payload: [64]u8 = [0x5A; 64]
    for i in 0..20000 {
        var ab := word.Undefined
        kind := i % 3
        if kind == 0 {
            var hl := HeapList[u8].New(h_alloc)
            hl.Extend(h_alloc, &payload) else {
                hl.Free(h_alloc)
                p.Check(false)
                return
            }
            ab = w.AdoptBuffer(hl, h_alloc, none, Cast[u64](i + 1), some(Vx06OnFin)) else {
                hl.Free(h_alloc)
                p.Check(false)
                return
            }
        } else if kind == 1 {
            ab = w.NewExternalArrayBuffer(&payload, none, Cast[u64](i + 1), some(Vx06OnFin)) else {
                p.Check(false)
                return
            }
        } else {
            ab = w.NewExternalArrayBufferWithHost(32, backing, Cast[u64](i + 1)) else {
                p.Check(false)
                return
            }
        }
        if !w.DetachArrayBuffer(ab) {
            p.Check(false)
            return
        }
    }
    p.Check(c.host.fin_calls.Load(atomic.Acquire) == 20000)
    p.Check(w.LiveExternalBufferCount() == 0)
    // Table capacities MUST stay O(1) bounded (strictly <= 8, never growing linearly to 20,000!).
    p.Check(w.ExternalBufferTableCapacity() <= 8)
    p.Check(w.ExternalBytesTableCapacity() <= 8)
    p.Check(w.ExternalCallbackTableCapacity() <= 8)

    // 2. GC-driven finalization (TECH_DEBT.md:70): allocate 32 unreferenced buffers, trigger full GC, poll!
    var gc_data: [128]u8 = [0x33; 128]
    for j in 0..32 {
        if (j & 1) == 0 {
            var hl := HeapList[u8].New(h_alloc)
            hl.Extend(h_alloc, &gc_data) else {
                hl.Free(h_alloc)
                p.Check(false)
                return
            }
            _ = w.AdoptBuffer(hl, h_alloc, none, Cast[u64](0x9000 + j), some(Vx06OnFin)) else {
                hl.Free(h_alloc)
                p.Check(false)
                return
            }
        } else {
            _ = w.NewExternalArrayBuffer(&gc_data, none, Cast[u64](0x9000 + j), some(Vx06OnFin)) else {
                p.Check(false)
                return
            }
        }
    }
    p.Check(w.LiveExternalBufferCount() == 32)
    w.RequestFullCollection()
    _ = Vx06Eval(w, p, "gc_sweep.js", "let sink = 0; for (let i = 0; i < 400; i++) { const o = { a: i, b: 'x' + i }; sink += o.a; } sink;")
    ran := w.PollBufferFinalizers()
    p.Check(ran == 32)
    p.Check(w.LiveExternalBufferCount() == 0)
    p.Check(w.PollBufferFinalizers() == 0)
    p.Check(c.host.fin_calls.Load(atomic.Acquire) == 20032)
    p.Check(w.ExternalBufferTableCapacity() <= 40)
    p.Check(w.ExternalBytesTableCapacity() <= 40)
    hv := w.VerifyHeap() else { u32(1) }
    p.Check(hv == 0 && !w.HeapLost())
}

Vx06CompactEngine(e: mut Engine, sc: &Scope, c: &Vx06CompactCase into sc) {
    _ = sc
    var cl := e.NewCluster(c.a, ClusterOptions.Default()) else {
        c.probe.Check(false)
        return
    }
    hooks := EnterHooks(
        event_loop: none,
        module_hooks: none,
        promise_rejection: none,
        buffer_host: some(dyn.SharedRef.Of(c.host)),
    )
    var cr := c
    census := cl.EnterWithHooks(&*e, c.a, some(602), hooks, mut cr, Vx06CompactInside) else {
        c.probe.Check(false)
        cl.Close(e)
        return
    }
    c.probe.census_blocks.Store(census.leaked_blocks, atomic.Relaxed)
    cl.Close(e)
}

test "OCT-VX-06.2: 20,000-cycle ExternalMem slot compaction and GC-driven finalization under stress" (sys: &System) {
    probe := Vx06NewProbe()
    host := Vx06HostState(
        fin_calls: atomic.Atomic[u32].New(0),
        fin_bytes: atomic.Atomic[u64].New(0),
        fin_ctx_xor: atomic.Atomic[u64].New(0),
        cb_reads: atomic.Atomic[u32].New(0),
        cb_writes: atomic.Atomic[u32].New(0),
        cb_data: atomic.Spin[[32]u8].New([0; 32]),
    )
    rc := Vx06CompactCase(a: sys.arena, heap: sys.heap, probe: &probe, host: &host)
    var opts := Options.Default()
    opts.checks.stress = halo.StressVerifyHeap | halo.StressEvacuateAll
    Run[&Vx06CompactCase](sys.arena, sys.io, opts, &rc, Vx06CompactEngine) else {
        Assert(false)
        return
    }
    if !probe.Passed() {
        sys.PrintErr("OCT-VX-06.2 FAIL: seen={s} failed={f} first_fail={ff} calls={c}\n", (
            s: probe.seen.Load(atomic.Relaxed),
            f: probe.failed.Load(atomic.Relaxed),
            ff: probe.first_fail.Load(atomic.Relaxed),
            c: host.fin_calls.Load(atomic.Acquire),
        )) else {}
    }
    Assert(probe.Passed())
    Assert(probe.census_blocks.Load(atomic.Relaxed) == 0)
    Assert(host.fin_calls.Load(atomic.Acquire) == 20032)
}

// ============================================================================
// Test 3: Inside.StringifyJsonUtf8To parity + ZERO Halo allocation fast-path proof
// ============================================================================

Vx06CheckJsonCase(w: mut Inside, p: &Vx06Probe, out: mut List[u8], expr: str, expected: ?str) {
    val := Vx06Eval(w, p, "json_case.js", expr)
    out.Clear()
    ok := w.StringifyJsonUtf8To(val, out) else {
        p.Check(false)
        return
    }
    if exp := expected {
        p.Check(ok && Vx06BytesEq(out.Items(), exp.AsBytes()))
    } else {
        p.Check(!ok && out.Len() == 0)
    }
}

Vx06JsonInside(w: mut Inside, p_ref: mut &Vx06Probe) {
    p := *p_ref
    var out := List[u8].New(w.a)

    // 1. Exact parity across primitives, escapes, UTF-8/emoji, lone surrogates, nested objects/arrays, JSON.rawJSON.
    Vx06CheckJsonCase(w, p, mut out, "0", some("0"))
    Vx06CheckJsonCase(w, p, mut out, "-0", some("0"))
    Vx06CheckJsonCase(w, p, mut out, "42", some("42"))
    Vx06CheckJsonCase(w, p, mut out, "-123456", some("-123456"))
    Vx06CheckJsonCase(w, p, mut out, "3.5", some("3.5"))
    Vx06CheckJsonCase(w, p, mut out, "NaN", some("null"))
    Vx06CheckJsonCase(w, p, mut out, "Infinity", some("null"))
    Vx06CheckJsonCase(w, p, mut out, "true", some("true"))
    Vx06CheckJsonCase(w, p, mut out, "false", some("false"))
    Vx06CheckJsonCase(w, p, mut out, "null", some("null"))
    Vx06CheckJsonCase(w, p, mut out, "''", some("\"\""))
    Vx06CheckJsonCase(w, p, mut out, "'a\"b\\\\c\\n\\t\\r\\b\\f\\u0000\\u001f'", some("\"a\\\"b\\\\c\\n\\t\\r\\b\\f\\u0000\\u001f\""))
    Vx06CheckJsonCase(w, p, mut out, "'café 🚀 日本語'", some("\"café 🚀 日本語\""))
    Vx06CheckJsonCase(w, p, mut out, "'\\uD800'", some("\"\\ud800\""))
    Vx06CheckJsonCase(
        w,
        p,
        mut out,
        "({customerId:'cust_42',totalCents:1995,ok:true,tags:['a','b'],nested:{x:1,y:null,skip:undefined,fn:()=>{}}})",
        some("{\"customerId\":\"cust_42\",\"totalCents\":1995,\"ok\":true,\"tags\":[\"a\",\"b\"],\"nested\":{\"x\":1,\"y\":null}}"),
    )
    Vx06CheckJsonCase(w, p, mut out, "[1, undefined, () => {}, Symbol('s'), 'ok', null]", some("[1,null,null,null,\"ok\",null]"))
    Vx06CheckJsonCase(w, p, mut out, "({r: JSON.rawJSON('123.450')})", some("{\"r\":123.450}"))

    // 2. Top-level omitted values (`undefined`, function, Symbol): return `false` AND keep pre-existing `out` intact!
    omitted_exprs: [3]str = ["undefined", "() => 1", "Symbol('k')"]
    for expr in omitted_exprs {
        v := Vx06Eval(w, p, "json_omit.js", expr)
        out.Clear()
        out.Extend("PREFIX:".AsBytes()) else {
            p.Check(false)
            return
        }
        wrote := w.StringifyJsonUtf8To(v, mut out) else {
            p.Check(false)
            return
        }
        p.Check(!wrote && Vx06BytesEq(out.Items(), "PREFIX:".AsBytes()))
    }

    // 3. Slow path: custom `toJSON`, getters, Proxy!
    Vx06CheckJsonCase(w, p, mut out, "({toJSON() { return { ok: 7, msg: 'from-toJSON' }; }})", some("{\"ok\":7,\"msg\":\"from-toJSON\"}"))
    Vx06CheckJsonCase(w, p, mut out, "({toJSON() { return undefined; }})", none)
    Vx06CheckJsonCase(w, p, mut out, "({get a() { return 11; }, b: 22})", some("{\"a\":11,\"b\":22}"))
    Vx06CheckJsonCase(
        w,
        p,
        mut out,
        "new Proxy({x: 1, y: 2}, { get(t, k) { return k === 'y' ? 99 : t[k]; } })",
        some("{\"x\":1,\"y\":99}"),
    )

    // 4. Error paths: BigInt TypeError & circular structure TypeError leave `out` untouched and throw JS TypeError!
    bi_val := Vx06Eval(w, p, "json_bi.js", "({n: 123n})")
    out.Clear()
    out.Extend("KEEP".AsBytes()) else {
        p.Check(false)
        return
    }
    var bi_threw := false
    _ = w.StringifyJsonUtf8To(bi_val, mut out) else err {
        bi_threw = FailureOf(err) == Failure.ThrewRuntime
        false
    }
    p.Check(bi_threw && Vx06BytesEq(out.Items(), "KEEP".AsBytes()))
    bi_exc := w.TakeException()
    bi_info := w.Describe(w.a, bi_exc) else { ExceptionInfo(error_type: "", message: "") }
    p.Check(Vx06BytesEq(bi_info.error_type.AsBytes(), "TypeError".AsBytes()))

    cyc_val := Vx06Eval(w, p, "json_cyc.js", "const c = {a: 1}; c.self = c; c;")
    out.Clear()
    out.Extend("KEEP2".AsBytes()) else {
        p.Check(false)
        return
    }
    var cyc_threw := false
    _ = w.StringifyJsonUtf8To(cyc_val, mut out) else err {
        cyc_threw = FailureOf(err) == Failure.ThrewRuntime
        false
    }
    p.Check(cyc_threw && Vx06BytesEq(out.Items(), "KEEP2".AsBytes()))
    cyc_exc := w.TakeException()
    cyc_info := w.Describe(w.a, cyc_exc) else { ExceptionInfo(error_type: "", message: "") }
    p.Check(Vx06BytesEq(cyc_info.error_type.AsBytes(), "TypeError".AsBytes()))

    // 5. ZERO Halo JS String / Heap allocation proof on the `JsonCleanShapeMeta` fast path!
    payload := Vx06Eval(
        w,
        p,
        "json_fast.js",
        "globalThis.__payload = { id: 1001, customerId: 'cust_abc', totalCents: 4999, paid: true, items: [{ sku: 'A1', qty: 2 }, { sku: 'B2', qty: 5 }] }; globalThis.__payload;",
    )
    expected_fast := "{\"id\":1001,\"customerId\":\"cust_abc\",\"totalCents\":4999,\"paid\":true,\"items\":[{\"sku\":\"A1\",\"qty\":2},{\"sku\":\"B2\",\"qty\":5}]}"
    out.Clear()
    w0 := w.StringifyJsonUtf8To(payload, mut out) else {
        p.Check(false)
        return
    }
    p.Check(w0 && Vx06BytesEq(out.Items(), expected_fast.AsBytes()))

    alloc_top_before := w.env.s.agent_cx.alloc_top
    open_block_before := w.env.s.nursery.OpenBlock()
    old_blocks_before := w.env.s.old.BlockCount()
    large_bytes_before := w.env.s.large.LiveBytes()
    gc_before := w.CollectionCount()
    for _ in 0..100 {
        out.Clear()
        ok := w.StringifyJsonUtf8To(payload, mut out) else {
            p.Check(false)
            return
        }
        if !ok || !Vx06BytesEq(out.Items(), expected_fast.AsBytes()) {
            p.Check(false)
            return
        }
    }
    p.Check(w.env.s.agent_cx.alloc_top == alloc_top_before)
    p.Check(w.env.s.nursery.OpenBlock() == open_block_before)
    p.Check(w.env.s.old.BlockCount() == old_blocks_before)
    p.Check(w.env.s.large.LiveBytes() == large_bytes_before)
    p.Check(w.CollectionCount() == gc_before)
    hv := w.VerifyHeap() else { u32(1) }
    p.Check(hv == 0 && !w.HeapLost())
}

view struct Vx06SimpleCase {
    a: &Arena
    probe: &Vx06Probe
    body: InsideBody[&Vx06Probe]
}

Vx06SimpleEngine(e: mut Engine, sc: &Scope, c: &Vx06SimpleCase into sc) {
    _ = sc
    var cl := e.NewCluster(c.a, ClusterOptions.Default()) else {
        c.probe.Check(false)
        return
    }
    var pr := c.probe
    census := cl.Enter(&*e, c.a, some(603), mut pr, c.body) else {
        c.probe.Check(false)
        cl.Close(e)
        return
    }
    c.probe.census_blocks.Store(census.leaked_blocks, atomic.Relaxed)
    cl.Close(e)
}

test "OCT-VX-06.3: Inside.StringifyJsonUtf8To spec parity and zero-allocation fast path" (sys: &System) {
    probe := Vx06NewProbe()
    rc := Vx06SimpleCase(a: sys.arena, probe: &probe, body: Vx06JsonInside)
    Run[&Vx06SimpleCase](sys.arena, sys.io, Options.Default(), &rc, Vx06SimpleEngine) else {
        Assert(false)
        return
    }
    if !probe.Passed() {
        sys.PrintErr("OCT-VX-06.3 FAIL: seen={s} failed={f} first_fail={ff}\n", (
            s: probe.seen.Load(atomic.Relaxed),
            f: probe.failed.Load(atomic.Relaxed),
            ff: probe.first_fail.Load(atomic.Relaxed),
        )) else {}
    }
    Assert(probe.Passed())
    Assert(probe.census_blocks.Load(atomic.Relaxed) == 0)
}

// ============================================================================
// Test 4: PrebuildObjectShape, AllocShapedObject, monomorphic IC, moving-GC stress, V-042 inspection
// ============================================================================

Vx06InspectOrFail(w: &Inside, p: &Vx06Probe, sid: u32, out: mut List[ShapedFieldDesc]): ?ObjectShapeLayout {
    res := w.InspectObjectShapeLayout(sid, out) else {
        p.Check(false)
        return none
    }
    if res.IsNone() {
        p.Check(false)
    }
    return res
}

Vx06ReadOwnOrFail(w: mut Inside, p: &Vx06Probe, obj: word.Value, name: str): ?word.Value {
    return w.ReadObjectOwnPropertyByName(obj, name) else {
        p.Check(false)
        none
    }
}

Vx06ShapedInside(w: mut Inside, p_ref: mut &Vx06Probe) {
    p := *p_ref

    // 1. PrebuildObjectShapeInfo buckets, idempotence, OwnKeyTable (> 8 fields), and validation rejections!
    empty_fields: [0]str = []
    info0 := w.PrebuildObjectShapeInfo(&empty_fields) else {
        p.Check(false)
        return
    }
    p.Check(info0.shape_id != 0 && info0.inline_cap == 4)

    order_fields: [4]str = ["customerId", "totalCents", "paid", "note"]
    info4 := w.PrebuildObjectShapeInfo(&order_fields) else {
        p.Check(false)
        return
    }
    sid4 := w.PrebuildObjectShape(&order_fields) else {
        p.Check(false)
        return
    }
    p.Check(info4.shape_id == sid4 && info4.inline_cap == 4)

    fields12: [12]str = ["f0", "f1", "f2", "f3", "f4", "f5", "f6", "f7", "f8", "f9", "f10", "f11"]
    info12 := w.PrebuildObjectShapeInfo(&fields12) else {
        p.Check(false)
        return
    }
    p.Check(info12.inline_cap == 16 && w.env.ss.HasOwnKeyTable(info12.shape_id))

    // Rejections: > 64 fields, duplicate field name, canonical array-index key!
    var too_many: [65]str = ["k"; 65]
    var rej_too_many := false
    _ = w.PrebuildObjectShape(&too_many) else {
        rej_too_many = true
        u32(0)
    }
    p.Check(rej_too_many)

    dup_fields: [3]str = ["a", "b", "a"]
    var rej_dup := false
    _ = w.PrebuildObjectShape(&dup_fields) else {
        rej_dup = true
        u32(0)
    }
    p.Check(rej_dup)

    idx_fields: [2]str = ["id", "42"]
    var rej_idx := false
    _ = w.PrebuildObjectShape(&idx_fields) else {
        rej_idx = true
        u32(0)
    }
    p.Check(rej_idx)

    // AllocShapedObject validation rejections: bad shape_id, wrong slot count, sentinel word!
    empty_vals: [0]word.Value = []
    var rej_bad_sid := false
    _ = w.AllocShapedObject(999999, &empty_vals) else {
        rej_bad_sid = true
        word.Undefined
    }
    p.Check(rej_bad_sid)

    var rej_bad_len := false
    bad_slots2: [2]word.Value = [word.BoxInt32(1), word.BoxInt32(2)]
    _ = w.AllocShapedObject(sid4, &bad_slots2) else {
        rej_bad_len = true
        word.Undefined
    }
    p.Check(rej_bad_len)

    var rej_sentinel := false
    bad_sent: [4]word.Value = [word.BoxInt32(1), word.Exc, word.True, word.Null]
    _ = w.AllocShapedObject(sid4, &bad_sent) else {
        rej_sentinel = true
        word.Undefined
    }
    p.Check(rej_sentinel)

    // 2. Allocate 200 pre-shaped objects holding freshly allocated JS Strings (moving-GC stress!), put in JS array!
    arr := w.NewArrayValue(200) else {
        p.Check(false)
        return
    }
    w.SetGlobal("orders", arr) else {
        p.Check(false)
        return
    }
    for i in 0..200 {
        cust_str := w.a.Fmt("cust_{n}", (n: i)) else {
            p.Check(false)
            return
        }
        s_idx := w.env.s.NewFlat(cust_str.AsBytes()) else {
            p.Check(false)
            return
        }
        t_row := runtime.ReserveTopWith(mut w.env, &[word.EncodeStringUnchecked(s_idx)]) else {
            p.Check(false)
            return
        }
        note_val := if (i & 1) == 0 {
            n_idx := w.env.s.NewFlat("vip".AsBytes()) else {
                runtime.Release(mut w.env, t_row)
                p.Check(false)
                return
            }
            word.EncodeStringUnchecked(n_idx)
        } else {
            word.Null
        }
        cust_rooted := t_row.Load(&*w.env.vs, 0)
        runtime.Release(mut w.env, t_row)
        slots: [4]word.Value = [
            cust_rooted,
            word.BoxInt32(Trunc[i32]((i + 1) * 100)),
            word.BoxBool((i & 1) == 0),
            note_val,
        ]
        obj := w.AllocShapedObject(sid4, &slots) else {
            p.Check(false)
            return
        }
        if got_sid := w.ObjectShapeId(obj) {
            p.Check(got_sid == sid4)
        } else {
            p.Check(false)
        }
        t_obj := runtime.ReserveTopWith(mut w.env, &[obj]) else {
            p.Check(false)
            return
        }
        orders_cur := w.GetGlobal("orders") else {
            runtime.Release(mut w.env, t_obj)
            p.Check(false)
            return
        }
        ok_set := w.ObjSetIndexValue(orders_cur, Trunc[u32](Cast[u64](i)), t_obj.Load(&*w.env.vs, 0)) else {
            runtime.Release(mut w.env, t_obj)
            p.Check(false)
            return
        }
        runtime.Release(mut w.env, t_obj)
        p.Check(ok_set)
    }

    // 3. Monomorphic JS property reads + Object.keys order + prototype identity + direct JSON wire serialization!
    js_res := Vx06Eval(
        w,
        p,
        "shaped_read.js",
        "function sumOrders(xs) { let s = 0; for (let i = 0; i < xs.length; i++) { const o = xs[i]; s += o.totalCents; } return s; } const s1 = sumOrders(orders); const s2 = sumOrders(orders); const o0 = orders[0]; const o199 = orders[199]; const okKeys = Object.keys(o0).join(',') === 'customerId,totalCents,paid,note'; const okProto = Object.getPrototypeOf(o0) === Object.prototype; const okVals = o0.customerId === 'cust_0' && o0.totalCents === 100 && o0.paid === true && o0.note === 'vip' && o199.customerId === 'cust_199' && o199.totalCents === 20000 && o199.paid === false && o199.note === null; (s1 === 2010000 && s2 === 2010000 && okKeys && okProto && okVals) ? 1 : 0",
    )
    p.Check(word.IsInt32(js_res) && word.UnboxInt32(js_res) == 1)

    o0_val := Vx06Eval(w, p, "shaped_o0.js", "orders[0]")
    var jout := List[u8].New(w.a)
    jok := w.StringifyJsonUtf8To(o0_val, mut jout) else {
        p.Check(false)
        return
    }
    p.Check(jok && Vx06BytesEq(jout.Items(), "{\"customerId\":\"cust_0\",\"totalCents\":100,\"paid\":true,\"note\":\"vip\"}".AsBytes()))

    // 4. V-042 Shape Inspection & Named Response Projection (reordered keys, overflow slots, getters, dict, Proxy)!
    atom_cid := w.InternAtom("customerId") else {
        p.Check(false)
        return
    }
    atom_cents := w.InternAtom("totalCents") else {
        p.Check(false)
        return
    }
    if cid_bs := w.AtomUtf8Bytes(atom_cid) {
        p.Check(Vx06BytesEq(cid_bs, "customerId".AsBytes()))
    } else {
        p.Check(false)
    }

    // 4a. Reordered JS-returned object with extra secret field (V-042 projection by name, never raw slot order!).
    reord := Vx06Eval(w, p, "a042_reord.js", "({ extraSecret: 'hide', totalCents: 777, customerId: 'c_reord' })")
    reord_sid := w.ObjectShapeId(reord) else {
        p.Check(false)
        return
    }
    p.Check(reord_sid != sid4)
    var desc_list := List[ShapedFieldDesc].New(w.a)
    layout := Vx06InspectOrFail(&*w, p, reord_sid, mut desc_list) else { return }
    p.Check(layout.is_ordinary_plain && !layout.is_dictionary && !layout.has_accessors && desc_list.Len() == 3)
    var cid_slot: u16 = 999
    var cents_slot: u16 = 999
    for fd in desc_list.Items() {
        if fd.key_atom == atom_cid && !fd.is_accessor && fd.is_enumerable {
            cid_slot = fd.slot
        } else if fd.key_atom == atom_cents && !fd.is_accessor && fd.is_enumerable {
            cents_slot = fd.slot
        }
    }
    p.Check(cid_slot == 2 && cents_slot == 1)
    if v_cents := w.ReadObjectSlotDirect(reord, reord_sid, cents_slot) {
        p.Check(word.IsInt32(v_cents) && word.UnboxInt32(v_cents) == 777)
    } else {
        p.Check(false)
    }
    p.Check(w.ReadObjectSlotDirect(reord, sid4, cents_slot).IsNone())
    if v_fast := w.ReadObjectOwnDataPropertyFast(reord, atom_cents) {
        p.Check(word.IsInt32(v_fast) && word.UnboxInt32(v_fast) == 777)
    } else {
        p.Check(false)
    }

    // 4b. Overflow slots (70 properties > MaxInlineCap 64)!
    ov_obj := Vx06Eval(w, p, "a042_ov.js", "const o = {}; for (let i = 0; i < 70; i++) o['p' + i] = i * 3; o;")
    ov_sid := w.ObjectShapeId(ov_obj) else {
        p.Check(false)
        return
    }
    ov_layout := Vx06InspectOrFail(&*w, p, ov_sid, mut desc_list) else { return }
    p.Check(!ov_layout.is_dictionary && ov_layout.prop_count == 70 && desc_list.Len() == 70)
    atom_p69 := w.InternAtom("p69") else {
        p.Check(false)
        return
    }
    if v_ov_direct := w.ReadObjectSlotDirect(ov_obj, ov_sid, 69) {
        p.Check(word.IsInt32(v_ov_direct) && word.UnboxInt32(v_ov_direct) == 207)
    } else {
        p.Check(false)
    }
    if v_ov_fast := w.ReadObjectOwnDataPropertyFast(ov_obj, atom_p69) {
        p.Check(word.IsInt32(v_ov_fast) && word.UnboxInt32(v_ov_fast) == 207)
    } else {
        p.Check(false)
    }
    if v_ov_name := Vx06ReadOwnOrFail(w, p, ov_obj, "p69") {
        p.Check(word.IsInt32(v_ov_name) && word.UnboxInt32(v_ov_name) == 207)
    } else {
        p.Check(false)
    }

    // 4c. Own getter: layout flags `has_accessors`, direct/fast safely refuse, `ReadObjectOwnPropertyByName` invokes getter!
    getter_obj := Vx06Eval(w, p, "a042_get.js", "({ _base: 50, get totalCents() { return this._base + 5; } })")
    g_sid := w.ObjectShapeId(getter_obj) else {
        p.Check(false)
        return
    }
    g_layout := Vx06InspectOrFail(&*w, p, g_sid, mut desc_list) else { return }
    p.Check(g_layout.has_accessors && !g_layout.is_ordinary_plain)
    p.Check(w.ReadObjectSlotDirect(getter_obj, g_sid, 1).IsNone())
    p.Check(w.ReadObjectOwnDataPropertyFast(getter_obj, atom_cents).IsNone())
    if v_get := Vx06ReadOwnOrFail(w, p, getter_obj, "totalCents") {
        p.Check(word.IsInt32(v_get) && word.UnboxInt32(v_get) == 55)
    } else {
        p.Check(false)
    }

    // 4d. Dictionary object (after `delete`), Proxy, and missing / inherited-only property!
    dict_obj := Vx06Eval(w, p, "a042_dict.js", "const d = { a: 1, totalCents: 321, b: 2 }; delete d.a; d;")
    d_sid := w.ObjectShapeId(dict_obj) else {
        p.Check(false)
        return
    }
    d_layout := Vx06InspectOrFail(&*w, p, d_sid, mut desc_list) else { return }
    p.Check(d_layout.is_dictionary && desc_list.Len() == 0)
    p.Check(w.ReadObjectSlotDirect(dict_obj, d_sid, 0).IsNone())
    if v_dict := Vx06ReadOwnOrFail(w, p, dict_obj, "totalCents") {
        p.Check(word.IsInt32(v_dict) && word.UnboxInt32(v_dict) == 321)
    } else {
        p.Check(false)
    }
    p.Check(Vx06ReadOwnOrFail(w, p, dict_obj, "noSuchField").IsNone())
    p.Check(Vx06ReadOwnOrFail(w, p, reord, "toString").IsNone())

    px_obj := Vx06Eval(w, p, "a042_px.js", "new Proxy({ totalCents: 888 }, {})")
    if v_px := Vx06ReadOwnOrFail(w, p, px_obj, "totalCents") {
        p.Check(word.IsInt32(v_px) && word.UnboxInt32(v_px) == 888)
    } else {
        p.Check(false)
    }

    hv := w.VerifyHeap() else { u32(1) }
    p.Check(hv == 0 && !w.HeapLost())
}

test "OCT-VX-06.4: PrebuildObjectShape, AllocShapedObject, monomorphic IC, moving-GC stress, V-042 inspection" (sys: &System) {
    probe := Vx06NewProbe()
    rc := Vx06SimpleCase(a: sys.arena, probe: &probe, body: Vx06ShapedInside)
    var opts := Options.Default()
    opts.checks.stress = halo.StressVerifyHeap | halo.StressEvacuateAll
    Run[&Vx06SimpleCase](sys.arena, sys.io, opts, &rc, Vx06SimpleEngine) else {
        Assert(false)
        return
    }
    if !probe.Passed() {
        sys.PrintErr("OCT-VX-06.4 FAIL: seen={s} failed={f} first_fail={ff}\n", (
            s: probe.seen.Load(atomic.Relaxed),
            f: probe.failed.Load(atomic.Relaxed),
            ff: probe.first_fail.Load(atomic.Relaxed),
        )) else {}
    }
    Assert(probe.Passed())
    Assert(probe.census_blocks.Load(atomic.Relaxed) == 0)
}
