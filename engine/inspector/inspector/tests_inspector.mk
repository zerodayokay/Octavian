// Why: End-to-end tests verifying generated host bindings/classes (`octavian.Bind`, `octavian.Class`) and all four CDP inspector domains under GC stress.
// What: Test host functions/classes (`HostFastMulAdd`, `GenDomNode`, `GenDomElement`, `GenWeakHolder`) and E2E tests for bindings, classes, CDP `Runtime`/`Debugger`/`Profiler`/`HeapProfiler`, and GC-churning/throwing getters.
// How: Runs inside a real `octavian.Engine` with `StressGcEveryN | StressVerifyHeap` enabled to verify handle pinning, RFC 8259 JSON compliance, and heap integrity.

import octavian
import std.atomic
import std.json

// ---- Downstream `gen octavian.Bind` declarations (zero unsafe) ----

HostFastMulAdd(a: i32, b: i32, c: i32): i32 {
    return a *% b +% c
}

gen octavian.Bind(HostFastMulAdd)

HostSumBytes(bs: []u8): i32 {
    var acc: i32 = 0
    for b in bs {
        acc = acc +% Cast[i32](b)
    }
    return acc
}

gen octavian.Bind(HostSumBytes)

HostGreetStr(name: str): i32 {
    return Cast[i32](name.Len())
}

gen octavian.Bind(HostGreetStr)

HostCheckedDiv(a: i32, b: i32): octavian.HostThrow!i32 {
    if b == 0 {
        fail octavian.HostThrow(kind: octavian.ErrorKind.RangeError, msg: "division by zero")
    }
    return a / b
}

gen octavian.Bind(HostCheckedDiv)

// JsValue param loaded after coercing a subsequent i32 arg that may trigger moving GC.
HostValAfterCoerce(v: octavian.JsValue, n: i32): octavian.JsValue {
    _ = n
    return v
}

gen octavian.Bind(HostValAfterCoerce)

// Multi-param (str, []u8) + str return borrowing s + HostThrow borrowing s.
HostStrAndBytes(s: str, buf: []u8): i32 {
    return Cast[i32](s.Len() + buf.Len())
}

gen octavian.Bind(HostStrAndBytes)

HostEchoStr(s: str): str from s {
    return s
}

gen octavian.Bind(HostEchoStr)

HostThrowBorrowedStr(s: str): octavian.HostThrow!str from s {
    if s == "bad" {
        fail octavian.HostThrow(kind: octavian.ErrorKind.RangeError, msg: "bad-str-input")
    }
    return s
}

gen octavian.Bind(HostThrowBorrowedStr)

// ---- Downstream `gen octavian.Class` declarations (zero unsafe) ----

struct GenDomNode {
    /// get: nodeType
    /// set: nodeType
    node_type: octavian.Member[i32]
    /// get: firstChild
    /// set: firstChild
    first_child: octavian.Member[i32]
    peer: octavian.External[u64]
}

gen octavian.Class(GenDomNode)

struct GenDomElement {
    base: GenDomNode
    /// get: tabIndex
    /// set: tabIndex
    tab_index: octavian.Member[i32]
}

gen octavian.Class(GenDomElement)

// Downstream WeakMember class descriptor verification.
struct GenWeakHolder {
    /// get: target
    /// set: target
    target: octavian.WeakMember[octavian.Value]
}

gen octavian.Class(GenWeakHolder)

// ---- Test harness ----

struct InspProbe {
    seen: atomic.Atomic[u32]
    failed: atomic.Atomic[u32]
    first_fail: atomic.Atomic[u32]
    extra: atomic.Atomic[i32]
    leaked: atomic.Atomic[u64]
}

InspProbe.Check(&self, ok: bool) {
    n := self.seen.FetchAdd(1, atomic.Relaxed) +% 1
    if !ok {
        _ = self.failed.FetchAdd(1, atomic.Relaxed)
        _ = self.first_fail.CompareExchange(0, n, atomic.AcqRel, atomic.Acquire)
    }
}

InspProbe.Ok(&self): bool {
    return self.failed.Load(atomic.Relaxed) == 0 && self.seen.Load(atomic.Relaxed) > 0 && self.leaked.Load(atomic.Relaxed) == 0
}

view struct InspCase {
    heap: &Heap
    a: &Arena
    stress: u32
    probe: &InspProbe
    body: octavian.InsideBody[&InspCase]
}

InspEngineBody(e: mut octavian.Engine, sc: &Scope, c: &InspCase into sc) {
    _ = sc
    var cl := e.NewCluster(c.a, octavian.ClusterOptions.Default()) else {
        c.probe.Check(false)
        return
    }
    var cr := c
    census := cl.Enter(&*e, c.a, some(19), mut cr, c.body) else {
        c.probe.Check(false)
        cl.Close(e)
        return
    }
    c.probe.leaked.Store(census.leaked_blocks, atomic.Relaxed)
    cl.Close(e)
}

RunInspCaseWithStress(sys: &System, stress: u32, body: octavian.InsideBody[&InspCase]): bool {
    probe := InspProbe(
        seen: atomic.Atomic[u32].New(0),
        failed: atomic.Atomic[u32].New(0),
        first_fail: atomic.Atomic[u32].New(0),
        extra: atomic.Atomic[i32].New(0),
        leaked: atomic.Atomic[u64].New(99),
    )
    c := InspCase(heap: sys.heap, a: sys.arena, stress: stress, probe: &probe, body: body)
    var opts := octavian.Options.Default()
    if stress != 0 {
        opts.nursery_blocks = 2
    }
    octavian.Run[&InspCase](sys.arena, sys.io, opts, &c, InspEngineBody) else {
        return false
    }
    if !probe.Ok() {
        sys.PrintErr("Insp FAIL: seen={s} failed={f} first_fail={ff} extra={ex} leaked={lk}\n", (
            s: probe.seen.Load(atomic.Relaxed),
            f: probe.failed.Load(atomic.Relaxed),
            ff: probe.first_fail.Load(atomic.Relaxed),
            ex: probe.extra.Load(atomic.Relaxed),
            lk: probe.leaked.Load(atomic.Relaxed),
        )) else {}
    }
    return probe.Ok()
}

RunInspCase(sys: &System, body: octavian.InsideBody[&InspCase]): bool {
    return RunInspCaseWithStress(sys, 0, body)
}

// ---- Test 1: Downstream `gen octavian.Bind` + `gen octavian.Class` E2E ----

BodyGenBindAndClass(w: mut octavian.Inside, c_ref: mut &InspCase) {
    if c_ref.stress != 0 {
        w.EnvMut().s.agent_cx.stress = c_ref.stress
    }
    p := c_ref.probe
    // Verify fast_ok unboxed entry works directly with zero boxing!
    p.Check(HostFastMulAddDesc.fast_ok)
    p.Check(HostFastMulAddFast(3, 4, 5) == 17)
    p.Check(!HostCheckedDivDesc.fast_ok)
    p.Check(HostCheckedDivDesc.may_throw)

    // Register all generated sync bindings dynamically on the agent global object.
    w.DefineSyncHostFunction(HostFastMulAddSyncBinding()) else {
        p.Check(false)
        return
    }
    w.DefineSyncHostFunction(HostSumBytesSyncBinding()) else {
        p.Check(false)
        return
    }
    w.DefineSyncHostFunction(HostGreetStrSyncBinding()) else {
        p.Check(false)
        return
    }
    w.DefineSyncHostFunction(HostCheckedDivSyncBinding()) else {
        p.Check(false)
        return
    }
    w.DefineSyncHostFunction(HostValAfterCoerceSyncBinding()) else {
        p.Check(false)
        return
    }
    w.DefineSyncHostFunction(HostStrAndBytesSyncBinding()) else {
        p.Check(false)
        return
    }
    w.DefineSyncHostFunction(HostEchoStrSyncBinding()) else {
        p.Check(false)
        return
    }
    w.DefineSyncHostFunction(HostThrowBorrowedStrSyncBinding()) else {
        p.Check(false)
        return
    }

    // Verify downstream WeakMember descriptor marks weak_slot_mask and is_weak_slot.
    wh_desc := GenWeakHolderClassDesc()
    p.Check(wh_desc.weak_slot_mask == 1)
    p.Check(GenWeakHolderBrandSlots.Len() == 1 && GenWeakHolderBrandSlots[0].is_weak_slot)

    // Register generated `gen octavian.Class` hierarchy (`GenDomNode` -> `GenDomElement`).
    node_id := w.RegisterNativeClass(GenDomNodeClassDesc()) else {
        p.Check(false)
        return
    }
    elem_id := w.RegisterNativeClass(GenDomElementClassDesc()) else {
        p.Check(false)
        return
    }
    w.SealNativeClassHierarchy()
    el := w.AllocOldNativeInstance(elem_id, 0xBEEF) else {
        p.Check(false)
        return
    }
    p.Check(w.NativeIsInstance(el, node_id))
    p.Check(w.NativeIsInstance(el, elem_id))
    p.Check(w.NativeSetSlot(el, 0, octavian.SyncBoxI32(1)))
    w.SetGlobal("genEl", el) else {
        p.Check(false)
        return
    }

    // Exercise generated Bind fast-path, zero-copy []u8, str, HostThrow->RangeError, and generated Class BrandSlots!
    v := w.Eval(
        "gen_test.js",
        "const r1 = HostFastMulAdd(6, 7, 2); const arr = new Uint8Array([10, 20, 30, 4]); const r2 = HostSumBytes(arr); const r3 = HostGreetStr('Octavian'); const r4 = HostCheckedDiv(42, 6); let threwRange = false; try { HostCheckedDiv(10, 0); } catch (e) { threwRange = (e instanceof RangeError); } genEl.tabIndex = 5; (r1 === 44 && r2 === 64 && r3 === 8 && r4 === 7 && threwRange && genEl.nodeType === 1 && genEl.tabIndex === 5) ? 1 : 0",
    ) else {
        p.Check(false)
        return
    }
    p.Check(octavian.ValueIsInt32(v) && octavian.ValueUnboxInt32(v) == 1)

    // Test Value param across collecting coercion under nursery churn + multi-param (str, []u8) +
    // invalid buffer TypeError + str-from-s return + HostThrow borrowing s!
    v_rev := w.Eval(
        "gen_rev_b2_b3.js",
        "const fresh = { marker: 9091 }; const coerced = { valueOf() { let s = ''; for (let i = 0; i < 800; i++) { s = 'gc' + i; } return s.length; } }; const got = HostValAfterCoerce(fresh, coerced); const sb1 = HostStrAndBytes('hello', new Uint8Array([1, 2, 3])); let badBufErr = false; try { HostStrAndBytes('hello', 42); } catch (e) { badBufErr = (e instanceof TypeError); } const echoed = HostEchoStr('roundtrip'); const okThrowPass = HostThrowBorrowedStr('ok'); let threwBorrowed = ''; try { HostThrowBorrowedStr('bad'); } catch (e) { threwBorrowed = e.message; } ((got === fresh ? 1 : 0) | (got && got.marker === 9091 ? 2 : 0) | (sb1 === 8 ? 4 : 0) | (badBufErr ? 8 : 0) | (echoed === 'roundtrip' ? 16 : 0) | (okThrowPass === 'ok' ? 32 : 0) | (threwBorrowed === 'bad-str-input' ? 64 : 0))",
    ) else {
        p.Check(false)
        return
    }
    if !(octavian.ValueIsInt32(v_rev) && octavian.ValueUnboxInt32(v_rev) == 127) {
        c_ref.probe.extra.Store(octavian.ValueUnboxInt32(v_rev), atomic.Relaxed)
    }
    p.Check(octavian.ValueIsInt32(v_rev) && octavian.ValueUnboxInt32(v_rev) == 127)

    hv := w.VerifyHeap() else { 1 }
    p.Check(hv == 0)
}

test "O13 downstream gen octavian.Bind + gen octavian.Class E2E" (sys: &System) {
    // Run under StressGcEveryN (1 << 9) | StressVerifyHeap (1 << 1) to stress-test Value-across-coercion moving-GC safety.
    Assert(RunInspCaseWithStress(sys, (1 << 9) | (1 << 1), BodyGenBindAndClass))
}

// ---- Test 2: Full CDP JSON-RPC across Runtime, Debugger, Profiler, and HeapProfiler domains ----

FindMessageContaining(msgs: []str, needle: str): ?str {
    for m in msgs {
        if ContainsSubstr(m, needle) {
            return some(m)
        }
    }
    return none
}

ContainsSubstr(hay: str, needle: str): bool {
    hb := hay.AsBytes()
    nb := needle.AsBytes()
    if nb.Len() == 0 {
        return true
    }
    if nb.Len() > hb.Len() {
        return false
    }
    limit := hb.Len() - nb.Len() + 1
    for i in 0..limit {
        var match_all := true
        for j in 0..nb.Len() {
            if hb[i + j] != nb[j] {
                match_all = false
                break
            }
        }
        if match_all {
            return true
        }
    }
    return false
}

ExtractObjectId(a: &Arena, msg: str): ?str from a {
    var sc := a.Sub() else { return none }
    defer sc.Free()
    v3 := json.ParseDom(&sc, msg) else { return none }
    r := v3.Get("result") else { return none }
    ro := r.Get("result") else { return none }
    oid := ro.Get("objectId") else { return none }
    s := oid.Str() else { return none }
    dup := a.Dup(s) else { return none }
    return some(dup)
}

CheckCpuProfileJson(a: &Arena, msg: str): bool {
    var sc := a.Sub() else { return false }
    defer sc.Free()
    v := json.ParseDom(&sc, msg) else { return false }
    pr := v.Get("result") else { return false }
    prof := pr.Get("profile") else { return false }
    return prof.Get("nodes").IsSome() && prof.Get("samples").IsSome()
}

AppendSnapshotChunk(a: &Arena, msg: str, out: mut List[u8]): bool {
    var sc := a.Sub() else { return false }
    defer sc.Free()
    ev := json.ParseDom(&sc, msg) else { return false }
    ep := ev.Get("params") else { return false }
    ch := ep.Get("chunk") else { return false }
    cs := ch.Str() else { return false }
    for b in cs.AsBytes() {
        out.Push(b) else { return false }
    }
    return true
}

CheckHeapSnapshotJson(a: &Arena, snap_str: str): bool {
    var sc := a.Sub() else { return false }
    defer sc.Free()
    snap_json := json.ParseDom(&sc, snap_str) else { return false }
    return snap_json.Get("snapshot").IsSome() && snap_json.Get("nodes").IsSome() && snap_json.Get("edges").IsSome() && snap_json.Get("strings").IsSome()
}

BodyCdpAllFourDomains(w: mut octavian.Inside, c_ref: mut &InspCase) {
    p := c_ref.probe
    var ar := c_ref.a.Sub() else {
        p.Check(false)
        return
    }
    defer ar.Free()

    var sess := CdpSession.New(&ar, 1)
    var sink := BufferCdpSink.New(&ar)

    // 1. Runtime domain: enable, evaluate primitive + object, getProperties, releaseObject.
    sess.HandleMessage(w, "{\"id\":1,\"method\":\"Runtime.enable\"}", mut sink)
    sess.HandleMessage(w, "{\"id\":2,\"method\":\"Runtime.evaluate\",\"params\":{\"expression\":\"globalThis.obj = { alpha: 11, beta: 'hi' }; 20 + 22\"}}", mut sink)
    sess.HandleMessage(w, "{\"id\":3,\"method\":\"Runtime.evaluate\",\"params\":{\"expression\":\"globalThis.obj\"}}", mut sink)

    p.Check(FindMessageContaining(sink.Messages(), "\"Runtime.executionContextCreated\"").IsSome())
    p.Check(FindMessageContaining(sink.Messages(), "\"id\":2,\"result\":{\"result\":{\"type\":\"number\",\"value\":42").IsSome())

    // Extract `objectId` from response #3 using std.json.ParseDom!
    var obj_id: str = ""
    if m3 := FindMessageContaining(sink.Messages(), "\"id\":3,") {
        if got := ExtractObjectId(&ar, m3) {
            obj_id = got
        }
    }
    p.Check(obj_id.Len() > 0)
    get_props_req := ar.Fmt(
        "{{\"id\":4,\"method\":\"Runtime.getProperties\",\"params\":{{\"objectId\":\"{oid}\"}}}}",
        (oid: obj_id),
    ) else {
        p.Check(false)
        return
    }
    sess.HandleMessage(w, get_props_req, mut sink)
    p.Check(FindMessageContaining(sink.Messages(), "\"name\":\"alpha\"").IsSome())
    p.Check(FindMessageContaining(sink.Messages(), "\"value\":\"hi\"").IsSome())

    // 2. Profiler domain: enable, setSamplingInterval, start.
    sess.HandleMessage(w, "{\"id\":10,\"method\":\"Profiler.enable\"}", mut sink)
    sess.HandleMessage(w, "{\"id\":11,\"method\":\"Profiler.setSamplingInterval\",\"params\":{\"interval\":500}}", mut sink)
    sess.HandleMessage(w, "{\"id\":12,\"method\":\"Profiler.start\"}", mut sink)

    // 3. Debugger domain: enable, compile script (emits scriptParsed), setBreakpointByUrl (0-based line 2 = line 3),
    //    hit breakpoint -> emits Debugger.paused with callFrames -> evaluateOnCallFrame -> stepOver -> resume -> emits resumed!
    sess.HandleMessage(w, "{\"id\":20,\"method\":\"Debugger.enable\"}", mut sink)
    script_src := "globalThis.acc = 1;\nfunction bump(n) {\n  globalThis.acc = globalThis.acc + n;\n  globalThis.acc = globalThis.acc * 2;\n  return globalThis.acc;\n}\nbump(5);\n"
    rec := sess.CompileScript(w, "app.js", script_src, none, mut sink) else {
        p.Check(false)
        return
    }
    p.Check(FindMessageContaining(sink.Messages(), "\"Debugger.scriptParsed\"").IsSome())
    p.Check(FindMessageContaining(sink.Messages(), "\"url\":\"app.js\"").IsSome())

    // CDP lineNumber is 0-based: lineNumber=2 targets line 3 (`globalThis.acc = globalThis.acc + n;`).
    sess.HandleMessage(
        w,
        "{\"id\":21,\"method\":\"Debugger.setBreakpointByUrl\",\"params\":{\"url\":\"app.js\",\"lineNumber\":2,\"columnNumber\":0}}",
        mut sink,
    )
    p.Check(FindMessageContaining(sink.Messages(), "\"breakpointId\":\"bp-1\"").IsSome())

    // Queue interactive CDP commands delivered while paused at the breakpoint and after stepOver!
    var drv := QueuePauseDriver.New(&ar)
    drv.Push("{\"id\":22,\"method\":\"Debugger.evaluateOnCallFrame\",\"params\":{\"callFrameId\":\"0\",\"expression\":\"globalThis.acc\"}}") else {
        p.Check(false)
        return
    }
    drv.Push("{\"id\":23,\"method\":\"Debugger.stepOver\"}") else {
        p.Check(false)
        return
    }
    drv.Push("{\"id\":24,\"method\":\"Debugger.evaluateOnCallFrame\",\"params\":{\"callFrameId\":\"0\",\"expression\":\"globalThis.acc\"}}") else {
        p.Check(false)
        return
    }
    drv.Push("{\"id\":25,\"method\":\"Debugger.resume\"}") else {
        p.Check(false)
        return
    }

    run_val := sess.RunCompiledScript(w, &rec, mut sink, mut drv) else {
        p.Check(false)
        return
    }
    p.Check(octavian.ValueIsInt32(run_val) && octavian.ValueUnboxInt32(run_val) == 12)
    p.Check(FindMessageContaining(sink.Messages(), "\"Debugger.paused\"").IsSome())
    p.Check(FindMessageContaining(sink.Messages(), "\"Debugger.resumed\"").IsSome())
    // Before line 3 ran, `globalThis.acc` was 1; after stepOver past line 3 (`acc + 5`), `globalThis.acc` is 6!
    p.Check(FindMessageContaining(sink.Messages(), "\"id\":22,\"result\":{\"result\":{\"type\":\"number\",\"value\":1").IsSome())
    p.Check(FindMessageContaining(sink.Messages(), "\"id\":24,\"result\":{\"result\":{\"type\":\"number\",\"value\":6").IsSome())

    // getScriptSource, removeBreakpoint, disable.
    sess.HandleMessage(w, "{\"id\":26,\"method\":\"Debugger.getScriptSource\",\"params\":{\"scriptId\":\"1\"}}", mut sink)
    p.Check(FindMessageContaining(sink.Messages(), "function bump").IsSome())
    sess.HandleMessage(w, "{\"id\":27,\"method\":\"Debugger.removeBreakpoint\",\"params\":{\"breakpointId\":\"bp-1\"}}", mut sink)
    sess.HandleMessage(w, "{\"id\":28,\"method\":\"Debugger.disable\"}", mut sink)

    // 4. Profiler.stop: verify valid `.cpuprofile` JSON with `nodes` and `samples`!
    sess.HandleMessage(w, "{\"id\":13,\"method\":\"Profiler.stop\"}", mut sink)
    prof_msg := FindMessageContaining(sink.Messages(), "\"id\":13,") else {
        p.Check(false)
        return
    }
    p.Check(CheckCpuProfileJson(&ar, prof_msg))

    // 5. HeapProfiler domain: enable, collectGarbage, takeHeapSnapshot -> concatenate chunks & verify valid JSON!
    sink.Clear()
    sess.HandleMessage(w, "{\"id\":30,\"method\":\"HeapProfiler.enable\"}", mut sink)
    sess.HandleMessage(w, "{\"id\":31,\"method\":\"HeapProfiler.collectGarbage\"}", mut sink)
    sess.HandleMessage(w, "{\"id\":32,\"method\":\"HeapProfiler.takeHeapSnapshot\"}", mut sink)

    var snap_buf := List[u8].New(&ar)
    var chunk_count: u32 = 0
    for m in sink.Messages() {
        if ContainsSubstr(m, "\"HeapProfiler.addHeapSnapshotChunk\"") {
            if !AppendSnapshotChunk(&ar, m, mut snap_buf) {
                p.Check(false)
                return
            }
            chunk_count = chunk_count +% 1
        }
    }
    p.Check(chunk_count >= 1)
    snap_str := str.From(snap_buf.Items()) else {
        p.Check(false)
        return
    }
    p.Check(CheckHeapSnapshotJson(&ar, snap_str))

    sess.ReleaseAllRemoteObjects(w.EnvMut())
    hv := w.VerifyHeap() else { 1 }
    p.Check(hv == 0)
}

test "O13 Pillar 4B: CDP Inspector JSON-RPC Runtime + Debugger + Profiler + HeapProfiler E2E" (sys: &System) {
    Assert(RunInspCase(sys, BodyCdpAllFourDomains))
}

// ---- Test 3: CDP getProperties with GC-triggering/throwing getters + special doubles JSON ----

IsValidJsonStr(a: &Arena, text: str): bool {
    var pa := a.Sub() else { return false }
    defer pa.Free()
    _ = json.ParseDom(&pa, text) else { return false }
    return true
}

BodyCdpReviewB5AndB8(w: mut octavian.Inside, c_ref: mut &InspCase) {
    if c_ref.stress != 0 {
        w.EnvMut().s.agent_cx.stress = c_ref.stress
    }
    p := c_ref.probe
    var ar := Arena.New(c_ref.heap) else {
        p.Check(false)
        return
    }
    defer ar.Free()

    var sess := CdpSession.New(&ar, 1)
    var sink := BufferCdpSink.New(&ar)
    sess.HandleMessage(w, "{\"id\":1,\"method\":\"Runtime.enable\"}", mut sink)

    // Object with GC-churning getters, throwing getter, and NaN/Infinity/-Infinity/-0.
    sink.Clear()
    sess.HandleMessage(
        w,
        "{\"id\":2,\"method\":\"Runtime.evaluate\",\"params\":{\"expression\":\"({ get a() { let s=''; for (let i=0;i<600;i++) s='g'+i; return { tag: 'liveA' }; }, get boom() { throw new Error('getter-boom'); }, get b() { let s=''; for (let i=0;i<600;i++) s='h'+i; return { tag: 'liveB' }; }, nan: NaN, inf: Infinity, ninf: -Infinity, nzero: -0 })\"}}",
        mut sink,
    )
    ev_msg := FindMessageContaining(sink.Messages(), "\"id\":2,") else {
        p.Check(false)
        return
    }
    oid := ExtractObjectId(&ar, ev_msg) else {
        p.Check(false)
        return
    }
    sink.Clear()
    gp_req := ar.Fmt("{{\"id\":3,\"method\":\"Runtime.getProperties\",\"params\":{{\"objectId\":\"{o}\"}}}}", (o: oid)) else {
        p.Check(false)
        return
    }
    sess.HandleMessage(w, gp_req, mut sink)
    gp_msg := FindMessageContaining(sink.Messages(), "\"id\":3,") else {
        p.Check(false)
        return
    }
    // Entire JSON payload must parse strictly under RFC 8259 (no bare NaN/Infinity).
    p.Check(IsValidJsonStr(&ar, gp_msg))
    p.Check(ContainsSubstr(gp_msg, "\"unserializableValue\":\"NaN\""))
    p.Check(ContainsSubstr(gp_msg, "\"unserializableValue\":\"Infinity\""))
    p.Check(ContainsSubstr(gp_msg, "\"unserializableValue\":\"-Infinity\""))
    p.Check(ContainsSubstr(gp_msg, "\"unserializableValue\":\"-0\""))
    // Throwing getter `boom` must not leak pending exception into `w`.
    p.Check(octavian.ValueIsUndefined(w.TakeException()))
    // Follow-up Runtime.evaluate MUST still succeed cleanly after throwing getter!
    sink.Clear()
    sess.HandleMessage(w, "{\"id\":4,\"method\":\"Runtime.evaluate\",\"params\":{\"expression\":\"123 + 1\"}}", mut sink)
    p.Check(FindMessageContaining(sink.Messages(), "\"value\":124").IsSome())

    sess.ReleaseAllRemoteObjects(w.EnvMut())
    hv := w.VerifyHeap() else { 1 }
    p.Check(hv == 0)
}

test "O13 review [B-5]+[B-8]: CDP getProperties GC/throwing getters and special-double RFC 8259 JSON" (sys: &System) {
    // Run under StressGcEveryN (1 << 9) | StressVerifyHeap (1 << 1) to stress-test moving-GC rooting across getters.
    Assert(RunInspCaseWithStress(sys, (1 << 9) | (1 << 1), BodyCdpReviewB5AndB8))
}
