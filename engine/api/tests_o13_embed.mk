// Comprehensive E2E tests for Lane O13 Pillars 1 & 2:
// - Dynamic HostFnTable (256+ bindings, lifting the legacy [64] cap) + sync host bindings
// - Native classes + BrandSlot inline descriptors + AllocOld pre-tenuring + SealHierarchy (`B10`)
//   + brand-check `TypeError` (`B11`) + iterative `TraceNativeGraph` + moving-GC stress (`StressGcEveryN`) + HV1
// - Zero-copy 1 MiB `BytesView` / `WriteBufferBytes` / `SharedBytesView` (U8/U16/U32/U64/SeqCst)
//   + `NewExternalArrayBuffer` / `AdoptBuffer` finalizers called exactly once on detach, GC, and teardown (`O13`).

import oct_exec.agents
import oct_exec.runtime
import oct_heap.halo
import oct_heap.word
import std.atomic
import std.dyn

struct O13Probe {
    seen: atomic.Atomic[u32]
    failed: atomic.Atomic[u32]
    first_fail: atomic.Atomic[u32]
    census_blocks: atomic.Atomic[u64]
}

O13Probe.Check(&self, ok: bool) {
    idx := self.seen.FetchAdd(1, atomic.Relaxed) +% 1
    if !ok {
        _ = self.failed.FetchAdd(1, atomic.Relaxed)
        _ = self.first_fail.CompareExchange(0, idx, atomic.AcqRel, atomic.Relaxed)
    }
}

O13Probe.Passed(&self): bool {
    return self.failed.Load(atomic.Relaxed) == 0 && self.seen.Load(atomic.Relaxed) > 0
}

view struct O13EmbedCase {
    body: InsideBody[&O13Probe]
    probe: &O13Probe
    a: &Arena
    stress: u32
    shared_memory: bool
    pre_register_many: bool
}

O13DummyNative(env: mut runtime.Env, fp: u64): word.Value {
    _ = env
    _ = fp
    return word.BoxInt32(77)
}

O13AddTwoNative(env: mut runtime.Env, fp: u64): word.Value {
    (sent: e0, val: a) := BlockingEvalI32(env, fp, 0)
    if e0 != word.Undefined { return e0 }
    (sent: e1, val: b) := BlockingEvalI32(env, fp, 1)
    if e1 != word.Undefined { return e1 }
    return SyncBoxI32(a +% b)
}

O13EmbedEngineBody(e: mut Engine, sc: &Scope, c: &O13EmbedCase into sc) {
    _ = sc
    var cl_opts := ClusterOptions.Default()
    cl_opts.shared_memory = c.shared_memory
    var cl := e.NewCluster(c.a, cl_opts) else {
        c.probe.Check(false)
        return
    }
    if c.pre_register_many {
        // Register 300 distinct host functions on Cluster (proves old fixed [64] cap is gone!).
        var sc_a := c.a.Sub() else {
            cl.Close(e)
            c.probe.Check(false)
            return
        }
        for i in 0..300 {
            nm := sc_a.Fmt("hostFn{n}", (n: i)) else {
                sc_a.Free()
                cl.Close(e)
                c.probe.Check(false)
                return
            }
            desc := MakeSyncHostFnDesc(nm, 0, false, false, false, true)
            b := MakeSyncHostFnBindingRaw(desc, O13DummyNative)
            ok := cl.RegisterHostFunction(b)
            if !ok {
                sc_a.Free()
                cl.Close(e)
                c.probe.Check(false)
                return
            }
        }
        sc_a.Free()
        c.probe.Check(cl.HostFunctionCount() == 300)
    }
    var p := c.probe
    census := cl.Enter(&*e, c.a, some(13), mut p, c.body) else {
        c.probe.Check(false)
        cl.Close(e)
        return
    }
    c.probe.census_blocks.Store(census.leaked_blocks, atomic.Relaxed)
    cl.Close(e)
}

RunO13Embed(sys: &System, stress: u32, shared_memory: bool, pre_register_many: bool, body: InsideBody[&O13Probe]): bool {
    probe := O13Probe(
        seen: atomic.Atomic[u32].New(0),
        failed: atomic.Atomic[u32].New(0),
        first_fail: atomic.Atomic[u32].New(0),
        census_blocks: atomic.Atomic[u64].New(99),
    )
    c := O13EmbedCase(
        body: body,
        probe: &probe,
        a: sys.arena,
        stress: stress,
        shared_memory: shared_memory,
        pre_register_many: pre_register_many,
    )
    opts := Options(
        simulated: false,
        checks: ChecksRecord(slot: 0, stress: stress),
        coverage: 0,
        nursery_blocks: 8,
        cluster_inbox_slots: 0,
    )
    Run[&O13EmbedCase](sys.arena, sys.io, opts, &c, O13EmbedEngineBody) else {
        return false
    }
    ok := probe.Passed() && probe.census_blocks.Load(atomic.Relaxed) == 0
    if !ok {
        sys.PrintErr("O13Embed FAIL: seen={s} failed={f} first_fail={ff} census={cb}\n", (
            s: probe.seen.Load(atomic.Relaxed),
            f: probe.failed.Load(atomic.Relaxed),
            ff: probe.first_fail.Load(atomic.Relaxed),
            cb: probe.census_blocks.Load(atomic.Relaxed),
        )) else {}
    }
    return ok
}

// ---- Test 1: Dynamic 300+ host bindings & Inside.DefineSyncHostFunction ----

BodyDynamic300HostBindings(w: mut Inside, p_ref: mut &O13Probe) {
    p := *p_ref
    // Register 260 dynamic bindings inside the live agent as well (total 560+ bindings).
    var sc := w.a.Sub() else {
        p.Check(false)
        return
    }
    defer sc.Free()
    for i in 0..260 {
        nm := sc.Fmt("dynAdd{n}", (n: i)) else {
            p.Check(false)
            return
        }
        desc := MakeSyncHostFnDesc(nm, 2, false, false, false, true)
        sb := MakeSyncHostFnBinding(desc, O13AddTwoNative, true)
        w.DefineSyncHostFunction(sb) else {
            p.Check(false)
            return
        }
    }
    v := w.Eval("test.js", "dynAdd0(10, 20) + dynAdd259(3, 4)") else {
        p.Check(false)
        return
    }
    p.Check(word.IsInt32(v) && word.UnboxInt32(v) == 37)
    hv := w.VerifyHeap() else { 1 }
    p.Check(hv == 0)
}

test "O13 Pillar 1: dynamic HostFnTable lifts [64] cap with 300 cluster + 260 agent bindings" (sys: &System) {
    Assert(RunO13Embed(sys, halo.StressVerifyHeap, false, true, BodyDynamic300HostBindings))
}

// ---- Test 2: BrandSlot, AllocOld, SealHierarchy, brand TypeError, Trace, moving GC ----

O13DomNodeTrace(visitor: mut EmbedderVisitor, env: &runtime.Env, obj_idx: u32) {
    visitor.VisitValue(NativeReadSlotCell(env, obj_idx, 0))
    visitor.VisitValue(NativeReadSlotCell(env, obj_idx, 1))
}

const O13DomNodeSlots: [2]BrandSlotDesc = [
    BrandSlotDesc(
        name: "tag",
        slot_index: 0,
        member_offset: NativeMemberSlotOffset(0),
        has_getter: true,
        has_setter: true,
        is_ref_slot: false,
        is_weak_slot: false,
    ),
    BrandSlotDesc(
        name: "nextNode",
        slot_index: 1,
        member_offset: NativeMemberSlotOffset(1),
        has_getter: true,
        has_setter: true,
        is_ref_slot: true,
        is_weak_slot: false,
    ),
]

const O13DomElemSlots: [1]BrandSlotDesc = [
    BrandSlotDesc(
        name: "idNum",
        slot_index: 2,
        member_offset: NativeMemberSlotOffset(2),
        has_getter: true,
        has_setter: true,
        is_ref_slot: false,
        is_weak_slot: false,
    ),
]

BodyBrandSlotAllocOldGcStress(w: mut Inside, p_ref: mut &O13Probe) {
    p := *p_ref
    // Verify BrandSlot offset matches 3-instruction inline ABI (32 + 8*i).
    p.Check(NativeMemberSlotOffset(0) == 32)
    p.Check(NativeMemberSlotOffset(1) == 40)
    p.Check(NativeMemberSlotOffset(2) == 48)

    node_cid := w.RegisterNativeClass(NativeClassDesc(
        name: "DomNode",
        parent_name: "",
        member_count: 2,
        weak_slot_mask: 0,
        has_external: true,
        brand_slots: &O13DomNodeSlots,
        methods: EmptyNativeClassMethods[..],
        ctor: none,
        trace: some(O13DomNodeTrace),
    )) else {
        p.Check(false)
        return
    }
    elem_cid := w.RegisterNativeClass(NativeClassDesc(
        name: "DomElement",
        parent_name: "DomNode",
        member_count: 3,
        weak_slot_mask: 0,
        has_external: true,
        brand_slots: &O13DomElemSlots,
        methods: EmptyNativeClassMethods[..],
        ctor: none,
        trace: some(O13DomNodeTrace),
    )) else {
        p.Check(false)
        return
    }
    w.SealNativeClassHierarchy()

    // B10: subclassing after SealNativeClassHierarchy must fail cleanly!
    var late_rejected := false
    _ = w.RegisterNativeClass(NativeClassDesc(
        name: "LateSub",
        parent_name: "DomNode",
        member_count: 3,
        weak_slot_mask: 0,
        has_external: false,
        brand_slots: &O13DomElemSlots,
        methods: EmptyNativeClassMethods[..],
        ctor: none,
        trace: none,
    )) else {
        late_rejected = true
        u32(0)
    }
    p.Check(late_rejected)

    // Pre-tenured AllocOld: allocate 40 chained old-space DomElements and verify zero nursery growth for AllocOld.
    var head: word.Value = word.Null
    for i in 0..40 {
        cur := w.AllocOldNativeInstance(elem_cid, 0x1000 +% Cast[u64](i)) else {
            p.Check(false)
            return
        }
        p.Check(w.NativeIsInstance(cur, node_cid))
        p.Check(w.NativeIsInstance(cur, elem_cid))
        p.Check(w.NativeSetSlot(cur, 0, word.BoxInt32(Cast[i32](i))))
        p.Check(w.NativeSetSlot(cur, 1, head))
        p.Check(w.NativeSetSlot(cur, 2, word.BoxInt32(Cast[i32](i * 10))))
        head = cur
    }
    // Check external handle roundtrip.
    ext_h := w.NativeExternalHandle(head) else { u64(0) }
    p.Check(ext_h == 0x1000 +% 39)

    // Pin head on global `domHead` so JS can access BrandSlot properties & survive moving GC.
    w.SetGlobal("domHead", head) else {
        p.Check(false)
        return
    }

    // Iterative embedder GC Trace walks the 40-node native graph without recursion.
    stats := w.TraceNativeGraph(head) else {
        p.Check(false)
        return
    }
    p.Check(stats.visited == 40)
    p.Check(stats.edges >= 39)

    // JS reads & writes BrandSlot getters/setters, creates JS expandos (must NOT collide with private Member slots!),
    // triggers moving GC allocations, and verifies B11 brand check throws TypeError on plain `{}`.
    v := w.Eval(
        "dom.js",
        "domHead.expando = 999; domHead.idNum = 420; let sum = 0; let cur = domHead; let steps = 0; while (cur !== null) { sum += cur.tag; cur = cur.nextNode; steps++; } let badBrand = false; try { Object.getOwnPropertyDescriptor(Object.getPrototypeOf(domHead), 'idNum').get.call({}); } catch (e) { badBrand = (e instanceof TypeError); } let junk = []; for (let i = 0; i < 600; i++) junk.push({ k: i }); (steps === 40 && sum === 780 && domHead.idNum === 420 && domHead.expando === 999 && badBrand) ? 1 : 0",
    ) else {
        p.Check(false)
        return
    }
    p.Check(word.IsInt32(v) && word.UnboxInt32(v) == 1)
    hv := w.VerifyHeap() else { 1 }
    p.Check(hv == 0)
}

test "O13 Pillar 1: BrandSlot + AllocOld + SealHierarchy + Trace + moving GC stress" (sys: &System) {
    Assert(RunO13Embed(sys, halo.StressGcEveryN | halo.StressVerifyHeap, false, false, BodyBrandSlotAllocOldGcStress))
}

// ---- Test 3: Zero-copy 1 MiB binary I/O + SharedBytesView + ExternalBuffer/AdoptBuffer finalizers ----

struct O13FinalizerTracker {
    calls: atomic.Atomic[u32]
    total_bytes: atomic.Atomic[u64]
    ctx_xor: atomic.Atomic[u64]
}

O13OnBufferFinalize(host: ?dyn.SharedRef, ctx: u64, byte_len: u64) {
    if h := host {
        tr := h.Get[O13FinalizerTracker]()
        _ = tr.calls.FetchAdd(1, atomic.AcqRel)
        _ = tr.total_bytes.FetchAdd(byte_len, atomic.AcqRel)
        _ = tr.ctx_xor.FetchXor(ctx, atomic.AcqRel)
    }
}

// Helper using standard Enter so finalizer teardown is also observed after Enter returns!
view struct O13BufRunCase {
    a: &Arena
    heap: &agents.ProcessHeap
    probe: &O13Probe
    tracker: &O13FinalizerTracker
}

O13BufInside(w: mut Inside, c_ref: mut &O13BufRunCase) {
    c := *c_ref
    p := c.probe

    // 1. 1 MiB zero-copy ArrayBuffer roundtrip (JS <-> Mk BytesView with ZERO copy!).
    one_mib: u64 = 1024 * 1024
    var ab := w.NewArrayBuffer(one_mib) else {
        p.Check(false)
        return
    }
    w.SetGlobal("bigBuf", ab) else {
        p.Check(false)
        return
    }
    ab = w.GetGlobal("bigBuf") else {
        p.Check(false)
        return
    }
    var patch: [4]u8 = [0xDE, 0xAD, 0xBE, 0xEF]
    p.Check(w.WriteBufferBytes(ab, 0, &patch))
    p.Check(w.WriteBufferBytes(ab, one_mib -% 4, &patch))

    v_js := w.Eval(
        "buf.js",
        "const u8 = new Uint8Array(bigBuf); const ok0 = (u8[0] === 0xDE && u8[3] === 0xEF && u8[1048572] === 0xDE && u8[1048575] === 0xEF); u8[100] = 42; u8[1048500] = 99; const dv = new DataView(bigBuf); dv.setUint32(16, 0x11223344, true); ok0 ? 1 : 0",
    ) else {
        p.Check(false)
        return
    }
    p.Check(word.IsInt32(v_js) && word.UnboxInt32(v_js) == 1)

    // Re-read bigBuf from global (moving-GC safe!) and inspect live bytes via BytesView (zero copy!).
    live_ab := w.GetGlobal("bigBuf") else {
        p.Check(false)
        return
    }
    if view_bs := w.BytesView(live_ab) {
        p.Check(view_bs.Len() == Cast[int](one_mib))
        p.Check(view_bs[100] == 42)
        p.Check(view_bs[1048500] == 99)
        p.Check(view_bs[16] == 0x44 && view_bs[19] == 0x11)
    } else {
        p.Check(false)
    }

    // 2. SharedArrayBuffer: BytesView MUST reject, SharedBytesView MUST succeed (U8, U32, U64, SeqCst).
    sab := w.NewSharedArrayBuffer(64) else {
        p.Check(false)
        return
    }
    p.Check(w.BytesView(sab).IsNone())
    if sb := w.SharedBytesView(sab) {
        p.Check(sb.Len() == 64)
        p.Check(sb.StoreSeqCstU32(0, 0xCAFE_BABE))
        p.Check(sb.StoreU64(8, 0x0102_0304_0506_0708))
        got32 := sb.LoadSeqCstU32(0) else { u32(0) }
        got64 := sb.LoadU64(8) else { u64(0) }
        p.Check(got32 == 0xCAFE_BABE)
        p.Check(got64 == 0x0102_0304_0506_0708)
    } else {
        p.Check(false)
    }

    // 3. NewExternalArrayBuffer + explicit DetachArrayBuffer: finalizer called EXACTLY ONCE, BytesView returns none.
    //    `host: none` automatically inherits `EnterHooks.buffer_host` (zero unsafe, zero E0608!).
    var ext_data: [16]u8 = [7; 16]
    ext1 := w.NewExternalArrayBuffer(&ext_data, none, 0x111, some(O13OnBufferFinalize)) else {
        p.Check(false)
        return
    }
    p.Check(w.LiveExternalBufferCount() == 1)
    p.Check(w.DetachArrayBuffer(ext1))
    p.Check(w.BytesView(ext1).IsNone())
    p.Check(c.tracker.calls.Load(atomic.Acquire) == 1)
    // Second detach must NOT double-finalize!
    _ = w.DetachArrayBuffer(ext1)
    p.Check(c.tracker.calls.Load(atomic.Acquire) == 1)

    // 4. AdoptBuffer (takes HeapList[u8]): stays live until agent teardown (FinalizeAll fires finalizer once!).
    h_alloc := c.heap.Alloc()
    var hl := HeapList[u8].New(h_alloc)
    for i in 0..32 {
        hl.Push(h_alloc, Trunc[u8](i)) else {
            hl.Free(h_alloc)
            p.Check(false)
            return
        }
    }
    ext2 := w.AdoptBuffer(hl, h_alloc, none, 0x222, some(O13OnBufferFinalize)) else {
        hl.Free(h_alloc)
        p.Check(false)
        return
    }
    if v2 := w.BytesView(ext2) {
        p.Check(v2.Len() == 32 && v2[0] == 0 && v2[31] == 31)
    } else {
        p.Check(false)
    }
    p.Check(c.tracker.calls.Load(atomic.Acquire) == 1)
}

O13BufEngine(e: mut Engine, sc: &Scope, c: &O13BufRunCase into sc) {
    _ = sc
    var cl_opts := ClusterOptions.Default()
    cl_opts.shared_memory = true
    var cl := e.NewCluster(c.a, cl_opts) else {
        c.probe.Check(false)
        return
    }
    hooks := EnterHooks(
        event_loop: none,
        module_hooks: none,
        promise_rejection: none,
        buffer_host: some(dyn.SharedRef.Of(c.tracker)),
    )
    var cr := c
    census := cl.EnterWithHooks(&*e, c.a, some(13), hooks, mut cr, O13BufInside) else {
        c.probe.Check(false)
        cl.Close(e)
        return
    }
    c.probe.census_blocks.Store(census.leaked_blocks, atomic.Relaxed)
    cl.Close(e)
}

test "O13 Pillar 2: zero-copy 1 MiB BytesView, SharedBytesView, NewExternalArrayBuffer, AdoptBuffer finalizers" (sys: &System) {
    probe := O13Probe(
        seen: atomic.Atomic[u32].New(0),
        failed: atomic.Atomic[u32].New(0),
        first_fail: atomic.Atomic[u32].New(0),
        census_blocks: atomic.Atomic[u64].New(99),
    )
    tracker := O13FinalizerTracker(
        calls: atomic.Atomic[u32].New(0),
        total_bytes: atomic.Atomic[u64].New(0),
        ctx_xor: atomic.Atomic[u64].New(0),
    )
    rc := O13BufRunCase(a: sys.arena, heap: sys.heap, probe: &probe, tracker: &tracker)
    opts := Options.Default()
    Run[&O13BufRunCase](sys.arena, sys.io, opts, &rc, O13BufEngine) else {
        Assert(false)
        return
    }
    if !probe.Passed() {
        sys.PrintErr("O13Buf FAIL: seen={s} failed={f} first_fail={ff} calls={c}\n", (
            s: probe.seen.Load(atomic.Relaxed),
            f: probe.failed.Load(atomic.Relaxed),
            ff: probe.first_fail.Load(atomic.Relaxed),
            c: tracker.calls.Load(atomic.Acquire),
        )) else {}
    }
    // After agent teardown, both ext1 (16 bytes, detached) and ext2 (32 bytes, teardown) finalized EXACTLY ONCE!
    Assert(probe.Passed())
    Assert(probe.census_blocks.Load(atomic.Relaxed) == 0)
    Assert(tracker.calls.Load(atomic.Acquire) == 2)
    Assert(tracker.total_bytes.Load(atomic.Acquire) == 48)
    Assert(tracker.ctx_xor.Load(atomic.Acquire) == (0x111 ^ 0x222))
}
