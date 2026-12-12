// Red-then-green regression tests for adversarial review findings B-1, B-2, and B-3 on (`1d6e096a`):
// - B-1 [Critical]: Live-agent & boot-snapshot ABA slot aliasing in `Inside.FinalizeExternalBuffers`.
// - B-2 [High]: V1/V2/V4 `IsValidJsSlotValue` validation + `AllocShapedObject` prototype/flag & `n > MaxInlineCap` guards.
// - B-3 [High]: Cross-agent `InstanceSharedStruct` (`ShapeFlagNoTransitions`) read without Acquire fence in
//   `ReadObjectSlotDirect` / `ReadObjectOwnDataPropertyFast`.

import oct_exec.agents
import oct_heap.cage
import oct_heap.halo
import oct_heap.word
import oct_object.shape
import std.atomic
import std.dyn

// ============================================================================
// B-1a & B-1b: Live-agent and boot-snapshot ABA slot aliasing on FinalizeExternalBuffers
// ============================================================================

view struct Vx06RevB1Case {
    a: &Arena
    heap: &agents.ProcessHeap
    probe: &Vx06Probe
    host: &Vx06HostState
}

Vx06RevB1LiveInside(w: mut Inside, c_ref: mut &Vx06RevB1Case) {
    c := *c_ref
    p := c.probe
    h_alloc := c.heap.Alloc()

    // Allocate first external buffer `oldBuf` filled with 0x11 and expose to JS.
    var hl1 := HeapList[u8].New(h_alloc)
    for _ in 0..32 {
        hl1.Push(h_alloc, 0x11) else {
            hl1.Free(h_alloc)
            p.Check(false)
            return
        }
    }
    ab1 := w.AdoptBuffer(hl1, h_alloc, none, 0xB101, some(Vx06OnFin)) else {
        hl1.Free(h_alloc)
        p.Check(false)
        return
    }
    w.SetGlobal("oldBuf", ab1) else {
        p.Check(false)
        return
    }
    _ = Vx06Eval(w, p, "b1a_setup.js", "globalThis.oldU8 = new Uint8Array(oldBuf); oldU8[0];")

    // Finalize all external buffers while agent stays live (recycles ext_id 1).
    w.FinalizeExternalBuffers()

    // Register a brand new external buffer `newBuf` filled with 0x99 (reuses ext_id 1!).
    var hl2 := HeapList[u8].New(h_alloc)
    for _ in 0..32 {
        hl2.Push(h_alloc, 0x99) else {
            hl2.Free(h_alloc)
            p.Check(false)
            return
        }
    }
    ab2 := w.AdoptBuffer(hl2, h_alloc, none, 0xB102, some(Vx06OnFin)) else {
        hl2.Free(h_alloc)
        p.Check(false)
        return
    }
    w.SetGlobal("newBuf", ab2) else {
        p.Check(false)
        return
    }

    // `oldBuf` MUST be detached, `oldU8[0]` MUST be undefined (never 0x99!), and writing `oldU8[0] = 0xEE`
    // MUST NOT corrupt `newBuf`!
    res := Vx06Eval(
        w,
        p,
        "b1a_check.js",
        "(() => { const det = oldBuf.detached === true && oldBuf.byteLength === 0; const r0 = oldU8[0] === undefined; oldU8[0] = 0xEE; const n8 = new Uint8Array(newBuf); return (det && r0 && n8[0] === 0x99) ? 1 : 0; })()",
    )
    p.Check(word.IsInt32(res) && word.UnboxInt32(res) == 1)

    old_cur := w.GetGlobal("oldBuf") else {
        p.Check(false)
        return
    }
    p.Check(w.BytesView(old_cur).IsNone())
    new_cur := w.GetGlobal("newBuf") else {
        p.Check(false)
        return
    }
    if bv2 := w.BytesView(new_cur) {
        p.Check(bv2.Len() == 32 && bv2[0] == 0x99 && bv2[31] == 0x99)
    } else {
        p.Check(false)
    }
    hv := w.VerifyHeap() else { u32(1) }
    p.Check(hv == 0 && !w.HeapLost())
}

Vx06RevB1SnapCapture(w: mut Inside, c_ref: mut &Vx06RevB1Case) {
    c := *c_ref
    p := c.probe
    h_alloc := c.heap.Alloc()

    var hl := HeapList[u8].New(h_alloc)
    for _ in 0..32 {
        hl.Push(h_alloc, 0x42) else {
            hl.Free(h_alloc)
            p.Check(false)
            return
        }
    }
    ab := w.AdoptBuffer(hl, h_alloc, none, 0xB103, some(Vx06OnFin)) else {
        hl.Free(h_alloc)
        p.Check(false)
        return
    }
    w.SetGlobal("snapExtAb", ab) else {
        p.Check(false)
        return
    }
    ok := Vx06Eval(w, p, "b1b_cap.js", "globalThis.snapExtU8 = new Uint8Array(snapExtAb); snapExtU8[0] === 0x42 ? 1 : 0")
    p.Check(word.IsInt32(ok) && word.UnboxInt32(ok) == 1)
}

Vx06RevB1SnapRestore(w: mut Inside, c_ref: mut &Vx06RevB1Case) {
    c := *c_ref
    p := c.probe
    h_alloc := c.heap.Alloc()

    // Register a new external buffer (takes ext_id 1 in the restored agent!).
    var hl := HeapList[u8].New(h_alloc)
    for _ in 0..32 {
        hl.Push(h_alloc, 0x77) else {
            hl.Free(h_alloc)
            p.Check(false)
            return
        }
    }
    fresh := w.AdoptBuffer(hl, h_alloc, none, 0xB104, some(Vx06OnFin)) else {
        hl.Free(h_alloc)
        p.Check(false)
        return
    }
    w.SetGlobal("freshAb", fresh) else {
        p.Check(false)
        return
    }

    // Restored `snapExtAb` MUST be detached (byteLength === 0) and MUST NOT alias `freshAb`!
    res := Vx06Eval(
        w,
        p,
        "b1b_rest.js",
        "(() => { const det = snapExtAb.detached === true && snapExtAb.byteLength === 0; const r0 = snapExtU8[0] === undefined; snapExtU8[0] = 0xAA; const f8 = new Uint8Array(freshAb); return (det && r0 && f8[0] === 0x77) ? 1 : 0; })()",
    )
    p.Check(word.IsInt32(res) && word.UnboxInt32(res) == 1)
    snap_ab := w.GetGlobal("snapExtAb") else {
        p.Check(false)
        return
    }
    p.Check(w.BytesView(snap_ab).IsNone())
    fresh_cur := w.GetGlobal("freshAb") else {
        p.Check(false)
        return
    }
    if bv := w.BytesView(fresh_cur) {
        p.Check(bv.Len() == 32 && bv[0] == 0x77)
    } else {
        p.Check(false)
    }
    hv := w.VerifyHeap() else { u32(1) }
    p.Check(hv == 0 && !w.HeapLost())
}

Vx06RevB1Engine(e: mut Engine, sc: &Scope, c: &Vx06RevB1Case into sc) {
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
    c1 := cl.EnterWithHooks(&*e, c.a, some(701), hooks, mut cr, Vx06RevB1LiveInside) else {
        c.probe.Check(false)
        cl.Close(e)
        return
    }
    c.probe.Check(c1.leaked_blocks == 0)

    snap := cl.CaptureAppSnapshotWith(&*e, c.a, hooks, mut cr, Vx06RevB1SnapCapture) else {
        c.probe.Check(false)
        cl.Close(e)
        return
    }
    c2 := cl.EnterFromSnapshotWithHooks(&*e, c.a, snap, some(702), hooks, mut cr, Vx06RevB1SnapRestore) else {
        c.probe.Check(false)
        cl.Close(e)
        return
    }
    c.probe.census_blocks.Store(c2.leaked_blocks, atomic.Relaxed)
    cl.Close(e)
}

test "FinalizeExternalBuffers detaches live buffers preventing live and snapshot ABA aliasing" (sys: &System) {
    probe := Vx06NewProbe()
    host := Vx06HostState(
        fin_calls: atomic.Atomic[u32].New(0),
        fin_bytes: atomic.Atomic[u64].New(0),
        fin_ctx_xor: atomic.Atomic[u64].New(0),
        cb_reads: atomic.Atomic[u32].New(0),
        cb_writes: atomic.Atomic[u32].New(0),
        cb_data: atomic.Spin[[32]u8].New([0; 32]),
    )
    rc := Vx06RevB1Case(a: sys.arena, heap: sys.heap, probe: &probe, host: &host)
    Run[&Vx06RevB1Case](sys.arena, sys.io, Options.Default(), &rc, Vx06RevB1Engine) else {
        Assert(false)
        return
    }
    if !probe.Passed() {
        sys.PrintErr("FAIL: seen={s} failed={f} first_fail={ff}\n", (
            s: probe.seen.Load(atomic.Relaxed),
            f: probe.failed.Load(atomic.Relaxed),
            ff: probe.first_fail.Load(atomic.Relaxed),
        )) else {}
    }
    Assert(probe.Passed())
    Assert(probe.census_blocks.Load(atomic.Relaxed) == 0)
    Assert(host.fin_calls.Load(atomic.Acquire) == 4)
}

// ============================================================================
// B-2: V1/V2/V4 IsValidJsSlotValue + AllocShapedObject shape flags & n > MaxInlineCap
// ============================================================================

Vx06RevB2Inside(w: mut Inside, p_ref: mut &Vx06Probe) {
    p := *p_ref
    f2: [2]str = ["a", "b"]
    sid2 := w.PrebuildObjectShape(&f2) else {
        p.Check(false)
        return
    }

    // 1. V1: Non-canonical NaN MUST be rejected!
    bad_nan: [2]word.Value = [0x7FF8_0000_0000_0001, word.BoxInt32(1)]
    var rej_nan := false
    _ = w.AllocShapedObject(sid2, &bad_nan) else {
        rej_nan = true
        word.Undefined
    }
    p.Check(rej_nan)

    // 2. V2: Zero-index object reference MUST be rejected!
    bad_zero_ref: [2]word.Value = [0xFFFB_0000_0000_0000, word.BoxInt32(1)]
    var rej_zero := false
    _ = w.AllocShapedObject(sid2, &bad_zero_ref) else {
        rej_zero = true
        word.Undefined
    }
    p.Check(rej_zero)

    // 3. V2/NullRegion: Sub-NullRegion index MUST be rejected!
    sub_null_idx := (cage.NullRegionSize >> 3) -% 1
    bad_sub_ref: [2]word.Value = [(u64(word.TagObject) << 48) | sub_null_idx, word.BoxInt32(1)]
    var rej_sub := false
    _ = w.AllocShapedObject(sid2, &bad_sub_ref) else {
        rej_sub = true
        word.Undefined
    }
    p.Check(rej_sub)

    // 4. V4: Dirty bits 47..32 in tagged ref MUST be rejected!
    bad_dirty_ref: [2]word.Value = [0xFFFB_0001_0000_0001, word.BoxInt32(1)]
    var rej_dirty := false
    _ = w.AllocShapedObject(sid2, &bad_dirty_ref) else {
        rej_dirty = true
        word.Undefined
    }
    p.Check(rej_dirty)

    // 5. Prototype-flagged shape (`ShapeFlagIsPrototype`) MUST be rejected!
    proto_sid := w.env.ss.PrototypeShape(w.env.agent, sid2) else {
        p.Check(false)
        return
    }
    p.Check((w.env.ss.GetShape(proto_sid).flags & shape.ShapeFlagIsPrototype) != 0)
    ok_vals: [2]word.Value = [word.BoxInt32(10), word.BoxInt32(20)]
    var rej_proto := false
    _ = w.AllocShapedObject(proto_sid, &ok_vals) else {
        rej_proto = true
        word.Undefined
    }
    p.Check(rej_proto)

    // 6. `n > MaxInlineCap` (65 slots) MUST be rejected before Cast[u32]!
    var big_slots: [65]word.Value = [word.BoxInt32(0); 65]
    var rej_big := false
    _ = w.AllocShapedObject(sid2, &big_slots) else {
        rej_big = true
        word.Undefined
    }
    p.Check(rej_big)

    // 7. Valid canonical NaN + valid JS reference still accepted cleanly and HV1 clean!
    valid_nan: [2]word.Value = [word.CanonicalNaN, word.Box(3.5)]
    good_obj := w.AllocShapedObject(sid2, &valid_nan) else {
        p.Check(false)
        return
    }
    p.Check(w.ObjectShapeId(good_obj).IsSome())
    hv := w.VerifyHeap() else { u32(1) }
    p.Check(hv == 0 && !w.HeapLost())
}

test "AllocShapedObject enforces V1/V2/V4 value invariants and prototype/flag guards" (sys: &System) {
    probe := Vx06NewProbe()
    rc := Vx06SimpleCase(a: sys.arena, probe: &probe, body: Vx06RevB2Inside)
    var opts := Options.Default()
    opts.checks.stress = halo.StressVerifyHeap
    Run[&Vx06SimpleCase](sys.arena, sys.io, opts, &rc, Vx06SimpleEngine) else {
        Assert(false)
        return
    }
    if !probe.Passed() {
        sys.PrintErr("FAIL: seen={s} failed={f} first_fail={ff}\n", (
            s: probe.seen.Load(atomic.Relaxed),
            f: probe.failed.Load(atomic.Relaxed),
            ff: probe.first_fail.Load(atomic.Relaxed),
        )) else {}
    }
    Assert(probe.Passed())
    Assert(probe.census_blocks.Load(atomic.Relaxed) == 0)
}

// ============================================================================
// B-3: InstanceSharedStruct rejected by relaxed ReadObjectSlotDirect / Fast
// ============================================================================

Vx06RevB3Inside(w: mut Inside, p_ref: mut &Vx06Probe) {
    p := *p_ref
    sp := Vx06Eval(w, p, "b3_ss.js", "shared struct Pair { a; b; } const sp = new Pair(); sp.a = 123; sp.b = 456; sp;")
    sp_sid := w.ObjectShapeId(sp) else {
        p.Check(false)
        return
    }
    atom_a := w.InternAtom("a") else {
        p.Check(false)
        return
    }
    // Relaxed direct/fast slot readers MUST refuse SharedStruct (return none) so callers use Acquire-safe path!
    p.Check(w.ReadObjectSlotDirect(sp, sp_sid, 0).IsNone())
    p.Check(w.ReadObjectOwnDataPropertyFast(sp, atom_a).IsNone())

    // InspectObjectShapeLayout MUST report `is_ordinary_plain == false`.
    var descs := List[ShapedFieldDesc].New(w.a)
    layout := Vx06InspectOrFail(&*w, p, sp_sid, mut descs) else { return }
    p.Check(!layout.is_ordinary_plain)

    // Full spec-compliant `ReadObjectOwnPropertyByName` MUST still read SharedStruct fields cleanly!
    if va := Vx06ReadOwnOrFail(w, p, sp, "a") {
        p.Check(word.IsInt32(va) && word.UnboxInt32(va) == 123)
    } else {
        p.Check(false)
    }
    if vb := Vx06ReadOwnOrFail(w, p, sp, "b") {
        p.Check(word.IsInt32(vb) && word.UnboxInt32(vb) == 456)
    } else {
        p.Check(false)
    }
    hv := w.VerifyHeap() else { u32(1) }
    p.Check(hv == 0 && !w.HeapLost())
}

Vx06RevB3Engine(e: mut Engine, sc: &Scope, c: &Vx06SimpleCase into sc) {
    _ = sc
    var cl_opts := ClusterOptions.Default()
    cl_opts.experimental_structs = true
    var cl := e.NewCluster(c.a, cl_opts) else {
        c.probe.Check(false)
        return
    }
    var pr := c.probe
    census := cl.Enter(&*e, c.a, some(703), mut pr, c.body) else {
        c.probe.Check(false)
        cl.Close(e)
        return
    }
    c.probe.census_blocks.Store(census.leaked_blocks, atomic.Relaxed)
    cl.Close(e)
}

test "ReadObjectSlotDirect and Fast refuse InstanceSharedStruct without Acquire fence" (sys: &System) {
    probe := Vx06NewProbe()
    rc := Vx06SimpleCase(a: sys.arena, probe: &probe, body: Vx06RevB3Inside)
    Run[&Vx06SimpleCase](sys.arena, sys.io, Options.Default(), &rc, Vx06RevB3Engine) else {
        Assert(false)
        return
    }
    if !probe.Passed() {
        sys.PrintErr("FAIL: seen={s} failed={f} first_fail={ff}\n", (
            s: probe.seen.Load(atomic.Relaxed),
            f: probe.failed.Load(atomic.Relaxed),
            ff: probe.first_fail.Load(atomic.Relaxed),
        )) else {}
    }
    Assert(probe.Passed())
    Assert(probe.census_blocks.Load(atomic.Relaxed) == 0)
}
