// Adversarial red-then-green regression tests for Wave 0 review blockers B-1..B-9.

import oct_base.bits
import oct_exec.builtins.install
import oct_exec.runtime
import oct_heap.halo
import oct_heap.image
import oct_heap.word
import oct_object.cell
import oct_object.shape
import std.atomic
import std.dyn
import std.hash

// ---- Local helpers ----

struct RevNoopCtx {
    ran: bool
}

RevNoopBody(w: mut Inside, ctx: mut RevNoopCtx) {
    _ = w
    ctx.ran = true
}

RevEvalOneBody(w: mut Inside, out: mut i32) {
    v := w.Eval("ok.js", "40 + 2") else {
        *out = -1
        return
    }
    *out = if word.IsInt32(v) { word.UnboxInt32(v) } else { -2 }
}

RevExpectSnapFail(cl: mut Cluster, e: &Engine, a: &Arena, bad_bytes: []u8, expect_oom: bool): bool {
    var noop := RevNoopCtx(ran: false)
    _ = cl.EnterFromSnapshot(e, a, bad_bytes, some(0x5555_AAAA_1111_2222), mut noop, RevNoopBody) else err {
        if noop.ran {
            return false
        }
        is_oom := match err {
            OutOfMemory { true }
            _ { false }
        }
        return is_oom == expect_oom
    }
    return false
}

RevExpectCorruptPayload(cl: mut Cluster, e: &Engine, a: &Arena, bad_bytes: []u8): bool {
    var noop := RevNoopCtx(ran: false)
    _ = cl.EnterFromSnapshot(e, a, bad_bytes, some(0x5555_AAAA_1111_2222), mut noop, RevNoopBody) else err {
        if noop.ran {
            return false
        }
        return match err {
            image.CorruptPayload { true }
            _ { false }
        }
    }
    return false
}

RevExpectInvalidShape(cl: mut Cluster, e: &Engine, a: &Arena, bad_bytes: []u8): bool {
    var noop := RevNoopCtx(ran: false)
    _ = cl.EnterFromSnapshot(e, a, bad_bytes, some(0x5555_AAAA_1111_2222), mut noop, RevNoopBody) else err {
        if noop.ran {
            return false
        }
        return match err {
            image.InvalidShapeGraph { true }
            _ { false }
        }
    }
    return false
}

RevCloneSnap(a: &Arena, src: &image.SnapshotData): OutOfMemory!image.SnapshotData from a, src {
    var cells := a.Slice[image.CellEntry](src.cells.Len()) else { fail OutOfMemory }
    for i in 0..src.cells.Len() { cells[i] = src.cells[i] }
    var shapes := a.Slice[image.ShapeEntry](src.shapes.Len()) else { fail OutOfMemory }
    for i in 0..src.shapes.Len() { shapes[i] = src.shapes[i] }
    var relocs := a.Slice[image.FieldReloc](src.relocs.Len()) else { fail OutOfMemory }
    for i in 0..src.relocs.Len() { relocs[i] = src.relocs[i] }
    var blob := a.Slice[u8](src.blob.Len()) else { fail OutOfMemory }
    blob.CopyFrom(src.blob)
    var code_bundle := a.Slice[u8](src.code_bundle.Len()) else { fail OutOfMemory }
    code_bundle.CopyFrom(src.code_bundle)
    return image.SnapshotData(
        abi_fingerprint: src.abi_fingerprint,
        atoms: src.atoms,
        symbols: src.symbols,
        shapes: shapes[..],
        cells: cells[..],
        blob: blob[..],
        relocs: relocs[..],
        intrinsics: src.intrinsics,
        globals: src.globals,
        global_proto_kind: src.global_proto_kind,
        global_proto_raw: src.global_proto_raw,
        global_proto_ref: src.global_proto_ref,
        global_extensible: src.global_extensible,
        code_bundle: code_bundle[..],
    )
}

// ===========================================================================
// B-1: Scrub NativeDynamicHost dyn_id on restore & harden PatchCapturedDynId
// ===========================================================================

RevUnrelatedNative(env: mut runtime.Env, fp: u64): word.Value {
    _ = env
    _ = fp
    return word.BoxInt32(9999)
}

RevB1CaptureInit(w: mut Inside, p_ref: mut &Wave0Probe) {
    p := *p_ref
    cid := w.RegisterNativeClass(Wave0WidgetClassDesc()) else {
        p.Check(false)
        return
    }
    w.SealNativeClassHierarchy()
    inst := w.AllocOldNativeInstance(cid, 0) else {
        p.Check(false)
        return
    }
    p.Check(w.NativeSetSlot(inst, 0, word.BoxInt32(21)))
    w.SetGlobal("widget", inst) else {
        p.Check(false)
        return
    }
    // Also define a dynamic host function via Inside.DefineHostFunction (uses NativeDynamicHost).
    desc := MakeSyncHostFnDesc("detachedDyn", 0, false, false, false, true)
    w.DefineHostFunction("detachedDyn", MakeSyncHostFnBindingRaw(desc, RevUnrelatedNative)) else {
        p.Check(false)
        return
    }
}

RevB1RestoreUnreboundCheck(w: mut Inside, p_ref: mut &Wave0Probe) {
    p := *p_ref
    // Register a brand-new unrelated dynamic native BEFORE calling RebindNativeClasses (claims dyn_id 0!).
    desc := MakeSyncHostFnDesc("unrelatedFresh", 0, false, false, false, true)
    w.DefineHostFunction("unrelatedFresh", MakeSyncHostFnBindingRaw(desc, RevUnrelatedNative)) else {
        p.Check(false)
        return
    }
    // Calling unrebound widget.doubleScore() or detachedDyn() MUST fail closed (throw), NEVER return 9999!
    js := """
    let threwMethod = false;
    try { widget.doubleScore(); } catch (e) { threwMethod = true; }
    let threwDetached = false;
    try { detachedDyn(); } catch (e) { threwDetached = true; }
    const freshOk = unrelatedFresh() === 9999;
    (threwMethod && threwDetached && freshOk) ? 1 : 0;
    """
    r := w.Eval("b1-unrebound.js", js) else {
        p.Check(false)
        return
    }
    p.Check(word.IsInt32(r) && word.UnboxInt32(r) == 1)
}

RevB1RestoreShadowCheck(w: mut Inside, p_ref: mut &Wave0Probe) {
    p := *p_ref
    // Replace VxWidget.prototype.doubleScore with a JS closure capturing secret=777, AND install an inherited
    // NativeDynamicHost function on Object.prototype under the same name after deleting the own property on another test.
    js_setup := """
    globalThis.shadowClosure = (function () {
        const secret = 777;
        return function () { return secret; };
    })();
    VxWidget.prototype.doubleScore = globalThis.shadowClosure;
    """
    _ = w.Eval("b1-shadow-setup.js", js_setup) else {
        p.Check(false)
        return
    }
    var descs: [1]NativeClassDesc = [Wave0WidgetClassDesc()]
    w.RebindNativeClasses(&descs) else {
        p.Check(false)
        return
    }
    // JS closure capture MUST still be 777 (NOT overwritten by PatchCapturedDynId)!
    r := w.Eval("b1-shadow-check.js", "widget.doubleScore() === 777 ? 1 : 0") else {
        p.Check(false)
        return
    }
    p.Check(word.IsInt32(r) && word.UnboxInt32(r) == 1)

    // Now delete own doubleScore and put a NativeDynamicHost (`unrelatedHost`) on Object.prototype;
    // RebindNativeClasses MUST use own-property lookup and NEVER touch Object.prototype.doubleScore!
    desc := MakeSyncHostFnDesc("protoProbe", 0, false, false, false, true)
    w.DefineHostFunction("protoProbe", MakeSyncHostFnBindingRaw(desc, RevUnrelatedNative)) else {
        p.Check(false)
        return
    }
    _ = w.Eval("b1-inherit-setup.js", "delete VxWidget.prototype.doubleScore; Object.prototype.doubleScore = protoProbe;") else {
        p.Check(false)
        return
    }
    w.RebindNativeClasses(&descs) else {
        p.Check(false)
        return
    }
    // Object.prototype.doubleScore must still dispatch to RevUnrelatedNative (9999), NOT Wave0WidgetDoubleScore!
    r2 := w.Eval("b1-inherit-check.js", "({}).doubleScore() === 9999 ? 1 : 0") else {
        p.Check(false)
        return
    }
    p.Check(word.IsInt32(r2) && word.UnboxInt32(r2) == 1)
}

EngineTestB1(e: mut Engine, sc: &Scope, ctx: &Wave0Ctx into sc) {
    _ = sc
    a := ctx.a
    p := ctx.probe
    opts := ClusterOptions.Default()
    var cl := e.NewCluster(a, opts) else {
        p.Check(false)
        return
    }
    defer cl.Close(mut *e)

    var p_cap := p
    snap := cl.CaptureAppSnapshotWith(&*e, a, NoEnterHooks, mut p_cap, RevB1CaptureInit) else {
        p.Check(false)
        return
    }

    // 1. Unrebound NativeDynamicHost cells must be scrubbed to -1 (fail closed).
    var p1 := p
    c1 := cl.EnterFromSnapshot(&*e, a, snap, some(11), mut p1, RevB1RestoreUnreboundCheck) else {
        p.Check(false)
        return
    }
    p.Check(c1.leaked_blocks == 0)

    // 2. PatchCapturedDynId must NOT overwrite JS closure captures or walk prototype chain.
    var p2 := p
    c2 := cl.EnterFromSnapshot(&*e, a, snap, some(22), mut p2, RevB1RestoreShadowCheck) else {
        p.Check(false)
        return
    }
    p.Check(c2.leaked_blocks == 0)

    // 3. Untrusted OCTI with an undersized NativeDynamicHost cell (sz < FunctionCellSize(1, 2)) must reject CorruptPayload!
    dec := image.DecodeSnapshot(a, snap, none) else {
        p.Check(false)
        return
    }
    dyn_rel := Trunc[u32](Cast[u64](install.Natives.Len())) +% NativeDynamicHost
    var mut_snap := RevCloneSnap(a, &dec) else {
        p.Check(false)
        return
    }
    var found_dyn := false
    var dyn_cid: int = -1
    for i in 0..mut_snap.cells.Len() {
        ce := mut_snap.cells[i]
        if ce.is_dynamic_shape && !ce.is_string_bytes && Cast[int](ce.shape_id) < mut_snap.shapes.Len() {
            se := mut_snap.shapes[Cast[int](ce.shape_id)]
            if cell.IsFunctionType(se.instance_type) && ce.payload_len >= 12 {
                rel := bits.ReadU32LE(mut_snap.blob, Cast[int](ce.payload_off) + 8) else { 0xFFFF_FFFF }
                if rel == dyn_rel {
                    // Shrink cell_bytes below FunctionCellSize(1, 2) (64 bytes) to 48 bytes and strip relocs >= 48
                    // so DecodeSnapshot passes and our B-1 RestoreSnapshotIntoRealm check rejects CorruptPayload!
                    var mcells := a.Slice[image.CellEntry](mut_snap.cells.Len()) else { break }
                    for k in 0..mut_snap.cells.Len() { mcells[k] = mut_snap.cells[k] }
                    mcells[i].cell_bytes = 48
                    mcells[i].payload_len = 40
                    mut_snap.cells = mcells[..]
                    var mrel := List[image.FieldReloc].New(a)
                    for r in mut_snap.relocs {
                        if Cast[int](r.cell_id) == i && u64(r.off) >= 48 {
                            continue
                        }
                        _ = mrel.Push(r) else {}
                    }
                    mut_snap.relocs = mrel.Done()[..]
                    found_dyn = true
                    dyn_cid = i
                    break
                }
            }
        }
    }
    p.Check(found_dyn && dyn_cid >= 0)
    bad_bytes := image.EncodeSnapshot(a, &mut_snap) else {
        p.Check(false)
        return
    }
    p.Check(RevExpectCorruptPayload(mut cl, &*e, a, bad_bytes))
}

test "review B-1: scrub NativeDynamicHost dyn_id & harden PatchCapturedDynId" (sys: &System) {
    probe := Wave0Probe.New()
    ctx := Wave0Ctx(a: sys.arena, alloc: sys.heap.Alloc(), probe: &probe)
    Run[&Wave0Ctx](sys.arena, sys.io, Options.Default(), &ctx, EngineTestB1).Must()
    if !probe.Passed() {
        sys.PrintErr("B-1 FAIL: seen={s} failed={f} first_fail={ff}\n", (
            s: probe.seen.Load(atomic.Relaxed),
            f: probe.failed.Load(atomic.Relaxed),
            ff: probe.first_fail.Load(atomic.Relaxed),
        )) else {}
    }
    Assert(probe.Passed())
}

// ===========================================================================
// B-2 & B-5: Corrupt Map/Set/Dict overflow table rejected cleanly (no HV4 panic / OOB)
//            AND error-path CodeTable.FreeImages(&cta) leaves Cluster reusable with 0 UAF/leaks
// ===========================================================================

EngineTestB2AndB5(e: mut Engine, sc: &Scope, ctx: &Wave0Ctx into sc) {
    _ = sc
    a := ctx.a
    p := ctx.probe
    opts := ClusterOptions.Default()
    var cl := e.NewCluster(a, opts) else {
        p.Check(false)
        return
    }
    defer cl.Close(mut *e)

    src := """
    globalThis.fn1 = function (x) { return x + 1; };
    globalThis.badMap = new Map([["k", 1]]);
    globalThis.badDict = { a: 1, b: 2, c: 3 };
    delete globalThis.badDict.a;
    """
    snap := cl.CaptureAppSnapshot(&*e, a, opts, some(src)) else {
        p.Check(false)
        return
    }
    dec := image.DecodeSnapshot(a, snap, none) else {
        p.Check(false)
        return
    }

    // Find Map cell, Dict cell, an OverflowStore cell, and a plain Object cell.
    var map_cid: int = -1
    var dict_cid: int = -1
    var plain_obj_cid: int = -1
    for i in 0..dec.cells.Len() {
        ce := dec.cells[i]
        if ce.is_dynamic_shape && !ce.is_string_bytes && Cast[int](ce.shape_id) < dec.shapes.Len() {
            se := dec.shapes[Cast[int](ce.shape_id)]
            if se.instance_type == cell.InstanceMap && map_cid < 0 {
                map_cid = i
            } else if (se.flags & shape.ShapeFlagDictionary) != 0 && dict_cid < 0 {
                dict_cid = i
            } else if se.instance_type == cell.InstanceOrdinary && (se.flags & shape.ShapeFlagDictionary) == 0 && plain_obj_cid < 0 {
                plain_obj_cid = i
            }
        }
    }
    p.Check(map_cid >= 0 && dict_cid >= 0 && plain_obj_cid >= 0)

    // Case 2a: Redirect Map's OffTableRef (+16) reloc to a plain InstanceObject cell (NOT InternalShapeOverflowStore).
    var m1 := RevCloneSnap(a, &dec) else {
        p.Check(false)
        return
    }
    var m1_relocs := a.Slice[image.FieldReloc](m1.relocs.Len()) else {
        p.Check(false)
        return
    }
    var map_tbl_cid: int = -1
    for i in 0..m1.relocs.Len() {
        m1_relocs[i] = m1.relocs[i]
        if Cast[int](m1_relocs[i].cell_id) == map_cid && m1_relocs[i].off == 16 && m1_relocs[i].kind == image.RelocKind.Ref32 {
            map_tbl_cid = Cast[int](m1_relocs[i].target.id)
            m1_relocs[i].target = image.NodeRef(kind: image.RefKind.Cell, id: Trunc[u32](Cast[u64](plain_obj_cid)))
        }
    }
    p.Check(map_tbl_cid >= 0)
    m1.relocs = m1_relocs[..]
    b1 := image.EncodeSnapshot(a, &m1) else {
        p.Check(false)
        return
    }
    p.Check(RevExpectCorruptPayload(mut cl, &*e, a, b1))

    // Case 2b: Corrupt Map's OverflowStore slots to non-power-of-two cap (e.g. slots = 21 -> cap = 3, NOT power of 2!).
    // Keep cell_bytes matching slots (cell.OverflowCellSize(21) = 16 + 168 = 184) so halo.Layouts.Plan passes and B-2 check MUST catch it!
    var m2 := RevCloneSnap(a, &dec) else {
        p.Check(false)
        return
    }
    var m2_cells := a.Slice[image.CellEntry](m2.cells.Len()) else {
        p.Check(false)
        return
    }
    for i in 0..m2.cells.Len() { m2_cells[i] = m2.cells[i] }
    var m2_data := a.Slice[u8](m2.blob.Len()) else {
        p.Check(false)
        return
    }
    m2_data.CopyFrom(m2.blob)
    // OffOverflowCap is byte 12 of cell = byte 4 of CellPayload! Shrink slots to 21 (cap = (21-3)/6 = 3, non-pow2) and match cell_bytes!
    mt_off := Cast[int](m2_cells[map_tbl_cid].payload_off)
    if m2_cells[map_tbl_cid].cell_bytes >= 184 {
        _ = bits.WriteU32LE(mut m2_data[..], mt_off + 4, 21)
        m2_cells[map_tbl_cid].cell_bytes = 184
        m2_cells[map_tbl_cid].payload_len = 176
        // Drop any relocs landing past byte 184 of map_tbl_cid so reloc validation passes cleanly into B-2 check!
        var filt := List[image.FieldReloc].New(a)
        for r in m2.relocs {
            if Cast[int](r.cell_id) == map_tbl_cid && u64(r.off) >= 184 {
                continue
            }
            _ = filt.Push(r) else {}
        }
        m2.cells = m2_cells[..]
        m2.blob = m2_data[..]
        m2.relocs = filt.Done()[..]
        b2 := image.EncodeSnapshot(a, &m2) else {
            p.Check(false)
            return
        }
        p.Check(RevExpectCorruptPayload(mut cl, &*e, a, b2))
    }

    // Case 2c: Redirect Dict object's OffOverflow (+12) reloc to a plain InstanceObject cell.
    var m3 := RevCloneSnap(a, &dec) else {
        p.Check(false)
        return
    }
    var m3_relocs := a.Slice[image.FieldReloc](m3.relocs.Len()) else {
        p.Check(false)
        return
    }
    var patched_dict := false
    for i in 0..m3.relocs.Len() {
        m3_relocs[i] = m3.relocs[i]
        if Cast[int](m3_relocs[i].cell_id) == dict_cid && m3_relocs[i].off == 12 && m3_relocs[i].kind == image.RelocKind.Ref32 {
            m3_relocs[i].target = image.NodeRef(kind: image.RefKind.Cell, id: Trunc[u32](Cast[u64](plain_obj_cid)))
            patched_dict = true
        }
    }
    p.Check(patched_dict)
    m3.relocs = m3_relocs[..]
    b3 := image.EncodeSnapshot(a, &m3) else {
        p.Check(false)
        return
    }
    p.Check(RevExpectCorruptPayload(mut cl, &*e, a, b3))

    // B-5 check: Every failed EnterFromSnapshot above had ALREADY populated `cl.code_table` with Section 8 images!
    // Reusing `cl` for a clean `Enter` + `Close` MUST succeed with 0 leaked blocks and ZERO UAF!
    var got: i32 = 0
    census := cl.Enter(&*e, a, some(77), mut got, RevEvalOneBody) else {
        p.Check(false)
        return
    }
    p.Check(got == 42 && census.leaked_blocks == 0)
}

test "review B-2 & B-5: corrupt Map/Dict tables rejected cleanly & error-path FreeImages has zero UAF" (sys: &System) {
    probe := Wave0Probe.New()
    ctx := Wave0Ctx(a: sys.arena, alloc: sys.heap.Alloc(), probe: &probe)
    Run[&Wave0Ctx](sys.arena, sys.io, Options.Default(), &ctx, EngineTestB2AndB5).Must()
    if !probe.Passed() {
        sys.PrintErr("B-2/B-5 FAIL: seen={s} failed={f} first_fail={ff}\n", (
            s: probe.seen.Load(atomic.Relaxed),
            f: probe.failed.Load(atomic.Relaxed),
            ff: probe.first_fail.Load(atomic.Relaxed),
        )) else {}
    }
    Assert(probe.Passed())
}

// ===========================================================================
// B-3 & B-6 (OACB): Untrusted Section 8 mod_rec, NativeClass, and WTF-8 validation
// ===========================================================================

RevB3CaptureInit(w: mut Inside, p_ref: mut &Wave0Probe) {
    BodyCaptureAppRichInit(w, p_ref)
    // Ensure snapshot contains a genuine heap flat string cell (`is_string_bytes == true`) for B-3 checks!
    _ = w.Eval("b3-str.js", "globalThis.heapStr = 'velox-non-atom-heap-string-' + (100 + 23);") else {
        (*p_ref).Check(false)
    }
}

EngineTestB3AndB6Oacb(e: mut Engine, sc: &Scope, ctx: &Wave0Ctx into sc) {
    _ = sc
    a := ctx.a
    p := ctx.probe
    var opts := ClusterOptions.Default()
    opts.jsx = JsxOptions(
        mode: JsxMode.Automatic,
        factory: "React.createElement",
        fragment_factory: "React.Fragment",
        import_source: "velox",
        ssr_template_lowering: false,
        ssr_template_defs: false,
    )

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
    add_desc := MakeSyncHostFnDesc("vxAdd", 2, false, false, false, true)
    p.Check(cl.RegisterHostFunction(MakeSyncHostFnBindingRaw(add_desc, Wave0HostAdd)))

    var p_cap := p
    snap := cl.CaptureAppSnapshotWith(&*e, &run_a, hooks, mut p_cap, RevB3CaptureInit) else {
        p.Check(false)
        return
    }
    dec := image.DecodeSnapshot(&run_a, snap, none) else {
        p.Check(false)
        return
    }
    cb := dec.code_bundle
    p.Check(cb.Len() >= 24)
    fn_cnt := Cast[int](bits.ReadU32LE(cb, 8) else { 0 })
    mr_cnt := Cast[int](bits.ReadU32LE(cb, 12) else { 0 })
    nc_cnt := Cast[int](bits.ReadU32LE(cb, 16) else { 0 })
    atom_sec_len := Cast[int](bits.ReadU32LE(cb, 20) else { 0 })
    p.Check(fn_cnt >= 1 && mr_cnt >= 1 && nc_cnt >= 1)

    // Find a string cell index and a non-NativeClass shape index for hostile substitutions.
    var str_cid: u32 = 0xFFFF_FFFF
    for i in 0..dec.cells.Len() {
        if dec.cells[i].is_string_bytes {
            str_cid = Trunc[u32](Cast[u64](i))
            break
        }
    }
    var non_nc_shape: u32 = 0xFFFF_FFFF
    for i in 0..dec.shapes.Len() {
        if dec.shapes[i].instance_type != cell.InstanceNativeClass {
            non_nc_shape = Trunc[u32](Cast[u64](i))
            break
        }
    }
    p.Check(str_cid != 0xFFFF_FFFF && non_nc_shape != 0xFFFF_FFFF)

    // Walk OACB to locate exact byte offsets of atom table, mod_recs[0], and native_classes[0].
    atom_off := 24
    var pos := 24 + atom_sec_len
    for _ in 0..fn_cnt {
        ilen := Cast[int](bits.ReadU32LE(cb, pos + 4) else { 0 })
        pos += 8 + ilen
    }
    mr0_off := pos
    pos += mr_cnt * 9
    nc0_off := pos

    // B-3a: Point mod_recs[0].mr_ref to a string cell (NOT CaptureListLayout) -> rejected!
    var s1 := RevCloneSnap(&run_a, &dec) else {
        p.Check(false)
        return
    }
    var cb1 := run_a.Slice[u8](cb.Len()) else {
        p.Check(false)
        return
    }
    cb1.CopyFrom(cb)
    _ = bits.WriteU32LE(mut cb1[..], mr0_off + 5, str_cid)
    s1.code_bundle = cb1[..]
    p.Check(RevExpectSnapFail(mut cl, &*e, &run_a, image.EncodeSnapshot(&run_a, &s1) else {
        p.Check(false)
        return
    }, false))

    // B-3b: Point native_classes[0].proto_ref to a string cell -> rejected!
    var s2 := RevCloneSnap(&run_a, &dec) else {
        p.Check(false)
        return
    }
    var cb2 := run_a.Slice[u8](cb.Len()) else {
        p.Check(false)
        return
    }
    cb2.CopyFrom(cb)
    // nc layout: +0 cid(4), +4 pidx(4), +8 bmin(4), +12 bmax(4), +16 mcnt(4), +20 wmask(8), +28 scanon(4), +32 csz(8), +40 pref(5), +45 cref(5)
    _ = bits.WriteU32LE(mut cb2[..], nc0_off + 41, str_cid)
    s2.code_bundle = cb2[..]
    p.Check(RevExpectSnapFail(mut cl, &*e, &run_a, image.EncodeSnapshot(&run_a, &s2) else {
        p.Check(false)
        return
    }, false))

    // B-3c: Self-cycle parent_idx = 0 on native_classes[0] -> rejected!
    var s3 := RevCloneSnap(&run_a, &dec) else {
        p.Check(false)
        return
    }
    var cb3 := run_a.Slice[u8](cb.Len()) else {
        p.Check(false)
        return
    }
    cb3.CopyFrom(cb)
    _ = bits.WriteU32LE(mut cb3[..], nc0_off + 4, 0)
    s3.code_bundle = cb3[..]
    p.Check(RevExpectSnapFail(mut cl, &*e, &run_a, image.EncodeSnapshot(&run_a, &s3) else {
        p.Check(false)
        return
    }, false))

    // B-3d: Non-InstanceNativeClass shape_canon -> rejected!
    var s4 := RevCloneSnap(&run_a, &dec) else {
        p.Check(false)
        return
    }
    var cb4 := run_a.Slice[u8](cb.Len()) else {
        p.Check(false)
        return
    }
    cb4.CopyFrom(cb)
    _ = bits.WriteU32LE(mut cb4[..], nc0_off + 28, non_nc_shape)
    s4.code_bundle = cb4[..]
    p.Check(RevExpectSnapFail(mut cl, &*e, &run_a, image.EncodeSnapshot(&run_a, &s4) else {
        p.Check(false)
        return
    }, false))

    // B-3e: Out-of-bounds weak_slot_mask (bit >= member_count) -> rejected!
    var s5 := RevCloneSnap(&run_a, &dec) else {
        p.Check(false)
        return
    }
    var cb5 := run_a.Slice[u8](cb.Len()) else {
        p.Check(false)
        return
    }
    cb5.CopyFrom(cb)
    _ = bits.WriteU64LE(mut cb5[..], nc0_off + 20, u64(1) << 40)
    s5.code_bundle = cb5[..]
    p.Check(RevExpectSnapFail(mut cl, &*e, &run_a, image.EncodeSnapshot(&run_a, &s5) else {
        p.Check(false)
        return
    }, false))

    // B-6 (OACB): Malformed WTF-8 in OACB atom table MUST fail CorruptPayload (NOT OutOfMemory)!
    var s6 := RevCloneSnap(&run_a, &dec) else {
        p.Check(false)
        return
    }
    var cb6 := run_a.Slice[u8](cb.Len()) else {
        p.Check(false)
        return
    }
    cb6.CopyFrom(cb)
    acnt := Cast[int](bits.ReadU32LE(cb6[..], atom_off) else { 0 })
    var ap := atom_off + 4
    var dirtied := false
    for _ in 0..acnt {
        alen := Cast[int](bits.ReadU32LE(cb6[..], ap) else { 0 })
        ap += 4
        if alen >= 2 {
            cb6[ap] = 0xFF
            cb6[ap + 1] = 0xFE
            dirtied = true
            break
        }
        ap += alen
    }
    p.Check(dirtied)
    s6.code_bundle = cb6[..]
    p.Check(RevExpectCorruptPayload(mut cl, &*e, &run_a, image.EncodeSnapshot(&run_a, &s6) else {
        p.Check(false)
        return
    }))
}

test "review B-3 & B-6(OACB): reject bad mod_rec, NativeClass, and malformed OACB WTF-8" (sys: &System) {
    probe := Wave0Probe.New()
    ctx := Wave0Ctx(a: sys.arena, alloc: sys.heap.Alloc(), probe: &probe)
    Run[&Wave0Ctx](sys.arena, sys.io, Options.Default(), &ctx, EngineTestB3AndB6Oacb).Must()
    if !probe.Passed() {
        sys.PrintErr("B-3/B-6 FAIL: seen={s} failed={f} first_fail={ff}\n", (
            s: probe.seen.Load(atomic.Relaxed),
            f: probe.failed.Load(atomic.Relaxed),
            ff: probe.first_fail.Load(atomic.Relaxed),
        )) else {}
    }
    Assert(probe.Passed())
}

// ===========================================================================
// B-7: EdgeChangeProto proto_kind/key_kind agreement & GcPinned + moving GC
// ===========================================================================

RevCheckProtoSurvivesGc(w: mut Inside, p_ref: mut &Wave0Probe) {
    p := *p_ref
    js := """
    let sum = 0;
    for (let i = 0; i < 64; i++) {
        const tmp = { x: i, s: "k" + i };
        sum += tmp.x;
    }
    (Object.getPrototypeOf(childObj) === customProto && childObj.fromProto === 777 && sum > 0) ? 1 : 0;
    """
    v := w.Eval("b7-gc.js", js) else {
        p.Check(false)
        return
    }
    p.Check(word.IsInt32(v) && word.UnboxInt32(v) == 1)
    p.Check(!w.HeapLost())
}

EngineTestB7(e: mut Engine, sc: &Scope, ctx: &Wave0Ctx into sc) {
    _ = sc
    a := ctx.a
    p := ctx.probe
    opts := ClusterOptions.Default()
    var cl := e.NewCluster(a, opts) else {
        p.Check(false)
        return
    }
    defer cl.Close(mut *e)

    src := """
    globalThis.customProto = { fromProto: 777 };
    globalThis.childObj = { own: 1 };
    Object.setPrototypeOf(globalThis.childObj, globalThis.customProto);
    """
    snap := cl.CaptureAppSnapshot(&*e, a, opts, some(src)) else {
        p.Check(false)
        return
    }
    // 1. Valid EdgeChangeProto restores with GcPinned and survives StressEvacuateAll + StressVerifyHeap!
    var p_ok := p
    census := cl.EnterFromSnapshot(&*e, a, snap, some(333), mut p_ok, RevCheckProtoSurvivesGc) else {
        p.Check(false)
        return
    }
    p.Check(census.leaked_blocks == 0)

    // 2. Hostile OCTI where EdgeChangeProto has proto_kind == Raw while key_kind == NodeRef -> MUST reject InvalidShapeGraph!
    dec := image.DecodeSnapshot(a, snap, none) else {
        p.Check(false)
        return
    }
    var m := RevCloneSnap(a, &dec) else {
        p.Check(false)
        return
    }
    var ms := a.Slice[image.ShapeEntry](m.shapes.Len()) else {
        p.Check(false)
        return
    }
    var found_ecp := false
    for i in 0..m.shapes.Len() {
        ms[i] = m.shapes[i]
        if ms[i].transition_kind == shape.EdgeChangeProto && ms[i].key_kind == image.ShapeKeyKind.NodeRef {
            ms[i].proto_kind = image.ShapeProtoKind.Raw
            ms[i].proto_raw = 0
            found_ecp = true
        }
    }
    p.Check(found_ecp)
    m.shapes = ms[..]
    bad := image.EncodeSnapshot(a, &m) else {
        p.Check(false)
        return
    }
    p.Check(RevExpectInvalidShape(mut cl, &*e, a, bad))
}

test "review B-7: EdgeChangeProto proto_kind/key_kind validation & GcPinned moving-GC safety" (sys: &System) {
    probe := Wave0Probe.New()
    ctx := Wave0Ctx(a: sys.arena, alloc: sys.heap.Alloc(), probe: &probe)
    opts := Options(
        simulated: false,
        checks: ChecksRecord(slot: 0, stress: halo.StressVerifyHeap | halo.StressEvacuateAll),
        coverage: 0,
        nursery_blocks: 8,
        cluster_inbox_slots: 0,
    )
    Run[&Wave0Ctx](sys.arena, sys.io, opts, &ctx, EngineTestB7).Must()
    if !probe.Passed() {
        sys.PrintErr("B-7 FAIL: seen={s} failed={f} first_fail={ff}\n", (
            s: probe.seen.Load(atomic.Relaxed),
            f: probe.failed.Load(atomic.Relaxed),
            ff: probe.first_fail.Load(atomic.Relaxed),
        )) else {}
    }
    Assert(probe.Passed())
}

// ===========================================================================
// B-8: InstallSnapshot freezes RegisterHostFunction (no fingerprint TOCTOU bypass)
// ===========================================================================

EngineTestB8(e: mut Engine, sc: &Scope, ctx: &Wave0Ctx into sc) {
    _ = sc
    a := ctx.a
    p := ctx.probe
    opts := ClusterOptions.Default()
    var cl := e.NewCluster(a, opts) else {
        p.Check(false)
        return
    }
    defer cl.Close(mut *e)

    snap := cl.CaptureAppSnapshot(&*e, a, opts, some("globalThis.x = 1;")) else {
        p.Check(false)
        return
    }
    // Before supervisor starts, install snapshot -> MUST freeze RegisterHostFunction!
    sid := cl.InstallSnapshot(&*e, snap) else {
        p.Check(false)
        return
    }
    p.Check(sid == 1)

    late_desc := MakeSyncHostFnDesc("lateHostFn", 2, false, false, false, true)
    p.Check(!cl.RegisterHostFunction(MakeSyncHostFnBindingRaw(late_desc, Wave0HostAdd)))
    p.Check(cl.HostFunctionCount() == 0)
}

test "review B-8: InstallSnapshot freezes Cluster.RegisterHostFunction" (sys: &System) {
    probe := Wave0Probe.New()
    ctx := Wave0Ctx(a: sys.arena, alloc: sys.heap.Alloc(), probe: &probe)
    RunWithHeap[&Wave0Ctx](sys.arena, sys.heap, sys.io, Options.Default(), &ctx, EngineTestB8).Must()
    if !probe.Passed() {
        sys.PrintErr("B-8 FAIL: seen={s} failed={f} first_fail={ff}\n", (
            s: probe.seen.Load(atomic.Relaxed),
            f: probe.failed.Load(atomic.Relaxed),
            ff: probe.first_fail.Load(atomic.Relaxed),
        )) else {}
    }
    Assert(probe.Passed())
}

// ===========================================================================
// B-6 (Runtime LUMA SyntaxError / SX19 eviction) & B-9 (E2E TSX Automatic Hygiene)
// ===========================================================================

RevBadWtf8LumaHostLoad(
    host: ?dyn.SharedRef,
    ctx: u64,
    env: mut runtime.Env,
    module_id: u32,
    out_source: mut List[u8],
    out_kind: mut u8,
): HostModuleStatus {
    _ = host
    _ = ctx
    if module_id == 201 {
        out_source.Extend(VeloxJsxRuntimeSrc.AsBytes()) else { return HostModuleStatus.Unsupported }
        *out_kind = HostModuleKindJs
        return HostModuleStatus.Ok
    }
    if module_id == 204 {
        var sc := env.scratch.Sub() else { return HostModuleStatus.Unsupported }
        defer sc.Free()
        base := CompileToLuma(&sc, "m.ts", "export const ok = 1;", true, JsxOptions.Default()) else {
            return HostModuleStatus.Unsupported
        }
        hdr := VerifyLuma(base) else { return HostModuleStatus.Unsupported }
        var work := sc.Slice[u8](base.Len()) else { return HostModuleStatus.Unsupported }
        work.CopyFrom(base)
        atom_off := base.Len() - 32 - Cast[int](hdr.module_section_bytes) - Cast[int](hdr.atom_section_bytes)
        acnt := Cast[int](bits.ReadU32LE(base, atom_off) else { 0 })
        var ap := atom_off + 4
        for _ in 0..acnt {
            alen := Cast[int](bits.ReadU32LE(base, ap) else { 0 })
            ap += 4
            if alen >= 2 {
                work[ap] = 0xFF
                work[ap + 1] = 0xFE
                break
            }
            ap += alen
        }
        sum := hash.Blake3(work[0..(work.Len() - 32)])
        for k in 0..32 { work[work.Len() - 32 + k] = sum[k] }
        out_source.Extend(work[..]) else { return HostModuleStatus.Unsupported }
        *out_kind = HostModuleKindLuma
        return HostModuleStatus.Ok
    }
    return HostModuleStatus.Unsupported
}

BodyTestB6AndB9E2E(w: mut Inside, p_ref: mut &Wave0Probe) {
    p := *p_ref
    // 1. B-6 runtime: importing a HostModuleKindLuma with malformed WTF-8 must throw SyntaxError (NOT Fault OOM / HeapLost)!
    var got_syntax_err := false
    _ = w.ImportModule("./cached.luma") else err {
        got_syntax_err = match err {
            runtime.ScriptThrow(phase: _) { true }
            _ { false }
        }
        word.Undefined
    }
    p.Check(got_syntax_err && !w.HeapLost())

    // 2. B-9 E2E: TSX automatic module with user `_jsx`, `_jsxs`, `_Fragment` declarations before & after JSX!
    hyg_src := """
    const _jsx = 40;
    const _Fragment = 2;
    export function run() {
        const el = <><span>{_jsx}</span><span>{_Fragment}</span></>;
        const _jsxs = 100;
        return { el, sum: _jsx + _Fragment + _jsxs };
    }
    """
    ns := w.EvalModule("hyg.tsx", hyg_src, 0) else {
        p.Check(false)
        return
    }
    w.SetGlobal("hygNs", ns) else {
        p.Check(false)
        return
    }
    ok := w.Eval("b9-check.js", """
        const r = hygNs.run();
        (r.sum === 142 && r.el.kind === "jsxs" && r.el.type === "FRAG"
         && r.el.props.children.length === 2
         && r.el.props.children[0].props.children === 40
         && r.el.props.children[1].props.children === 2) ? 1 : 0;
    """) else {
        p.Check(false)
        return
    }
    p.Check(word.IsInt32(ok) && word.UnboxInt32(ok) == 1)
    p.Check(!w.HeapLost())
}

EngineTestB6AndB9E2E(e: mut Engine, sc: &Scope, ctx: &Wave0Ctx into sc) {
    _ = sc
    a := ctx.a
    p := ctx.probe
    var opts := ClusterOptions.Default()
    opts.jsx = JsxOptions(
        mode: JsxMode.Automatic,
        factory: "React.createElement",
        fragment_factory: "React.Fragment",
        import_source: "velox",
        ssr_template_lowering: false,
        ssr_template_defs: false,
    )
    host_box := Wave0HooksHost.New()
    host_ref := dyn.SharedRef.Of(&host_box)
    hooks := EnterHooks(
        event_loop: none,
        module_hooks: some(HostModuleHooks(
            host: some(host_ref),
            ctx: 0,
            resolve_module: some(Wave0HostResolve),
            load_module: some(RevBadWtf8LumaHostLoad),
            init_import_meta: none,
            import_dynamic: none,
            ensure_can_compile_strings: none,
        )),
        promise_rejection: none,
        buffer_host: none,
    )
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
    census := cl.EnterWithHooks(&*e, &run_a, some(909), hooks, mut p_body, BodyTestB6AndB9E2E) else {
        p.Check(false)
        return
    }
    p.Check(census.leaked_blocks == 0)
}

test "review B-6(runtime) & B-9(E2E): malformed LUMA throws SyntaxError & TSX automatic JSX hygiene" (sys: &System) {
    probe := Wave0Probe.New()
    ctx := Wave0Ctx(a: sys.arena, alloc: sys.heap.Alloc(), probe: &probe)
    Run[&Wave0Ctx](sys.arena, sys.io, Options.Default(), &ctx, EngineTestB6AndB9E2E).Must()
    if !probe.Passed() {
        sys.PrintErr("B-6/B-9 FAIL: seen={s} failed={f} first_fail={ff}\n", (
            s: probe.seen.Load(atomic.Relaxed),
            f: probe.failed.Load(atomic.Relaxed),
            ff: probe.first_fail.Load(atomic.Relaxed),
        )) else {}
    }
    Assert(probe.Passed())
}
