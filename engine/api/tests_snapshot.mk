// Why: boot snapshots must capture deterministically, reject corrupt inputs safely, rehash across secrets, and match fresh realm execution.
// What: tests for snapshot determinism, G1 validation of truncated/corrupt snapshots, full JS parity across seeds, moving nursery GC, and private-symbol shape restoration.
// How: captures OCTI boot images, boots fresh clusters under distinct seeds, and runs parity suites under StressVerifyHeap.

import oct_base.bits
import oct_heap.halo
import oct_heap.image
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.shape
import std.simd

const SnapshotParitySrc: str = """
var out = [];
var o = Object.assign({ a: 1 }, { b: 2 });
out.push("obj:" + o.a + "," + o.b + "," + Object.keys(o).join("-"));

var arr = [3, 1, 4, 1, 5].map(function (x) { return x * 2; }).filter(function (x) { return x > 2; });
out.push("arr:" + arr.join(","));

var m = new Map();
m.set("k1", 10);
m.set("k2", 20);
var s = new Set([1, 2, 2, 3]);
out.push("col:" + m.get("k1") + "," + m.get("k2") + "," + m.size + "," + s.size);

var re = /([a-z]+)-(\\d+)/;
var rm = re.exec("oct-42");
out.push("re:" + rm[1] + ":" + rm[2]);

var d = new Date(Date.UTC(2026, 0, 15, 12, 30, 0));
out.push("date:" + d.toISOString() + ":" + (typeof d.getTimezoneOffset()));

var ta = new Int32Array([10, 20, 30, 40]);
var tsum = 0;
for (var i = 0; i < ta.length; i++) {
    tsum += ta[i];
}
out.push("ta:" + tsum);

function makeCounter(base) {
    var n = base;
    return function (step) {
        n += step;
        return n;
    };
}
var ctr = makeCounter(100);
out.push("clo:" + ctr(5) + "," + ctr(7));

var pval = 0;
Promise.resolve(21).then(function (v) { pval = v * 2; });

var parsed = JSON.parse('{"x":[1,2,3]}');
out.push("json:" + JSON.stringify(parsed));

var iterObj = {};
iterObj[Symbol.iterator] = function () {
    var k = 0;
    return {
        next: function () {
            k++;
            return k <= 3 ? { value: k * 10, done: false } : { value: undefined, done: true };
        }
    };
};
var isum = 0;
for (var v of iterObj) {
    isum += v;
}
out.push("iter:" + isum);
print(out.join("|"));
"""

const SnapshotGcStressSrc: str = """
function churn(n) {
    var acc = 0;
    var map = new Map();
    for (var i = 0; i < n; i++) {
        var obj = { a: i, b: [i, i + 1], c: "k" + (i & 7) };
        if ((i & 1) === 0) {
            map.set(obj.c, obj.a);
        }
        acc = (acc + obj.a + obj.b[1]) | 0;
    }
    return acc + map.size;
}
print(churn(48));
"""

struct SnapEvalOut {
    out_buf: [512]u8
    out_len: int
    err: bool
    prom_ok: bool
    hv_lost: bool
}

CopyEvalOut(ctx: mut SnapEvalOut, raw: []u8) {
    n := if raw.Len() < 512 { raw.Len() } else { 512 }
    for i in 0..n {
        ctx.out_buf[i] = raw[i]
    }
    ctx.out_len = n
}

RunSnapParityBody(w: mut Inside, ctx: mut SnapEvalOut) {
    res := w.Eval("snap-parity.js", SnapshotParitySrc) else {
        ctx.err = true
        return
    }
    if word.IsSentinel(res) {
        ctx.err = true
        return
    }
    w.MicrotaskCheckpoint() else {
        ctx.err = true
        return
    }
    pcheck := w.Eval("snap-prom.js", "pval") else {
        ctx.err = true
        return
    }
    ctx.prom_ok = word.IsInt32(pcheck) && word.UnboxInt32(pcheck) == 42
    ctx.hv_lost = w.HeapLost()
    CopyEvalOut(ctx, w.Output())
}

RunSnapGcBody(w: mut Inside, ctx: mut SnapEvalOut) {
    res := w.Eval("snap-gc.js", SnapshotGcStressSrc) else {
        ctx.err = true
        return
    }
    if word.IsSentinel(res) {
        ctx.err = true
        return
    }
    ctx.hv_lost = w.HeapLost()
    CopyEvalOut(ctx, w.Output())
}

struct SnapSuiteCtx {
    a: &Arena
    ok: bool
}

RunSnapParitySuite(e: mut Engine, sc: &Scope, ctx: mut SnapSuiteCtx) {
    _ = sc
    a := ctx.a
    opts := ClusterOptions.Default()
    snap1 := CaptureBootSnapshot(mut *e, a, opts) else { return }
    snap2 := CaptureBootSnapshot(mut *e, a, opts) else { return }
    if !simd.Equal(snap1, snap2) {
        return
    }
    info := VerifyBootSnapshot(snap1, opts) else { return }
    if info.cell_count < 100 || info.shape_count < 20 || info.atom_count < 50 || info.global_count < 20 {
        return
    }

    // Corrupt / wrong-options snapshots must fail cleanly (G1).
    var bad_opts := opts
    bad_opts.shared_memory = !opts.shared_memory
    var fp_rejected := false
    _ = VerifyBootSnapshot(snap1, bad_opts) else { fp_rejected = true }
    if !fp_rejected {
        return
    }
    var trunc_rejected := false
    _ = VerifyBootSnapshot(snap1[0..snap1.Len() / 2], opts) else { trunc_rejected = true }
    if !trunc_rejected {
        return
    }

    // Fresh baseline execution under seed A.
    var fresh_cl := e.NewCluster(a, opts) else { return }
    defer fresh_cl.Close(mut *e)
    var fresh_out := SnapEvalOut(out_buf: [0; 512], out_len: 0, err: false, prom_ok: false, hv_lost: false)
    fresh_leaks := fresh_cl.Enter(&*e, a, some(0x1111_2222_3333_4444), mut fresh_out, RunSnapParityBody) else { return }
    if fresh_out.err || !fresh_out.prom_ok || fresh_out.hv_lost || fresh_leaks.leaked_blocks != 0 {
        return
    }

    // Snapshot-bootstrapped execution under DIFFERENT seed B (proving IMG3 secret rehash).
    var snap_cl := e.NewCluster(a, opts) else { return }
    defer snap_cl.Close(mut *e)
    var snap_out := SnapEvalOut(out_buf: [0; 512], out_len: 0, err: false, prom_ok: false, hv_lost: false)
    snap_leaks := snap_cl.EnterFromSnapshot(&*e, a, snap1, some(0x9999_8888_7777_6666), mut snap_out, RunSnapParityBody) else { return }
    if snap_out.err || !snap_out.prom_ok || snap_out.hv_lost || snap_leaks.leaked_blocks != 0 {
        return
    }
    if fresh_out.out_len == 0 || fresh_out.out_len != snap_out.out_len ||
        !simd.Equal(fresh_out.out_buf[0..fresh_out.out_len], snap_out.out_buf[0..snap_out.out_len]) {
        return
    }
    ctx.ok = true
}

RunSnapGcSuite(e: mut Engine, sc: &Scope, ctx: mut SnapSuiteCtx) {
    _ = sc
    a := ctx.a
    opts := ClusterOptions.Default()
    snap := CaptureBootSnapshot(mut *e, a, opts) else { return }
    var cl := e.NewCluster(a, opts) else { return }
    defer cl.Close(mut *e)
    var out := SnapEvalOut(out_buf: [0; 512], out_len: 0, err: false, prom_ok: false, hv_lost: false)
    leaks := cl.EnterFromSnapshot(&*e, a, snap, some(0xCAFE_BABE_1234_5678), mut out, RunSnapGcBody) else { return }
    // sum_{i=0..47} (2*i + 1) = 48*48 = 2304; i even -> i & 7 in {0, 2, 4, 6} -> map.size = 4 -> 2308.
    if out.err || out.hv_lost || leaks.leaked_blocks != 0 {
        return
    }
    if out.out_len != 5 || !simd.Equal(out.out_buf[0..out.out_len], b"2308\n") {
        return
    }
    ctx.ok = true
}

test "O12B Snapshot deterministic capture, G1 validation, and full JS parity across secrets" (sys: &System) {
    var ctx := SnapSuiteCtx(a: sys.arena, ok: false)
    _ = try Run(sys.arena, sys.io, Options.Default(), mut ctx, RunSnapParitySuite)
    Assert(ctx.ok)
}

test "O12B Snapshot-bootstrapped realm survives moving nursery GC and HV1 stress with zero leaks" (sys: &System) {
    var opts := Options.Default()
    opts.checks.stress = halo.StressNurseryEverySafepoint | halo.StressVerifyHeap
    var ctx := SnapSuiteCtx(a: sys.arena, ok: false)
    _ = try Run(sys.arena, sys.io, opts, mut ctx, RunSnapGcSuite)
    Assert(ctx.ok)
}

RunPrivSymCheckBody(w: mut Inside, ctx: mut SnapEvalOut) {
    res := w.Eval("snap-privsym.js", """
var syms = Object.getOwnPropertySymbols(__o12bPrivObj);
print(syms.length + ":" + __o12bPrivObj[syms[0]]);
""") else {
        ctx.err = true
        return
    }
    if word.IsSentinel(res) {
        ctx.err = true
        return
    }
    ctx.hv_lost = w.HeapLost()
    CopyEvalOut(ctx, w.Output())
}

RunSnapB12Suite(e: mut Engine, sc: &Scope, ctx: mut SnapSuiteCtx) {
    _ = sc
    a := ctx.a
    opts := ClusterOptions.Default()
    raw_snap := CaptureBootSnapshot(mut *e, a, opts) else { return }
    fp := BootSnapshotFingerprint(opts)

    // Helper: decode fresh mutable SnapshotData copy for each adversarial mutation.
    var cl := e.NewCluster(a, opts) else { return }
    defer cl.Close(mut *e)
    var dummy := SnapEvalOut(out_buf: [0; 512], out_len: 0, err: false, prom_ok: false, hv_lost: false)

    // 1. Mismatched `cell_bytes` vs `halo.Layouts.Plan` on a dynamic object cell -> rejected cleanly!
    var dec1 := image.DecodeSnapshot(a, raw_snap, some(fp)) else { return }
    cells1 := a.Slice[image.CellEntry](dec1.cells.Len()) else { return }
    for i in 0..dec1.cells.Len() { cells1[i] = dec1.cells[i] }
    var obj_cid := -1
    for i in 0..cells1.Len() {
        if cells1[i].is_dynamic_shape && !cells1[i].is_string_bytes && cells1[i].cell_bytes >= 24 {
            obj_cid = i
            break
        }
    }
    if obj_cid < 0 { return }
    cells1[obj_cid].cell_bytes = cells1[obj_cid].cell_bytes +% 8
    blob1 := a.Slice[u8](dec1.blob.Len() + 8) else { return }
    for i in 0..dec1.blob.Len() { blob1[i] = dec1.blob[i] }
    for i in 0..8 { blob1[dec1.blob.Len() + i] = 0 }
    // Copy cell payload + 8 extra zero bytes at end of blob.
    old_p := dec1.CellPayload(Cast[u32](obj_cid))
    blob1_ext := a.Slice[u8](dec1.blob.Len() + old_p.Len() + 8) else { return }
    for i in 0..dec1.blob.Len() { blob1_ext[i] = dec1.blob[i] }
    for i in 0..old_p.Len() { blob1_ext[dec1.blob.Len() + i] = old_p[i] }
    for i in 0..8 { blob1_ext[dec1.blob.Len() + old_p.Len() + i] = 0 }
    cells1[obj_cid].payload_off = Trunc[u32](Cast[u64](dec1.blob.Len()))
    cells1[obj_cid].payload_len = Trunc[u32](Cast[u64](old_p.Len() + 8))
    dec1.blob = blob1_ext[..]
    dec1.cells = cells1[..]
    var bad1_rejected := false
    _ = cl.EnterFromPreparedSnapshot(&*e, a, &dec1, some(1), mut dummy, RunSnapGcBody) else { bad1_rejected = true }
    if !bad1_rejected { return }

    // 2. Forged non-relocated heap reference inside a `ValueField` -> rejected cleanly!
    var dec2 := image.DecodeSnapshot(a, raw_snap, some(fp)) else { return }
    blob2 := a.Slice[u8](dec2.blob.Len()) else { return }
    for i in 0..dec2.blob.Len() { blob2[i] = dec2.blob[i] }
    var vf_patched := false
    for r in dec2.relocs {
        if r.kind == image.RelocKind.Value {
            ce := dec2.cells[Cast[int](r.cell_id)]
            at := Cast[int](ce.payload_off) + Cast[int](r.off -% 8)
            _ = bits.WriteU64LE(blob2, at, word.EncodeObjectUnchecked(1))
            vf_patched = true
            break
        }
    }
    if !vf_patched { return }
    dec2.blob = blob2[..]
    var bad2_rejected := false
    _ = cl.EnterFromPreparedSnapshot(&*e, a, &dec2, some(2), mut dummy, RunSnapGcBody) else { bad2_rejected = true }
    if !bad2_rejected { return }

    // 3. Out-of-bounds `rel_fn` on an `InstanceFunction` cell -> rejected cleanly!
    var dec3 := image.DecodeSnapshot(a, raw_snap, some(fp)) else { return }
    blob3 := a.Slice[u8](dec3.blob.Len()) else { return }
    for i in 0..dec3.blob.Len() { blob3[i] = dec3.blob[i] }
    var fn_patched := false
    for ce in dec3.cells {
        if ce.is_dynamic_shape && !ce.is_string_bytes && cell.IsFunctionType(dec3.shapes[Cast[int](ce.shape_id)].instance_type) && ce.cell_bytes >= 20 {
            at := Cast[int](ce.payload_off) + Cast[int](closure.OffFunctionIndex -% 8)
            _ = bits.WriteU32LE(blob3, at, 0x00FF_FFFF)
            fn_patched = true
            break
        }
    }
    if !fn_patched { return }
    dec3.blob = blob3[..]
    var bad3_rejected := false
    _ = cl.EnterFromPreparedSnapshot(&*e, a, &dec3, some(3), mut dummy, RunSnapGcBody) else { bad3_rejected = true }
    if !bad3_rejected { return }

    // 4. Private-symbol-keyed shape restore: add a `SymbolKind.Private` symbol, a shape transition keyed
    //    by that symbol, an ordinary object cell holding `BoxInt32(777)` in slot 0, and global `__o12bPrivObj`!
    var dec4 := image.DecodeSnapshot(a, raw_snap, some(fp)) else { return }
    // Append atom "__o12bPrivObj" and object payload (24 bytes total cell -> 16B payload: 8B elements=0 + 8B slot0=777).
    gname := b"__o12bPrivObj"
    blob4 := a.Slice[u8](dec4.blob.Len() + gname.Len() + 16) else { return }
    for i in 0..dec4.blob.Len() { blob4[i] = dec4.blob[i] }
    gname_off := Trunc[u32](Cast[u64](dec4.blob.Len()))
    for i in 0..gname.Len() { blob4[dec4.blob.Len() + i] = gname[i] }
    obj_pay_off := Trunc[u32](Cast[u64](dec4.blob.Len() + gname.Len()))
    for i in 0..16 { blob4[Cast[int](obj_pay_off) + i] = 0 }
    _ = bits.WriteU64LE(blob4, Cast[int](obj_pay_off) + 8, word.BoxInt32(777))

    atoms4 := a.Slice[image.AtomEntry](dec4.atoms.Len() + 1) else { return }
    for i in 0..dec4.atoms.Len() { atoms4[i] = dec4.atoms[i] }
    gname_atom_id := Trunc[u32](Cast[u64](dec4.atoms.Len()))
    atoms4[Cast[int](gname_atom_id)] = image.AtomEntry(off: gname_off, len: Trunc[u32](Cast[u64](gname.Len())))

    syms4 := a.Slice[image.SymbolEntry](dec4.symbols.Len() + 1) else { return }
    for i in 0..dec4.symbols.Len() { syms4[i] = dec4.symbols[i] }
    priv_sym_id := Trunc[u32](Cast[u64](dec4.symbols.Len()))
    syms4[Cast[int](priv_sym_id)] = image.SymbolEntry(
        kind: image.SymbolKind.Private,
        wk_id: 0,
        flags: 0,
        desc: image.RawEncodedValue(word.Undefined),
    )

    shapes4 := a.Slice[image.ShapeEntry](dec4.shapes.Len() + 2) else { return }
    for i in 0..dec4.shapes.Len() { shapes4[i] = dec4.shapes[i] }
    root_sh_id := Trunc[u32](Cast[u64](dec4.shapes.Len()))
    child_sh_id := root_sh_id +% 1
    shapes4[Cast[int](root_sh_id)] = image.ShapeEntry(
        parent: image.NoParentShape,
        instance_type: cell.InstanceOrdinary,
        flags: 0,
        inline_cap: 1,
        internal_words: 0,
        transition_kind: 0,
        transition_attrs: 0,
        proto_kind: image.ShapeProtoKind.Raw,
        key_kind: image.ShapeKeyKind.Raw,
        is_agent_local: false,
        proto_raw: word.Null,
        proto_ref: image.NullNodeRef,
        key_raw: 0,
        key_ref: image.NullNodeRef,
    )
    shapes4[Cast[int](child_sh_id)] = image.ShapeEntry(
        parent: root_sh_id,
        instance_type: cell.InstanceOrdinary,
        flags: 0,
        inline_cap: 1,
        internal_words: 0,
        transition_kind: shape.EdgeAddData,
        transition_attrs: shape.AttrWritable | shape.AttrEnumerable | shape.AttrConfigurable,
        proto_kind: image.ShapeProtoKind.Raw,
        key_kind: image.ShapeKeyKind.NodeRef,
        is_agent_local: false,
        proto_raw: word.Null,
        proto_ref: image.NullNodeRef,
        key_raw: 0,
        key_ref: image.NodeRef(kind: image.RefKind.Symbol, id: priv_sym_id),
    )

    cells4 := a.Slice[image.CellEntry](dec4.cells.Len() + 1) else { return }
    for i in 0..dec4.cells.Len() { cells4[i] = dec4.cells[i] }
    priv_obj_cid := Trunc[u32](Cast[u64](dec4.cells.Len()))
    cells4[Cast[int](priv_obj_cid)] = image.CellEntry(
        is_dynamic_shape: true,
        is_string_bytes: false,
        shape_id: child_sh_id,
        aux8: 0,
        aux16: 0,
        cell_bytes: 24,
        payload_off: obj_pay_off,
        payload_len: 16,
    )

    globs4 := a.Slice[image.GlobalEntry](dec4.globals.Len() + 1) else { return }
    for i in 0..dec4.globals.Len() { globs4[i] = dec4.globals[i] }
    globs4[dec4.globals.Len()] = image.GlobalEntry(
        key: image.NodeRef(kind: image.RefKind.Atom, id: gname_atom_id),
        attrs: shape.AttrWritable | shape.AttrEnumerable,
        val: image.EncodedValue(kind: image.ValKind.Object, raw: 0, target: image.NodeRef(kind: image.RefKind.Cell, id: priv_obj_cid)),
    )

    dec4.blob = blob4[..]
    dec4.atoms = atoms4[..]
    dec4.symbols = syms4[..]
    dec4.shapes = shapes4[..]
    dec4.cells = cells4[..]
    dec4.globals = globs4[..]
    re_enc := image.EncodeSnapshot(a, &dec4) else { return }
    var priv_out := SnapEvalOut(out_buf: [0; 512], out_len: 0, err: false, prom_ok: false, hv_lost: false)
    leaks4 := cl.EnterFromSnapshot(&*e, a, re_enc, some(0x5555_6666_7777_8888), mut priv_out, RunPrivSymCheckBody) else { return }
    if priv_out.err || priv_out.hv_lost || leaks4.leaked_blocks != 0 {
        return
    }
    if priv_out.out_len != 6 || !simd.Equal(priv_out.out_buf[0..priv_out.out_len], b"1:777\n") {
        return
    }
    ctx.ok = true
}

test "O12B Snapshot [B-12] adversarial restore rejects forged cells/refs/natives and round-trips private-symbol shapes" (sys: &System) {
    var ctx := SnapSuiteCtx(a: sys.arena, ok: false)
    _ = try Run(sys.arena, sys.io, Options.Default(), mut ctx, RunSnapB12Suite)
    Assert(ctx.ok)
}
