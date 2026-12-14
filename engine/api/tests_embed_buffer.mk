// Why: Hosts need a per-agent embedder byte buffer (`env.embed_buf` / `Inside.EmbedBuf`), direct
// HTML-escaped string append (`NativeAppendStringBytesToEmbedBuf`), and 2-slot native instance allocation
// (`NativeAllocInstance2InEnv`).
// What: Unit tests covering `EmbedBuf`/`ClearEmbedBuf`/`ReserveEmbedBuf`, `NativeAppendStringBytesToEmbedBuf`
// (raw, HTML escape, SIMD boundary lengths, non-ASCII, ropes, lone surrogates, error cases),
// `NativeAllocInstance2InEnv` (including GC stress & `VerifyHeap`), and `StringifyJsonUtf8To` direct writes.
// How: Installs synchronous host callbacks + 2-slot and 1-slot native classes and drives them under normal and
// `StressGcEveryAlloc` options.

import oct_heap.halo
import oct_heap.word

const Vx35PairClassName: str = "__vx35_pair"
const Vx35SingleClassName: str = "__vx35_single"
const Vx35PairMembers: u32 = 2
const Vx35SingleMembers: u32 = 1
const Vx35ExtHandle: u64 = 0x1234_5678_9ABC_DEF0
const Vx35NoBrandSlots: []BrandSlotDesc = []

const Vx35EmbedPairIds: u32 = 0
const Vx35EmbedPairCell: u32 = 1
const Vx35EmbedPairCap: u32 = 2
const Vx35EmbedSingleIds: u32 = 3
const Vx35EmbedSingleCell: u32 = 4
const Vx35EmbedSingleCap: u32 = 5
const Vx35Shift32: u64 = 32
const Vx35Mask32: u64 = 0xFFFF_FFFF

const Vx35ReserveBytes: int = 4096

Vx35LoadPlan(env: &NativeEnv, id_slot: u32, cell_slot: u32, cap_slot: u32, member_count: u32): NativeAllocPlan {
    ids := NativeEmbedderSlotInEnv(env, id_slot)
    return NativeAllocPlan(
        class_id: Trunc[u32](ids & Vx35Mask32),
        shape_id: Trunc[u32](ids >> Vx35Shift32),
        cell_size: NativeEmbedderSlotInEnv(env, cell_slot),
        member_count: member_count,
        inline_cap: Trunc[u32](NativeEmbedderSlotInEnv(env, cap_slot)),
    )
}

// `__vx35_append(val, escape_bool)`: returns the `i32` status from `NativeAppendStringBytesToEmbedBuf`.
HostVx35Append(env: mut NativeEnv, fp: u64): word.Value {
    v := CapiFrameArg(&*env, fp, 0)
    esc := CapiFrameArg(&*env, fp, 1) == word.True
    rc := NativeAppendStringBytesToEmbedBuf(env, v, esc)
    return word.BoxInt32(rc)
}

// `__vx35_pair(s0, s1)`: allocates a 2-slot native instance via `NativeAllocInstance2InEnv`.
HostVx35MakePair(env: mut NativeEnv, fp: u64): word.Value {
    s0 := CapiFrameArg(&*env, fp, 0)
    s1 := CapiFrameArg(&*env, fp, 1)
    plan := Vx35LoadPlan(&*env, Vx35EmbedPairIds, Vx35EmbedPairCell, Vx35EmbedPairCap, Vx35PairMembers)
    inst := NativeAllocInstance2InEnv(env, &plan, Vx35ExtHandle, s0, s1) else {
        return CapiThrowRangeError(env, "vx35: pair alloc failed")
    }
    return inst
}

// `__vx35_read_pair(obj)`: reads `[s0, s1]` back via `NativeReadMemberInEnv`, or `"bad"` if invalid.
HostVx35ReadPair(env: mut NativeEnv, fp: u64): word.Value {
    obj := CapiFrameArg(&*env, fp, 0)
    plan := Vx35LoadPlan(&*env, Vx35EmbedPairIds, Vx35EmbedPairCell, Vx35EmbedPairCap, Vx35PairMembers)
    h := NativeInstanceHandleInEnv(&*env, obj, plan.class_id) else {
        return NativeBoxUtf8BytesInEnv(env, "bad-brand".AsBytes())
    }
    if h != Vx35ExtHandle {
        return NativeBoxUtf8BytesInEnv(env, "bad-handle".AsBytes())
    }
    s0 := NativeReadMemberInEnv(&*env, obj, 0)
    s1 := NativeReadMemberInEnv(&*env, obj, 1)
    if word.IsString(s0) && word.IsString(s1) {
        _ = NativeAppendStringBytesToEmbedBuf(env, s0, false)
        env.embed_buf.Push(0x3A) else { return word.False }
        _ = NativeAppendStringBytesToEmbedBuf(env, s1, false)
        return word.True
    }
    if word.IsInt32(s0) && word.IsInt32(s1) {
        return word.BoxInt32(word.UnboxInt32(s0) + word.UnboxInt32(s1))
    }
    return word.False
}

// `__vx35_bad_alloc2()`: verifies `NativeAllocInstance2InEnv` returns `none` for `member_count < 2` or stale shape.
HostVx35BadAlloc2(env: mut NativeEnv, fp: u64): word.Value {
    _ = fp
    single := Vx35LoadPlan(&*env, Vx35EmbedSingleIds, Vx35EmbedSingleCell, Vx35EmbedSingleCap, Vx35SingleMembers)
    if NativeAllocInstance2InEnv(env, &single, 0, word.BoxInt32(1), word.BoxInt32(2)).IsSome() {
        return word.False
    }
    var stale := Vx35LoadPlan(&*env, Vx35EmbedPairIds, Vx35EmbedPairCell, Vx35EmbedPairCap, Vx35PairMembers)
    stale.shape_id = 0x00FF_FFFF
    if NativeAllocInstance2InEnv(env, &stale, 0, word.BoxInt32(1), word.BoxInt32(2)).IsSome() {
        return word.False
    }
    return word.True
}

Vx35Install(w: mut Inside): bool {
    var descs: [2]NativeClassDesc = [
        NativeClassDesc(
            name: Vx35PairClassName,
            parent_name: "",
            member_count: Vx35PairMembers,
            weak_slot_mask: 0,
            has_external: true,
            brand_slots: Vx35NoBrandSlots,
            methods: EmptyNativeClassMethods,
            ctor: none,
            trace: none,
        ),
        NativeClassDesc(
            name: Vx35SingleClassName,
            parent_name: "",
            member_count: Vx35SingleMembers,
            weak_slot_mask: 0,
            has_external: false,
            brand_slots: Vx35NoBrandSlots,
            methods: EmptyNativeClassMethods,
            ctor: none,
            trace: none,
        ),
    ]
    var ids: [2]u32 = [0; 2]
    w.RegisterNativeClassesInto(&descs, mut ids) else { return false }
    p_plan := w.PrepareNativeAlloc(ids[0]) else { return false }
    s_plan := w.PrepareNativeAlloc(ids[1]) else { return false }
    if !w.SetEmbedderSlot(Vx35EmbedPairIds, u64(p_plan.class_id) | (u64(p_plan.shape_id) << Vx35Shift32)) ||
        !w.SetEmbedderSlot(Vx35EmbedPairCell, p_plan.cell_size) ||
        !w.SetEmbedderSlot(Vx35EmbedPairCap, u64(p_plan.inline_cap)) {
        return false
    }
    if !w.SetEmbedderSlot(Vx35EmbedSingleIds, u64(s_plan.class_id) | (u64(s_plan.shape_id) << Vx35Shift32)) ||
        !w.SetEmbedderSlot(Vx35EmbedSingleCell, s_plan.cell_size) ||
        !w.SetEmbedderSlot(Vx35EmbedSingleCap, u64(s_plan.inline_cap)) {
        return false
    }
    app := MakeSyncHostFnDesc("append", 2, false, false, false, false)
    w.DefineHostFunction("__vx35_append", MakeSyncHostFnBindingRaw(app, HostVx35Append)) else { return false }
    mk := MakeSyncHostFnDesc("pair", 2, true, true, false, false)
    w.DefineHostFunction("__vx35_pair", MakeSyncHostFnBindingRaw(mk, HostVx35MakePair)) else { return false }
    rd := MakeSyncHostFnDesc("read_pair", 1, false, false, false, false)
    w.DefineHostFunction("__vx35_read_pair", MakeSyncHostFnBindingRaw(rd, HostVx35ReadPair)) else { return false }
    bad := MakeSyncHostFnDesc("bad_alloc2", 0, false, false, false, false)
    w.DefineHostFunction("__vx35_bad_alloc2", MakeSyncHostFnBindingRaw(bad, HostVx35BadAlloc2)) else { return false }
    return true
}

struct Vx35State {
    ok: bool
    hv1_ok: bool
    stage: i32
}

struct Vx35Run {
    a: &Arena
    stress: bool
    st: Vx35State
}

Vx35BytesEq(a: []u8, b: []u8): bool {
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

Vx35Body(w: mut Inside, st: mut Vx35State) {
    st.stage = 1
    if !Vx35Install(w) {
        return
    }
    st.stage = 2
    if w.ReserveEmbedBuf(-1) || !w.ReserveEmbedBuf(Vx35ReserveBytes) {
        return
    }
    st.stage = 3
    // 1. Raw + HTML escape + non-ASCII + SIMD boundary lengths (>32B) + error cases + Output isolation.
    r1 := w.Eval("vx35_buf.js", """
        print("stdout-stays-separate");
        const r0 = __vx35_append("raw:<ok>&'\\"", false);
        const r1 = __vx35_append("|", false);
        const r2 = __vx35_append("a&b<c>d\\"e'f", true);
        const r3 = __vx35_append("|", false);
        const longPrefix = "0123456789abcdef0123456789abcdef_";
        const r4 = __vx35_append(longPrefix + "é🚀<x>", true);
        const r5 = __vx35_append("|", false);
        const rope = ("left-" + "0123456789abcdef0123456789abcdef-").repeat(2) + "<b>\\uD800";
        const r6 = __vx35_append(rope, true);
        const bad0 = __vx35_append(undefined, false);
        const bad1 = __vx35_append(42, true);
        const bad2 = __vx35_append({}, false);
        const r7 = __vx35_append("", true);
        [r0, r1, r2, r3, r4, r5, r6, r7, bad0, bad1, bad2].join(",");
    """) else { return }
    st.stage = 4
    var sc := w.a.Sub() else { return }
    defer sc.Free()
    sv := (w.ReadJsString(&sc, r1) else { return }) else { return }
    st.stage = 5
    if sv != "0,0,0,0,0,0,0,0,-1,-1,-1" {
        return
    }
    st.stage = 6
    want_buf := "raw:<ok>&'\"|a&amp;b&lt;c&gt;d&quot;e&#39;f|0123456789abcdef0123456789abcdef_é🚀&lt;x&gt;|left-0123456789abcdef0123456789abcdef-left-0123456789abcdef0123456789abcdef-&lt;b&gt;\u{FFFD}"
    if !Vx35BytesEq(w.EmbedBuf(), want_buf.AsBytes()) {
        return
    }
    st.stage = 7
    // `Output` (`print`) is isolated from `EmbedBuf`, and `ClearEmbedBuf` leaves `Output` intact.
    if w.Output().Len() == 0 {
        return
    }
    w.ClearEmbedBuf()
    if w.EmbedBuf().Len() != 0 || w.Output().Len() == 0 {
        return
    }
    st.stage = 8

    // 2. `NativeAllocInstance2InEnv` with immediate ints, heap strings across GC, and invalid plan rejection.
    r2 := w.Eval("vx35_alloc2.js", """
        if (!__vx35_bad_alloc2()) throw new Error("bad_alloc2");
        const p_num = __vx35_pair(17, 25);
        if (__vx35_read_pair(p_num) !== 42) throw new Error("num_pair");
        const pairs = [];
        for (let i = 0; i < 64; i++) {
            pairs.push(__vx35_pair("k" + i, "v" + i));
        }
        const ok = __vx35_read_pair(pairs[63]);
        const forged = __vx35_read_pair({});
        ok === true && forged === "bad-brand";
    """) else { return }
    st.stage = 9
    if r2 != word.True {
        return
    }
    st.stage = 10
    if !Vx35BytesEq(w.EmbedBuf(), "k63:v63".AsBytes()) {
        return
    }
    st.stage = 11

    // 3. `StringifyJsonUtf8To` writes directly into `out` (preserving prefix, handling UTF-8 + leaf + bail + omit).
    var jout := List[u8].New(&sc)
    jout.Extend("hdr:".AsBytes()) else { return }
    jval := w.Eval("vx35_json.js", "({ id: 7, name: 'café-🚀', ok: true, sub: { x: 'a\"b' } })") else { return }
    st.stage = 12
    wrote := w.StringifyJsonUtf8To(jval, mut jout) else { return }
    st.stage = 13
    if !wrote {
        return
    }
    st.stage = 14
    if !Vx35BytesEq(jout.Items(), "hdr:{\"id\":7,\"name\":\"café-🚀\",\"ok\":true,\"sub\":{\"x\":\"a\\\"b\"}}".AsBytes()) {
        return
    }
    st.stage = 15
    saved_len := jout.Len()
    omitted := w.StringifyJsonUtf8To(word.Undefined, mut jout) else { return }
    if omitted || jout.Len() != saved_len {
        return
    }
    st.stage = 16
    bi := w.Eval("vx35_bi.js", "1n") else { return }
    var threw := false
    _ = w.StringifyJsonUtf8To(bi, mut jout) else {
        threw = true
        false
    }
    if !threw || jout.Len() != saved_len {
        return
    }
    st.stage = 17
    _ = w.TakeException()
    hv := w.VerifyHeap() else { return }
    st.hv1_ok = hv == 0
    st.ok = true
}

Vx35RunBody(e: mut Engine, sc: &Scope, r: mut Vx35Run) {
    _ = sc
    var c := e.NewCluster(r.a, ClusterOptions.Default()) else { return }
    leak := c.Enter(&*e, r.a, none, mut r.st, Vx35Body) else {
        c.Close(e)
        return
    }
    _ = leak
    c.Close(e)
}

test "EmbedBuf, NativeAppendStringBytesToEmbedBuf, NativeAllocInstance2InEnv, and direct JSON stringify" (sys: &System) {
    var r := Vx35Run(a: sys.arena, stress: false, st: Vx35State(ok: false, hv1_ok: false, stage: 0))
    RunWithHeap[mut Vx35Run](sys.arena, sys.heap, sys.io, Options.Default(), mut r, Vx35RunBody) else {
        Assert(false)
        return
    }
    Assert(r.st.stage == 17)
    Assert(r.st.ok && r.st.hv1_ok)

    var opts := Options.Default()
    opts.checks.stress = halo.StressGcEveryAlloc | halo.StressVerifyHeap
    var rs := Vx35Run(a: sys.arena, stress: true, st: Vx35State(ok: false, hv1_ok: false, stage: 0))
    RunWithHeap[mut Vx35Run](sys.arena, sys.heap, sys.io, opts, mut rs, Vx35RunBody) else {
        Assert(false)
        return
    }
    Assert(rs.st.stage == 17)
    Assert(rs.st.ok && rs.st.hv1_ok)
}
