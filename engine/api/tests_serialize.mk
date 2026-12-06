// Why: structured serialization must isolate distinct clusters, share large public values zero-copy, and enforce HTML cluster SAB rules.
// What: tests for cross-cluster deep-copy isolation, zero-copy TagPublicRef sharing of >4 KiB strings/BigInts, and SharedArrayBuffer HTML cluster/COI checks.
// How: transfers serialized records between independent clusters and between same-cluster realms.

import oct_exec.runtime
import oct_heap.cage
import oct_heap.word

SetGlobal(w: mut Inside, name: str, val: word.Value): bool {
    t := runtime.ReserveTopWith(mut w.env, [val][..]) else {
        return false
    }
    defer runtime.Release(mut w.env, t)
    atom := w.env.s.InternBytes(w.env.atoms, name.AsBytes()) else {
        return false
    }
    res := runtime.GenericSetGlobal(mut w.env, atom, t.Load(&*w.env.vs, 0), false)
    return !word.IsSentinel(res)
}

view struct A5State {
    a: &Arena
    c1_id: u32
    c2_id: u32
    wire_bytes: List[u8]
    step_c1: i32
    ok_c1: bool
    ok_c2: bool
    pub_rec: ?SerializedRecord
    sab_rec: ?SerializedRecord
}

A5Cluster1Body(w: mut Inside, st: mut A5State) {
    w.SetHtmlClusterKey(11)
    st.step_c1 = 1
    val := w.Eval(
        "a5_c1.js",
        "var src = { tag: 'cross-cluster', count: 77, nested: [1, 2, 3], big: 'X'.repeat(6000) }; var sab = new SharedArrayBuffer(8); src;",
    ) else {
        st.step_c1 = -1
        return
    }
    st.step_c1 = 2
    ctx_cross := w.ClusterSerializeContext(true, true, none, u64(st.c2_id))
    rec := w.StructuredSerializeWith(st.a, val, word.Undefined, false, &ctx_cross) else {
        st.step_c1 = -2
        return
    }
    // Cross-cluster payload must never emit `TagPublicRef` (`public_refs.Len == 0`) or share private cells.
    if rec.public_refs.Len() != 0 || rec.shared_buffers.Len() != 0 {
        st.step_c1 = -3
        return
    }
    for b in rec.bytes.Items() {
        _ = st.wire_bytes.Push(b) else { return }
    }
    // Mutating source in cluster 1 after serializing must not affect cluster 2.
    _ = w.Eval("a5_c1_mut.js", "src.nested[0] = 999;") else {
        st.step_c1 = -4
        return
    }

    // Same-cluster record with TagPublicRef (for negative check in cluster 2).
    big_s := w.Eval("a5_c1_str.js", "'Y'.repeat(6000);") else {
        st.step_c1 = -5
        return
    }
    ctx_same := w.ClusterSerializeContext(true, true, none, u64(st.c1_id))
    rec_pub := w.StructuredSerializeWith(st.a, big_s, word.Undefined, false, &ctx_same) else {
        st.step_c1 = -6
        return
    }
    if rec_pub.public_refs.Len() != 1 {
        st.step_c1 = -7
        return
    }
    st.pub_rec = some(rec_pub)

    // Cross-cluster serialize of SharedArrayBuffer must fail with DataCloneError.
    sab_v := w.Eval("a5_c1_sab.js", "sab;") else {
        st.step_c1 = -8
        return
    }
    bad_sab := w.StructuredSerializeWith(st.a, sab_v, word.Undefined, false, &ctx_cross)
    if bad_sab.IsSome() {
        st.step_c1 = -9
        return
    }
    _ = w.TakeException()

    // Same-cluster SAB record (for negative cross-cluster deserialize check in cluster 2).
    var rec_sab := w.StructuredSerializeWith(st.a, sab_v, word.Undefined, false, &ctx_same) else {
        st.step_c1 = -10
        return
    }
    if rec_sab.shared_buffers.Len() != 1 {
        w.ReleaseSerializedSharedRefs(mut rec_sab)
        st.step_c1 = -11
        return
    }
    st.sab_rec = some(rec_sab)
    st.ok_c1 = true
}

A5Cluster2Body(w: mut Inside, st: mut A5State) {
    w.SetHtmlClusterKey(11)
    v := w.StructuredDeserializeBytes(st.wire_bytes.Items(), false)
    if word.IsSentinel(v) {
        return
    }
    // Install deserialized object on globalThis via Eval-accessible binding by checking its properties directly.
    if !word.IsObject(v) {
        return
    }
    if !SetGlobal(w, "got", v) {
        return
    }
    ok_v := w.Eval(
        "a5_c2_check.js",
        "got.tag === 'cross-cluster' && got.count === 77 && got.nested.length === 3 && got.nested[0] === 1 && got.nested[2] === 3 && got.big.length === 6000;",
    ) else {
        return
    }
    if ok_v != word.True {
        return
    }

    // Reject cross-cluster TagPublicRef record from cluster 1.
    if pr := &st.pub_rec {
        ctx2 := w.ClusterSerializeContext(true, true, none, 0)
        bad1 := w.StructuredDeserializeWith(pr, &ctx2)
        if !word.IsSentinel(bad1) {
            return
        }
        _ = w.TakeException()
    }
    // Reject cross-cluster SharedArrayBuffer record from cluster 1.
    if sr := &st.sab_rec {
        ctx2 := w.ClusterSerializeContext(true, true, none, 0)
        bad2 := w.StructuredDeserializeWith(sr, &ctx2)
        if !word.IsSentinel(bad2) {
            return
        }
        _ = w.TakeException()
    }
    st.ok_c2 = true
}

A5Cluster1CleanupBody(w: mut Inside, st: mut A5State) {
    if sr := mut st.sab_rec {
        w.ReleaseSerializedSharedRefs(mut *sr)
    }
}

A5EngineBody(e: mut Engine, sc: &Scope, st: mut A5State) {
    _ = sc
    var opts := ClusterOptions.Default()
    opts.shared_memory = true
    var c1 := e.NewCluster(st.a, opts) else { return }
    var c2 := e.NewCluster(st.a, opts) else {
        c1.Close(e)
        return
    }
    st.c1_id = c1.Id()
    st.c2_id = c2.Id()
    _ = c1.Enter(&*e, st.a, some(11), st, A5Cluster1Body) else {
        c2.Close(e)
        c1.Close(e)
        return
    }
    _ = c2.Enter(&*e, st.a, some(22), st, A5Cluster2Body) else {
        _ = c1.Enter(&*e, st.a, some(11), st, A5Cluster1CleanupBody) else {}
        c2.Close(e)
        c1.Close(e)
        return
    }
    _ = c1.Enter(&*e, st.a, some(11), st, A5Cluster1CleanupBody) else {}
    c2.Close(e)
    c1.Close(e)
}

test "L6-14 A5: two independent clusters exchange objects as deep copies with distinct identity" (sys: &System) {
    var st := A5State(
        a: sys.arena,
        c1_id: 0,
        c2_id: 0,
        wire_bytes: List[u8].New(sys.arena),
        step_c1: 0,
        ok_c1: false,
        ok_c2: false,
        pub_rec: none,
        sab_rec: none,
    )
    try Run[mut A5State](sys.arena, sys.io, Options.Default(), mut st, A5EngineBody)
    Assert(st.c1_id != st.c2_id)
    Assert(st.step_c1 != -1)
    Assert(st.step_c1 != -2)
    Assert(st.step_c1 != -3)
    Assert(st.step_c1 != -4)
    Assert(st.step_c1 != -5)
    Assert(st.step_c1 != -6)
    Assert(st.step_c1 != -7)
    Assert(st.step_c1 != -8)
    Assert(st.step_c1 != -9)
    Assert(st.step_c1 != -10)
    Assert(st.step_c1 != -11)
    Assert(st.ok_c1)
    Assert(st.ok_c2)
}

view struct Sz58State {
    a: &Arena
    ok_sz8: bool
    ok_sz5_roundtrip: bool
    ok_sz5_mismatch: bool
    ok_sz5_non_iso: bool
}

Sz58InsideBody(w: mut Inside, st: mut Sz58State) {
    w.SetHtmlClusterKey(101)

    // 1. SZ8: 1 MiB string + >4 KiB BigInt share public cells via TagPublicRef with zero byte copies.
    _ = w.Eval("sz8_s.js", "var bigS = 'A'.repeat(1048576);") else {
        return
    }
    _ = w.Eval("sz8_b1.js", "var b1 = BigInt('0x10');") else {
        return
    }
    _ = w.Eval("sz8_b2.js", "var r0 = '0'.repeat(9000);") else {
        return
    }
    _ = w.Eval("sz8_b.js", "var bigB = BigInt('0x1' + r0);") else {
        return
    }
    pair := w.Eval("sz8.js", "var pairObj = { s: bigS, b: bigB }; pairObj;") else {
        return
    }
    var rec8 := w.StructuredSerialize(st.a, pair, false) else {
        return
    }
    if rec8.public_refs.Len() == 2 && rec8.bytes.Len() < 256 {
        out8 := w.StructuredDeserialize(&rec8)
        if word.IsSentinel(out8) || !SetGlobal(w, "out8", out8) {
            return
        }
        eq8 := w.Eval(
            "sz8_check.js",
            "out8.s.length === 1048576 && out8.s === bigS && out8.b === bigB;",
        ) else { word.False }
        if eq8 != word.True {
            return
        }
        // Verify public cell identity and GcPublic were preserved without re-copying bytes.
        s0 := w.Eval("sz8_s0.js", "bigS;") else { word.Undefined }
        s1 := w.Eval("sz8_s1.js", "out8.s;") else { word.Undefined }
        b0 := w.Eval("sz8_b0.js", "bigB;") else { word.Undefined }
        b1 := w.Eval("sz8_b1.js", "out8.b;") else { word.Undefined }
        s_pub := word.IsString(s1) && (w.env.s.bt.CellLoadGc(w.env.s.c, word.RefIndex(s1), cage.CellHeaderBytes) & cage.GcPublic) != 0
        b_pub := word.IsBigInt(b1) && (w.env.s.bt.CellLoadGc(w.env.s.c, word.RefIndex(b1), cage.CellHeaderBytes) & cage.GcPublic) != 0
        // Cluster default PublishHooks placeholder must never return an unpublished private cell index.
        pub_stub_ok := word.IsString(s0) && w.env.realm.PublishHooks().InvokePublishCell(word.RefIndex(s0)) == 0
        if pub_stub_ok && s_pub && b_pub && word.RefIndex(s1) == rec8.public_refs.Items()[0] && word.IsBigInt(b0) && word.RefIndex(b1) == rec8.public_refs.Items()[1] {
            st.ok_sz8 = true
        }
    }

    // 2. SZ5: growable SharedArrayBuffer roundtrip within same HTML cluster & isolated realm.
    sab_v := w.Eval(
        "sz5_make.js",
        "var gsab = new SharedArrayBuffer(16, { maxByteLength: 64 }); new Int32Array(gsab)[0] = 0x12345678; gsab.grow(32); gsab;",
    ) else {
        return
    }
    ctx_same := w.ClusterSerializeContext(true, true, some(101), 0)
    var rec5 := w.StructuredSerializeWith(st.a, sab_v, word.Undefined, false, &ctx_same) else {
        return
    }
    if rec5.shared_buffers.Len() == 1 && rec5.shared_buffers.Items()[0].growable && rec5.shared_buffers.Items()[0].max_byte_len == 64 {
        out5 := w.StructuredDeserializeWith(&rec5, &ctx_same)
        if !word.IsSentinel(out5) && SetGlobal(w, "out5", out5) {
            ok5 := w.Eval(
                "sz5_check.js",
                "out5 !== gsab && out5.growable === true && out5.byteLength === 32 && out5.maxByteLength === 64 && new Int32Array(out5)[0] === 0x12345678 && ((new Int32Array(out5)[1] = 0x77), new Int32Array(gsab)[1] === 0x77);",
            ) else { word.False }
            if ok5 == word.True {
                st.ok_sz5_roundtrip = true
            }
        }
    }
    w.ReleaseSerializedSharedRefs(mut rec5)

    // 3. SZ5: mismatched HTML cluster key throws DataCloneError.
    ctx_mismatch := w.ClusterSerializeContext(true, true, some(202), 0)
    bad_mismatch := w.StructuredSerializeWith(st.a, sab_v, word.Undefined, false, &ctx_mismatch)
    if bad_mismatch.IsNone() {
        _ = w.TakeException()
        st.ok_sz5_mismatch = true
    }

    // 4. SZ5: non-cross-origin-isolated realm throws DataCloneError even within same HTML cluster.
    w.SetCrossOriginIsolated(false)
    bad_iso := w.StructuredSerializeWith(st.a, sab_v, word.Undefined, false, &ctx_same)
    if bad_iso.IsNone() {
        _ = w.TakeException()
        st.ok_sz5_non_iso = true
    }
}

Sz58EngineBody(e: mut Engine, sc: &Scope, st: mut Sz58State) {
    _ = sc
    var opts := ClusterOptions.Default()
    opts.shared_memory = true
    var c := e.NewCluster(st.a, opts) else { return }
    _ = c.Enter(&*e, st.a, some(58), st, Sz58InsideBody) else {
        c.Close(e)
        return
    }
    c.Close(e)
}

test "L6-14 SZ8 and SZ5: TagPublicRef sharing and SharedArrayBuffer HTML cluster and isolation checks" (sys: &System) {
    var st := Sz58State(
        a: sys.arena,
        ok_sz8: false,
        ok_sz5_roundtrip: false,
        ok_sz5_mismatch: false,
        ok_sz5_non_iso: false,
    )
    try Run[mut Sz58State](sys.arena, sys.io, Options.Default(), mut st, Sz58EngineBody)
    Assert(st.ok_sz8)
    Assert(st.ok_sz5_roundtrip)
    Assert(st.ok_sz5_mismatch)
    Assert(st.ok_sz5_non_iso)
}
