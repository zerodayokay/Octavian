// Why: sampler leases, carrier-migration detection, LineTableCache, WTF-8 JSON escaping, and single-pass heap snapshots need tests.
// What: tests for SampleTarget, WalkCopiedStackFrames, SamplerControl, concurrent Bind/Refresh/Unbind vs SamplePreemptiveOnce, RefreshCurrentThread, RunSamplerLoop, LineTableCache, EscapeWtf8JsonBytes, and StreamEnvHeapSnapshot.
// How: exercises concurrent sampling races, multi-realm heap graphs with lone surrogates, and key redaction under bounded writers.

import oct_base.hash
import oct_exec.runtime
import oct_heap.cage
import oct_heap.cx
import oct_heap.halo
import oct_heap.stack
import oct_heap.trusted
import oct_heap.walk
import oct_heap.word
import oct_object.cell
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_platform.native
import oct_platform.vm
import std.atomic
import std.json
import stdrt = std.runtime
import std.time

test "profiler SampleTarget bind, unbind, and cooperative flag round-trip" {
    target := SampleTarget.New()
    Assert(target.Tid() == 0)
    Assert(!target.TakeCooperativeSampleRequest())

    target.RequestCooperativeSample()
    Assert(target.TakeCooperativeSampleRequest())
    Assert(!target.TakeCooperativeSampleRequest())

    target.BindCurrentThread()
    if Target.os == Os.Windows {
        Assert(target.Tid() != 0)
    }
    Assert(target.Generation() >= 2)
    Assert(!target.RefreshCurrentThread())
    target.Unbind()
    Assert(target.Tid() == 0)
    Assert(!target.RefreshCurrentThread())
}

test "profiler WalkCopiedStackFrames returns zero on empty context and bounded on bogus rbp" {
    var out: [4]RawFrame = [RawFrame(kind: RawFrameKind.Lumen, id: 0, pc: 0); 4]
    empty_ctx := native.EmptyThreadContextSnap(0)
    var buf: [64]u8 = [0; 64]
    Assert(WalkCopiedStackFrames(&empty_ctx, 0x1000, &buf, mut out) == 0)

    var bad_ctx := native.EmptyThreadContextSnap(0)
    bad_ctx.ok = true
    bad_ctx.rsp = 0x1000
    bad_ctx.rbp = 0x1000
    Assert(WalkCopiedStackFrames(&bad_ctx, 0x1000, &buf, mut out) == 0)
}

test "profiler SamplerControl stop flag transitions cleanly" {
    ctl := SamplerControl.New()
    Assert(!ctl.ShouldStop())
    Assert(!ctl.IsRunning())
    Assert(ctl.Turns() == 0)
    ctl.RequestStop()
    Assert(ctl.ShouldStop())
    ctl.Reset()
    Assert(!ctl.ShouldStop() && ctl.Turns() == 0)
}

// Stress worker: rapidly binds, pauses briefly, refreshes, and unbinds on a dedicated OS carrier.
TargetChurnWorker(
    target: &SampleTarget,
    sampler_ready: &atomic.Atomic[u32],
    stop_flag: &atomic.Atomic[u32],
    iters_done: &atomic.Atomic[u32],
    attempts: &atomic.Atomic[u32],
) {
    for sampler_ready.Load(atomic.Acquire) == 0 {
        atomic.Pause()
    }
    for _ in 0..200 {
        target.BindCurrentThread()
        for _ in 0..256 {
            atomic.Pause()
        }
        _ = target.RefreshCurrentThread()
        target.Unbind()
        _ = iters_done.FetchAdd(1, atomic.AcqRel)
    }
    for attempts.Load(atomic.Acquire) == 0 {
        atomic.Pause()
    }
    stop_flag.Store(1, atomic.Release)
}

TargetChurnCarrier(
    d_io: Io,
    target: &SampleTarget,
    sampler_ready: &atomic.Atomic[u32],
    stop_flag: &atomic.Atomic[u32],
    iters_done: &atomic.Atomic[u32],
    attempts: &atomic.Atomic[u32],
) {
    scope s := d_io.Scope() {
        s.go TargetChurnWorker(target, sampler_ready, stop_flag, iters_done, attempts)
    }
}

SamplerRaceWorker(
    target: &SampleTarget,
    collector: &SamplerCollector,
    sampler_ready: &atomic.Atomic[u32],
    stop_flag: &atomic.Atomic[u32],
    attempts: &atomic.Atomic[u32],
) {
    var stack_buf: [SampleStackCopyBytes]u8 = [0; SampleStackCopyBytes]
    var cached_tid: u32 = 0
    var cached_handle: u64 = 0
    defer {
        if cached_handle != 0 {
            _ = native.CloseSampleThread(cached_handle)
        }
    }
    sampler_ready.Store(1, atomic.Release)
    for stop_flag.Load(atomic.Acquire) == 0 {
        _ = SamplePreemptiveOnce(target, collector, mut cached_tid, mut cached_handle, mut stack_buf)
        _ = attempts.FetchAdd(1, atomic.AcqRel)
    }
}

SamplerRaceCarrier(
    d_io: Io,
    target: &SampleTarget,
    collector: &SamplerCollector,
    sampler_ready: &atomic.Atomic[u32],
    stop_flag: &atomic.Atomic[u32],
    attempts: &atomic.Atomic[u32],
) {
    scope s := d_io.Scope() {
        s.go SamplerRaceWorker(target, collector, sampler_ready, stop_flag, attempts)
    }
}

test "profiler O10 stress: concurrent Bind/Refresh/Unbind racing preemptive SamplePreemptiveOnce has zero TOCTOU race" (sys: &System) {
    target := SampleTarget.New()
    collector := SamplerCollector.New()
    sampler_ready := atomic.Atomic[u32].New(0)
    stop_flag := atomic.Atomic[u32].New(0)
    iters_done := atomic.Atomic[u32].New(0)
    attempts := atomic.Atomic[u32].New(0)

    scope sc := sys.io.Scope() {
        sc.go TargetChurnCarrier(stdrt.Dedicated(sys.io), &target, &sampler_ready, &stop_flag, &iters_done, &attempts)
        sc.go SamplerRaceCarrier(stdrt.Dedicated(sys.io), &target, &collector, &sampler_ready, &stop_flag, &attempts)
    }

    Assert(iters_done.Load(atomic.Acquire) == 200)
    Assert(target.Tid() == 0)
    Assert(target.Generation() >= 400)
    Assert(attempts.Load(atomic.Acquire) > 0)
}

MigrationBindWorker(target: &SampleTarget, first_tid: &atomic.Atomic[u32]) {
    target.BindCurrentThread()
    first_tid.Store(target.Tid(), atomic.Release)
}

MigrationBindCarrier(d_io: Io, target: &SampleTarget, first_tid: &atomic.Atomic[u32]) {
    scope s := d_io.Scope() {
        s.go MigrationBindWorker(target, first_tid)
    }
}

MigrationRefreshWorker(target: &SampleTarget, migrated: &atomic.Atomic[u32], second_tid: &atomic.Atomic[u32]) {
    if target.RefreshCurrentThread() {
        migrated.Store(1, atomic.Release)
    }
    second_tid.Store(target.Tid(), atomic.Release)
    target.Unbind()
}

MigrationRefreshCarrier(d_io: Io, target: &SampleTarget, migrated: &atomic.Atomic[u32], second_tid: &atomic.Atomic[u32]) {
    scope s := d_io.Scope() {
        s.go MigrationRefreshWorker(target, migrated, second_tid)
    }
}

test "profiler O10: RefreshCurrentThread detects OS carrier migration and updates TID and stack bounds" (sys: &System) {
    target := SampleTarget.New()
    first_tid := atomic.Atomic[u32].New(0)
    second_tid := atomic.Atomic[u32].New(0)
    migrated := atomic.Atomic[u32].New(0)

    scope sc1 := sys.io.Scope() {
        sc1.go MigrationBindCarrier(stdrt.Dedicated(sys.io), &target, &first_tid)
    }
    scope sc2 := sys.io.Scope() {
        sc2.go MigrationRefreshCarrier(stdrt.Dedicated(sys.io), &target, &migrated, &second_tid)
    }

    if Target.os == Os.Windows {
        t1 := first_tid.Load(atomic.Acquire)
        t2 := second_tid.Load(atomic.Acquire)
        Assert(t1 != 0 && t2 != 0)
        if t1 != t2 {
            Assert(migrated.Load(atomic.Acquire) == 1 && target.Migrations() == 1)
        }
    }
    Assert(target.Tid() == 0)
}

SamplerLoopCarrier(d_io: Io, ctl: &SamplerControl, target: &SampleTarget, collector: &SamplerCollector) {
    scope s := d_io.Scope() {
        // 60-second sleep interval: only ctl.wake can wake this loop inside the test's 2s CancelAfter scopes.
        s.go RunSamplerLoop(d_io, ctl, target, collector, SamplerMode.Cooperative, 60_000_000, none, 0)
    }
}

test "profiler O10: RunSamplerLoop wakes immediately on ctl.Wake and ctl.RequestStop without sleeping 60s" (sys: &System) {
    ctl := SamplerControl.New()
    target := SampleTarget.New()
    collector := SamplerCollector.New()

    scope sc := sys.io.Scope() {
        sc.go SamplerLoopCarrier(stdrt.Dedicated(sys.io), &ctl, &target, &collector)
        scope ready_sc := sys.io.Scope() {
            ready_sc.CancelAfter(time.Seconds(2))
            for !ctl.IsRunning() || ctl.Turns() == 0 {
                sys.io.Sleep(time.Millis(1)) else { break }
            }
        }
        Assert(ctl.IsRunning() && ctl.Turns() > 0)

        // Explicit wake must drive an immediate extra turn without waiting 60s (PF5: CancelAfter bound, no wall clock).
        before_wake := ctl.Turns()
        ctl.Wake()
        scope wake_sc := sys.io.Scope() {
            wake_sc.CancelAfter(time.Seconds(2))
            for ctl.Turns() <= before_wake {
                sys.io.Sleep(time.Millis(1)) else { break }
            }
        }
        Assert(ctl.Turns() > before_wake)

        // RequestStop must wake ctl.wake immediately and terminate the loop well inside 2s (not 60s).
        ctl.RequestStop()
        scope stop_sc := sys.io.Scope() {
            stop_sc.CancelAfter(time.Seconds(2))
            ctl.WaitStopped(sys.io)
        }
        Assert(!ctl.IsRunning())
    }
}

test "profiler O10: LineTableCache builds prism.LineTable once per script span and serves O(log L) hits" (sys: &System) {
    var jq := runtime.JobQueue.New(sys.arena)
    var src_buf := List[u8].New(sys.arena)
    for line_no in 1..41 {
        line := sys.arena.Fmt("var x{n} = {n};\n", (n: line_no)).Must()
        for b in line.AsBytes() {
            src_buf.Push(b).Must()
        }
    }
    src := str.From(src_buf.Items()).Must()
    fns: [2]u32 = [10, 11]
    bodies: [2]u32 = [0, 1]
    jq.RecordScriptSources("timing.js", src.AsBytes(), &fns, &bodies).Must()
    Assert(jq.ScriptName(11).Must() == "timing.js")

    var cache := runtime.LineTableCache.New(sys.arena)
    // First lookup builds the single LineTable for span 0; all 49 subsequent lookups across both functions hit cache.
    lc0 := cache.Lookup(&jq, 10, 0).Must().Must()
    Assert(lc0.line == 1 && lc0.col == 1)
    // Find byte offset of line 2 ("var x2 = 2, \n") and line 10.
    line1_len := "var x1 = 1;\n".Len()
    lc1 := cache.Lookup(&jq, 11, Trunc[u32](line1_len + 4)).Must().Must()
    Assert(lc1.line == 2 && lc1.col == 5)
    for i in 0..24 {
        _ = cache.Lookup(&jq, 10, Trunc[u32](i * 4)).Must().Must()
        _ = cache.Lookup(&jq, 11, Trunc[u32](i * 4 + 2)).Must().Must()
    }
    Assert(cache.Builds() == 1)
    Assert(cache.Hits() == 49)
}

test "profiler O10: WTF-8 to RFC 8259 JSON escaping handles lone surrogates, controls, quotes, UTF-8, and bad bytes" (sys: &System) {
    // Mix of ASCII, quote, backslash, controls (\0, \n, \t, 0x1F), valid UTF-8 (é, €, 😀),
    // WTF-8 lone high surrogate U+D800 (ED A0 80), lone low surrogate U+DFFF (ED BF BF), and malformed 0xFF.
    raw_bytes: [29]u8 = [
        0x61, 0x22, 0x5C, 0x00, 0x0A, 0x09, 0x1F,
        0xC3, 0xA9,
        0xE2, 0x82, 0xAC,
        0xF0, 0x9F, 0x98, 0x80,
        0xED, 0xA0, 0x80,
        0xED, 0xBF, 0xBF,
        0xFF, 0xED, 0xA0, 0x7A, 0x08, 0x0C, 0x0D,
    ]
    var esc := List[u8].New(sys.arena)
    esc.Push(0x22).Must()
    EscapeWtf8JsonBytes(&raw_bytes, mut esc).Must()
    esc.Push(0x22).Must()
    json_str := DupProfileStr(sys.arena, str.From(esc.Items()).Must()).Must()
    Assert(json_str.Find("\\ud800").IsSome())
    Assert(json_str.Find("\\udfff").IsSome())
    Assert(json_str.Find("\\u0000").IsSome())
    Assert(json_str.Find("\\u001f").IsSome())
    Assert(json_str.Find("\\ufffd").IsSome())
    // Must be valid RFC 8259 JSON under std.json.ParseDomWtf8.
    parsed := json.ParseDomWtf8(sys.arena, json_str).Must()
    ok_str := match parsed {
        .Text(s: _) { true }
        _ { false }
    }
    Assert(ok_str)

    // Profile.ToJsonStr with quotes/controls/backslashes must parse cleanly under strict std.json.ParseDom.
    var pb := ProfileBuilder.New(sys.arena, 100).Must()
    cf := CallFrameInfo(
        fn_name: "fn\"quote\\slash\n\t\x01",
        script_id: "1",
        url: "c:\\src\\app.ts",
        line: 3,
        col: 9,
        fn_index: 1,
        pc: 4,
        code_index: 0,
        is_native: false,
    )
    pb.AddSample(150, &[cf]).Must()
    prof := pb.Finish(200)
    pjson := prof.ToJsonStr(sys.arena).Must()
    pdoc := json.ParseDom(sys.arena, pjson).Must()
    Assert(pdoc.Get("nodes").IsSome() && pdoc.Get("samples").IsSome())
}

ProfTypeDesc(t: u16, fixed: u8, flags: u8, word1: u8, kinds: [8]u8): trusted.InstanceTypeDesc {
    return trusted.InstanceTypeDesc(
        instance_type: t,
        fixed_internal_words: fixed,
        flags: flags,
        var_count_offset: 0,
        has_word1_refs: word1,
        var_unit: 0,
        var_kind: trusted.VarNone,
        field_kinds: kinds,
    )
}

ProfAllocCell(
    n: mut halo.Nursery,
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    pool: &trusted.TrustedPool,
    bt: mut trusted.BlockTable,
    chunks: mut halo.ChunkPool,
    agent_cx: mut cx.Cx,
    old: mut halo.OldAllocator,
    size: u64,
    sid: u32,
    aux8: u8,
): ?u32 {
    match halo.BumpAlloc(agent_cx, size) {
        ok(idx) {
            if !n.InitPlacement(c, &*bt, idx, size, sid, aux8, 0, 0) {
                return none
            }
            return some(idx)
        }
        err(_) {}
    }
    got := n.Request(c, tbl, pool, bt, chunks, agent_cx, size, n.Attached()) else {
        return none
    }
    if idx := got {
        if !n.InitPlacement(c, &*bt, idx, size, sid, aux8, 0, 0) {
            return none
        }
        return some(idx)
    }
    old_idx := old.AllocOld(c, tbl, pool, bt, chunks, &*agent_cx, size, sid, aux8, none) else {
        return none
    }
    return some(old_idx)
}

test "profiler O10: single-pass O(E) HeapSnapshot covers real multi-realm Realm.Peer* roots, WTF-8 lone surrogates, SX24 redaction, and valid RFC 8259 JSON" (sys: &System) {
    var tbl := vm.ReservationTable.New(sys.arena)
    defer tbl.Close()
    var c := cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0).Must()
    defer c.Release(mut tbl)
    var ts := trusted.TrustedSpace.New(sys.arena, mut tbl, 1, 16_777_216).Must()
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var cta := trusted.ClusterTrustedAlloc.New(&pool, 4_194_304)
    defer {
        _ = cta.Release()
    }
    var ss := shape.ShapeSpace.New(&pool, &cta, 4096, 32, cx.NoChecksHooks).Must()
    defer {
        _ = ss.Release()
    }
    var bt := trusted.BlockTable.New(4096, 256).Must()
    defer bt.Release(&pool)
    var chunks := halo.ChunkPool.New(sys.arena, &c)
    defer chunks.Close()
    var types := trusted.InstanceTypeTable.NewDefault().Must()
    defer types.Release()
    raw_k := trusted.FieldKindRaw
    internal := trusted.InstFlagInternalLayout | trusted.InstFlagNoWord1
    types.Register(ProfTypeDesc(cell.InstanceOrdinary, 0, 0, 1, [0; 8])).Must()
    var str_desc := ProfTypeDesc(cell.InstanceInternalStringFlat, 2, internal, 0, [raw_k, raw_k, 0, 0, 0, 0, 0, 0])
    str_desc.var_count_offset = 16
    str_desc.var_unit = 1
    str_desc.var_kind = trusted.VarRaw
    types.Register(str_desc).Must()

    // Allocate 2-inline-slot object shape with 2 live data properties in ShapeSpace so Halo traces both inline slots.
    s_root := ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, realm.ProtoNull, 2, 0, 0, 0)).Must()
    s1 := ss.AddDataProperty(s_root, 1001, 7).Must()
    s_obj := ss.AddDataProperty(s1, 1002, 7).Must()

    var agent_cx := cx.NewCx()
    agent_cx.agent_id = 1
    agent_cx.cage_base = c.ObjBase()
    var old := halo.OldAllocator.New(sys.arena, 1, 1)
    defer old.Close()
    var nursery := halo.Nursery.New(sys.arena, 1)
    defer {
        _ = nursery.Release(&c, &tbl, mut bt, mut chunks, mut agent_cx, none)
    }
    var vs := stack.VmStack.New(65_536, 65_536).Must()
    defer vs.Release()
    var ct := trusted.CodeTable.New(64, 16).Must()
    defer ct.Release()

    // 1. Flat WTF-8 string with lone high surrogate U+D800 + control byte 0x01 (`aux8 = 0` so HeapWalk skips string_prefix,
    //    exercising heap_snapshot's raw string.Cells WTF-8 recovery + \uXXXX JSON escaping!).
    wtf8_bytes: [6]u8 = [0x61, 0xED, 0xA0, 0x80, 0x01, 0x62]
    wtf8_str_idx := ProfAllocCell(mut nursery, &c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, mut old, 32, string.FormFlat, 0).Must()
    _ = bt.CellStoreRef32(&c, wtf8_str_idx, 32, string.OffByteLen, 6)
    Assert(bt.CellWriteBytes(&c, wtf8_str_idx, 32, string.OffData, &wtf8_bytes))

    // 2. Flat UTF-8 string containing a redacted secret key.
    secret_bytes := "prefix_TOP_SECRET_KEY_suffix".AsBytes()
    secret_size := string.FlatCellSize(Trunc[u64](Cast[uint](secret_bytes.Len())))
    secret_str_idx := ProfAllocCell(mut nursery, &c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, mut old, secret_size, string.FormFlat, 1).Must()
    _ = bt.CellStoreRef32(&c, secret_str_idx, secret_size, string.OffByteLen, Trunc[u32](Cast[uint](secret_bytes.Len())))
    Assert(bt.CellWriteBytes(&c, secret_str_idx, secret_size, string.OffData, secret_bytes))

    // 3. Peer-realm-only object holding the lone-surrogate WTF-8 string and secret string.
    peer_obj := ProfAllocCell(mut nursery, &c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, mut old, 32, s_obj, 0).Must()
    _ = bt.CellStoreValue(&c, peer_obj, 32, 16, word.EncodeStringUnchecked(wtf8_str_idx))
    _ = bt.CellStoreValue(&c, peer_obj, 32, 24, word.EncodeStringUnchecked(secret_str_idx))

    // 4. Primary-realm chain of 1,024 objects to verify O(N + E) single-pass scaling and exact edge/node parity.
    var prev_val := word.Undefined
    for _ in 0..1024 {
        obj_idx := ProfAllocCell(mut nursery, &c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, mut old, 32, s_obj, 0).Must()
        _ = bt.CellStoreValue(&c, obj_idx, 32, 16, prev_val)
        _ = bt.CellStoreValue(&c, obj_idx, 32, 24, word.EncodeStringUnchecked(wtf8_str_idx))
        prev_val = word.EncodeObjectUnchecked(obj_idx)
    }

    // 5. Create real primary + secondary peer realm (`Realm.Peer*`) via `CreateSecondaryRealm` and walk with `AgentRoots.OfFull`.
    sec_key := hash.Secret.New(0x1234, 0x5678)
    var primary := realm.Realm.New(sys.arena, &ss, none, 1, 0, 1, realm.ProtoNull, sec_key).Must()
    defer primary.Release()
    _ = primary.CreateSecondaryRealm(&ss, none, 0x8000_0002, sec_key).Must()
    Assert(primary.PeerCount() == 2)
    _ = primary.SetIntrinsic(realm.IntrinsicId.ObjectProto, prev_val)
    // Peer-realm object is rooted EXCLUSIVELY inside the secondary peer realm (`peers[1]`)!
    primary.RewritePeerIntrinsicAt(1, realm.IntrinsicId.ObjectProto, word.EncodeObjectUnchecked(peer_obj))

    var jq := runtime.JobQueue.New(sys.arena)
    var global_val := word.Undefined
    var rs_buf := List[u64].New(sys.arena)
    var src := runtime.AgentRoots.OfFull(mut primary, mut jq, &ss, none, mut global_val, mut rs_buf)

    var ids := halo.WalkIdTable.New(sys.arena)
    defer ids.Close()
    cells_view := string.Cells(c: &c, bt: &bt)
    meta := SnapshotEnvMeta(
        code: some(&ct),
        cells: some(&cells_view),
        jobs: none,
        bt: &bt,
        c: &c,
    )
    var input := walk.HeapWalkInput[runtime.AgentRoots](
        c: &c,
        bt: &bt,
        shapes: ss.Table(),
        types: &types,
        agent_cx: mut agent_cx,
        vs: mut vs,
        code_table: &ct,
        source: mut src,
        open_top: nursery.OpenTop(&agent_cx),
        open_block: nursery.OpenBlock(),
        include_public: true,
    )
    secret_key := "TOP_SECRET_KEY".AsBytes()
    redact: [1][]u8 = [secret_key]
    opts := SnapshotOptions(chunk_bytes: 256, include_public: true, redact_keys: &redact)
    var writer := BufferSnapshotWriter.New(sys.arena)
    summary := StreamHeapSnapshotWithIds(sys.arena, mut input, &walk.NoHeapWalkHooks, mut ids, &opts, mut writer, some(&meta)).Must()

    // Must contain primary chain (1024 objects) + peer_obj + 2 strings + synthetic roots = >= 1029 nodes and >= 2048 edges.
    Assert(summary.walk.node_count >= 1029)
    Assert(summary.walk.edge_count >= 2048)
    Assert(writer.ChunkCount() > 10)

    json_text := DupProfileStr(sys.arena, writer.AsStr()).Must()
    // Lone-surrogate WTF-8 string cell recovered & escaped as \ud800\u0001; SX24 redacted secret key completely.
    Assert(json_text.Find("a\\ud800\\u0001b").IsSome())
    Assert(json_text.Find("[REDACTED]").IsSome())
    Assert(json_text.Find("TOP_SECRET_KEY").IsNone())

    // Must parse cleanly as valid RFC 8259 JSON (WTF-8 mode handles \ud800 lone surrogates).
    doc := json.ParseDomWtf8(sys.arena, json_text).Must()
    var nodes_arr_len := 0
    var edges_arr_len := 0
    var edge_sum: u64 = 0
    match &doc {
        .Object(members: members) {
            ms := members.Items()
            for mi in 0..ms.Len() {
                m := &ms[mi]
                k := str.From(m.key.AsBytes()) else { continue }
                if k == "nodes" {
                    match &m.value {
                        .Array(items: arr) {
                            nodes_arr_len = arr.Len()
                            var ni := 0
                            for ni + 6 < nodes_arr_len {
                                match &arr.Items()[ni + 4] {
                                    .Number(text: ec_text) {
                                        var ec: u64 = 0
                                        for ch in (*ec_text).AsBytes() {
                                            if ch >= 48 && ch <= 57 {
                                                ec = ec *% 10 +% u64(ch - 48)
                                            }
                                        }
                                        edge_sum = edge_sum +% ec
                                    }
                                    _ {}
                                }
                                ni += 7
                            }
                        }
                        _ {}
                    }
                } else if k == "edges" {
                    match &m.value {
                        .Array(items: arr) {
                            edges_arr_len = arr.Len()
                        }
                        _ {}
                    }
                }
            }
        }
        _ { Assert(false) }
    }
    Assert(Cast[u64](nodes_arr_len) == u64(summary.walk.node_count) * 7)
    Assert(Cast[u64](edges_arr_len) == u64(summary.walk.edge_count) * 3)
    Assert(edge_sum == u64(summary.walk.edge_count))
}
