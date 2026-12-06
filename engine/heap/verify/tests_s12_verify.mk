// Why: verifies that `VerifyHeapWithPublic` catches cross-agent/public use of agent-local shapes, private keys/protos on cluster shapes, and invalid shared exotic placements.
// What: planted-violation tests for `S12Failed` and `EX10Failed`.
// How: constructs shapes and cells violating agent-local ownership, cluster publication purity, and shared struct/mutex/condition placement rules.

import cage
import cx
import halo
import oct_platform.vm
import trusted
import walk
import word

VerifyS12(
    a: &Arena,
    c: &cage.Cage,
    bt: &trusted.BlockTable,
    shapes: &trusted.ShapeTable,
    types: &trusted.InstanceTypeTable,
    hooks: &cx.VerifyHooks,
    sums: &ShapeChecksums,
): OutOfMemory!walk.Report {
    hv := walk.HeapView(c: c, bt: bt, shapes: shapes, types: types, open_top: 0, open_block: 0)
    return try VerifyHeap(a, &hv, hooks, sums)
}

test "L6-03 HV1 S12 EX10: catches cross-agent/public agent-local shape use, private keys/protos on cluster shapes, and invalid EX10 cells" (sys: &System) {
    var tbl := vm.ReservationTable.New(sys.arena)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(sys.arena, mut tbl, 1, 8_388_608)
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(4096, 256)
    defer bt.Release(&pool)
    var chunks := halo.ChunkPool.New(sys.arena, &c)
    defer chunks.Close()
    var store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = store.Release()
    }
    shapes_store := trusted.ShapeStore.New(&store)

    var shapes := try trusted.ShapeTable.New(4096, 512)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    kit := try NewKit(&shapes, mut types)
    raw := trusted.FieldKindRaw
    // Register SharedStruct (49) and Mutex (51) matching EX10 / 04 5.1-5.2.
    try types.Register(trusted.InstanceTypeDesc(
        instance_type: 49,
        fixed_internal_words: 2,
        flags: 0,
        var_count_offset: 0,
        has_word1_refs: 0,
        var_unit: 0,
        var_kind: trusted.VarNone,
        field_kinds: [raw, raw, 0, 0, 0, 0, 0, 0],
    ))
    try types.Register(trusted.InstanceTypeDesc(
        instance_type: 51,
        fixed_internal_words: 2,
        flags: 0,
        var_count_offset: 0,
        has_word1_refs: 0,
        var_unit: 0,
        var_kind: trusted.VarNone,
        field_kinds: [raw, raw, 0, 0, 0, 0, 0, 0],
    ))

    var agent1_cx := cx.NewCx()
    agent1_cx.agent_id = 1
    var agent2_cx := cx.NewCx()
    agent2_cx.agent_id = 2
    var old1 := halo.OldAllocator.New(sys.arena, 1, 1)
    defer old1.Close()
    var old2 := halo.OldAllocator.New(sys.arena, 2, 1)
    defer old2.Close()
    var pub := halo.PublicBlockAllocator.New(sys.arena, 1)
    defer pub.Close()

    cluster_sid := kit.ShapeFor(16)
    // Pinned private prototype owned by agent 1 and pinned private key owned by agent 1.
    priv_proto1 := try old1.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent1_cx, 16, cluster_sid, 0, none)
    Assert(bt.CellInitWord1(&c, priv_proto1, 16, 0, 0))
    _ = bt.CellFetchOrGc(&c, priv_proto1, cage.ObjectHeaderBytes, cage.GcPinned)
    _ = bt.IncPinned(priv_proto1 >> 12)

    priv_key1 := try old1.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent1_cx, 16, cluster_sid, 0, none)
    Assert(bt.CellInitWord1(&c, priv_key1, 16, 0, 0))
    _ = bt.CellFetchOrGc(&c, priv_key1, cage.ObjectHeaderBytes, cage.GcPinned)
    _ = bt.IncPinned(priv_key1 >> 12)

    // Agent 1 local shape (owner = 1) with agent 1's pinned prototype and key.
    descs1 := try trusted.DescArray.NewCopy(&shapes_store, 4, trusted.NoDescArray, 0)
    Assert(descs1.TryAppend(0, u64(priv_key1)))
    var rec1 := trusted.InvalidShapeRecord
    rec1.instance_type = TObj
    rec1.owner = 1
    rec1.inline_cap = 1
    rec1.prop_count = 1
    rec1.prototype = word.EncodeObjectUnchecked(priv_proto1)
    rec1.descriptors = descs1
    local_sid1 := try shapes.AllocShape(rec1)

    // SharedStruct shape (owner = 0, ShapeFlagSealed | ShapeFlagNoTransitions).
    var ss_rec := trusted.InvalidShapeRecord
    ss_rec.instance_type = 49
    ss_rec.flags = (1 << 1) | (1 << 14)
    ss_rec.internal_words = 2
    ss_rec.inline_cap = 1
    ss_rec.prop_count = 1
    ss_rec.prototype = word.Null
    ss_sid := try shapes.AllocShape(ss_rec)

    // Clean baseline: agent 1 cell uses local_sid1; agent 2 cell uses cluster_sid; public SharedStruct uses ss_sid.
    c1 := try old1.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent1_cx, 24, local_sid1, 0, none)
    Assert(bt.CellInitWord1(&c, c1, 24, 0, 0) && bt.CellInitValue(&c, c1, 24, 16, word.Undefined))
    c2 := try old2.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent2_cx, 16, cluster_sid, 0, none)
    Assert(bt.CellInitWord1(&c, c2, 16, 0, 0))
    pub_ss := try pub.AllocPublic(&c, &tbl, &pool, mut bt, mut chunks, &agent1_cx, 40, ss_sid, 0, true, none)
    Assert(bt.CellInitWord1(&c, pub_ss, 40, 0, 0) && bt.CellStoreValue(&c, pub_ss, 40, 16, 0) && bt.CellStoreValue(&c, pub_ss, 40, 24, 0) && bt.CellInitValue(&c, pub_ss, 40, 32, word.Undefined))

    var sums := try ShapeChecksums.New(4096, 512)
    defer sums.Release()
    hooks := cx.NoVerifyHooks
    Assert((try VerifyS12(sys.arena, &c, &bt, &shapes, &types, &hooks, &sums)).Ok())

    // 1. Agent 2 cell using Agent 1's agent-local shape -> S12Failed.
    c2_bad := try old2.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent2_cx, 24, local_sid1, 0, none)
    Assert(bt.CellInitWord1(&c, c2_bad, 24, 0, 0) && bt.CellInitValue(&c, c2_bad, 24, 16, word.Undefined))
    r_cross := try VerifyS12(sys.arena, &c, &bt, &shapes, &types, &hooks, &sums)
    Assert(!r_cross.Ok() && r_cross.detail == S12Failed && r_cross.at == c2_bad)
    Assert(bt.CellStoreShapeId(&c, c2_bad, 24, kit.ShapeFor(24)))
    Assert((try VerifyS12(sys.arena, &c, &bt, &shapes, &types, &hooks, &sums)).Ok())

    // 2. Public cell using Agent 1's agent-local shape -> S12Failed.
    pub_bad := try pub.AllocPublic(&c, &tbl, &pool, mut bt, mut chunks, &agent1_cx, 24, local_sid1, 0, true, none)
    Assert(bt.CellInitWord1(&c, pub_bad, 24, 0, 0) && bt.CellInitValue(&c, pub_bad, 24, 16, word.Undefined))
    r_pub := try VerifyS12(sys.arena, &c, &bt, &shapes, &types, &hooks, &sums)
    Assert(!r_pub.Ok() && r_pub.detail == S12Failed && r_pub.at == pub_bad)
    Assert(bt.CellStoreShapeId(&c, pub_bad, 24, kit.ShapeFor(24)))
    Assert((try VerifyS12(sys.arena, &c, &bt, &shapes, &types, &hooks, &sums)).Ok())

    // 3. Cluster shape naming a private prototype -> S12Failed.
    var bad_cproto := trusted.InvalidShapeRecord
    bad_cproto.instance_type = TObj
    bad_cproto.prototype = word.EncodeObjectUnchecked(priv_proto1)
    bad_cproto_sid := try shapes.AllocShape(bad_cproto)
    r_cproto := try VerifyS12(sys.arena, &c, &bt, &shapes, &types, &hooks, &sums)
    Assert(!r_cproto.Ok() && r_cproto.fault == walk.Fault.ShapeCheck && r_cproto.detail == S12Failed && r_cproto.at == bad_cproto_sid)
    Assert(shapes.FreeShape(bad_cproto_sid))
    Assert((try VerifyS12(sys.arena, &c, &bt, &shapes, &types, &hooks, &sums)).Ok())

    // 4. Cluster shape naming a private descriptor key -> S12Failed.
    var bad_ckey := trusted.InvalidShapeRecord
    bad_ckey.instance_type = TObj
    bad_ckey.inline_cap = 1
    bad_ckey.prop_count = 1
    bad_ckey.prototype = word.Null
    bad_ckey.descriptors = descs1
    bad_ckey_sid := try shapes.AllocShape(bad_ckey)
    r_ckey := try VerifyS12(sys.arena, &c, &bt, &shapes, &types, &hooks, &sums)
    Assert(!r_ckey.Ok() && r_ckey.fault == walk.Fault.ShapeCheck && r_ckey.detail == S12Failed && r_ckey.at == bad_ckey_sid)
    Assert(shapes.FreeShape(bad_ckey_sid))
    Assert((try VerifyS12(sys.arena, &c, &bt, &shapes, &types, &hooks, &sums)).Ok())

    // 5. EX10 violation: SharedStruct allocated in private old space -> EX10Failed.
    priv_ss := try old1.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent1_cx, 40, ss_sid, 0, none)
    Assert(bt.CellInitWord1(&c, priv_ss, 40, 0, 0) && bt.CellStoreValue(&c, priv_ss, 40, 16, 0) && bt.CellStoreValue(&c, priv_ss, 40, 24, 0) && bt.CellInitValue(&c, priv_ss, 40, 32, word.Undefined))
    r_ex10 := try VerifyS12(sys.arena, &c, &bt, &shapes, &types, &hooks, &sums)
    Assert(!r_ex10.Ok() && r_ex10.detail == EX10Failed && r_ex10.at == priv_ss)
    Assert(bt.CellStoreShapeId(&c, priv_ss, 40, kit.ShapeFor(40)))
    Assert((try VerifyS12(sys.arena, &c, &bt, &shapes, &types, &hooks, &sums)).Ok())
}
