// Why: verifies that publication visibility checks catch private cross-owner leaks, public-to-private edges, string invariants, mixed-block start mismatches, and checksum tampering.
// What: planted-violation tests for `VerifyHeapWithPublic` covering `H1Failed`, `H2Failed`, `T15VisFailed`, `H8Failed`, and `PubChecksumFailed`.
// How: constructs minimal valid published graphs and flips one bit or pointer per invariant to assert exact fault reporting.

import cage
import cx
import halo
import oct_platform.vm
import roots
import trusted
import walk
import word

RegisterVisStringTypes(types: mut trusted.InstanceTypeTable): vm.Error!void {
    raw := trusted.FieldKindRaw
    ref_hi := trusted.FieldKindRef32Hi
    int_now1 := trusted.InstFlagInternalLayout | trusted.InstFlagNoWord1
    try types.Register(trusted.InstanceTypeDesc(
        instance_type: LayoutStringRope,
        fixed_internal_words: 2,
        flags: int_now1,
        var_count_offset: 0,
        has_word1_refs: 0,
        var_unit: 0,
        var_kind: trusted.VarNone,
        field_kinds: [raw, ref_hi, 0, 0, 0, 0, 0, 0],
    ))
    try types.Register(trusted.InstanceTypeDesc(
        instance_type: LayoutStringFlat,
        fixed_internal_words: 2,
        flags: int_now1 | trusted.InstFlagVarMinWord,
        var_count_offset: 16,
        has_word1_refs: 0,
        var_unit: 1,
        var_kind: trusted.VarRaw,
        field_kinds: [raw, ref_hi, 0, 0, 0, 0, 0, 0],
    ))
    val := trusted.FieldKindValue
    try types.Register(trusted.InstanceTypeDesc(
        instance_type: LayoutSymbol,
        fixed_internal_words: 2,
        flags: int_now1,
        var_count_offset: 0,
        has_word1_refs: 0,
        var_unit: 0,
        var_kind: trusted.VarNone,
        field_kinds: [raw, val, 0, 0, 0, 0, 0, 0],
    ))
    try types.Register(trusted.InstanceTypeDesc(
        instance_type: LayoutBigInt,
        fixed_internal_words: 1,
        flags: int_now1,
        var_count_offset: 8,
        has_word1_refs: 0,
        var_unit: 8,
        var_kind: trusted.VarRaw,
        field_kinds: [raw, 0, 0, 0, 0, 0, 0, 0],
    ))
    try types.Register(trusted.InstanceTypeDesc(
        instance_type: LayoutStringIndex,
        fixed_internal_words: 1,
        flags: int_now1,
        var_count_offset: 8,
        has_word1_refs: 0,
        var_unit: 8,
        var_kind: trusted.VarRaw,
        field_kinds: [raw, 0, 0, 0, 0, 0, 0, 0],
    ))
}

VerifyVis(
    a: &Arena,
    c: &cage.Cage,
    bt: &trusted.BlockTable,
    shapes: &trusted.ShapeTable,
    types: &trusted.InstanceTypeTable,
    hooks: &cx.VerifyHooks,
    sums: &ShapeChecksums,
    pub_sums: &PublicChecksums,
    pub_starts: &halo.PublicStarts,
): OutOfMemory!walk.Report {
    hv := walk.HeapView(c: c, bt: bt, shapes: shapes, types: types, open_top: 0, open_block: 0)
    return try VerifyHeapWithPublic(a, &hv, hooks, sums, some(pub_sums), some(pub_starts))
}

test "L6-05 HV1: H1, H2, T15, H8 mixed-starts, and publication checksum catch planted violations" (sys: &System) {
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

    var shapes := try trusted.ShapeTable.New(4096, 512)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    kit := try NewKit(&shapes, mut types)
    try RegisterVisStringTypes(mut types)

    // Create one frozen shape and one non-frozen shape for checksum testing.
    var frec := trusted.InvalidShapeRecord
    frec.instance_type = TObj
    frec.inline_cap = 1
    frec.flags = PubShapeFlagFrozen
    frec.prototype = word.Null
    frozen_sid := try shapes.AllocShape(frec)
    priv_sid := kit.ShapeFor(24)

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

    var ag_blk := trusted.AgentBlock.NewUnpublished().Must()
    defer {
        _ = ag_blk.Free()
    }
    var ag := ag_blk.Split()
    var hp := roots.Heap.Of(mut ag)

    var sums := try ShapeChecksums.New(4096, 512)
    defer sums.Release()
    hooks := cx.NoVerifyHooks
    var pub_sums := PublicChecksums.New(sys.arena)
    defer pub_sums.Done()
    var pub_starts := halo.PublicStarts.New(sys.arena)
    defer pub_starts.Done()

    v99: word.Value = (u64(word.TagInt32) << 48) | u64(99)
    v100: word.Value = (u64(word.TagInt32) << 48) | u64(100)

    // Sound baseline cells:
    // - p1 (agent 1 old), p2 (agent 2 old), pub_obj (frozen in public block),
    //   mixed_pub (promoted to public in agent 1's old -> mixed block), pub_str (flat string with flags 0x44).
    p1 := try old1.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent1_cx, 24, priv_sid, 0, none)
    _ = bt.CellStoreValue(&c, p1, 24, cage.ObjectHeaderBytes, word.Undefined)
    p2 := try old2.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent2_cx, 24, priv_sid, 0, none)
    _ = bt.CellStoreValue(&c, p2, 24, cage.ObjectHeaderBytes, word.Undefined)
    pub_obj := try pub.AllocPublic(&c, &tbl, &pool, mut bt, mut chunks, &agent1_cx, 24, frozen_sid, 0, true, none)
    _ = bt.CellStoreValue(&c, pub_obj, 24, cage.ObjectHeaderBytes, v99)
    mixed_pub := try old1.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent1_cx, 24, frozen_sid, 0, none)
    _ = bt.CellStoreValue(&c, mixed_pub, 24, cage.ObjectHeaderBytes, word.EncodeObjectUnchecked(pub_obj))
    var commit_list := [halo.PublishEntry(idx: mixed_pub, size_bytes: 24, is_string: false, is_slice: false, slice_parent: 0)]
    _ = halo.CommitPublishBits(&hp, &c, mut bt, mut pub_starts, commit_list[..])

    pub_str := try pub.AllocPublic(&c, &tbl, &pool, mut bt, mut chunks, &agent1_cx, 32, u32(LayoutStringFlat), StringFlagHash | StringFlagCanonicalNumericComputed, true, none)
    _ = bt.CellStoreRef32(&c, pub_str, 32, 16, 4)
    _ = bt.CellStoreRef32(&c, pub_str, 32, OffStringRef, 0)

    pub_crumbs := try pub.AllocPublic(&c, &tbl, &pool, mut bt, mut chunks, &agent1_cx, 24, u32(LayoutStringIndex), 0, true, none)
    _ = bt.CellStoreRef32(&c, pub_crumbs, 24, 8, 1)
    _ = bt.CellStoreValue(&c, pub_crumbs, 24, 16, u64(0x1122_3344_5566_7788))

    pub_sym := try pub.AllocPublic(&c, &tbl, &pool, mut bt, mut chunks, &agent1_cx, 24, u32(LayoutSymbol), 0, true, none)
    _ = bt.CellStoreValue(&c, pub_sym, 24, 16, word.EncodeStringUnchecked(pub_str))

    pub_bi := try pub.AllocPublic(&c, &tbl, &pool, mut bt, mut chunks, &agent1_cx, 24, u32(LayoutBigInt), 0, true, none)
    _ = bt.CellStoreRef32(&c, pub_bi, 24, 8, 1)
    _ = bt.CellStoreValue(&c, pub_bi, 24, 16, u64(42))

    pub_nonascii := try pub.AllocPublic(&c, &tbl, &pool, mut bt, mut chunks, &agent1_cx, 224, u32(LayoutStringFlat), StringFlagHash | StringFlagCanonicalNumericComputed | StringFlagHasIndex, true, none)
    _ = bt.CellStoreRef32(&c, pub_nonascii, 224, 8, 100)
    _ = bt.CellStoreRef32(&c, pub_nonascii, 224, 16, 200)
    _ = bt.CellStoreRef32(&c, pub_nonascii, 224, OffStringRef, pub_crumbs)

    // Private cell referring to public cell is allowed (H1).
    _ = bt.CellStoreValue(&c, p1, 24, cage.ObjectHeaderBytes, word.EncodeObjectUnchecked(pub_obj))

    // Record publication checksums.
    var pub_list := [pub_obj, mixed_pub, pub_str, pub_crumbs, pub_sym, pub_bi, pub_nonascii]
    Assert(pub_sums.RecordCells(&c, &bt, &shapes, &types, pub_list[..]))

    clean := try VerifyVis(sys.arena, &c, &bt, &shapes, &types, &hooks, &sums, &pub_sums, &pub_starts)
    Assert(clean.Ok())

    // 1. Planted H1 violation: agent 1 private cell refers to agent 2 private cell.
    _ = bt.CellStoreValue(&c, p1, 24, cage.ObjectHeaderBytes, word.EncodeObjectUnchecked(p2))
    r_h1 := try VerifyVis(sys.arena, &c, &bt, &shapes, &types, &hooks, &sums, &pub_sums, &pub_starts)
    Assert(!r_h1.Ok() && r_h1.detail == H1Failed && r_h1.at == p1)
    _ = bt.CellStoreValue(&c, p1, 24, cage.ObjectHeaderBytes, word.EncodeObjectUnchecked(pub_obj))

    // 2. Planted H2 violation (public -> private): pub_obj refers to p1.
    _ = bt.CellStoreValue(&c, pub_obj, 24, cage.ObjectHeaderBytes, word.EncodeObjectUnchecked(p1))
    r_h2 := try VerifyVis(sys.arena, &c, &bt, &shapes, &types, &hooks, &sums, &pub_sums, &pub_starts)
    Assert(!r_h2.Ok())
    _ = bt.CellStoreValue(&c, pub_obj, 24, cage.ObjectHeaderBytes, v99)
    Assert((try VerifyVis(sys.arena, &c, &bt, &shapes, &types, &hooks, &sums, &pub_sums, &pub_starts)).Ok())

    // 3. Planted H2 violation (public cell has GcRemembered).
    _ = bt.CellFetchOrGc(&c, pub_obj, 24, cage.GcRemembered)
    r_h2_rem := try VerifyVis(sys.arena, &c, &bt, &shapes, &types, &hooks, &sums, &pub_sums, &pub_starts)
    Assert(!r_h2_rem.Ok() && r_h2_rem.detail == H2Failed)
    _ = bt.CellFetchAndGc(&c, pub_obj, 24, 0xFF ^ cage.GcRemembered)

    // 4. Planted publication checksum violation: mutate immutable payload of frozen pub_obj.
    _ = bt.CellStoreValue(&c, pub_obj, 24, cage.ObjectHeaderBytes, v100)
    r_chk := try VerifyVis(sys.arena, &c, &bt, &shapes, &types, &hooks, &sums, &pub_sums, &pub_starts)
    Assert(!r_chk.Ok() && r_chk.fault == walk.Fault.Checksum && r_chk.detail == PubChecksumFailed)
    _ = bt.CellStoreValue(&c, pub_obj, 24, cage.ObjectHeaderBytes, v99)

    // 5. Planted H8 violation: mismatch between `GcPublic` and `pub_starts` in mixed block, and missing `GcPinned`.
    Assert(pub_starts.ClearCell(&c, &bt, halo.Layouts(shapes: &shapes, types: &types), mixed_pub))
    r_h8 := try VerifyVis(sys.arena, &c, &bt, &shapes, &types, &hooks, &sums, &pub_sums, &pub_starts)
    Assert(!r_h8.Ok() && r_h8.detail == H8Failed)
    Assert(pub_starts.SetCell(mixed_pub, 24))

    // 6. Planted T15 violation: public string missing StringFlagCanonicalNumericComputed.
    _ = c.WriteObjectByte((u64(pub_str) << 3) +% cage.OffAux8, StringFlagHash)
    r_t15 := try VerifyVis(sys.arena, &c, &bt, &shapes, &types, &hooks, &sums, &pub_sums, &pub_starts)
    Assert(!r_t15.Ok() && r_t15.detail == T15VisFailed)
    _ = c.WriteObjectByte((u64(pub_str) << 3) +% cage.OffAux8, StringFlagHash | StringFlagCanonicalNumericComputed)
    Assert((try VerifyVis(sys.arena, &c, &bt, &shapes, &types, &hooks, &sums, &pub_sums, &pub_starts)).Ok())

    // 7. Planted checksum tampering on published Symbol (136), BigInt (137), and StringIndex (139).
    _ = bt.CellStoreValue(&c, pub_sym, 24, 16, word.Undefined)
    r_sym_chk := try VerifyVis(sys.arena, &c, &bt, &shapes, &types, &hooks, &sums, &pub_sums, &pub_starts)
    Assert(!r_sym_chk.Ok() && r_sym_chk.fault == walk.Fault.Checksum && r_sym_chk.detail == PubChecksumFailed && r_sym_chk.at == pub_sym)
    _ = bt.CellStoreValue(&c, pub_sym, 24, 16, word.EncodeStringUnchecked(pub_str))

    _ = bt.CellStoreValue(&c, pub_bi, 24, 16, u64(43))
    r_bi_chk := try VerifyVis(sys.arena, &c, &bt, &shapes, &types, &hooks, &sums, &pub_sums, &pub_starts)
    Assert(!r_bi_chk.Ok() && r_bi_chk.fault == walk.Fault.Checksum && r_bi_chk.detail == PubChecksumFailed && r_bi_chk.at == pub_bi)
    _ = bt.CellStoreValue(&c, pub_bi, 24, 16, u64(42))

    _ = bt.CellStoreValue(&c, pub_crumbs, 24, 16, u64(0x7999_9999_9999_9999))
    r_cr_chk := try VerifyVis(sys.arena, &c, &bt, &shapes, &types, &hooks, &sums, &pub_sums, &pub_starts)
    Assert(!r_cr_chk.Ok() && r_cr_chk.fault == walk.Fault.Checksum && r_cr_chk.detail == PubChecksumFailed && r_cr_chk.at == pub_crumbs)
    _ = bt.CellStoreValue(&c, pub_crumbs, 24, 16, u64(0x1122_3344_5566_7788))

    // 8. Planted T15 violation: public non-ASCII flat string > 64 units missing StringFlagHasIndex.
    _ = c.WriteObjectByte((u64(pub_nonascii) << 3) +% cage.OffAux8, StringFlagHash | StringFlagCanonicalNumericComputed)
    r_t15_cr := try VerifyVis(sys.arena, &c, &bt, &shapes, &types, &hooks, &sums, &pub_sums, &pub_starts)
    Assert(!r_t15_cr.Ok() && r_t15_cr.detail == T15VisFailed)
    _ = c.WriteObjectByte((u64(pub_nonascii) << 3) +% cage.OffAux8, StringFlagHash | StringFlagCanonicalNumericComputed | StringFlagHasIndex)
    Assert((try VerifyVis(sys.arena, &c, &bt, &shapes, &types, &hooks, &sums, &pub_sums, &pub_starts)).Ok())
}
