// Focused unit tests for Lane prototype fast-shape ceiling (`DictMaxProtoChainProperties = 512`).

import oct_heap.cx
import oct_heap.trusted
import oct_platform.vm
import tuning

test "W4B: prototype-like and ShapeFlagIsPrototype shapes stay fast up to 512 properties while plain objects cap at 128" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(&a, mut res_tbl, 1, 8_388_608)
    defer {
        _ = ts.Teardown(mut res_tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()
    var ss_store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ss_store.Release()
    }
    var ss := try ShapeSpace.New(&pool, &ss_store, 8192, 16, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }

    Assert(DictMaxProtoChainProperties == 512)

    // 1. Plain ordinary object (prop 0 has AttrDefaultData = writable|enumerable|configurable):
    // stays fast through 128 properties and triggers ChainTooLong at prop_count == 128.
    plain_root := try ss.GetOrCreateRootShape(none, MakeRootShapeKey(InstanceOrdinary, 1, 4, 0, 0, 0))
    var cur_plain := plain_root
    var k: u32 = 100
    for i in 0..int(tuning.DictMaxChainProperties) {
        cur_plain = try ss.AddDataProperty(cur_plain, k +% Trunc[u32](i), AttrDefaultData)
    }
    plain_rec := ss.GetShape(cur_plain)
    Assert(!IsPrototypeLikeShape(&plain_rec))
    Assert(plain_rec.prop_count == tuning.DictMaxChainProperties)
    Assert(AddTrigger(&plain_rec, 0, 0) == DictionaryTrigger.ChainTooLong)

    // 2. Constructor/class `.prototype` pattern (prop 0 has AttrWritable | AttrConfigurable, non-enumerable
    // `constructor`, even before first instance sets `ShapeFlagIsPrototype`): stays fast past 272 methods
    // (e.g. Acorn's `Parser.prototype`) up to 512 properties, and triggers ChainTooLong only at 512.
    proto_root := try ss.GetOrCreateRootShape(none, MakeRootShapeKey(InstanceOrdinary, 2, 4, 0, 0, 0))
    var cur_proto := try ss.AddDataProperty(proto_root, 50, AttrWritable | AttrConfigurable)
    rec1 := ss.GetShape(cur_proto)
    Assert(IsPrototypeLikeShape(&rec1))
    Assert(AddTrigger(&rec1, 0, 0) == DictionaryTrigger.None)

    // Build 300 total properties (> 128, > Acorn's 272) and verify fast shape + S13 chain invariant.
    for i in 1..300 {
        cur_proto = try ss.AddDataProperty(cur_proto, 1000 +% Trunc[u32](i), AttrWritable | AttrConfigurable)
    }
    rec300 := ss.GetShape(cur_proto)
    Assert(rec300.prop_count == 300)
    Assert((rec300.flags & ShapeFlagDictionary) == 0)
    Assert(IsPrototypeLikeShape(&rec300))
    Assert(AddTrigger(&rec300, 0, 0) == DictionaryTrigger.None)
    Assert(VerifyShapeS13Hook(ss.VerifyCtx(), cur_proto) == cx.CheckPassed)

    // Advance to 512 properties and verify exact ceiling trigger.
    for i in 300..int(DictMaxProtoChainProperties) {
        cur_proto = try ss.AddDataProperty(cur_proto, 1000 +% Trunc[u32](i), AttrWritable | AttrConfigurable)
    }
    rec512 := ss.GetShape(cur_proto)
    Assert(rec512.prop_count == DictMaxProtoChainProperties)
    Assert(AddTrigger(&rec512, 0, 0) == DictionaryTrigger.ChainTooLong)

    // 3. Explicit `ShapeFlagIsPrototype` also gets the 512 ceiling even when prop 0 is enumerable.
    var flagged := plain_rec
    flagged.flags = flagged.flags | ShapeFlagIsPrototype
    Assert(IsPrototypeLikeShape(&flagged))
    Assert(AddTrigger(&flagged, 0, 0) == DictionaryTrigger.None)
    flagged.prop_count = DictMaxProtoChainProperties
    Assert(AddTrigger(&flagged, 0, 0) == DictionaryTrigger.ChainTooLong)
}
