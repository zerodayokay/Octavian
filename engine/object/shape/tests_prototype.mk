// Why: installed prototype objects must receive unique shapes that share field-feedback runs with their copied descriptor arrays.
// What: tests verifying unique prototype shape transitions and FeedbackBytes run sharing across prototype and transition paths.
// How: creates prototype shapes via PrototypeShape and checks transition table isolation and feedback run indices.

import oct_heap.cx
import oct_heap.trusted
import oct_platform.vm

test "L3-11 VC3: an object installed as a prototype takes a unique shape, and so do its transitions" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(&a, mut res_tbl, 1, 1_048_576)
    defer {
        _ = ts.Teardown(mut res_tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()
    var ss_store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ss_store.Release()
    }
    var ss := try ShapeSpace.New(&pool, &ss_store, 4096, 16, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }

    root := try ss.GetOrCreateRootShape(none, MakeRootShapeKey(InstanceOrdinary, 1, 4, 0, 0, 0))
    x := try ss.AddDataProperty(root, 300, AttrDefaultData)
    // Two objects of shape x become prototypes: each gets its own shape, which no table names.
    p1 := try ss.PrototypeShape(none, x)
    p2 := try ss.PrototypeShape(none, x)
    Assert(p1 != p2 && p1 != x && (try ss.PrototypeShape(none, p1)) == p1)
    r1 := ss.GetShape(p1)
    Assert((r1.flags & ShapeFlagIsPrototype) != 0 && (ss.GetShape(x).flags & ShapeFlagIsPrototype) == 0)
    Assert(r1.parent == x && r1.prop_count == 1 && r1.descriptors.Token() == ss.GetShape(x).descriptors.Token())
    Assert(r1.field_feedback == ss.GetShape(x).field_feedback)
    Assert(ss.LookupTransition(none, x, trusted.ShapeEdge(kind: EdgeToPrototype, attrs: 0, key: 0), false).IsNone())
    Assert(ss.LookupProperty(p1, 300, 0).IsSome() && VerifyShapeS13Hook(ss.VerifyCtx(), p1) == cx.CheckPassed)
    // A prototype's add keeps the flag and is reached by that prototype alone; a plain object's add of the same key
    // is another shape.
    c1 := try ss.AddDataProperty(p1, 301, AttrDefaultData)
    c2 := try ss.AddDataProperty(p2, 301, AttrDefaultData)
    Assert(c1 != c2 && (ss.GetShape(c1).flags & ShapeFlagIsPrototype) != 0)
    Assert(c1 != (try ss.AddDataProperty(x, 301, AttrDefaultData)))
}

test "L3-11 S17: a shape takes a field-feedback run with its descriptor array and shares it with the array" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(&a, mut res_tbl, 1, 1_048_576)
    defer {
        _ = ts.Teardown(mut res_tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()
    var ss_store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ss_store.Release()
    }
    var ss := try ShapeSpace.New(&pool, &ss_store, 4096, 16, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }

    root := try ss.GetOrCreateRootShape(none, MakeRootShapeKey(InstanceOrdinary, 1, 4, 0, 0, 0))
    Assert(ss.GetShape(root).field_feedback == NoFeedbackRun)
    // x makes the array, y appends to it: one run, entry i of each being descriptor i's.
    x := try ss.AddDataProperty(root, 300, AttrDefaultData)
    y := try ss.AddDataProperty(x, 301, AttrDefaultData)
    rx := ss.GetShape(x)
    run := rx.field_feedback
    Assert(run != NoFeedbackRun && ss.GetShape(y).field_feedback == run)
    // A branch from x copies the array (y claimed its tail), so it takes a run of its own, past the first one.
    z := try ss.AddDataProperty(x, 302, AttrDefaultData)
    rz := ss.GetShape(z)
    Assert(rz.descriptors.Token() != rx.descriptors.Token())
    Assert(rz.field_feedback >= run +% rx.descriptors.Cap() || rz.field_feedback +% rz.descriptors.Cap() <= run)
    // A shape without descriptors names no run; every entry of a run reads empty until a store.
    Assert(ss.GetShape(try ss.DictionaryShape(none, y)).field_feedback == NoFeedbackRun)
    Assert(ss.Feedback().Read(run) == 0 && ss.Feedback().Read(rz.field_feedback +% 2) == 0)
    Assert(ss.Feedback().NeedsGeneralize(run, 1))
}
