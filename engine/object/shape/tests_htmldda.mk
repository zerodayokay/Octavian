// Why: objects flagged with [[IsHTMLDDA]] must retain ShapeFlagIsHtmlDda on their root shape and across every derived shape transition.
// What: test verifying [[IsHTMLDDA]] root key isolation and flag preservation across property additions.
// How: compares WithHtmlDda root shapes against ordinary roots in a standalone TrustedSpace.

import oct_heap.cx
import oct_heap.trusted
import oct_platform.vm

test "L3-12 S10: an [[IsHTMLDDA]] root has the flag, its own root and every shape reached from it keeps it" (sys: &System) {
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

    plain_key := MakeRootShapeKey(InstanceOrdinary, 1, 4, 0, 0, 0)
    plain := try ss.GetOrCreateRootShape(none, plain_key)
    dda := try ss.GetOrCreateRootShape(none, plain_key.WithHtmlDda())
    // Its own interned root: the flag is part of the root key (S9), so plain objects never share its shapes.
    Assert(dda != plain && dda == (try ss.GetOrCreateRootShape(none, plain_key.WithHtmlDda())))
    Assert(IsHtmlDda(ss.GetShape(dda).flags) && !IsHtmlDda(ss.GetShape(plain).flags))
    // Every edge copies it: an add, an integrity level, and dictionary mode, which hangs off the same root.
    child := try ss.AddDataProperty(dda, 300, AttrDefaultData)
    Assert(IsHtmlDda(ss.GetShape(child).flags))
    frozen := try ss.Transition(none, child, trusted.ShapeEdge(kind: EdgeFreeze, attrs: 0, key: 0), false)
    Assert(IsHtmlDda(ss.GetShape(frozen).flags))
    dict := try ss.DictionaryShape(none, child)
    Assert(IsHtmlDda(ss.GetShape(dict).flags) && ss.GetShape(dict).parent == dda)
    Assert(!IsHtmlDda(ss.GetShape(try ss.DictionaryShape(none, try ss.AddDataProperty(plain, 300, AttrDefaultData))).flags))
}
