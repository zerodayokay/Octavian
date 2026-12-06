// Why: dictionary shapes, child-count triggers, rollback on failed edges, concurrent child-count updates, and root-key bits must stay consistent.
// What: tests for dictionary shape interning, 65th-child S18 trigger, bound/Proxy [[Construct]] root keys, parallel child-count races, and non-writable array length flags.
// How: drives multi-carrier concurrent edge additions and deletions against one parent shape to verify exact child counts.

import cell
import oct_heap.cx
import oct_heap.trusted
import oct_platform.vm
import std.atomic
import std.runtime

test "L1-16 S18 dictionary shapes: shared per root and flags, unique for a prototype" (sys: &System) {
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
    y := try ss.AddDataProperty(root, 301, AttrDefaultData)
    dx := try ss.DictionaryShape(none, x)
    // One dictionary shape for (type, prototype, capacity, internal words, subspace) and flags (S18).
    Assert(dx == (try ss.DictionaryShape(none, y)) && dx == (try ss.DictionaryShape(none, dx)))
    drec := ss.GetShape(dx)
    Assert((drec.flags & ShapeFlagDictionary) != 0 && drec.prop_count == 0 && drec.parent == root && drec.inline_cap == 4)
    Assert(ss.LookupProperty(dx, 300, 0).IsNone())
    // Integrity levels are dictionary shapes with the flags (S10); the same edge twice is the same shape.
    frozen := try ss.DictionaryIntegrityShape(none, dx, EdgeFreeze)
    Assert(frozen != dx && frozen == (try ss.DictionaryIntegrityShape(none, dx, EdgeFreeze)))
    Assert((ss.GetShape(frozen).flags & (ShapeFlagFrozen | ShapeFlagDictionary)) == (ShapeFlagFrozen | ShapeFlagDictionary))
    Assert(frozen == (try ss.DictionaryIntegrityShape(none, frozen, EdgeFreeze)))
    // A prototype gets a unique dictionary shape each time (VC3's exact guard on a prototype's shape id).
    var proto_rec := ss.GetShape(x)
    proto_rec.flags = proto_rec.flags | ShapeFlagIsPrototype
    proto := try ss.shapes.AllocShape(proto_rec)
    p1 := try ss.DictionaryShape(none, proto)
    p2 := try ss.DictionaryShape(none, proto)
    Assert(p1 != p2 && p1 != dx && (ss.GetShape(p1).flags & (ShapeFlagIsPrototype | ShapeFlagDictionary)) == (ShapeFlagIsPrototype | ShapeFlagDictionary))
    // S16's fresh transitions are never interned and flagged unstable; the interned path is untouched.
    f1 := try ss.FreshTransition(none, root, trusted.ShapeEdge(kind: EdgeAddData, attrs: AttrDefaultData, key: 300), false)
    Assert(f1 != x && (ss.GetShape(f1).flags & ShapeFlagUnstable) != 0 && ss.GetShape(f1).parent == root)
    Assert((ss.LookupTransition(none, root, trusted.ShapeEdge(kind: EdgeAddData, attrs: AttrDefaultData, key: 300), false) else { 0 }) == x)
    // Every new shape's chain passes S13's check: the dictionary shapes reach the root by one non-add edge, and a
    // fresh shape owns a copy of its parent's descriptors.
    for id in [dx, frozen, p1, f1] {
        Assert(VerifyShapeS13Hook(ss.VerifyCtx(), id) == cx.CheckPassed)
    }
    Assert(ss.GetShape(p1).parent == root)
    Assert(IntegrityHolds(ss.GetShape(frozen).flags, EdgeSeal) && !IntegrityHolds(drec.flags, EdgePreventExtensions))
    Assert(ShapeStress(StressShapes) && !ShapeStress(0))
    var counter: u32 = 0
    Assert(!StressDictionaryNow(mut counter) && !StressDictionaryNow(mut counter) && !StressDictionaryNow(mut counter) && StressDictionaryNow(mut counter))
}

test "dict Q10, S18: a shape counts its own table's children, and its 65th child trips the trigger" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(&a, mut res_tbl, 1, 4_194_304)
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
    root_rec := ss.GetShape(root)
    Assert(ss.ChildCount(root) == 0)
    // Each new key is a child; a hit adds none (S11). The 64 children pass; adding a 65th is the trigger (S18).
    var last: u32 = 0
    for k in 0..64 {
        last = try ss.AddDataProperty(root, Trunc[u32](1000 + k), AttrDefaultData)
        want := if k == 63 { DictionaryTrigger.TooManyChildren } else { DictionaryTrigger.None }
        Assert(AddTrigger(&root_rec, ss.ChildCount(root), 0) == want)
    }
    Assert(ss.ChildCount(root) == 64 && (try ss.AddDataProperty(root, 1000, AttrDefaultData)) != last)
    Assert(ss.ChildCount(root) == 64 && ss.ChildCount(last) == 0)
    // A dictionary shape is a child of its root too (S18's to-dictionary edge), and a grandchild counts at its parent.
    _ = try ss.DictionaryShape(none, last)
    _ = try ss.AddDataProperty(last, 7, AttrDefaultData)
    Assert(ss.ChildCount(root) == 65 && ss.ChildCount(last) == 1)
    // A freed child leaves its parent's count (S20); the last one leaves no entry.
    Assert(ss.FreeShape(try ss.AddDataProperty(last, 7, AttrDefaultData)) && ss.ChildCount(last) == 0)
    Assert(ss.FreeShape(last) && ss.ChildCount(root) == 64)
}

test "objects-core Q10, S9: a bound function's or Proxy's [[Construct]] is a root-key bit (BoundFunctionCreate, ProxyCreate)" (sys: &System) {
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

    bound := MakeRootShapeKey(cell.InstanceBoundFunction, 1, 0, 3, 0, 0)
    plain_b := try ss.GetOrCreateRootShape(none, bound)
    ctor_b := try ss.GetOrCreateRootShape(none, bound.WithConstructorTarget())
    // Two roots, one key each; only the one over a constructor target constructs. Both are callable (step 4).
    Assert(plain_b != ctor_b && ctor_b == (try ss.GetOrCreateRootShape(none, bound.WithConstructorTarget())))
    Assert((ss.GetShape(plain_b).flags & (ShapeFlagCallable | ShapeFlagConstructor)) == ShapeFlagCallable)
    Assert((ss.GetShape(ctor_b).flags & (ShapeFlagCallable | ShapeFlagConstructor)) == (ShapeFlagCallable | ShapeFlagConstructor))
    // A Proxy over a constructor is callable and constructs (step 7); the bit means nothing on other types.
    proxy := try ss.GetOrCreateRootShape(none, MakeRootShapeKey(cell.InstanceProxy, 1, 0, 2, 0, 0).WithConstructorTarget())
    Assert((ss.GetShape(proxy).flags & (ShapeFlagCallable | ShapeFlagConstructor)) == (ShapeFlagCallable | ShapeFlagConstructor))
    var refused := false
    _ = ss.GetOrCreateRootShape(none, MakeRootShapeKey(InstanceOrdinary, 1, 0, 0, 0, 0).WithConstructorTarget()) else {
        refused = true
    }
    Assert(refused)
    // The bit is rebuilt from the record: a dictionary shape of a constructing bound function hangs off its own root,
    // and freeing that root removes the right key (S18, S20).
    child := try ss.AddDataProperty(ctor_b, 5, AttrDefaultData)
    Assert(ss.GetShape(try ss.DictionaryShape(none, child)).parent == ctor_b)
    lone := try ss.GetOrCreateRootShape(none, MakeRootShapeKey(cell.InstanceProxy, 2, 0, 2, 0, 0).WithConstructorTarget())
    Assert(ss.FreeShape(lone))
    Assert((try ss.GetOrCreateRootShape(none, MakeRootShapeKey(cell.InstanceProxy, 2, 0, 2, 0, 0).WithConstructorTarget())) != lone)
}

test "dict Q10, S18: a child whose edge cannot be entered leaves its parent's count and table as they were" (sys: &System) {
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
    // A store capped at 0 bytes: integrity edges need no descriptors and a first edge is inline, so only an edge table
    // needs the store.
    var none_store := trusted.ClusterTrustedAlloc.New(&pool, 0)
    defer {
        _ = none_store.Release()
    }
    var ss := try ShapeSpace.New(&pool, &none_store, 4096, 16, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }

    root := try ss.GetOrCreateRootShape(none, MakeRootShapeKey(InstanceOrdinary, 1, 4, 0, 0, 0))
    prevent := trusted.ShapeEdge(kind: EdgePreventExtensions, attrs: 0, key: 0)
    seal := trusted.ShapeEdge(kind: EdgeSeal, attrs: 0, key: 0)
    first := try ss.Transition(none, root, prevent, false)
    Assert(ss.ChildCount(root) == 1)
    // The second edge promotes the inline edge to a table, which the store refuses before anything is published: the
    // count, kept with the edges, stays at the inline edge's one, and the refused child's id is freed unseen.
    var refused := false
    _ = ss.Transition(none, root, seal, false) else {
        refused = true
    }
    Assert(refused && ss.ChildCount(root) == 1)
    Assert(ss.LookupTransition(none, root, seal, false).IsNone() && ss.LookupTransition(none, root, prevent, false).Must() == first)
}

/// Writers, and adds per writer, of the S18 count race.
const CountRaceWriters: int = 4
const CountRaceAdds: int = 64

/// What the count race's tasks share: the space, the parent, and the counters read after they join.
view struct CountRace {
    ss: &ShapeSpace
    parent: u32
    writers_done: atomic.Atomic[u32]
    errors: atomic.Atomic[u32]
    over: atomic.Atomic[u32]
}

/// Writer `w`'s key for its `k`th child: the writers' keys are disjoint, so every add makes a new child.
CountRaceKey(w: int, k: int): u32 {
    return Trunc[u32](7000 + w * CountRaceAdds + k)
}

/// Writer `w` adds its children to the parent and frees each odd one right after adding it; every add and free holds
/// the parent's stripe (NewTableChild, FreeShape), while the other writers do the same and the table is rebuilt.
CountRaceWriter(race: &CountRace, w: int) {
    for k in 0..CountRaceAdds {
        child := race.ss.AddDataProperty(race.parent, CountRaceKey(w, k), AttrDefaultData) else {
            // acq_rel; pairs with the acquire load after the scope joins
            _ = race.errors.FetchAdd(1, atomic.AcqRel)
            continue
        }
        if (k & 1) != 0 && !race.ss.FreeShape(child) {
            // acq_rel; as above
            _ = race.errors.FetchAdd(1, atomic.AcqRel)
        }
    }
    // acq_rel; pairs with the reader's acquire load, which stops once every writer is done
    _ = race.writers_done.FetchAdd(1, atomic.AcqRel)
}

/// Reads the parent's count lock-free until every writer is done, counting each read above the adds that can happen:
/// an update lost or doubled under the race would leave the count off, and a lost increment wraps it at its remove.
CountRaceReader(race: &CountRace) {
    limit := Trunc[u32](CountRaceWriters * CountRaceAdds)
    // acquire; pairs with the writers' AcqRel FetchAdd
    for race.writers_done.Load(atomic.Acquire) < Trunc[u32](CountRaceWriters) {
        if race.ss.ChildCount(race.parent) > limit {
            // acq_rel; pairs with the acquire load after the scope joins
            _ = race.over.FetchAdd(1, atomic.AcqRel)
        }
    }
}

/// Task `t` of the count race on its own carrier: a writer below CountRaceWriters, else the reader.
CountRaceCarrier(d_io: Io, race: &CountRace, t: int) {
    scope s := d_io.Scope() {
        if t < CountRaceWriters {
            s.go CountRaceWriter(race, t)
        } else {
            s.go CountRaceReader(race)
        }
    }
}

test "QR-1, S18: writers adding and freeing one parent's children at once leave its count exact, and a lock-free reader never sees it pass the adds" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(&a, mut res_tbl, 2, 4_194_304)
    defer {
        _ = ts.Teardown(mut res_tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()
    var store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = store.Release()
    }
    var ss := try ShapeSpace.New(&pool, &store, 4096, 32, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }
    root := try ss.GetOrCreateRootShape(none, MakeRootShapeKey(InstanceOrdinary, 1, 4, 0, 0, 0))

    var race := CountRace(
        ss: &ss,
        parent: root,
        writers_done: atomic.Atomic[u32].New(0),
        errors: atomic.Atomic[u32].New(0),
        over: atomic.Atomic[u32].New(0),
    )
    scope sh := sys.io.Scope() {
        for t in 0..(CountRaceWriters + 1) {
            sh.go CountRaceCarrier(runtime.Dedicated(sys.io), &race, t)
        }
    }
    // acquire; pairs with the AcqRel FetchAdds in the tasks
    Assert(race.errors.Load(atomic.Acquire) == 0 && race.over.Load(atomic.Acquire) == 0)
    // Each writer's even children stay and its odd ones are gone: the count is the live edges, exactly.
    Assert(ss.ChildCount(root) == Trunc[u32](CountRaceWriters * CountRaceAdds / 2))
    for w in 0..CountRaceWriters {
        for k in 0..CountRaceAdds {
            found := ss.LookupTransition(none, root, trusted.ShapeEdge(kind: EdgeAddData, attrs: AttrDefaultData, key: u64(CountRaceKey(w, k))), false)
            Assert(found.IsSome() == ((k & 1) == 0))
        }
    }
}

test "objects-closures Q3 E10: an array's non-writable length is a shape flag reached by its own interned edge" (sys: &System) {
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
    edge := trusted.ShapeEdge(kind: EdgeLengthReadOnly, attrs: 0, key: 0)
    arr := try ss.GetOrCreateRootShape(none, MakeRootShapeKey(InstanceArray, 1, 2, 1, 0, 0))
    Assert(LengthWritable(ss.GetShape(arr).flags))
    ro := try ss.Transition(none, arr, edge, false)
    rrec := ss.GetShape(ro)
    // The edge sets the flag, keeps everything else, and is interned: the same edge gives the same shape (S2, S11).
    Assert(ro != arr && !LengthWritable(rrec.flags) && rrec.parent == arr && rrec.prop_count == 0 && ro == (try ss.Transition(none, arr, edge, false)))
    Assert(VerifyShapeS13Hook(ss.VerifyCtx(), ro) == cx.CheckPassed)
    // The flag survives dictionary mode and integrity edges; a frozen array's length is read-only without it (S10).
    Assert(!LengthWritable(ss.GetShape(try ss.DictionaryShape(none, ro)).flags))
    // A dictionary-mode array takes the flag as the dictionary shape of its root and flags, shared (S18).
    darr := try ss.DictionaryShape(none, arr)
    dro := try ss.DictionaryIntegrityShape(none, darr, EdgeLengthReadOnly)
    Assert(dro != darr && dro == (try ss.DictionaryShape(none, ro)) && !LengthWritable(ss.GetShape(dro).flags))
    Assert(dro == (try ss.DictionaryIntegrityShape(none, dro, EdgeLengthReadOnly)) && VerifyShapeS13Hook(ss.VerifyCtx(), dro) == cx.CheckPassed)
    frozen := try ss.Transition(none, arr, trusted.ShapeEdge(kind: EdgeFreeze, attrs: 0, key: 0), false)
    Assert(!LengthWritable(ss.GetShape(frozen).flags) && (ss.GetShape(frozen).flags & ShapeFlagLengthReadOnly) == 0)
    // Only an array has a `length` word to guard: the edge from any other shape is refused.
    obj := try ss.GetOrCreateRootShape(none, MakeRootShapeKey(InstanceOrdinary, 1, 2, 0, 0, 0))
    var refused := false
    _ = ss.Transition(none, obj, edge, false) else {
        refused = true
    }
    Assert(refused)
}
