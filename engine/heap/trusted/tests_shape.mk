// Why: ShapeTable, ShapeStore, AgentShapeMaps, and AtomicPageRun must enforce masked reads, owner segments, lock-free edge tables, refcounted descriptors, and retired-shape retention.
// What: unit tests covering ShapeTable masking/growth/segments, concurrent FreeShape races, DescArray COW/refcounting, EdgeTable promotions, AgentShapeMaps, AtomicPageRun, and retired-slot reads.
// How: exercises single-threaded and 8-task concurrent shape allocation/freeing and validates descriptor sharing and edge-table promotion counts.

import oct_platform.vm
import std.atomic
import std.runtime

TestRecord(owner: u32): ShapeRecord {
    var rec := InvalidShapeRecord
    rec.instance_type = 1
    rec.flags = 1
    rec.inline_cap = 8
    rec.owner = owner
    rec.prototype = 1
    return rec
}

test "shape table: masked ids, free to the invalid shape, growth by block, one-line slots" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try TrustedSpace.New(&a, mut res_tbl, 9, 65_536)
    {
        var st := ShapeTable.New(4096, 16) else {
            Assert(false)
            _ = ts.Teardown(mut res_tbl)
            return
        }
        defer st.Release()

        // A record is 48 bytes and a slot one 64-byte line.
        Assert(SizeOf[ShapeRecord]() == 48 && SizeOf[ShapeSlot]() == Cast[int](ShapeSlotBytes))

        Assert(!st.Get(InvalidShapeId).IsValid())
        Assert(!st.FreeShape(InvalidShapeId))
        Assert(!st.FreeShape(1)) // not yet allocated
        // Ids 1 to 255 are the internal layouts', so the cluster's first id is 256 (section 2).
        var record := TestRecord(0)
        record.prop_count = 5
        id1 := st.AllocShape(record).Must()
        Assert(id1 == 256 && id1 == FirstDynamicShapeId && st.Get(id1).IsValid() && st.Get(id1).prototype == 1)
        Assert(st.Ref(id1).PrototypeWord() == st.Get(id1).prototype)
        Assert(st.Ref(id1).Header().prop_count == st.Get(id1).prop_count)
        Assert(st.CommittedLen() == 512)

        // An id past the committed size reads the entry it masks to, and never touches an uncommitted page.
        if vm.QuerySupported() {
            Assert(!st.QueryEntryPage(2048).is_committed)
        }
        Assert(st.Get(2048 +% id1).IsValid() && st.Get(2048 +% id1).prototype == 1)
        Assert(st.RefExact(2048 +% id1).IsNone() && !st.RefExact(id1).IsNone())
        if vm.QuerySupported() {
            Assert(!st.QueryEntryPage(2048).is_committed)
        }

        // The slot table grows by doubling as ids pass its committed size.
        var last := id1
        for last < 520 {
            last = st.AllocShape(TestRecord(0)).Must()
        }
        Assert(st.CommittedLen() == 1024)

        // A freed id stops being live at once, but its record stays readable until the epoch; ReleaseRetiredShapes then
        // overwrites its slot with the invalid shape and hands the id out again.
        st.NoteFreshChild(300)
        Assert(st.FreshChildCount(300) == 1)
        Assert(st.FreeShape(300))
        st.NoteFreshChild(300)
        Assert(st.FreshChildCount(300) == 0)
        Assert(st.RefExact(300).IsNone() && st.Get(300).IsValid() && st.Get(300).prototype == 1)
        Assert(!st.FreeShape(300))
        Assert(st.AllocShape(TestRecord(0)).Must() == 521)
        Assert(st.ReleaseRetiredShapes() == 1)
        Assert(!st.Get(300).IsValid() && st.RefExact(300).IsNone() && st.Ref(300).OwnKeys().IsEmpty())
        var reused := TestRecord(0)
        reused.prototype = 7
        Assert(st.AllocShape(reused).Must() == 300)
        Assert(st.FreshChildCount(300) == 0)
        Assert(st.Get(300).prototype == 7 && st.RefExact(300).IsSome() && st.Ref(300).Transitions() == 0)

        // An invalid record is refused.
        var refused := false
        _ = st.AllocShape(InvalidShapeRecord) else { refused = true }
        Assert(refused)
    }
    _ = ts.Teardown(mut res_tbl)
}

test "shape headers match the full record across retirement and id reuse" {
    var table := try ShapeTable.New(4096, 16)
    defer table.Release()
    Assert(SizeOf[ShapeHeader]() == SizeOf[u64]())
    Assert(!table.Ref(InvalidShapeId).Header().IsValid())
    var record := TestRecord(0)
    // Each field has a distinct value, including high bytes of u16s.
    record.instance_type = 0x123
    record.flags = 0x401
    record.inline_cap = 17
    record.internal_words = 9
    record.prop_count = 300
    // Keep the owner segment alive while the tested slot is recycled.
    _ = try table.AllocShape(TestRecord(0))
    id := try table.AllocShape(record)
    source := table.Ref(id)
    header := source.Header()
    full := source.Record()
    Assert(header.IsValid() && header.instance_type == full.instance_type && header.flags == full.flags)
    Assert(header.inline_cap == full.inline_cap && header.internal_words == full.internal_words)
    Assert(header.prop_count == full.prop_count)
    Assert(table.FreeShape(id) && table.Ref(id).Header().prop_count == record.prop_count)
    Assert(table.ReleaseRetiredShapes() == 1 && !table.Ref(id).Header().IsValid())
    Assert(table.AllocShape(TestRecord(0)).Must() == id)
    Assert(table.Ref(id).Header().instance_type == 1 && table.Ref(id).Header().prop_count == 0)
}

test "shape table: each owner allocates from its own segments, reopened when ids come back (VH B2)" {
    var st := try ShapeTable.New(8192, 16)
    defer st.Release()

    c := st.AllocShape(TestRecord(0)).Must()
    a1 := st.AllocShape(TestRecord(1)).Must()
    a2 := st.AllocShape(TestRecord(2)).Must()
    Assert(c == FirstDynamicShapeId && a1 == 1024 && a2 == 2048)
    Assert(st.SegmentOwner(c).Must() == 0 && st.SegmentOwner(a1).Must() == 1 && st.SegmentOwner(a2).Must() == 2)
    Assert(st.SegmentOwner(7000).IsNone())

    // Agent 1 fills its segment and moves to a fresh one, owned by it alone.
    var last := a1
    for i in 1..ShapeSegmentSize {
        _ = i
        last = st.AllocShape(TestRecord(1)).Must()
    }
    Assert(last == 2047)
    next := st.AllocShape(TestRecord(1)).Must()
    Assert(next == 3072 && st.SegmentOwner(next).Must() == 1)

    // An id freed in the full segment returns to agent 1 once released, ahead of the fresh segment's bump.
    Assert(st.FreeShape(1500))
    Assert(st.ReleaseRetiredShapes() == 1)
    Assert(st.AllocShape(TestRecord(1)).Must() == 1500)
    Assert(st.AllocShape(TestRecord(1)).Must() == 3073)
    Assert(st.AllocShape(TestRecord(2)).Must() == 2049)
}

FreeTask(st: &ShapeTable, id: u32, wins: &atomic.Atomic[u32]) {
    if st.FreeShape(id) {
        // acq_rel; pairs with the acquire load after the scope joins
        _ = wins.FetchAdd(1, atomic.AcqRel)
    }
}

FreeCarrier(d_io: Io, st: &ShapeTable, id: u32, wins: &atomic.Atomic[u32]) {
    scope s := d_io.Scope() {
        s.go FreeTask(st, id, wins)
    }
}

test "shape table: of 8 tasks freeing one id at once, one frees it and the id comes back once" (sys: &System) {
    var st := try ShapeTable.New(4096, 16)
    defer st.Release()
    for round in 0..20 {
        _ = round
        id := st.AllocShape(TestRecord(0)).Must()
        wins := atomic.Atomic[u32].New(0)
        scope sh := sys.io.Scope() {
            for t in 0..8 {
                _ = t
                sh.go FreeCarrier(runtime.Dedicated(sys.io), &st, id, &wins)
            }
        }
        // acquire; pairs with the AcqRel FetchAdd in the tasks
        Assert(wins.Load(atomic.Acquire) == 1)
        Assert(st.ReleaseRetiredShapes() == 1)
        Assert(st.AllocShape(TestRecord(0)).Must() == id)
        Assert(st.AllocShape(TestRecord(0)).Must() != id)
    }
}

test "descriptor arrays: one append per tail, copies stay private, scans see only the first n" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try TrustedSpace.New(&a, mut res_tbl, 10, 1_048_576)
    {
        var pool := TrustedPool.New(mut ts, &res_tbl)
        defer pool.Close()
        var store := ClusterTrustedAlloc.New(&pool, UnlimitedTrustedBytes)
        shapes_store := ShapeStore.New(&store)

        Assert(NoDescArray.IsNone() && NoDescArray.Cap() == 0 && NoDescArray.At(0) == 0)
        Assert(NoDescArray.FindNewest(4, 1).IsNone() && !NoDescArray.TryAppend(0, 1))

        d := DescArray.NewCopy(&shapes_store, 4, NoDescArray, 0).Must()
        Assert(d.Cap() == 4 && d.Len() == 0)
        Assert(d.TryAppend(0, 0xA))
        // Two shapes with n == 1 share the array: only the first claims slot 1 (S13).
        Assert(d.TryAppend(1, 0xB))
        Assert(!d.TryAppend(1, 0xC))
        Assert(d.Len() == 2 && d.At(0) == 0xA && d.At(1) == 0xB && d.At(9) == 0)
        Assert(d.FindNewest(2, 0xB).Must() == 0xB && d.FindNewest(1, 0xB).IsNone() && d.FindNewest(99, 0xA).Must() == 0xA)
        // The scan returns the newest descriptor of a key: an attribute change re-enters the key above the old one.
        Assert(d.TryAppend(2, (u64(7) << 32) | 0xA) && d.FindNewest(3, 0xA).Must() == ((u64(7) << 32) | 0xA))

        // The loser copies its first n descriptors and appends in its own array.
        e := DescArray.NewCopy(&shapes_store, 4, d, 1).Must()
        Assert(e.Len() == 1 && e.TryAppend(1, 0xC))
        Assert(e.At(1) == 0xC && d.At(1) == 0xB)
        Assert(!e.TryAppend(4, 0xD))

        // Own-key tables find each key by its hash (S14).
        var big := DescArray.NewCopy(&shapes_store, 16, NoDescArray, 0).Must()
        var hashes: [12]u32 = [0; 12]
        for i in 0..12 {
            k := Trunc[u32](100 + i)
            Assert(big.TryAppend(Trunc[u32](i), u64(k)))
            hashes[i] = Trunc[u32](Mix64(u64(k)))
        }
        t := OwnKeyTable.Build(&shapes_store, big, 12, hashes[0..12]).Must()
        Assert(!t.IsEmpty())
        for i in 0..12 {
            Assert(t.Find(Trunc[u32](100 + i), hashes[i]).Must() == Trunc[u32](i))
        }
        Assert(t.Find(999, Trunc[u32](Mix64(999))).IsNone())
        var short := false
        _ = OwnKeyTable.Build(&shapes_store, big, 12, hashes[0..3]) else { short = true }
        Assert(short)

        _ = store.Release()
    }
    _ = ts.Teardown(mut res_tbl)
}

/// A child of `parent` along `e`, as a transition makes it (S11).
ChildRecord(parent: u32, e: ShapeEdge): ShapeRecord {
    var rec := TestRecord(0)
    rec.parent = parent
    rec.transition_kind = e.kind
    rec.transition_attrs = e.attrs
    rec.transition_key = e.key
    return rec
}

test "edge tables: children that come and go neither grow the table nor rebuild it on every add (S14, S20)" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try TrustedSpace.New(&a, mut res_tbl, 13, 1_048_576)
    defer {
        _ = ts.Teardown(mut res_tbl)
    }
    var pool := TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()
    var store := ClusterTrustedAlloc.New(&pool, UnlimitedTrustedBytes)
    defer {
        _ = store.Release()
    }
    var st := try ShapeTable.New(4096, 16)
    defer st.Release()
    shapes_store := ShapeStore.New(&store)

    // Three children stay, so the hash form holds 3 live edges; then 200 children come and go in turn.
    parent := try st.AllocShape(TestRecord(0))
    Assert(st.ChildCount(parent) == 0)
    var rebuilds: u32 = 0
    for k in 0..203 {
        e := ShapeEdge(kind: 1, attrs: 7, key: Trunc[u64](k))
        child := try st.AllocShape(ChildRecord(parent, e))
        before := st.Ref(parent).Transitions()
        try st.AddTransition(&shapes_store, parent, e, child)
        Assert(st.FindTransition(parent, e).Must() == child)
        // S18's count goes with the edges: inline is one, the promoted table two, then one per live edge, across the
        // rebuilds too.
        want := if k < 3 { Trunc[u32](k) +% 1 } else { u32(4) }
        Assert(st.ChildCount(parent) == want)
        if k >= 3 {
            if st.Ref(parent).Transitions() != before {
                rebuilds = rebuilds +% 1
            }
            Assert(st.RemoveTransition(parent, e, child) && st.FindTransition(parent, e).IsNone())
            Assert(st.ChildCount(parent) == 3)
        }
    }
    // A rebuild leaves a quarter of the slots free, so rebuilds stay a fraction of the adds, and the table stays the
    // size its live edges need, not the size of every edge it ever held.
    Assert(rebuilds > 0 && rebuilds *% 4 <= 200 && EdgeTable(addr: st.Ref(parent).Transitions()).Mask() +% 1 == 16)
    // A remove that finds no edge changes no count.
    Assert(!st.RemoveTransition(parent, ShapeEdge(kind: 1, attrs: 7, key: 999), parent) && st.ChildCount(parent) == 3)
    for k in 0..3 {
        Assert(!st.FindTransition(parent, ShapeEdge(kind: 1, attrs: 7, key: Trunc[u64](k))).IsNone())
    }
}

test "QR-1, S18: a promotion counts only the inline child that is still the parent's, and removing the inline edge counts 0" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try TrustedSpace.New(&a, mut res_tbl, 14, 1_048_576)
    defer {
        _ = ts.Teardown(mut res_tbl)
    }
    var pool := TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()
    var store := ClusterTrustedAlloc.New(&pool, UnlimitedTrustedBytes)
    defer {
        _ = store.Release()
    }
    var st := try ShapeTable.New(4096, 16)
    defer st.Release()
    shapes_store := ShapeStore.New(&store)

    parent := try st.AllocShape(TestRecord(0))
    e1 := ShapeEdge(kind: 1, attrs: 7, key: 1)
    e2 := ShapeEdge(kind: 1, attrs: 7, key: 2)
    c1 := try st.AllocShape(ChildRecord(parent, e1))
    try st.AddTransition(&shapes_store, parent, e1, c1)
    Assert(st.ChildCount(parent) == 1 && !st.HasTransitionTable(parent))
    Assert(st.RemoveTransition(parent, e1, c1) && st.ChildCount(parent) == 0)

    // An inline child freed without its edge, its id then reused elsewhere, is not filed under the parent when a second
    // edge promotes the word to a table (S20), so the table counts the one live child.
    try st.AddTransition(&shapes_store, parent, e1, c1)
    Assert(st.FreeShape(c1) && st.ReleaseRetiredShapes() == 1)
    Assert(st.AllocShape(TestRecord(0)).Must() == c1)
    c2 := try st.AllocShape(ChildRecord(parent, e2))
    try st.AddTransition(&shapes_store, parent, e2, c2)
    Assert(st.HasTransitionTable(parent) && st.ChildCount(parent) == 1 && st.FindTransition(parent, e1).IsNone())

    // The same, but the freed inline id comes back as the very child being added, along another edge of the parent:
    // the promotion files it once, under its new edge only.
    other := try st.AllocShape(TestRecord(0))
    oc := try st.AllocShape(ChildRecord(other, e1))
    try st.AddTransition(&shapes_store, other, e1, oc)
    Assert(st.FreeShape(oc) && st.ReleaseRetiredShapes() == 1)
    Assert(st.AllocShape(ChildRecord(other, e2)).Must() == oc)
    try st.AddTransition(&shapes_store, other, e2, oc)
    Assert(st.ChildCount(other) == 1 && st.FindTransition(other, e2).Must() == oc && st.FindTransition(other, e1).IsNone())

    // A table at half load is rebuilt for its next edge; when the store refuses the new table, nothing is published
    // and the stored count stays.
    for k in 3..6 {
        e := ShapeEdge(kind: 1, attrs: 7, key: Trunc[u64](k))
        try st.AddTransition(&shapes_store, parent, e, try st.AllocShape(ChildRecord(parent, e)))
    }
    Assert(st.ChildCount(parent) == 4)
    store.SetByteCap(store.LiveBytes())
    e6 := ShapeEdge(kind: 1, attrs: 7, key: 6)
    var refused := false
    st.AddTransition(&shapes_store, parent, e6, try st.AllocShape(ChildRecord(parent, e6))) else {
        refused = true
    }
    Assert(refused && st.ChildCount(parent) == 4 && st.FindTransition(parent, e6).IsNone())
}

test "agent shape maps: roots and overlay edges, grown and found" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try TrustedSpace.New(&a, mut res_tbl, 11, 1_048_576)
    {
        var pool := TrustedPool.New(mut ts, &res_tbl)
        defer pool.Close()
        var alloc := AgentTrustedAlloc.New(&pool, 262_144)
        var maps := AgentShapeMaps.New(&alloc, 3)

        Assert(maps.AgentId() == 3 && maps.RootTableAddr() == 0 && maps.FindRoot(1, 2).IsNone())
        for i in 0..100 {
            k := Trunc[u64](i)
            maps.AddRoot(k, k *% 3, Trunc[u32](1000 + i)).Must()
        }
        for i in 0..100 {
            k := Trunc[u64](i)
            Assert(maps.FindRoot(k, k *% 3).Must() == Trunc[u32](1000 + i))
        }
        Assert(maps.FindRoot(5, 16).IsNone() && maps.FindEdge(5, 15).IsNone())
        maps.AddEdge(5, 15, 77).Must()
        Assert(maps.FindEdge(5, 15).Must() == 77 && maps.EdgeTableAddr() != 0)

        maps.Release()
        census := alloc.Release()
        Assert(census.leaked_blocks == 0)
    }
    _ = ts.Teardown(mut res_tbl)
}

test "AtomicPageRun publishes runs without exposing PageRun forging (SX4)" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try TrustedSpace.New(&a, mut res_tbl, 12, 65_536)
    slot := AtomicPageRun.New()
    Assert(slot.IsEmpty() && slot.Tag() == 0)
    r1 := ts.AllocPages(&res_tbl, 1).Must()
    r2 := ts.AllocPages(&res_tbl, 1).Must()
    Assert(slot.CompareExchange(none, r1))
    Assert(!slot.IsEmpty() && slot.Tag() != 0)
    Assert(!slot.CompareExchange(none, r2))
    Assert(slot.CompareExchange(some(r1), r2))
    loaded := slot.Load(&ts).Must()
    Assert(loaded.StartPage() == r2.StartPage() && loaded.Pages() == r2.Pages())
    _ = ts.Teardown(mut res_tbl)
}

test "shape table: records sit inline in one-line slots, and a freed id keeps its record and own-key table until the epoch (Q2)" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try TrustedSpace.New(&a, mut res_tbl, 14, 1_048_576)
    defer {
        _ = ts.Teardown(mut res_tbl)
    }
    var pool := TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()
    var store := ClusterTrustedAlloc.New(&pool, UnlimitedTrustedBytes)
    defer {
        _ = store.Release()
    }
    var st := try ShapeTable.New(4096, 16)
    defer st.Release()
    shapes_store := ShapeStore.New(&store)

    id := try st.AllocShape(TestRecord(0))
    // One masked address per read: neighbouring ids are a line apart, and an id past the committed size masks onto one.
    Assert(st.Ref(id +% 1).slot == st.Ref(id).slot +% ShapeSlotBytes && st.Ref(id +% st.CommittedLen()).slot == st.Ref(id).slot)

    var no_hashes: [1]u32 = [0; 1]
    tbl := OwnKeyTable.Build(&shapes_store, NoDescArray, 0, no_hashes[0..0]).Must()
    // Slots that growth committed and never wrote are free: the invalid shape, not live (the free slot is all zero
    // bytes, TrustedTable.GrowZeroed).
    Assert(st.CommittedLen() == 512 && !st.Get(511).IsValid() && st.RefExact(511).IsNone() && st.Ref(511).OwnKeys().IsEmpty())
    // Only a live id takes an own-key table, once (S14): not the invalid shape, not an unallocated id.
    Assert(!st.Ref(InvalidShapeId).PublishOwnKeys(tbl) && !st.Ref(id +% 1).PublishOwnKeys(tbl))
    Assert(st.Ref(id).PublishOwnKeys(tbl) && !st.Ref(id).PublishOwnKeys(tbl) && st.Ref(id).OwnKeys().addr == tbl.addr)

    // Freed: no longer live, yet a reader still holding the id reads its record and table until the epoch.
    Assert(st.FreeShape(id) && st.RefExact(id).IsNone())
    Assert(st.Get(id).IsValid() && st.Get(id).prototype == 1 && st.Ref(id).OwnKeys().addr == tbl.addr)
    Assert(!st.Ref(id).PublishOwnKeys(tbl))
    // After the epoch the slot is the invalid shape, and the id's next shape starts with no table.
    Assert(st.ReleaseRetiredShapes() == 1 && !st.Get(id).IsValid() && st.Ref(id).OwnKeys().IsEmpty())
    Assert(try st.AllocShape(TestRecord(0)) == id)
    Assert(st.RefExact(id).IsSome() && st.Ref(id).OwnKeys().IsEmpty() && st.Ref(id).PublishOwnKeys(tbl))
}
