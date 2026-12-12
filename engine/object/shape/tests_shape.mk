// Why: shape IDs, checksums, concurrent root interning, shared-tail descriptor claiming, inline-to-hash transitions, slack tracking, and memory accounting must all hold.
// What: tests covering shape ID masking/reuse, S1 checksum verification, 8-task root/tail races, transition table growth, attribute changes, slack settling, and leak census checks.
// How: drives both single-threaded invariant tests and 8-carrier concurrent transition races on ShapeSpace.

import cell
import oct_base.hash
import oct_heap.cx
import oct_heap.halo
import oct_heap.trusted
import oct_platform.vm
import std.atomic
import std.build
import std.runtime

const TestSecret: hash.Secret = hash.Secret(k0: 0x0123_4567_89AB_CDEF, k1: 0xFEDC_BA98_7654_3210)

DataEdge(key: u32): trusted.ShapeEdge {
    return trusted.ShapeEdge(kind: EdgeAddData, attrs: AttrDefaultData, key: u64(key))
}

/// The key hash the tests stand in for an atom's cached hash with (HS1, S14).
KeyHash(key: u32): u32 {
    return hash.MixU32(key, TestSecret)
}

/// S1 recorder for the tests: what publication records must be the checksum the hook recomputes from the table.
RecordAndCheck(ctx: uint, shape_id: u32, sum: u64) {
    // INVARIANT S1: publication records the checksum of the record it published, which the hook recomputes.
    Assert(sum != 0 && sum == ShapeChecksumHook(ctx, shape_id))
}

test "L1-14 shape ids: masked reads, exact ids for changes, frees unlink edges, and reused ids never match old edges" (sys: &System) {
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

    root := try ss.GetOrCreateRootShape(none, MakeRootShapeKey(InstanceOrdinary, 1, 8, 0, 0, 0))
    Assert(root >= trusted.FirstDynamicShapeId && ss.GetShape(root).IsValid())
    // A corrupted id reads the shape it masks to (S2, SX8); a change through it is refused.
    Assert(ss.GetShape(root | 0xFFFF_0000).prototype == 1)
    var refused := false
    _ = ss.AddDataProperty(root | 0xFFFF_0000, 100, AttrDefaultData) else { refused = true }
    Assert(refused)

    // A freed shape leaves its parent's table and takes no change at once; it reads the invalid shape after the epoch
    // stays intact across transition-table growth.
    p1 := try ss.AddDataProperty(root, 5, AttrDefaultData)
    p2 := try ss.AddDataProperty(root, 6, AttrDefaultData)
    c := try ss.AddDataProperty(p1, 10, AttrDefaultData)
    Assert(ss.FreeShape(c))
    Assert(ss.Table().RefExact(c).IsNone() && ss.LookupTransition(none, p1, DataEdge(10), false).IsNone())
    var refused_freed := false
    _ = ss.AddDataProperty(c, 11, AttrDefaultData) else { refused_freed = true }
    Assert(refused_freed && !ss.FreeShape(c))
    Assert(ss.ReleaseRetiredShapes() == 1 && !ss.GetShape(c).IsValid())
    // The id comes back for another parent's child; p1's old edge is gone, so p1 makes a fresh child.
    reused := try ss.AddDataProperty(p2, 10, AttrDefaultData)
    Assert(reused == c && ss.GetShape(reused).parent == p2)
    fresh := try ss.AddDataProperty(p1, 10, AttrDefaultData)
    Assert(fresh != c && ss.GetShape(fresh).parent == p1)

    // Even an edge left behind by a bare table free never matches the id's next owner: the inline check reads the
    // child's parent (F4).
    c2 := try ss.AddDataProperty(fresh, 20, AttrDefaultData)
    Assert(ss.Table().FreeShape(c2))
    Assert(ss.ReleaseRetiredShapes() == 1)
    other := try ss.AddDataProperty(p2, 20, AttrDefaultData)
    Assert(other == c2 && ss.LookupTransition(none, fresh, DataEdge(20), false).IsNone())
    // Promoting `fresh`'s inline edge to a table must not file the reused id under it either.
    c3 := try ss.AddDataProperty(fresh, 21, AttrDefaultData)
    Assert(ss.Table().HasTransitionTable(fresh) && ss.LookupTransition(none, fresh, DataEdge(21), false).Must() == c3)
    Assert(ss.LookupTransition(none, fresh, DataEdge(20), false).IsNone())

    // A child in its parent's hash table leaves it when freed: once its id is reused under another parent with the same
    // edge, the old parent finds nothing and makes a fresh child (S20).
    Assert(ss.Table().HasTransitionTable(root))
    p3 := try ss.AddDataProperty(root, 7, AttrDefaultData)
    Assert(ss.FreeShape(p3) && ss.ReleaseRetiredShapes() == 1)
    elsewhere := try ss.AddDataProperty(p1, 7, AttrDefaultData)
    Assert(elsewhere == p3 && ss.LookupTransition(none, root, DataEdge(7), false).IsNone())
    Assert(try ss.AddDataProperty(root, 7, AttrDefaultData) != p3)

    // A cluster root leaves the root table when freed; the same key then makes a new root.
    Assert(ss.FreeShape(reused) && ss.FreeShape(other) && ss.FreeShape(p2))
    lone := try ss.GetOrCreateRootShape(none, MakeRootShapeKey(InstanceOrdinary, 2, 8, 0, 0, 0))
    Assert(ss.FreeShape(lone))
    Assert(try ss.GetOrCreateRootShape(none, MakeRootShapeKey(InstanceOrdinary, 2, 8, 0, 0, 0)) != lone)
}

test "L1-14 S1: the checksum covers every immutable field, ignores transitions and own keys, and is what publication records" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(&a, mut res_tbl, 2, 1_048_576)
    defer {
        _ = ts.Teardown(mut res_tbl)
    }
    ts_base := ts.Base()
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()
    var probe_store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = probe_store.Release()
    }
    var probe := try ShapeSpace.New(&pool, &probe_store, 4096, 16, cx.NoChecksHooks)
    defer {
        _ = probe.Release()
    }
    // The recorder's context is the space's own verify context, so it can recompute what it is handed.
    var ss_store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ss_store.Release()
    }
    var ss := try ShapeSpace.New(&pool, &ss_store, 4096, 16, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }
    ss.checks = cx.ChecksHooks(ctx: ss.VerifyCtx(), record_shape_checksum: some(RecordAndCheck))

    // Every immutable field changes the checksum.
    base := ss.GetShape(try ss.GetOrCreateRootShape(none, MakeRootShapeKey(InstanceOrdinary, 10, 8, 1, 2, 0)))
    sum := ComputeShapeChecksum(&base)
    var variants: [14]trusted.ShapeRecord = [base; 14]
    variants[0].instance_type = InstanceArray
    variants[1].flags = base.flags | ShapeFlagSealed
    variants[2].inline_cap = 9
    variants[3].internal_words = 2
    variants[4].prop_count = 1
    variants[5].owner = 9
    variants[6].parent = 41
    variants[7].prototype = 11
    variants[8].transition_key = 1
    variants[9].transition_kind = EdgeAddAccessor
    variants[10].transition_attrs = AttrEnumerable
    variants[11].realm_subspace = 3
    variants[12].field_feedback = 7
    variants[13].descriptors = probe.GetShape(try probe.AddDataProperty(try probe.GetOrCreateRootShape(none, MakeRootShapeKey(InstanceOrdinary, 1, 8, 0, 0, 0)), 1, AttrDefaultData)).descriptors
    for f in variants {
        Assert(ComputeShapeChecksum(&f) != sum)
    }

    // Publication records on every path: cluster root, inline child, promoted table, in-place insert, grown table,
    // agent root and overlay child; RecordAndCheck asserts each record.
    root := try ss.GetOrCreateRootShape(none, MakeRootShapeKey(InstanceOrdinary, 20, 8, 0, 0, 0))
    ctx := ss.VerifyCtx()
    sum_root := ShapeChecksumHook(ctx, root)
    for k in 0..12 {
        _ = try ss.AddDataProperty(root, Trunc[u32](200 + k), AttrDefaultData)
    }
    Assert(ss.Table().HasTransitionTable(root))
    // The transitions changed; the checksum did not.
    Assert(ShapeChecksumHook(ctx, root) == sum_root)
    var chain := root
    for k in 0..10 {
        chain = try ss.AddDataProperty(chain, Trunc[u32](300 + k), AttrDefaultData)
    }
    sum_chain := ShapeChecksumHook(ctx, chain)
    var hashes: [10]u32 = [0; 10]
    for k in 0..10 {
        hashes[k] = KeyHash(Trunc[u32](300 + k))
    }
    Assert(try ss.BuildOwnKeyTable(chain, hashes[0..10]))
    Assert(ss.HasOwnKeyTable(chain) && ShapeChecksumHook(ctx, chain) == sum_chain)

    var alloc := trusted.AgentTrustedAlloc.New(&pool, 262_144)
    defer {
        _ = alloc.Release()
    }
    var acx := cx.NewCx()
    acx.agent_id = 1
    var state := try halo.AgentObjectState.New(&alloc, ts_base, 1, 2, mut acx)
    defer state.Release(mut acx)
    var agent := try AgentShapes.New(&alloc, &state, 1)
    defer agent.Release()
    _ = try ss.GetOrCreateRootShape(some(&agent), MakeRootShapeKey(InstanceOrdinary, EncodePrivateProtoForTest(), 8, 0, 0, 1))
    _ = try ss.Transition(some(&agent), root, trusted.ShapeEdge(kind: EdgeAddPrivate, attrs: AttrPrivate | AttrWritable, key: 0xFACE), true)

    // A planted write to an immutable field changes the recomputed checksum, so verification fails.
    if build.Profile != build.ProfileKind.Release {
        Assert(ss.PlantFlagsForTest(root, ShapeFlagFrozen))
        Assert(ShapeChecksumHook(ctx, root) != sum_root)
    }
    Assert(ShapeChecksumHook(ctx, trusted.InvalidShapeId) == 0)
}

/// A private prototype word for the tests' agent-local roots (S12): a cage index, as EncodeObjectProto makes.
EncodePrivateProtoForTest(): u64 {
    return 0xFFFB_0000_0000_0777
}

RootInternTask(ss: &ShapeSpace, key: RootShapeKey, out: &atomic.Atomic[u32], errors: &atomic.Atomic[u32]) {
    sid := ss.GetOrCreateRootShape(none, key) else {
        // acq_rel; pairs with the acquire load after the scope joins
        _ = errors.FetchAdd(1, atomic.AcqRel)
        return
    }
    // release; pairs with the acquire loads after the scope joins
    out.Store(sid, atomic.Release)
}

RootInternCarrier(d_io: Io, ss: &ShapeSpace, key: RootShapeKey, out: &atomic.Atomic[u32], errors: &atomic.Atomic[u32]) {
    scope s := d_io.Scope() {
        s.go RootInternTask(ss, key, out, errors)
    }
}

test "L1-15 S9: 8 tasks creating one root shape at once all get one id" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(&a, mut res_tbl, 3, 4_194_304)
    defer {
        _ = ts.Teardown(mut res_tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()
    var ss_store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ss_store.Release()
    }
    var ss := try ShapeSpace.New(&pool, &ss_store, 4096, 32, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }

    key := MakeRootShapeKey(InstanceOrdinary, 0x42, 8, 1, 0, 0)
    var ids: [8]atomic.Atomic[u32] = [
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
        atomic.Atomic[u32].New(0),
    ]
    errors := atomic.Atomic[u32].New(0)
    scope sh := sys.io.Scope() {
        for t in 0..8 {
            sh.go RootInternCarrier(runtime.Dedicated(sys.io), &ss, key, &ids[t], &errors)
        }
    }
    // acquire; pairs with the AcqRel FetchAdd in the tasks
    Assert(errors.Load(atomic.Acquire) == 0)
    // acquire; pairs with the release stores in the tasks
    w := ids[0].Load(atomic.Acquire)
    Assert(w != trusted.InvalidShapeId)
    for t in 1..8 {
        // acquire; as above
        Assert(ids[t].Load(atomic.Acquire) == w)
    }
    Assert(try ss.GetOrCreateRootShape(none, key) == w)
}

test "L1-15 S13: branches see only their own descriptors, a shared tail is claimed once, and the check finds a plant" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(&a, mut res_tbl, 4, 2_097_152)
    defer {
        _ = ts.Teardown(mut res_tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()
    var ss_store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ss_store.Release()
    }
    var ss := try ShapeSpace.New(&pool, &ss_store, 4096, 32, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }
    ctx := ss.VerifyCtx()

    // Two branches from one shape: the first appends to its parent's array, the second copies (S13).
    root := try ss.GetOrCreateRootShape(none, MakeRootShapeKey(InstanceOrdinary, 1, 8, 0, 0, 0))
    sa := try ss.AddDataProperty(root, 10, AttrDefaultData)
    sb := try ss.AddDataProperty(sa, 20, AttrDefaultData)
    sc := try ss.AddDataProperty(sa, 30, AttrDefaultData)
    Assert(ss.GetShape(sb).descriptors.Token() == ss.GetShape(sa).descriptors.Token())
    Assert(ss.GetShape(sc).descriptors.Token() != ss.GetShape(sa).descriptors.Token())
    Assert(VerifyShapeS13Hook(ctx, sa) == cx.CheckPassed && VerifyShapeS13Hook(ctx, sb) == cx.CheckPassed && VerifyShapeS13Hook(ctx, sc) == cx.CheckPassed)
    Assert(ss.LookupProperty(sb, 20, KeyHash(20)).Must().slot == 1 && ss.LookupProperty(sb, 30, KeyHash(30)).IsNone())
    Assert(ss.LookupProperty(sc, 30, KeyHash(30)).Must().slot == 1 && ss.LookupProperty(sc, 20, KeyHash(20)).IsNone())

    // A shape and its prototype-change child share the array with one n; whichever adds second copies (F3).
    cp := try ss.Transition(none, sa, trusted.ShapeEdge(kind: EdgeChangeProto, attrs: 0, key: 2), false)
    cpc := try ss.AddDataProperty(cp, 40, AttrDefaultData)
    Assert(ss.LookupProperty(sb, 20, KeyHash(20)).Must().slot == 1 && ss.LookupProperty(cpc, 40, KeyHash(40)).Must().slot == 1)
    Assert(VerifyShapeS13Hook(ctx, cpc) == cx.CheckPassed && VerifyShapeS13Hook(ctx, sb) == cx.CheckPassed)

    // A planted descriptor mismatch fails the S13 check.
    if build.Profile != build.ProfileKind.Release {
        Assert(ss.PlantDescriptorForTest(sb, 1, PackDescriptor(999, AttrWritable, 1)))
        Assert(VerifyShapeS13Hook(ctx, sb) == S13Failed)
    }
    Assert(VerifyShapeS13Hook(ctx, trusted.InvalidShapeId) == S13Failed)
}

/// Rounds of the S13 race: each round 8 siblings share one parent's tail and add at once.
const RaceRounds: int = 200

/// One racer: in round r, once the gate opens it, adds key 500 + i to sibling `sibs[r * 8 + i]`.
RaceAddTask(ss: &ShapeSpace, sibs: &[1600]u32, i: int, gate: &atomic.Atomic[u32], done: &atomic.Atomic[u32], errors: &atomic.Atomic[u32]) {
    for r in 0..RaceRounds {
        // acquire; pairs with the release store that opens round r
        for gate.Load(atomic.Acquire) <= Trunc[u32](r) {}
        _ = ss.AddDataProperty(sibs[r * 8 + i], Trunc[u32](500 + i), AttrDefaultData) else {
            // acq_rel; pairs with the acquire load after the scope joins
            _ = errors.FetchAdd(1, atomic.AcqRel)
        }
        // acq_rel; pairs with the acquire load that closes round r
        _ = done.FetchAdd(1, atomic.AcqRel)
    }
}

RaceAddCarrier(d_io: Io, ss: &ShapeSpace, sibs: &[1600]u32, i: int, gate: &atomic.Atomic[u32], done: &atomic.Atomic[u32], errors: &atomic.Atomic[u32]) {
    scope s := d_io.Scope() {
        s.go RaceAddTask(ss, sibs, i, gate, done, errors)
    }
}

test "L1-15 S13: eight shapes sharing one tail add at once, round after round; one claims it, the rest copy (F3)" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(&a, mut res_tbl, 8, 8_388_608)
    defer {
        _ = ts.Teardown(mut res_tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()
    var ss_store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ss_store.Release()
    }
    var ss := try ShapeSpace.New(&pool, &ss_store, 8192, 32, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }
    ctx := ss.VerifyCtx()

    // Each round's parent owns its tail; its 8 prototype-change children share the array with the same n, each under
    // its own stripe, so their adds race on one slot.
    root := try ss.GetOrCreateRootShape(none, MakeRootShapeKey(InstanceOrdinary, 1, 8, 0, 0, 0))
    var sibs: [1600]u32 = [0; 1600]
    for r in 0..RaceRounds {
        p := try ss.AddDataProperty(root, Trunc[u32](1000 + r), AttrDefaultData)
        for i in 0..8 {
            sibs[r * 8 + i] = try ss.Transition(none, p, trusted.ShapeEdge(kind: EdgeChangeProto, attrs: 0, key: Trunc[u64](100 + i)), false)
        }
    }
    gate := atomic.Atomic[u32].New(0)
    done := atomic.Atomic[u32].New(0)
    errors := atomic.Atomic[u32].New(0)
    scope sh := sys.io.Scope() {
        for i in 0..8 {
            sh.go RaceAddCarrier(runtime.Dedicated(sys.io), &ss, &sibs, i, &gate, &done, &errors)
        }
        for r in 0..RaceRounds {
            // release; opens round r to the racers' acquire loads
            gate.Store(Trunc[u32](r + 1), atomic.Release)
            // acquire; pairs with the racers' AcqRel FetchAdd
            for done.Load(atomic.Acquire) < Trunc[u32](8 * (r + 1)) {}
        }
    }
    // acquire; pairs with the AcqRel FetchAdd in the racers
    Assert(errors.Load(atomic.Acquire) == 0)
    for r in 0..RaceRounds {
        for i in 0..8 {
            key := Trunc[u32](500 + i)
            kid := ss.LookupTransition(none, sibs[r * 8 + i], DataEdge(key), false).Must()
            Assert(VerifyShapeS13Hook(ctx, kid) == cx.CheckPassed && ss.LookupProperty(kid, key, KeyHash(key)).Must().slot == 1)
        }
    }
}

test "L1-15 S11 S14 PN2: transitions go inline then hashed, own-key tables find every key, frozen attributes, private fields" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(&a, mut res_tbl, 5, 2_097_152)
    defer {
        _ = ts.Teardown(mut res_tbl)
    }
    ts_base := ts.Base()
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()
    var ss_store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ss_store.Release()
    }
    var ss := try ShapeSpace.New(&pool, &ss_store, 4096, 32, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }
    root := try ss.GetOrCreateRootShape(none, MakeRootShapeKey(InstanceOrdinary, 1, 8, 1, 0, 0))

    // S11: one inline edge, then a hash table that fills in place and grows; every edge stays found, one child per key.
    c0 := try ss.AddDataProperty(root, 5000, AttrDefaultData)
    Assert(!ss.Table().HasTransitionTable(root))
    Assert(ss.LookupTransition(none, root, DataEdge(5000), false).Must() == c0)
    var kids: [40]u32 = [0; 40]
    kids[0] = c0
    for i in 1..40 {
        kids[i] = try ss.AddDataProperty(root, Trunc[u32](5000 + i), AttrDefaultData)
    }
    Assert(ss.Table().HasTransitionTable(root))
    for i in 0..40 {
        Assert(ss.LookupTransition(none, root, DataEdge(Trunc[u32](5000 + i)), false).Must() == kids[i])
        Assert(try ss.AddDataProperty(root, Trunc[u32](5000 + i), AttrDefaultData) == kids[i])
    }
    Assert(ss.LookupTransition(none, root, DataEdge(4999), false).IsNone())
    Assert(ss.LookupTransition(none, root, trusted.ShapeEdge(kind: EdgeAddData, attrs: AttrEnumerable, key: 5000), false).IsNone())

    // S14: up to 8 properties scan; above, the own-key table built from the keys' hashes finds each in O(1).
    var cur := root
    for i in 0..12 {
        attrs := if i == 4 { AttrEnumerable } else { AttrDefaultData }
        cur = try ss.AddDataProperty(cur, Trunc[u32](7000 + i), attrs)
    }
    Assert(VerifyShapeS13Hook(ss.VerifyCtx(), cur) == cx.CheckPassed)
    Assert(ss.LookupProperty(cur, 7004, KeyHash(7004)).Must().attrs == AttrEnumerable)
    var hashes: [12]u32 = [0; 12]
    for i in 0..12 {
        hashes[i] = KeyHash(Trunc[u32](7000 + i))
    }
    var short := false
    _ = ss.BuildOwnKeyTable(cur, hashes[0..4]) else { short = true }
    Assert(short && !ss.HasOwnKeyTable(cur))
    Assert(try ss.BuildOwnKeyTable(cur, hashes[0..12]))
    Assert(!(try ss.BuildOwnKeyTable(cur, hashes[0..12])))
    for i in 0..12 {
        d := ss.LookupProperty(cur, Trunc[u32](7000 + i), hashes[i]).Must()
        Assert(d.slot == Trunc[u32](i) && d.key == Trunc[u32](7000 + i))
        // O7: slots below the inline capacity (8) are inline after the internal word, the rest in the overflow store.
        loc := ResolveSlot(&ss.GetShape(cur), d.slot)
        if i < 8 {
            Assert(loc.is_inline && loc.inline_byte_offset == cell.InlineSlotOffset(1, Trunc[u32](i)))
        } else {
            Assert(!loc.is_inline && loc.overflow_slot_index == Trunc[u32](i - 8))
        }
    }
    Assert(ss.LookupProperty(cur, 99999, KeyHash(99999)).IsNone())
    Assert(ss.DescriptorAt(cur, 11).Must().key == 7011 && ss.DescriptorAt(cur, 12).IsNone())
    // LookupPropertyIn answers as LookupProperty from a record the caller already read, through the table and the scan.
    cur_rec := ss.GetShape(cur)
    Assert(ss.LookupPropertyIn(cur, &cur_rec, 7004, hashes[4]).Must().attrs == AttrEnumerable)
    Assert(ss.LookupPropertyIn(cur, &cur_rec, 7011, hashes[11]).Must().slot == 11)
    Assert(ss.LookupPropertyIn(cur, &cur_rec, 99999, KeyHash(99999)).IsNone())
    c0_rec := ss.GetShape(c0)
    Assert(ss.LookupPropertyIn(c0, &c0_rec, 5000, KeyHash(5000)).Must().slot == 0)

    // S10: freeze is a transition; the frozen shape's data properties read non-writable, non-configurable.
    frozen := try ss.Transition(none, cur, trusted.ShapeEdge(kind: EdgeFreeze, attrs: 0, key: 0), false)
    fr := ss.GetShape(frozen)
    Assert((fr.flags & ShapeFlagFrozen) != 0 && (fr.flags & ShapeFlagExtensible) == 0)
    Assert(ss.LookupProperty(frozen, 7000, hashes[0]).Must().attrs == AttrEnumerable)
    var not_ext := false
    _ = ss.AddDataProperty(frozen, 1, AttrDefaultData) else { not_ext = true }
    Assert(not_ext)

    // PN2: a private field is added to a frozen object and stays writable; its shape is the agent's (S12).
    var alloc := trusted.AgentTrustedAlloc.New(&pool, 262_144)
    defer {
        _ = alloc.Release()
    }
    var acx := cx.NewCx()
    acx.agent_id = 1
    var state := try halo.AgentObjectState.New(&alloc, ts_base, 1, 2, mut acx)
    defer state.Release(mut acx)
    var agent := try AgentShapes.New(&alloc, &state, 1)
    defer agent.Release()
    priv_edge := trusted.ShapeEdge(kind: EdgeAddPrivate, attrs: AttrPrivate | AttrWritable, key: 0xFACE)
    var needs_agent := false
    _ = ss.Transition(none, frozen, priv_edge, true) else { needs_agent = true }
    Assert(needs_agent)
    priv := try ss.Transition(some(&agent), frozen, priv_edge, true)
    Assert(ss.GetShape(priv).owner == 1 && (ss.GetShape(priv).flags & ShapeFlagFrozen) != 0)
    Assert(ss.LookupProperty(priv, 0xFACE, KeyHash(0xFACE)).Must().attrs == (AttrPrivate | AttrWritable))
    Assert(VerifyShapeS13Hook(ss.VerifyCtx(), priv) == cx.CheckPassed)
}

test "L1-15 S10 S11 S13: attribute changes copy and mark watched, the check applies the newest, flag and capacity edges" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(&a, mut res_tbl, 9, 1_048_576)
    defer {
        _ = ts.Teardown(mut res_tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()
    var ss_store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ss_store.Release()
    }
    var ss := try ShapeSpace.New(&pool, &ss_store, 4096, 32, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }
    ctx := ss.VerifyCtx()
    root := try ss.GetOrCreateRootShape(none, MakeRootShapeKey(InstanceOrdinary, 1, 4, 0, 0, 0))
    sa := try ss.AddDataProperty(root, 10, AttrDefaultData)
    sb := try ss.AddAccessorProperty(sa, 11, AttrConfigurable)
    Assert(ss.LookupProperty(sb, 11, KeyHash(11)).Must().attrs == (AttrConfigurable | AttrAccessor))

    // Changing the last property's attributes copies the array, so the parent still reads its own, and a watched
    // attribute marks the child has-watched (VC6).
    ch := try ss.Transition(none, sb, trusted.ShapeEdge(kind: EdgeChangeAttrs, attrs: AttrAccessor | AttrWatched, key: 11), false)
    Assert(ss.GetShape(ch).prop_count == 2 && ss.GetShape(ch).descriptors.Token() != ss.GetShape(sb).descriptors.Token())
    Assert((ss.GetShape(ch).flags & ShapeFlagHasWatched) != 0 && (ss.GetShape(sb).flags & ShapeFlagHasWatched) == 0)
    Assert(ss.LookupProperty(ch, 11, KeyHash(11)).Must().attrs == (AttrAccessor | AttrWatched))
    Assert(ss.LookupProperty(sb, 11, KeyHash(11)).Must().attrs == (AttrConfigurable | AttrAccessor))
    var no_prop := false
    _ = ss.Transition(none, root, trusted.ShapeEdge(kind: EdgeChangeAttrs, attrs: 0, key: 0), false) else { no_prop = true }
    Assert(no_prop)

    // The S13 check gives the add before a change the change's attributes, and a slot alone wrong fails it.
    chc := try ss.AddDataProperty(ch, 12, AttrDefaultData)
    Assert(VerifyShapeS13Hook(ctx, ch) == cx.CheckPassed && VerifyShapeS13Hook(ctx, chc) == cx.CheckPassed)
    if build.Profile != build.ProfileKind.Release {
        Assert(ss.PlantDescriptorForTest(chc, 2, PackDescriptor(12, AttrDefaultData, 7)))
        Assert(VerifyShapeS13Hook(ctx, chc) != cx.CheckPassed)
    }

    // Prevent-extensions and seal clear extensible and share the array; a sealed property reads non-configurable.
    pe := try ss.Transition(none, sa, trusted.ShapeEdge(kind: EdgePreventExtensions, attrs: 0, key: 0), false)
    Assert((ss.GetShape(pe).flags & ShapeFlagExtensible) == 0 && ss.LookupProperty(pe, 10, KeyHash(10)).Must().attrs == AttrDefaultData)
    sealed := try ss.Transition(none, sa, trusted.ShapeEdge(kind: EdgeSeal, attrs: 0, key: 0), false)
    Assert((ss.GetShape(sealed).flags & (ShapeFlagSealed | ShapeFlagExtensible)) == ShapeFlagSealed)
    Assert(ss.LookupProperty(sealed, 10, KeyHash(10)).Must().attrs == (AttrWritable | AttrEnumerable))
    Assert(ss.GetShape(sealed).descriptors.Token() == ss.GetShape(sa).descriptors.Token())

    // A capacity edge changes the inline capacity alone, up to the maximum (S19).
    wide := try ss.Transition(none, sa, trusted.ShapeEdge(kind: EdgeChangeCapacity, attrs: 0, key: 16), false)
    Assert(ss.GetShape(wide).inline_cap == 16 && ss.GetShape(wide).prop_count == 1 && VerifyShapeS13Hook(ctx, wide) == cx.CheckPassed)
    var too_wide := false
    _ = ss.Transition(none, sa, trusted.ShapeEdge(kind: EdgeChangeCapacity, attrs: 0, key: 65), false) else { too_wide = true }
    Assert(too_wide)
}

test "L1-15 S9 S11 S12: agent roots and the overlay live in the agent's tables, named by its object-state record" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(&a, mut res_tbl, 6, 2_097_152)
    defer {
        _ = ts.Teardown(mut res_tbl)
    }
    ts_base := ts.Base()
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()
    var ss_store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ss_store.Release()
    }
    var ss := try ShapeSpace.New(&pool, &ss_store, 4096, 32, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }
    var alloc := trusted.AgentTrustedAlloc.New(&pool, 262_144)
    defer {
        _ = alloc.Release()
    }
    var acx1 := cx.NewCx()
    acx1.agent_id = 1
    var st1 := try halo.AgentObjectState.New(&alloc, ts_base, 1, 2, mut acx1)
    defer st1.Release(mut acx1)
    var ag1 := try AgentShapes.New(&alloc, &st1, 1)
    onerr ag1.Release()
    var acx2 := cx.NewCx()
    acx2.agent_id = 2
    var st2 := try halo.AgentObjectState.New(&alloc, ts_base, 3, 4, mut acx2)
    defer st2.Release(mut acx2)
    {
        var ag2 := try AgentShapes.New(&alloc, &st2, 2)
        defer ag2.Release()

        // An agent-local root (private prototype) is interned in its agent's table and ids from its own segment (VH B2).
        key1 := MakeRootShapeKey(InstanceOrdinary, EncodePrivateProtoForTest(), 8, 0, 0, 1)
        r1 := try ss.GetOrCreateRootShape(some(&ag1), key1)
        Assert(try ss.GetOrCreateRootShape(some(&ag1), key1) == r1)
        Assert(ss.Table().SegmentOwner(r1).Must() == 1 && st1.RootShapeTableAddr() != 0)
        var wrong_agent := false
        _ = ss.GetOrCreateRootShape(some(&ag2), key1) else { wrong_agent = true }
        Assert(wrong_agent)
        r2 := try ss.GetOrCreateRootShape(some(&ag2), MakeRootShapeKey(InstanceOrdinary, EncodePrivateProtoForTest(), 8, 0, 0, 2))
        Assert(r2 != r1 && ss.Table().SegmentOwner(r2).Must() == 2)

        // A private child of a cluster parent is in the agent's overlay only: other agents and the parent's table never
        // see it, and the parent's descriptors are untouched (S11).
        root := try ss.GetOrCreateRootShape(none, MakeRootShapeKey(InstanceOrdinary, 1, 8, 0, 0, 0))
        e := trusted.ShapeEdge(kind: EdgeAddPrivate, attrs: AttrPrivate, key: 0xFACE)
        pc := try ss.Transition(some(&ag1), root, e, true)
        Assert(ss.GetShape(pc).owner == 1 && st1.TransitionOverlayAddr() != 0)
        Assert(ss.LookupTransition(some(&ag1), root, e, true).Must() == pc)
        Assert(ss.LookupTransition(some(&ag2), root, e, true).IsNone() && ss.LookupTransition(none, root, e, true).IsNone())
        Assert(ss.Table().FindTransition(root, e).IsNone() && ss.GetShape(root).descriptors.IsNone())
        Assert(try ss.Transition(some(&ag1), root, e, true) == pc)
        // A private name is a private cell whatever the caller's flag says: the same overlay child, never a duplicate.
        Assert(try ss.Transition(some(&ag1), root, e, false) == pc)
        Assert(ss.LookupTransition(some(&ag1), root, e, false).Must() == pc)
        Assert(!ss.FreeShape(pc))
        pc2 := try ss.Transition(some(&ag2), root, e, true)
        Assert(pc2 != pc && ss.GetShape(pc2).owner == 2)

        // An agent-local parent's children stay in its own table and are its agent's alone (S12).
        pcc := try ss.Transition(some(&ag1), pc, DataEdge(7), false)
        Assert(ss.GetShape(pcc).owner == 1 && ss.Table().FindTransition(pc, DataEdge(7)).Must() == pcc)
        var foreign := false
        _ = ss.Transition(some(&ag2), pc, DataEdge(8), false) else { foreign = true }
        Assert(foreign)
        // AddDataProperty finds an agent-local parent's child, but making one needs the agent.
        Assert(try ss.AddDataProperty(pc, 7, AttrDefaultData) == pcc)
        var needs_owner := false
        _ = ss.AddDataProperty(pc, 9, AttrDefaultData) else { needs_owner = true }
        Assert(needs_owner)

        // A cluster parent's agent-local child by a non-add edge (a private prototype) copies the parent's descriptors, so
        // its own adds never take the cluster parent's tail, and the cluster's next child still appends in place (S11).
        cp := try ss.AddDataProperty(root, 50, AttrDefaultData)
        oc := try ss.Transition(some(&ag1), cp, trusted.ShapeEdge(kind: EdgeChangeProto, attrs: 0, key: EncodePrivateProtoForTest()), true)
        Assert(ss.GetShape(oc).owner == 1 && ss.GetShape(oc).descriptors.Token() != ss.GetShape(cp).descriptors.Token())
        occ := try ss.Transition(some(&ag1), oc, DataEdge(51), false)
        Assert(ss.LookupProperty(occ, 51, KeyHash(51)).Must().slot == 1 && VerifyShapeS13Hook(ss.VerifyCtx(), occ) == cx.CheckPassed)
        cpc := try ss.AddDataProperty(cp, 52, AttrDefaultData)
        Assert(ss.GetShape(cpc).descriptors.Token() == ss.GetShape(cp).descriptors.Token())
    }
    ag1.Release()
    Assert(st1.RootShapeTableAddr() == 0 && st1.TransitionOverlayAddr() == 0)
}

test "L1-17 O8: a constructor adding 3 properties settles at capacity 3, and its later objects are 40 bytes" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(&a, mut res_tbl, 7, 1_048_576)
    defer {
        _ = ts.Teardown(mut res_tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()
    var ss_store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ss_store.Release()
    }
    var ss := try ShapeSpace.New(&pool, &ss_store, 4096, 32, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }

    var st := try SlackTracker.New(&ss, none, MakeRootShapeKey(InstanceOrdinary, 2, 0, 0, 0, 0))
    pre := st.BeginAlloc()
    Assert(!st.IsSettled() && pre.inline_cap == 8 && pre.cell_bytes == 80)
    Assert(ss.GetShape(pre.root_shape).inline_cap == 8)
    for i in 0..7 {
        _ = i
        Assert(st.BeginAlloc().root_shape == pre.root_shape)
        try st.RecordObservation(&ss, none, 3)
    }
    post := st.BeginAlloc()
    Assert(st.IsSettled() && st.FinalInlineCap() == 3 && post.inline_cap == 3 && post.cell_bytes == 40)
    Assert(post.root_shape != pre.root_shape && ss.GetShape(post.root_shape).inline_cap == 3)
    try st.RecordObservation(&ss, none, 50)
    Assert(st.FinalInlineCap() == 3)
}

RootFreeTask(ss: &ShapeSpace, id: u32) {
    _ = ss.FreeShape(id)
}

RootFreeCarrier(d_io: Io, ss: &ShapeSpace, id: u32) {
    scope s := d_io.Scope() {
        s.go RootFreeTask(ss, id)
    }
}

test "F28: racing frees of one cluster root never unlink a newer root of the same key" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(&a, mut res_tbl, 7, 4_194_304)
    defer {
        _ = ts.Teardown(mut res_tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()
    var ss_store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ss_store.Release()
    }
    var ss := try ShapeSpace.New(&pool, &ss_store, 4096, 32, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }

    // Deterministic: a stale free of a root already replaced under its key leaves the newer root interned.
    key := MakeRootShapeKey(InstanceOrdinary, 0x51, 8, 0, 0, 0)
    old := try ss.GetOrCreateRootShape(none, key)
    Assert(ss.FreeShape(old))
    newer := try ss.GetOrCreateRootShape(none, key)
    Assert(newer != old && !ss.FreeShape(old) && try ss.GetOrCreateRootShape(none, key) == newer)
    // A live root carrying the key of another, interned root reaches the root table's compare: its free unlinks
    // nothing and frees nothing, so the interned root stays (a plain Remove would unlink `newer`).
    stray := try ss.Table().AllocShape(RootRecord(&key))
    Assert(!ss.FreeShape(stray) && ss.Table().RefExact(stray).IsSome() && try ss.GetOrCreateRootShape(none, key) == newer)

    // Racing: 4 tasks free a root while 4 intern its key; afterwards every live root the interners got is the interned one.
    for round in 0..16 {
        k := MakeRootShapeKey(InstanceOrdinary, Cast[u64](0x100 + round), 8, 0, 0, 0)
        victim := try ss.GetOrCreateRootShape(none, k)
        var got: [4]atomic.Atomic[u32] = [
            atomic.Atomic[u32].New(0),
            atomic.Atomic[u32].New(0),
            atomic.Atomic[u32].New(0),
            atomic.Atomic[u32].New(0),
        ]
        errors := atomic.Atomic[u32].New(0)
        scope sh := sys.io.Scope() {
            for t in 0..4 {
                sh.go RootFreeCarrier(runtime.Dedicated(sys.io), &ss, victim)
                sh.go RootInternCarrier(runtime.Dedicated(sys.io), &ss, k, &got[t], &errors)
            }
        }
        // acquire; pairs with the AcqRel FetchAdd in the tasks
        Assert(errors.Load(atomic.Acquire) == 0)
        interned := try ss.GetOrCreateRootShape(none, k)
        for t in 0..4 {
            // acquire; pairs with the release store in RootInternTask
            g := got[t].Load(atomic.Acquire)
            Assert(ss.Table().RefExact(g).IsNone() || g == interned)
        }
    }
}

test "QR4 S13 inductive: each shape against its parent; a corrupt ancestor is caught at the ancestor" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(&a, mut res_tbl, 4, 4_194_304)
    defer {
        _ = ts.Teardown(mut res_tbl)
    }
    ts_base := ts.Base()
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()
    var ss_store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ss_store.Release()
    }
    var ss := try ShapeSpace.New(&pool, &ss_store, 8192, 32, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }
    ctx := ss.VerifyCtx()

    // A root (n = 0) and a chain of 2000 adds, each appending to its parent's shared array: every shape passes on its
    // own, against its parent only.
    root := try ss.GetOrCreateRootShape(none, MakeRootShapeKey(InstanceOrdinary, 1, 4, 0, 0, 0))
    Assert(VerifyShapeS13Hook(ctx, root) == cx.CheckPassed)
    var cur := root
    for k in 0..2000 {
        cur = try ss.AddDataProperty(cur, 1000 +% Cast[u32](k), AttrDefaultData)
        Assert(VerifyShapeS13Hook(ctx, cur) == cx.CheckPassed)
    }

    // Edges that keep n (prevent-extensions, prototype) share or copy the parent's array; both pass.
    sa := try ss.AddDataProperty(root, 10, AttrDefaultData)
    sb := try ss.AddDataProperty(sa, 20, AttrDefaultData)
    sc := try ss.AddDataProperty(sa, 30, AttrDefaultData)
    pe := try ss.Transition(none, sb, trusted.ShapeEdge(kind: EdgePreventExtensions, attrs: 0, key: 0), false)
    cp := try ss.Transition(none, sb, trusted.ShapeEdge(kind: EdgeChangeProto, attrs: 0, key: 2), false)
    for id in [sa, sb, sc, pe, cp] {
        Assert(VerifyShapeS13Hook(ctx, id) == cx.CheckPassed)
    }

    // A planted entry in sa's array, which sb shares: sa fails at its own edge, sb (whose own entry is intact) passes,
    // and sc, holding a copy, fails against its corrupt parent; scanning every shape in id order reports sa first.
    Assert(ss.GetShape(sb).descriptors.Token() == ss.GetShape(sa).descriptors.Token())
    Assert(ss.GetShape(sc).descriptors.Token() != ss.GetShape(sa).descriptors.Token())
    if build.Profile != build.ProfileKind.Release {
        good := ss.GetShape(sa).descriptors.At(0)
        Assert(ss.PlantDescriptorForTest(sa, 0, PackDescriptor(999, AttrDefaultData, 0)))
        Assert(VerifyShapeS13Hook(ctx, sa) == S13Failed && VerifyShapeS13Hook(ctx, sb) == cx.CheckPassed)
        Assert(VerifyShapeS13Hook(ctx, sc) == S13Failed)
        var first_bad: u32 = trusted.InvalidShapeId
        for id in [root, sa, sb, sc, pe, cp] {
            if first_bad == trusted.InvalidShapeId && VerifyShapeS13Hook(ctx, id) != cx.CheckPassed {
                first_bad = id
            }
        }
        Assert(first_bad == sa)
        Assert(ss.PlantDescriptorForTest(sa, 0, good) && VerifyShapeS13Hook(ctx, sc) == cx.CheckPassed)

        // A copy whose inherited prefix differs from its parent's fails at the copy, while the parent passes.
        Assert(ss.PlantDescriptorForTest(sc, 0, PackDescriptor(10, AttrWritable, 0)))
        Assert(VerifyShapeS13Hook(ctx, sc) == S13Failed && VerifyShapeS13Hook(ctx, sa) == cx.CheckPassed)
    }

    // A change of attributes copies: its last descriptor keeps the parent's key and slot with the edge's attributes,
    // and the rest is the parent's. A wrong attribute, key or slot there, or a wrong inherited entry, fails it alone.
    ch := try ss.Transition(none, sb, trusted.ShapeEdge(kind: EdgeChangeAttrs, attrs: AttrWritable, key: 20), false)
    Assert(VerifyShapeS13Hook(ctx, ch) == cx.CheckPassed)
    if build.Profile != build.ProfileKind.Release {
        own := ss.GetShape(ch).descriptors.At(1)
        for bad in [PackDescriptor(20, AttrDefaultData, 1), PackDescriptor(21, AttrWritable, 1), PackDescriptor(20, AttrWritable, 2)] {
            Assert(ss.PlantDescriptorForTest(ch, 1, bad))
            Assert(VerifyShapeS13Hook(ctx, ch) == S13Failed && VerifyShapeS13Hook(ctx, sb) == cx.CheckPassed)
        }
        Assert(ss.PlantDescriptorForTest(ch, 1, own) && VerifyShapeS13Hook(ctx, ch) == cx.CheckPassed)
        Assert(ss.PlantDescriptorForTest(ch, 0, PackDescriptor(10, AttrWritable, 0)))
        Assert(VerifyShapeS13Hook(ctx, ch) == S13Failed && VerifyShapeS13Hook(ctx, sb) == cx.CheckPassed)
    }

    // An edge that keeps n copies the array for an agent-local child of a cluster shape (S11): an inherited entry
    // planted in the copy fails the child alone.
    var alloc := trusted.AgentTrustedAlloc.New(&pool, 262_144)
    defer {
        _ = alloc.Release()
    }
    var acx := cx.NewCx()
    acx.agent_id = 1
    var state := try halo.AgentObjectState.New(&alloc, ts_base, 1, 2, mut acx)
    defer state.Release(mut acx)
    var agent := try AgentShapes.New(&alloc, &state, 1)
    defer agent.Release()
    local := try ss.Transition(some(&agent), sb, trusted.ShapeEdge(kind: EdgeChangeProto, attrs: 0, key: 3), true)
    Assert(ss.GetShape(local).owner == 1 && ss.GetShape(local).descriptors.Token() != ss.GetShape(sb).descriptors.Token())
    Assert(VerifyShapeS13Hook(ctx, local) == cx.CheckPassed)
    if build.Profile != build.ProfileKind.Release {
        Assert(ss.PlantDescriptorForTest(local, 1, PackDescriptor(20, AttrWritable, 1)))
        Assert(VerifyShapeS13Hook(ctx, local) == S13Failed && VerifyShapeS13Hook(ctx, sb) == cx.CheckPassed)
    }
}

test "Q15: the shape store is the cluster's allocator, under its cap, and the space reports what it keeps for the census" (sys: &System) {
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

    // A cluster allocator also used by someone else: the census subtracts only what the space retains (AL8).
    var store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    _ = store.AllocBytes(48, 8).Must()
    base_bytes := store.LiveBytes()
    var ss := ShapeSpace.New(&pool, &store, 4096, 16, cx.NoChecksHooks).Must()
    root := ss.GetOrCreateRootShape(none, MakeRootShapeKey(InstanceOrdinary, 1, 8, 0, 0, 0)).Must()
    var cur := root
    for k in 0..40 {
        // Siblings and a long chain: descriptor arrays, a transition table that grows, and an own-key table.
        cur = ss.AddDataProperty(cur, 1000 +% Trunc[u32](k), AttrDefaultData).Must()
        _ = ss.AddDataProperty(root, 2000 +% Trunc[u32](k), AttrDefaultData).Must()
    }
    var hashes: [40]u32 = [0; 40]
    for i in 0..40 {
        hashes[i] = KeyHash(ss.DescriptorAt(cur, Trunc[u32](i)).Must().key)
    }
    Assert(ss.BuildOwnKeyTable(cur, hashes[0..40]).Must())
    live_blocks := store.LiveBlocks()
    live_bytes := store.LiveBytes()
    kept := ss.Release()
    // Everything the space allocated is in the cluster's counts, and nothing else of the space's is.
    Assert(kept.blocks > 0 && kept.blocks == live_blocks -% 1 && kept.bytes == live_bytes -% base_bytes)
    // The other user's block stays live (only the trusted module frees by address, verify-cap V10): the census names
    // it beside the space's, and excluding what the space keeps leaves exactly it.
    census := store.Release()
    Assert(census.leaked_blocks == kept.blocks +% 1 && census.leaked_bytes == kept.bytes +% base_bytes)
    clean := census.Excluding(kept)
    Assert(clean.leaked_blocks == 1 && clean.leaked_bytes == base_bytes)

    // Under a small cap, a space's growth fails cleanly with OutOfMemory and never allocates past it (ML3).
    var tight := trusted.ClusterTrustedAlloc.New(&pool, 256)
    var small := ShapeSpace.New(&pool, &tight, 4096, 16, cx.NoChecksHooks).Must()
    var failed := false
    var at := small.GetOrCreateRootShape(none, MakeRootShapeKey(InstanceOrdinary, 1, 8, 0, 0, 0)).Must()
    for k in 0..64 {
        at = small.AddDataProperty(at, 3000 +% Trunc[u32](k), AttrDefaultData) else {
            failed = true
            break
        }
    }
    Assert(failed && tight.LiveBytes() <= 256)
    tight_kept := small.Release()
    Assert(tight.Release().Excluding(tight_kept).leaked_blocks == 0)
}

test "Q2-T: shape records copy in and out a word at a time, and a lookup reads only its two words" (sys: &System) {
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
    var store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = store.Release()
    }
    var ss := try ShapeSpace.New(&pool, &store, 4096, 16, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }
    // The record is whole words, so the copy covers every field (01 3.1).
    Assert(SizeOf[trusted.ShapeRecord]() == 48)

    root := try ss.GetOrCreateRootShape(none, MakeRootShapeKey(InstanceOrdinary, 0x1234_5678, 8, 0, 0, 0))
    s1 := try ss.AddDataProperty(root, 77, AttrDefaultData)
    s2 := try ss.AddDataProperty(s1, 78, AttrDefaultData)
    rec := ss.GetShape(s2)
    Assert(rec.parent == s1 && rec.prop_count == 2 && rec.prototype == 0x1234_5678 && rec.inline_cap == 8)
    Assert(rec.transition_key == 78 && rec.instance_type == InstanceOrdinary && rec.descriptors.Cap() >= 2)
    // The two-word view a lookup reads agrees with the whole record, field by field.
    v := ss.Table().Ref(s2).LookupView()
    Assert(v.flags == rec.flags && v.prop_count == rec.prop_count && v.descriptors.Token() == rec.descriptors.Token())
    Assert(ss.LookupProperty(s2, 78, KeyHash(78)).Must().slot == 1)
    // A planted flags word is seen by both the record and the lookup view (the plant goes through the same copy).
    if build.Profile != build.ProfileKind.Release {
        Assert(ss.PlantFlagsForTest(s2, 0xBEEF))
        Assert(ss.GetShape(s2).flags == 0xBEEF && ss.Table().Ref(s2).LookupView().flags == 0xBEEF)
        Assert(ss.GetShape(s2).prop_count == 2 && ss.GetShape(s2).parent == s1)
    }
}
