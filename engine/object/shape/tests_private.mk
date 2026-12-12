// Why: private field/brand shape transitions, extensibility rules, large own-key lookups, and agent-local private key rooting must obey spec invariants.
// What: tests for private add/find/faults, seal/freeze isolation, nonextensible proposal behavior, own-key table lookup past linear limit, and VisitAgentKeys.
// How: exercises AddPrivate, CheckPrivateAdd, FindPrivate, and VisitAgentKeys across cluster and agent-local shapes.

import cell
import oct_heap.cx
import oct_heap.halo
import oct_heap.trusted
import oct_platform.vm

const PrivX: u32 = 0xF001
const PrivY: u32 = 0xF002
const Brand: u32 = 0xF0B0

/// Collects the keys VisitAgentKeys hands it.
struct KeyLog {
    keys: [16]u32
    n: int
}

impl AgentKeyVisitor for KeyLog {
    Key(mut self, key: u32) {
        if self.n < 16 {
            self.keys[self.n] = key
        }
        self.n += 1
    }
}

/// True when `log` holds `key` exactly once.
KeyLog.HasOnce(&self, key: u32): bool {
    var seen := 0
    for i in 0..self.n {
        if self.keys[i] == key {
            seen += 1
        }
    }
    return seen == 1
}

/// A plain add of private name `name` to `shape_id` by `agent`, flag off; the result's fault is the caller's to check.
AddField(ss: &ShapeSpace, agent: &AgentShapes, shape_id: u32, name: u32): vm.Error!PrivateAdd {
    return try ss.AddPrivate(agent, shape_id, name, KeyHash(name), PrivateKind.Field, false)
}

test "L3-08 PN2 PN3 PN5: a private add is an interned edge, a second add of a name and a read of an absent one are the TypeError" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(&a, mut res_tbl, 11, 2_097_152)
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
    var acx := cx.NewCx()
    acx.agent_id = 1
    var state := try halo.AgentObjectState.New(&alloc, ts_base, 1, 2, mut acx)
    defer state.Release(mut acx)
    var agent := try AgentShapes.New(&alloc, &state, 1)
    defer agent.Release()
    root := try ss.GetOrCreateRootShape(none, MakeRootShapeKey(InstanceOrdinary, 1, 4, 0, 0, 0))

    // PrivateFieldAdd: the child is the agent's, in its overlay only (S11, S12), slot 0, writable and private.
    x := try AddField(&ss, &agent, root, PrivX)
    Assert(x.fault == PrivateFault.None && x.slot == 0 && x.shape != root)
    xr := ss.GetShape(x.shape)
    Assert(xr.owner == 1 && (xr.flags & ShapeFlagHasPrivate) != 0 && xr.transition_kind == EdgeAddPrivate)
    Assert(ss.LookupTransition(some(&agent), root, PrivateEdge(PrivX, PrivateKind.Field), true).Must() == x.shape)
    Assert(ss.Table().FindTransition(root, PrivateEdge(PrivX, PrivateKind.Field)).IsNone())
    Assert(ss.LookupProperty(x.shape, PrivX, KeyHash(PrivX)).Must().attrs == AttrPrivateField)
    // The same add from the same shape is the same child (S2's interning).
    Assert((try AddField(&ss, &agent, root, PrivX)).shape == x.shape)

    // Step 3: adding a name already present is the TypeError, with the shape unchanged and no child made.
    dup := try AddField(&ss, &agent, x.shape, PrivX)
    Assert(dup.fault == PrivateFault.Present && dup.shape == x.shape && ss.ChildCount(x.shape) == 0)
    Assert(ss.CheckPrivateAdd(x.shape, PrivX, KeyHash(PrivX), false) == PrivateFault.Present)

    // PrivateGet / PrivateSet steps 1 and 2: a present name gives its slot, an absent one the TypeError; a name is
    // never inherited and never found on a shape that did not add it (PN5).
    Assert(ss.FindPrivate(x.shape, PrivX, KeyHash(PrivX)).fault == PrivateFault.None)
    Assert(ss.FindPrivate(x.shape, PrivY, KeyHash(PrivY)).fault == PrivateFault.Absent)
    Assert(ss.FindPrivate(root, PrivX, KeyHash(PrivX)).fault == PrivateFault.Absent)

    // A second field takes slot 1 in the agent-local shape's own table.
    y := try AddField(&ss, &agent, x.shape, PrivY)
    Assert(y.fault == PrivateFault.None && y.slot == 1 && ss.FindPrivate(y.shape, PrivY, KeyHash(PrivY)).slot == 1)
    Assert(ss.Table().FindTransition(x.shape, PrivateEdge(PrivY, PrivateKind.Field)).Must() == y.shape)
    Assert(VerifyShapeS13Hook(ss.VerifyCtx(), y.shape) == cx.CheckPassed)

    // PN3: the brand is one more add, not writable; its check is one lookup; a second brand add is the TypeError.
    b := try ss.AddPrivate(&agent, y.shape, Brand, KeyHash(Brand), PrivateKind.Method, false)
    Assert(b.fault == PrivateFault.None && ss.LookupProperty(b.shape, Brand, KeyHash(Brand)).Must().attrs == AttrPrivateBrand)
    Assert(ss.FindPrivate(b.shape, Brand, KeyHash(Brand)).fault == PrivateFault.None)
    Assert(ss.FindPrivate(y.shape, Brand, KeyHash(Brand)).fault == PrivateFault.Absent)
    Assert((try ss.AddPrivate(&agent, b.shape, Brand, KeyHash(Brand), PrivateKind.Method, false)).fault == PrivateFault.Present)

    // A dictionary shape takes no edge: its object adds to its property dictionary (S18).
    dict := try ss.DictionaryShape(none, root)
    var refused := false
    _ = AddField(&ss, &agent, dict, PrivX) else { refused = true }
    Assert(refused)
}

test "L3-08 PN2 PN4: freeze, seal and prevent-extensions skip private fields; with the flag a non-extensible add throws" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(&a, mut res_tbl, 12, 2_097_152)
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
    var acx := cx.NewCx()
    acx.agent_id = 1
    var state := try halo.AgentObjectState.New(&alloc, ts_base, 1, 2, mut acx)
    defer state.Release(mut acx)
    var agent := try AgentShapes.New(&alloc, &state, 1)
    defer agent.Release()
    root := try ss.GetOrCreateRootShape(none, MakeRootShapeKey(InstanceOrdinary, 1, 4, 0, 0, 0))
    named := try ss.AddDataProperty(root, 7, AttrDefaultData)

    // A private field added before freeze stays writable after it; the named property does not (S10, PN2).
    x := try AddField(&ss, &agent, named, PrivX)
    fx := try ss.Transition(some(&agent), x.shape, trusted.ShapeEdge(kind: EdgeFreeze, attrs: 0, key: 0), false)
    Assert(ss.LookupProperty(fx, PrivX, KeyHash(PrivX)).Must().attrs == AttrPrivateField)
    Assert(ss.LookupProperty(fx, 7, KeyHash(7)).Must().attrs == AttrEnumerable)

    // Without the flag, a private field is added to a frozen, sealed or non-extensible object (PN2).
    for kind in [EdgeFreeze, EdgeSeal, EdgePreventExtensions] {
        locked := try ss.Transition(none, named, trusted.ShapeEdge(kind: kind, attrs: 0, key: 0), false)
        added := try AddField(&ss, &agent, locked, PrivX)
        Assert(added.fault == PrivateFault.None && ss.LookupProperty(added.shape, PrivX, KeyHash(PrivX)).Must().attrs == AttrPrivateField)
        Assert((ss.GetShape(added.shape).flags & ShapeFlagExtensible) == 0)
        // With `nonextensible-applies-to-private` on, the same add is the TypeError, and no child is made (PN2).
        ne := try ss.AddPrivate(&agent, locked, PrivY, KeyHash(PrivY), PrivateKind.Field, true)
        Assert(ne.fault == PrivateFault.NotExtensible && ne.shape == locked)
        Assert(ss.LookupTransition(some(&agent), locked, PrivateEdge(PrivY, PrivateKind.Field), true).IsNone())
        Assert(ss.CheckPrivateAdd(locked, PrivY, KeyHash(PrivY), true) == PrivateFault.NotExtensible)
        // A brand is refused as well (PrivateMethodOrAccessorAdd under the proposal).
        Assert((try ss.AddPrivate(&agent, locked, Brand, KeyHash(Brand), PrivateKind.Method, true)).fault == PrivateFault.NotExtensible)
    }
    // The flag changes nothing on an extensible object, where a present name is still Present; on a non-extensible
    // one the proposal's extensible check comes first, so a present name there is NotExtensible.
    Assert((try ss.AddPrivate(&agent, named, PrivY, KeyHash(PrivY), PrivateKind.Field, true)).fault == PrivateFault.None)
    Assert(ss.CheckPrivateAdd(x.shape, PrivX, KeyHash(PrivX), true) == PrivateFault.Present)
    Assert(ss.CheckPrivateAdd(fx, PrivX, KeyHash(PrivX), true) == PrivateFault.NotExtensible)
    Assert(ss.CheckPrivateAdd(fx, PrivX, KeyHash(PrivX), false) == PrivateFault.Present)

    // PN4: a Proxy's shape (exotic-get) takes private fields like an ordinary one.
    proxy := try ss.GetOrCreateRootShape(none, MakeRootShapeKey(cell.InstanceProxy, 0, 0, 2, 0, 0))
    px := try AddField(&ss, &agent, proxy, PrivX)
    Assert(px.fault == PrivateFault.None && ss.IsExoticGet(px.shape) && ss.FindPrivate(px.shape, PrivX, KeyHash(PrivX)).slot == 0)
}

test "L3-08 S14: private names are found past the scan limit, by the scan and through the own-key table" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(&a, mut res_tbl, 13, 2_097_152)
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
    var acx := cx.NewCx()
    acx.agent_id = 1
    var state := try halo.AgentObjectState.New(&alloc, ts_base, 1, 2, mut acx)
    defer state.Release(mut acx)
    var agent := try AgentShapes.New(&alloc, &state, 1)
    defer agent.Release()
    var cur := try ss.GetOrCreateRootShape(none, MakeRootShapeKey(InstanceOrdinary, 1, 4, 0, 0, 0))
    x := try AddField(&ss, &agent, cur, PrivX)
    cur = x.shape
    var hashes: [11]u32 = [0; 11]
    hashes[0] = KeyHash(PrivX)
    for k in 1..11 {
        cur = try ss.Transition(some(&agent), cur, DataEdge(Trunc[u32](100 + k)), false)
        hashes[k] = KeyHash(Trunc[u32](100 + k))
    }
    Assert(ss.FindPrivate(cur, PrivX, KeyHash(PrivX)).slot == 0 && !ss.HasOwnKeyTable(cur))
    Assert(try ss.BuildOwnKeyTable(cur, hashes[0..11]))
    Assert(ss.FindPrivate(cur, PrivX, KeyHash(PrivX)).slot == 0 && ss.FindPrivate(cur, PrivY, KeyHash(PrivY)).fault == PrivateFault.Absent)
    Assert((try AddField(&ss, &agent, cur, PrivX)).fault == PrivateFault.Present)
}

test "L3-08 S12: an agent's shapes hold the keys they added, each visited once, and no other agent's or cluster key" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(&a, mut res_tbl, 14, 2_097_152)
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
    var alloc := trusted.AgentTrustedAlloc.New(&pool, 262_144)
    defer {
        _ = alloc.Release()
    }
    var acx1 := cx.NewCx()
    acx1.agent_id = 1
    var st1 := try halo.AgentObjectState.New(&alloc, ts_base, 1, 2, mut acx1)
    defer st1.Release(mut acx1)
    var ag1 := try AgentShapes.New(&alloc, &st1, 1)
    defer ag1.Release()
    var acx2 := cx.NewCx()
    acx2.agent_id = 2
    var st2 := try halo.AgentObjectState.New(&alloc, ts_base, 3, 4, mut acx2)
    defer st2.Release(mut acx2)
    var ag2 := try AgentShapes.New(&alloc, &st2, 2)
    defer ag2.Release()

    // Cluster keys 7 and 8; agent 1 adds PrivX, then the brand and the named key 9 on its own shapes; agent 2 PrivY.
    root := try ss.GetOrCreateRootShape(none, MakeRootShapeKey(InstanceOrdinary, 1, 4, 0, 0, 0))
    c7 := try ss.AddDataProperty(root, 7, AttrDefaultData)
    _ = try ss.AddDataProperty(c7, 8, AttrDefaultData)
    x := try AddField(&ss, &ag1, c7, PrivX)
    b := try ss.AddPrivate(&ag1, x.shape, Brand, KeyHash(Brand), PrivateKind.Method, false)
    _ = try ss.Transition(some(&ag1), b.shape, DataEdge(9), false)
    // A non-add edge on an agent-local shape names no new key.
    _ = try ss.Transition(some(&ag1), b.shape, trusted.ShapeEdge(kind: EdgeSeal, attrs: 0, key: 0), false)
    _ = try AddField(&ss, &ag2, c7, PrivY)

    var log1 := KeyLog(keys: [0; 16], n: 0)
    ss.VisitAgentKeys[KeyLog](1, mut log1)
    Assert(log1.n == 3 && log1.HasOnce(PrivX) && log1.HasOnce(Brand) && log1.HasOnce(9))
    var log2 := KeyLog(keys: [0; 16], n: 0)
    ss.VisitAgentKeys[KeyLog](2, mut log2)
    Assert(log2.n == 1 && log2.HasOnce(PrivY))
    var none_log := KeyLog(keys: [0; 16], n: 0)
    ss.VisitAgentKeys[KeyLog](3, mut none_log)
    Assert(none_log.n == 0)
}
