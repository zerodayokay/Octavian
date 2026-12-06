// Why: exotic object tests require a single-agent heap initialized with cell, elements, closure, and exotic instance-type tables.
// What: Checks, Env, WithEnv, Shape, and FakeString.
// How: initializes a cage, trusted space, ShapeSpace, Halo allocators, and all lower object instance-type registrations before running the test body.

import cell
import closure
import elements
import oct_base.hash
import oct_heap.barrier
import oct_heap.cage
import oct_heap.cx
import oct_heap.halo
import oct_heap.trusted
import oct_heap.word
import oct_platform.vm
import shape
import string

const TestSecret: hash.Secret = hash.Secret(k0: 0x0F1E_2D3C_4B5A_6978, k1: 0x8796_A5B4_C3D2_E1F0)

/// What a closure test body works with: the agent's object heap, a shape space, the populated instance-type table
/// (with the closure and exotic layouts), and an arena.
view struct Env {
    h: mut elements.ObjectHeap
    ss: &shape.ShapeSpace
    types: &trusted.InstanceTypeTable
    a: &Arena
}

/// Counts the failed checks of a test body (a helper holds no panic site, CS12); its test block asserts none failed.
struct Checks {
    failed: u32
    seen: u32
}

Checks.That(mut self, ok: bool) {
    self.seen = self.seen +% 1
    if !ok {
        self.failed = self.failed +% 1
    }
}

/// Runs `body` over a fresh one-agent cluster heap with a shape space and the instance-type table; the
/// returned checks are the body's, or one failure when the fixture could not be built.
WithEnv(sys: &System, body: fn(env: mut Env, ck: mut Checks): void): Checks {
    var ck := Checks(failed: 0, seen: 0)
    var a := Arena.New(sys.heap) else {
        return Checks(failed: 1, seen: 1)
    }
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0) else {
        return Checks(failed: 1, seen: 1)
    }
    defer c.Release(mut tbl)
    var ts := trusted.TrustedSpace.New(&a, mut tbl, 1, 67_108_864) else {
        return Checks(failed: 1, seen: 1)
    }
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := trusted.BlockTable.NewDefault() else {
        return Checks(failed: 1, seen: 1)
    }
    defer bt.Release(&pool)
    var chunks := halo.ChunkPool.New(&a, &c)
    defer chunks.Close()
    var old := halo.OldAllocator.New(&a, 1, 7)
    defer old.Close()
    var large := halo.LargeAllocator.New(&a, 1, 3)
    defer large.Close()
    // The agent's nursery, unattached: these heaps' objects are old (ObjectHeap.Alloc).
    var nursery := halo.Nursery.New(&a, 1)
    defer nursery.Forget()
    var agent_cx := cx.NewCx()
    var bctx := barrier.BarrierContext.NewWithCaps(&a, &pool, 4, 1024, 1024, mut agent_cx) else {
        return Checks(failed: 1, seen: 1)
    }
    defer bctx.Release()
    var ss_store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ss_store.Release()
    }
    var ss := shape.ShapeSpace.New(&pool, &ss_store, 4096, 64, cx.NoChecksHooks) else {
        return Checks(failed: 1, seen: 1)
    }
    defer {
        _ = ss.Release()
    }
    var types := trusted.InstanceTypeTable.NewDefault() else {
        return Checks(failed: 1, seen: 1)
    }
    defer types.Release()
    cell.PopulateInstanceTypeTable(mut types) else {
        return Checks(failed: 1, seen: 1)
    }
    closure.RegisterClosureTypes(mut types) else {
        return Checks(failed: 1, seen: 1)
    }
    RegisterExoticTypes(mut types) else {
        return Checks(failed: 1, seen: 1)
    }
    var h := elements.ObjectHeap.New(&c, &tbl, &pool, mut bt, mut chunks, mut old, mut nursery, mut large, mut bctx, mut agent_cx, TestSecret)
    var e := Env(h: mut h, ss: &ss, types: &types, a: &a)
    body(mut e, mut ck)
    return ck
}

/// The root shape of instance type `t` with `words` internal words and `cap` inline slots, prototype `null`, and data
/// properties keyed `1001`, `1002`, ... with attributes `attrs`, one per entry.
Shape(env: &Env, t: u16, words: u32, cap: u8, attrs: []u8): ?u32 {
    var sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(t, word.Null, cap, Trunc[u8](words), 0, 0)) else {
        return none
    }
    var key: u32 = 1001
    for a in attrs {
        sid = env.ss.AddDataProperty(sid, key, a) else {
            return none
        }
        key = key +% 1
    }
    return some(sid)
}

/// A flat string cell of `units` UTF-16 units as far as `string.Cells.Units` reads it, its bytes not written.
FakeString(env: mut Env, units: u32): word.Value {
    idx := env.h.Alloc(string.FixedCellBytes, string.FormFlat, 0) else {
        return word.Undefined
    }
    if !env.h.StoreRaw32(idx, string.FixedCellBytes, string.OffUnits, units) || !env.h.StoreRaw32(idx, string.FixedCellBytes, string.OffHash, 0) {
        return word.Undefined
    }
    return word.EncodeStringUnchecked(idx)
}
