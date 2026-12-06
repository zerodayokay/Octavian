// Why: closure unit tests require an isolated single-agent heap with shapes, cells, and instance types initialized.
// What: Checks, Env, WithEnv, Root, Ordinary, Function, WalkWith, and WalksClean.
// How: sets up a cage, trusted space, ShapeSpace, Halo allocators, and closure/cell instance-type tables before invoking the test callback.

import cell
import elements
import oct_base.hash
import oct_heap.barrier
import oct_heap.cage
import oct_heap.cx
import oct_heap.halo
import oct_heap.trusted
import oct_heap.walk
import oct_heap.word
import oct_platform.vm
import shape

const TestSecret: hash.Secret = hash.Secret(k0: 0x0F1E_2D3C_4B5A_6978, k1: 0x8796_A5B4_C3D2_E1F0)

/// What a closure test body works with: the agent's object heap, a shape space, the populated instance-type table
/// (with this module's capture list), and an arena for heap walks.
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
    RegisterClosureTypes(mut types) else {
        return Checks(failed: 1, seen: 1)
    }
    var h := elements.ObjectHeap.New(&c, &tbl, &pool, mut bt, mut chunks, mut old, mut nursery, mut large, mut bctx, mut agent_cx, TestSecret)
    var e := Env(h: mut h, ss: &ss, types: &types, a: &a)
    body(mut e, mut ck)
    return ck
}

/// The root shape of instance type `t` with `words` internal words and `cap` inline slots, prototype `null`.
Root(env: &Env, t: u16, words: u32, cap: u8): ?u32 {
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(t, word.Null, cap, Trunc[u8](words), 0, 0)) else {
        return none
    }
    return some(sid)
}

/// Makes an ordinary object with no slots, or 0 on failure.
Ordinary(env: mut Env): u32 {
    sid := Root(&*env, cell.InstanceOrdinary, 0, 0) else {
        return 0
    }
    rec := env.ss.GetShape(sid)
    o := NewObjectCell(mut *env.h, sid, &rec, elements.KindPackedAny, NoSlots[..]) else {
        return 0
    }
    return o.idx
}

/// Makes a function of type `InstanceFunction` with `captures` and `cap` inline slots, or 0 on failure.
Function(env: mut Env, fn_index: u32, captures: []word.Value, cap: u8): u32 {
    k := Trunc[u32](Cast[u64](captures.Len()))
    sid := Root(&*env, cell.InstanceFunction, FunctionInternalWords(k), cap) else {
        return 0
    }
    rec := env.ss.GetShape(sid)
    return NewFunction(mut *env.h, sid, &rec, fn_index, word.Undefined, captures) else { 0 }
}

/// Runs HV1-lite's walk over the heap with `hooks`.
WalkWith(env: &Env, hooks: &cx.VerifyHooks): ?walk.Report {
    v := walk.HeapView(c: (&*env.h).Cage(), bt: (&*env.h).Blocks(), shapes: env.ss.Table(), types: env.types, open_top: 0, open_block: 0)
    r := walk.Walk(env.a, &v, hooks) else {
        return none
    }
    return some(r)
}

/// True when the walk with no object-side hooks passes over every cell.
WalksClean(env: &Env): bool {
    hooks := cx.NoVerifyHooks
    r := WalkWith(env, &hooks) else {
        return false
    }
    return r.Ok()
}
