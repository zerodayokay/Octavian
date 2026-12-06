// Why: BigInt tests need a self-contained single-agent heap with registered cell types and object verification hooks.
// What: Checks, Env, WithEnv, and WalkWithBigIntCheck test harness helpers.
// How: initializes a cage, trusted space, Halo nursery/old/large allocators, and VerifyHooks combining elements checks with CheckBigIntCell.

import cell
import elements
import oct_base.hash
import oct_heap.barrier
import oct_heap.cage
import oct_heap.cx
import oct_heap.halo
import oct_heap.trusted
import oct_heap.walk
import oct_platform.vm
import shape

const TestSecret: hash.Secret = hash.Secret(k0: 0x6269_6769_6E74_0001, k1: 0x6269_6769_6E74_0002)

/// What a BigInt test body works with: the agent's object heap, the shape table and instance types a heap walk reads
/// (the BigInt row registered), and an arena for scratch and walks.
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

/// True when some check ran and none failed.
Checks.AllHeld(&self): bool {
    return self.failed == 0 && self.seen > 0
}

/// Runs `body` over a fresh one-agent heap with a shape space and the instance types (cell's rows, then this module's);
/// the returned checks are the body's, or one failure when the fixture could not be built.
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
    RegisterTypes(mut types) else {
        return Checks(failed: 1, seen: 1)
    }
    var h := elements.ObjectHeap.New(&c, &tbl, &pool, mut bt, mut chunks, mut old, mut nursery, mut large, mut bctx, mut agent_cx, TestSecret)
    var e := Env(h: mut h, ss: &ss, types: &types, a: &a)
    body(mut e, mut ck)
    return ck
}

/// Object verification hook composing elements checks with BG1's BigInt check,
/// the first failure winning.
TestCheckObject(ctx: uint, idx: u32): u32 {
    code := trusted.VerifyCheckCell(ctx, idx, elements.CheckElementsCell)
    if code != cx.CheckPassed {
        return code
    }
    return trusted.VerifyCheckCell(ctx, idx, CheckBigIntCell)
}

/// Runs HV1-lite's walk over the heap with `check_object` composing BG1's check.
WalkWithBigIntCheck(env: &Env): ?walk.Report {
    // The hooks' context is a VerifyContext over the walked heap, live across the walk.
    vctx := trusted.VerifyContext.New((&*env.h).Cage(), (&*env.h).Blocks(), env.ss.Table())
    hooks := cx.VerifyHooks(ctx: vctx.Ctx(), shape_checksum: none, check_object: some(TestCheckObject), check_shape: none)
    v := walk.HeapView(c: (&*env.h).Cage(), bt: (&*env.h).Blocks(), shapes: env.ss.Table(), types: env.types, open_top: 0, open_block: 0)
    r := walk.Walk(env.a, &v, &hooks) else {
        return none
    }
    return some(r)
}
