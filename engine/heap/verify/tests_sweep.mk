// Why: verifies on-demand Immix line sweeping, hole reuse without overwriting live cells, large-cell freeing, and idle block decommit.
// What: tests for `halo` sweeping across every cell size/line offset and large-cell/idle-block reclamation.
// How: allocates chains of objects and large cells, drops half, runs marking + sweep cycles with zero evacuation budget, and validates with `walk` and `CheckMarked`.

import barrier
import cage
import cx
import halo
import oct_platform.vm
import stack
import trusted
import word

/// The holder objects' size: 255 slots, the last one chaining to the next holder.
const HolderBytes: u64 = 2056
const HolderSlots: int = 254

/// The blocks of the agent that are committed: every block not free, and the free pool's blocks the sweeper freed
/// that are not decommitted yet (OS12's committed size; nursery blocks are none here).
Gc.CommittedBlocks(&self): int {
    var n := 0
    blocks := self.bt.CommittedLen()
    var b: u32 = 0
    for b < blocks {
        if self.bt.LoadState(b) != trusted.BlockStateFree {
            n += 1
        }
        b = b +% 1
    }
    return n + self.cycle.IdleCommittedBlocks()
}

test "L2-06 IM5 and IM6: cells of every size at every line offset, half killed, swept and the holes reused: no live cell overwritten" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(&a, mut tbl, 1, 8_388_608)
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(4096, 128)
    defer bt.Release(&pool)
    var shapes := try trusted.ShapeTable.New(4096, 16)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    kit := try NewKit(&shapes, mut types)
    try RegisterGcTypes(mut types)
    var chunks := halo.ChunkPool.New(&a, &c)
    defer chunks.Close()
    var old := halo.OldAllocator.New(&a, 1, 1)
    defer old.Close()
    var cyc := try halo.OldCycle.New(&a, &pool, 1, 1, trusted.DefaultMarkWorklistEntries)
    defer cyc.Release()
    var lg := halo.LargeAllocator.New(&a, 1, 1)
    defer lg.Close()
    var agent_cx := cx.NewCx()
    agent_cx.agent_id = 1
    var bctx := try barrier.BarrierContext.New(&a, &pool, mut agent_cx)
    defer bctx.Release()
    var ct := try trusted.CodeTable.New(256, 16)
    defer ct.Release()
    var vs := try stack.VmStack.New(65_536, 65_536)
    defer vs.Release()
    var trem := halo.TrustedRemembered.New(&a)
    defer trem.Close()
    var n := halo.Nursery.New(&a, 1)
    defer {
        _ = n.Release(&c, &tbl, mut bt, mut chunks, mut agent_cx, none)
    }
    var src := TestSource(words: [word.Undefined; 12], rewrites: 0)
    holder_shape := kit.ShapeFor(HolderBytes)
    // Only sweeping is under test: cycles use evacuation budget 0.
    cyc.SetEvacBudget(0)
    var g := Gc(a: &a, c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, old: mut old, bctx: mut bctx, agent_cx: mut agent_cx, layouts: halo.Layouts(shapes: &shapes, types: &types), vs: mut vs, ct: &ct, src: mut src, trem: mut trem, n: mut n, cycle: mut cyc, large: mut lg, shapes: &shapes, types: &types, failed: false)

    // Five chained holders, rooted by a handle, keep the odd cells: every size from 16 to 512 bytes at every granule
    // offset of a line, each with its number in slot 0 when it has one (an 8-byte cell is an internal layout, which no
    // object slot may name, V7).
    var holders: [5]u32 = [0; 5]
    for h in 0..5 {
        holders[h] = g.OldObj(HolderBytes, holder_shape)
        if h > 0 {
            g.Put(holders[h - 1], HolderBytes, Cast[u64](HolderSlots), Obj(holders[h]))
        }
    }
    g.src.words[0] = Obj(holders[0])
    var live: [1024]u32 = [0; 1024]
    var live_bytes: [1024]u64 = [0; 1024]
    var kept := 0
    var i := 0
    for sz in 2..65 {
        bytes := Cast[u64](sz) * 8
        for off in 0..32 {
            idx := g.old.AllocAtLineOffset(g.c, g.tbl, g.pool, mut *g.bt, mut *g.chunks, &*g.agent_cx, Cast[u32](off), bytes, kit.ShapeFor(bytes), 0, none) else {
                g.failed = true
                continue
            }
            if bytes >= 24 {
                g.Put(idx, bytes, 0, Num(i))
            }
            if (i & 1) == 1 {
                live[kept] = idx
                live_bytes[kept] = bytes
                g.Put(holders[kept / HolderSlots], HolderBytes, Cast[u64](kept % HolderSlots), Obj(idx))
                kept += 1
            }
            i += 1
        }
    }
    Assert(kept == 1008 && !g.failed)

    // One cycle: the dead half's lines become holes, the line after each marked run stays live (IM5).
    Assert(g.OldCycle() && g.Oracle().Ok() && g.HeapOk())
    st := g.cycle.Stats()
    Assert(st.recycled_blocks > 0 && st.unsized == 0)
    // The holes are reused: cells of every small size fill them, each written whole.
    var landed := 0
    for k in 0..6_000 {
        bytes := Cast[u64](3 + (k % 30)) * 8
        idx := g.OldObj(bytes, kit.ShapeFor(bytes))
        for s in 0..Cast[int]((bytes - 16) / 8) {
            g.Put(idx, bytes, Cast[u64](s), Num(1_000_000))
        }
        for j in 0..1008 {
            if (live[j] >> 12) == (idx >> 12) {
                landed += 1
                break
            }
        }
    }
    Assert(landed > 0)
    // Every live cell is intact: its start bit, its shape and its number.
    var j := 0
    i = 0
    for sz in 2..65 {
        bytes := Cast[u64](sz) * 8
        for _ in 0..32 {
            if (i & 1) == 1 {
                idx := live[j]
                Assert(g.bt.HasStartBit(idx) && g.bt.CellLoadShapeId(g.c, idx, live_bytes[j]) == kit.ShapeFor(bytes))
                if bytes >= 24 {
                    Assert(g.Get(idx, bytes, 0) == Num(i))
                }
                j += 1
            }
            i += 1
        }
    }
    Assert(g.Oracle().Ok() && g.HeapOk() && !g.failed)
}

test "L2-06 OS8 and OS12: unmarked large cells freed; freed blocks decommitted after two idle cycles, the committed size falling" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(&a, mut tbl, 1, 8_388_608)
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(4096, 128)
    defer bt.Release(&pool)
    var shapes := try trusted.ShapeTable.New(4096, 16)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    kit := try NewKit(&shapes, mut types)
    try RegisterGcTypes(mut types)
    var chunks := halo.ChunkPool.New(&a, &c)
    defer chunks.Close()
    var old := halo.OldAllocator.New(&a, 1, 1)
    defer old.Close()
    var cyc := try halo.OldCycle.New(&a, &pool, 1, 1, trusted.DefaultMarkWorklistEntries)
    defer cyc.Release()
    var lg := halo.LargeAllocator.New(&a, 1, 1)
    defer lg.Close()
    var agent_cx := cx.NewCx()
    agent_cx.agent_id = 1
    var bctx := try barrier.BarrierContext.New(&a, &pool, mut agent_cx)
    defer bctx.Release()
    var ct := try trusted.CodeTable.New(256, 16)
    defer ct.Release()
    var vs := try stack.VmStack.New(65_536, 65_536)
    defer vs.Release()
    var trem := halo.TrustedRemembered.New(&a)
    defer trem.Close()
    var n := halo.Nursery.New(&a, 1)
    defer {
        _ = n.Release(&c, &tbl, mut bt, mut chunks, mut agent_cx, none)
    }
    var src := TestSource(words: [word.Undefined; 12], rewrites: 0)
    big_shape := kit.ShapeFor(HolderBytes)
    large_bytes: u64 = 12_288
    // OS12's idle count is under test: its cycles evacuate nothing (a slice's freed blocks join the same list).
    cyc.SetEvacBudget(0)
    var g := Gc(a: &a, c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, old: mut old, bctx: mut bctx, agent_cx: mut agent_cx, layouts: halo.Layouts(shapes: &shapes, types: &types), vs: mut vs, ct: &ct, src: mut src, trem: mut trem, n: mut n, cycle: mut cyc, large: mut lg, shapes: &shapes, types: &types, failed: false)

    // Three large cells, one rooted (OS8); a spike of unrooted old cells, about 1.2 MiB.
    var larges: [3]u32 = [0; 3]
    for k in 0..3 {
        larges[k] = try g.large.AllocLarge(g.c, g.tbl, g.pool, mut *g.bt, mut *g.chunks, &*g.agent_cx, large_bytes, kit.ShapeFor(large_bytes), 0, false, none)
        Assert(Finish(g.c, &*g.bt, larges[k], large_bytes))
    }
    g.src.words[1] = Obj(larges[1])
    keep := g.OldObj(HolderBytes, big_shape)
    g.src.words[0] = Obj(keep)
    for _ in 0..600 {
        _ = g.OldObj(HolderBytes, big_shape)
    }

    // Cycle 1: the unmarked large cells and the spike's blocks are freed; the freed blocks stay committed.
    Assert(g.OldCycle())
    st1 := g.cycle.Stats()
    freed := g.cycle.IdleCommittedBlocks()
    Assert(st1.freed_large == 2 && g.large.LiveCount() == 1 && g.bt.HasStartBit(larges[1]) && !g.bt.HasStartBit(larges[0]))
    Assert(freed >= 30 && Cast[int](st1.freed_blocks) == freed && st1.decommitted_blocks == 0)
    before := g.CommittedBlocks()
    // Cycle 2: idle one cycle, still committed.
    Assert(g.OldCycle() && g.cycle.IdleCommittedBlocks() == freed && g.cycle.Stats().decommitted_blocks == 0)
    Assert(g.CommittedBlocks() == before)
    // Cycle 3: idle two cycles, decommitted: the committed size falls by exactly those blocks (OS12).
    Assert(g.OldCycle())
    Assert(Cast[int](g.cycle.Stats().decommitted_blocks) == freed && g.cycle.IdleCommittedBlocks() == 0)
    Assert(g.CommittedBlocks() == before - freed)
    // A decommitted block is committed again when it is taken: new cells land and keep what is written.
    var again: [64]u32 = [0; 64]
    for k in 0..64 {
        again[k] = g.OldObj(HolderBytes, big_shape)
        g.Put(again[k], HolderBytes, 0, Num(k))
    }
    for k in 0..64 {
        Assert(g.Get(again[k], HolderBytes, 0) == Num(k))
    }
    Assert(g.Oracle().Ok() && g.HeapOk() && !g.failed)
}
