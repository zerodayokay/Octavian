// Why: nursery blocks promoted in place for pinned cells must be registered in OldAllocator so agent teardown releases them without leaking.
// What: regression test verifying PromotePinned registers promoted blocks once and ReleasePrivate returns them to BlockStateFree.
// How: places two pinned cells in a nursery block, calls PromotePinned, and asserts BlockCount == 1 before and BlockStateFree after ReleasePrivate.

import cage
import oct_platform.vm
import trusted

test "O02 PromotePinned registers promoted nursery block in old.all_blocks so ReleasePrivate frees it" (sys: &System) {
    var tbl := vm.ReservationTable.New(sys.arena)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(sys.arena, mut tbl, 1, 8_388_608)
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(4096, 128)
    defer bt.Release(&pool)
    var chunks := ChunkPool.New(sys.arena, &c)
    defer chunks.Close()

    owner: u32 = 1
    blk := try chunks.AcquireBlock(&c, &tbl, &pool, mut bt, trusted.BlockStateNursery, owner, 0, none)
    idx1 := blk << 12
    idx2 := idx1 +% 4
    Assert(bt.PlaceCellWords(&c, idx1, cage.CellHeaderBytes, 0, InternalLayoutFiller8, 0, 0, false, 0, 0))
    Assert(bt.PlaceCellWords(&c, idx2, cage.CellHeaderBytes, 0, InternalLayoutFiller8, 0, 0, false, 0, 0))

    var old := OldAllocator.New(sys.arena, owner, 1)
    defer old.Close()
    Assert(old.BlockCount() == 0)

    // Two pinned cells in the same nursery block must register the block in old.all_blocks exactly once.
    pinned: [2]u32 = [idx1, idx2]
    Assert(PromotePinned(mut bt, mut old, &c, owner, pinned[..]))
    Assert(bt.LoadState(blk) == trusted.BlockStateOldPrivate)
    Assert(old.BlockCount() == 1)

    // Agent teardown must now see and release the promoted block back to BlockStateFree (zero block leak).
    old.ReleasePrivate(&c, &tbl, mut bt, mut chunks, none)
    Assert(bt.LoadState(blk) == trusted.BlockStateFree)
}
