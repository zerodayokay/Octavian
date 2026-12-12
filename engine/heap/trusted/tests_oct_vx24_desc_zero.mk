import oct_platform.vm

// EnsureChunkMeta grows the descriptor table without writing entries, so an agent whose first chunk lies
// far up the cage keeps the descriptors below it as untouched pages. A never-written entry must still read exactly as
// FreeBlockDesc, and a block leaving Free from such an entry must start with all its lines free.
test "zero-grown block descriptors read as FreeBlockDesc and leave Free with all lines free" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try TrustedSpace.New(&a, mut res_tbl, 1, 1_048_576)
    defer {
        _ = ts.Teardown(mut res_tbl)
    }
    var pool := TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()
    var bt := try BlockTable.New(4096, 128)
    defer bt.Release(&pool)

    far_chunk: u32 = 9
    try bt.EnsureChunkMeta(&pool, far_chunk)
    Assert(bt.CommittedLen() >= (far_chunk +% 1) *% BlocksPerChunk)

    // A block of a chunk never ensured, and one of the ensured chunk, both never written.
    for blk in [BlocksPerChunk *% 3 +% 5, far_chunk *% BlocksPerChunk +% 7] {
        d := bt.GetDesc(blk)
        Assert(d.state == FreeBlockDesc.state && d.owner == 0 && d.flags == 0 && d.sweep_epoch == 0)
        Assert(d.free_lines == FreeBlockDesc.free_lines && d.live_bytes == 0 && d.pinned_count == 0)
        Assert(bt.LoadState(blk) == BlockStateFree)
    }

    blk := far_chunk *% BlocksPerChunk +% 7
    Assert(bt.TryTransitionState(blk, BlockStateOldPrivate, 7, 0))
    owned := bt.GetDesc(blk)
    Assert(owned.state == BlockStateOldPrivate && owned.owner == 7 && owned.free_lines == FreeBlockDesc.free_lines)

    // A swept block keeps its lowered count; freeing it restores all lines, and so does leaving Free again.
    Assert(bt.SetFreeLines(blk, 3))
    Assert(bt.GetDesc(blk).free_lines == 3)
    Assert(bt.TryTransitionState(blk, BlockStateFree, 0, 0))
    Assert(bt.GetDesc(blk).free_lines == FreeBlockDesc.free_lines)
    Assert(bt.TryTransitionState(blk, BlockStateNursery, 9, 0))
    Assert(bt.GetDesc(blk).free_lines == FreeBlockDesc.free_lines && bt.GetDesc(blk).owner == 9)
}
