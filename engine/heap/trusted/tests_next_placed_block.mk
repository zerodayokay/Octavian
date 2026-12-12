import oct_platform.vm

// A GC loop over the committed descriptors steps only through the chunks with side metadata in the agent's table or
// the cluster's (BlockTable.NextPlacedBlock), so the descriptor pages of chunks no block was placed in are never read
// and stay untouched. Every block it steps over must read Free, and every block of a chunk with metadata, the
// agent's own or one a sibling published to the cluster, must be visited.
test "NextPlacedBlock visits the chunks with local or cluster side metadata, NextOwnBlock only the agent's own, and both step over the others" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try TrustedSpace.New(&a, mut res_tbl, 1, 8_388_608)
    defer {
        _ = ts.Teardown(mut res_tbl)
    }
    var pool := TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()
    var cm := try ClusterBlockMeta.New(&pool, 4096, 128)
    defer cm.Release()
    var bt_a := try BlockTable.NewWithCluster(4096, 128, &cm)
    defer bt_a.Release(&pool)
    var bt_b := try BlockTable.NewWithCluster(4096, 128, &cm)
    defer bt_b.Release(&pool)

    // Agent A places in chunk 2 and chunk 9; agent B in chunk 5 (published) and chunk 7 (private to B).
    own_lo: u32 = 2
    own_hi: u32 = 9
    pub_chunk: u32 = 5
    b_chunk: u32 = 7
    try bt_a.EnsureChunkMeta(&pool, own_lo)
    try bt_a.EnsureChunkMeta(&pool, own_hi)
    try bt_b.EnsureChunkMeta(&pool, pub_chunk)
    try bt_b.EnsureChunkMeta(&pool, b_chunk)
    a_blk := own_hi *% BlocksPerChunk +% 7
    pub_blk := pub_chunk *% BlocksPerChunk +% 3
    b_blk := b_chunk *% BlocksPerChunk +% 1
    Assert(bt_a.TryTransitionState(a_blk, BlockStateOldPrivate, 1, 0))
    Assert(bt_b.TryTransitionState(pub_blk, BlockStatePublic, 0, 0))
    Assert(bt_b.TryTransitionState(b_blk, BlockStateOldPrivate, 2, 0))

    end := bt_a.CommittedLen()
    Assert(end >= (own_hi +% 1) *% BlocksPerChunk)
    Assert(bt_a.NextPlacedBlock(0, end) == own_lo *% BlocksPerChunk)
    Assert(bt_a.NextPlacedBlock(own_lo *% BlocksPerChunk +% 5, end) == own_lo *% BlocksPerChunk +% 5)
    // The published chunk is found through the cluster's metadata; B's private chunk is stepped over.
    Assert(bt_a.NextPlacedBlock((own_lo +% 1) *% BlocksPerChunk, end) == pub_chunk *% BlocksPerChunk)
    Assert(bt_a.NextPlacedBlock((pub_chunk +% 1) *% BlocksPerChunk, end) == own_hi *% BlocksPerChunk)
    Assert(bt_a.NextPlacedBlock((own_hi +% 1) *% BlocksPerChunk, end) == end)
    Assert(bt_a.NextPlacedBlock(end, end) == end)

    // The loop shape the collector uses visits exactly the three chunks, and sees A's block and the public one.
    var visits: u32 = 0
    var saw_own := false
    var saw_pub := false
    var b: u32 = 0
    for b < end {
        b = bt_a.NextPlacedBlock(b, end)
        if b >= end {
            break
        }
        visits = visits +% 1
        st := bt_a.LoadState(b)
        if st == BlockStateOldPrivate {
            saw_own = b == a_blk
        } else if st == BlockStatePublic {
            saw_pub = b == pub_blk
        }
        b = b +% 1
    }
    Assert(visits == 3 *% BlocksPerChunk && saw_own && saw_pub)

    // NextOwnBlock steps over every chunk A did not place in itself: the published chunk too, which A's own blocks
    // never live in, so its old-generation loops read only A's two chunks.
    Assert(bt_a.NextOwnBlock(0, end) == own_lo *% BlocksPerChunk)
    Assert(bt_a.NextOwnBlock(own_lo *% BlocksPerChunk +% 5, end) == own_lo *% BlocksPerChunk +% 5)
    Assert(bt_a.NextOwnBlock((own_lo +% 1) *% BlocksPerChunk, end) == own_hi *% BlocksPerChunk)
    Assert(bt_a.NextOwnBlock((own_hi +% 1) *% BlocksPerChunk, end) == end)
    Assert(bt_a.NextOwnBlock(end, end) == end)
    // B's own walk finds its published chunk and its private one, in order, and nothing of A's.
    Assert(bt_b.NextOwnBlock(0, end) == pub_chunk *% BlocksPerChunk)
    Assert(bt_b.NextOwnBlock((pub_chunk +% 1) *% BlocksPerChunk, end) == b_chunk *% BlocksPerChunk)
    Assert(bt_b.NextOwnBlock((b_chunk +% 1) *% BlocksPerChunk, end) == end)
    var own_visits: u32 = 0
    var own_saw := false
    var o: u32 = 0
    for o < end {
        o = bt_a.NextOwnBlock(o, end)
        if o >= end {
            break
        }
        own_visits = own_visits +% 1
        own_saw = own_saw || o == a_blk
        o = o +% 1
    }
    Assert(own_visits == 2 *% BlocksPerChunk && own_saw)

    // Every block stepped over reads Free through A's table (B's private block included).
    var s: u32 = 0
    for s < end {
        chunk := s >> 7
        if chunk != own_lo && chunk != own_hi && chunk != pub_chunk {
            Assert(bt_a.LoadState(s) == BlockStateFree)
        }
        s = s +% 1
    }
}
