// Why: speculation ledgers and code GC state must uphold monotonic bit retention and epoch reclamation.
//
// What: unit tests for ClusterLedger and CodeGcState.
//
// How: checks monotonic bit ORing and out-of-range tag safety on ClusterLedger, and checks that
// retired agent-owned code stays pinned across overlays and active frames until safepoints pass.

test "L6-15 tier: ClusterLedger records monotonic CheckKind bits and never clears bits" (sys: &System) {
    a := sys.arena
    var ledger := ClusterLedger.New(a, sys.heap.Alloc())
    defer ledger.Release()

    Assert(ledger.ReadWord(10, 12) == 0 && ledger.SiteCount() == 0)
    // First failure of CheckKind.Shape (tag 1) sets bit 1 and returns true.
    Assert(ledger.Record(10, 12, 1))
    Assert(ledger.ReadWord(10, 12) == 2 && ledger.SiteCount() == 1)
    // Duplicate bit returns false and preserves existing bits.
    Assert(!ledger.Record(10, 12, 1))
    Assert(ledger.ReadWord(10, 12) == 2)
    // Distinct kind at same site ORs into the ledger word.
    Assert(ledger.Record(10, 12, 3))
    Assert(ledger.ReadWord(10, 12) == (2 | 8))
    // Out-of-range kind tag refuses without panicking (G1).
    Assert(!ledger.Record(10, 12, 32))
}

test "L6-15 tier: CodeGcState keeps agent-owned overlay code live across GC and reclaims on clear or agent exit after epoch" (sys: &System) {
    a := sys.arena
    var gc := CodeGcState.New(a)

    Assert(gc.RegisterAgent(1, 0x1000))
    Assert(gc.RegisterAgent(1, 0x1000))
    Assert(!gc.RegisterAgent(1, 0x9000))
    Assert(gc.RegisterAgent(2, 0x2000))
    Assert(gc.ReserveEntry())

    // Agent 1 installs agent-owned code_index 100 at addr 0xA001 for fn 5; agent 2 installs 101 at 0xA002.
    Assert(gc.RegisterCode(100, 5, 0xA001, 1))
    Assert(gc.RegisterCode(101, 5, 0xA002, 2))
    // Cluster-shared code_index 102 at 0xC000.
    Assert(gc.RegisterCode(102, 6, 0xC000, 0))

    // Both overlays live: nothing retires or collects.
    empty_u32: [0]u32 = []
    empty_u64: [0]u64 = []
    reclaimed0 := try gc.CollectReclaimable(a, [u32(102)][..], [u64(0xA001), 0xA002][..], empty_u32[..])
    Assert(reclaimed0.Len() == 0)

    // Clear agent 1's overlay for fn 5 -> retires code 100, keeps 101 alive.
    Assert(gc.SyncOverlay(1, 5, 0) == 1)
    // Before agent 2 passes a safepoint, code 100 cannot be reclaimed yet (CT8.5 epoch).
    gc.AgentSafepoint(1)
    reclaimed_pre_epoch := try gc.CollectReclaimable(a, [u32(102)][..], [u64(0xA002)][..], empty_u32[..])
    Assert(reclaimed_pre_epoch.Len() == 0)

    // Even after agent 2 passes a safepoint, an active frame reference pins code 100.
    gc.AgentSafepoint(2)
    reclaimed_pinned := try gc.CollectReclaimable(a, [u32(102)][..], [u64(0xA002)][..], [u32(100)][..])
    Assert(reclaimed_pinned.Len() == 0)

    // Once active frame exits, code 100 is reclaimed!
    reclaimed1 := try gc.CollectReclaimable(a, [u32(102)][..], [u64(0xA002)][..], empty_u32[..])
    Assert(reclaimed1.Len() == 1 && reclaimed1[0] == 100)

    // Agent 2 exits cleanly -> retires code 101, and with agent 1 passing a safepoint it is reclaimed!
    Assert(gc.UnregisterAgent(2) == 1)
    gc.AgentSafepoint(1)
    reclaimed2 := try gc.CollectReclaimable(a, [u32(102)][..], empty_u64[..], empty_u32[..])
    Assert(reclaimed2.Len() == 1 && reclaimed2[0] == 101)
}
