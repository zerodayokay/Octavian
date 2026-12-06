// Why: Lock-free seqlock OSR slot publication needs unit tests for hash collision isolation, selective clearing, and retired-code filtering.
// What: Test exercising PublishOsrEntryAt, LookupOsrEntryAtLockFree, ClearOsrEntry, and MarkCodeRetired.
// How: Publishes colliding function indices modulo OsrDirectSlots and verifies lock-free lookups never tear or return retired code.

import oct_heap.trusted
import oct_platform.cpu
import oct_platform.vm

// `` unit test for seqlock-protected lock-free OSR slot publication, hash-slot collision isolation,
// selective `ClearOsrEntry`, and `MarkCodeRetired` filtering.
test "O11 [B-3]: seqlock OSR slots isolate collisions, reject retired code, and clear selectively" (sys: &System) {
    var tbl := trusted.CodeTable.New(64, 16).Must()
    defer tbl.Release()
    var blk := trusted.AgentBlock.NewUnpublished().Must()
    defer {
        _ = blk.Free()
    }
    var ag := blk.Split()
    pk := ag.AgentPoke()
    cfg := LiveTierConfig(
        features: cpu.FeatureSet.Baseline,
        cluster_id: 1,
        blinding_seed: 0x1234_5678,
        step_budget: 0,
        spectre_index_mask: false,
    )
    var rt := LiveTierRuntime.New(sys.arena, sys.arena.Alloc(), pk, cfg)
    s := rt.StateMut().Must()

    fn_a := u32(7)
    fn_b := u32(7) + u32(OsrDirectSlots) // Collides with fn_a on `(fn_idx & OsrDirectMask)`.
    code_a := u32(12)
    code_b := u32(13)

    // Empty initially.
    e0 := s.LookupOsrEntryLockFree(fn_a)
    Assert(e0.osr_addr == 0 && e0.code_index == 0)

    // Publish fn_a -> visible with exact (code_index, osr_addr); colliding fn_b sees miss (never torn fn_a addr).
    s.PublishOsrEntry(fn_a, code_a, 0x1000_2000)
    a1 := s.LookupOsrEntryLockFree(fn_a)
    b1 := s.LookupOsrEntryLockFree(fn_b)
    Assert(a1.code_index == code_a && a1.osr_addr == 0x1000_2000)
    Assert(b1.code_index == 0 && b1.osr_addr == 0)

    // Overwrite same slot with colliding fn_b -> fn_b sees exact (code_b, 0x3000_4000); fn_a cleanly misses.
    s.PublishOsrEntry(fn_b, code_b, 0x3000_4000)
    a2 := s.LookupOsrEntryLockFree(fn_a)
    b2 := s.LookupOsrEntryLockFree(fn_b)
    Assert(a2.code_index == 0 && a2.osr_addr == 0)
    Assert(b2.code_index == code_b && b2.osr_addr == 0x3000_4000)

    // Selective ClearOsrEntry(fn_a) must NOT clobber colliding fn_b's live OSR slot.
    s.ClearOsrEntry(fn_a)
    b3 := s.LookupOsrEntryLockFree(fn_b)
    Assert(b3.code_index == code_b && b3.osr_addr == 0x3000_4000)

    // Retiring code_b immediately invalidates LockFree lookup even before ClearOsrEntry.
    s.MarkCodeRetired(code_b)
    b4 := s.LookupOsrEntryLockFree(fn_b)
    Assert(b4.code_index == 0 && b4.osr_addr == 0)

    // Re-publish fn_a with fresh code_a+2 and clear fn_a explicitly.
    s.PublishOsrEntry(fn_a, code_a + 2, 0x5000_6000)
    a3 := s.LookupOsrEntryLockFree(fn_a)
    Assert(a3.code_index == code_a + 2 && a3.osr_addr == 0x5000_6000)
    s.ClearOsrEntry(fn_a)
    a4 := s.LookupOsrEntryLockFree(fn_a)
    Assert(a4.code_index == 0 && a4.osr_addr == 0)

    // Tear down cleanly (avoid needing real realm for empty runtime).
    var r_nil := 0
    _ = r_nil
    LiveTierRuntime(alloc, state, empty_queue: _) := rt
    if box := state {
        FreeEmptyTierState(box.Take(alloc), alloc)
    }
}

test "P3 [B-1]: Glint OSR fallback never returns an address LiveTierEnter would reject" (sys: &System) {
    var tbl := trusted.CodeTable.New(64, 16).Must()
    defer tbl.Release()
    var blk := trusted.AgentBlock.NewUnpublished().Must()
    defer {
        _ = blk.Free()
    }
    var ag := blk.Split()
    pk := ag.AgentPoke()
    cfg := LiveTierConfig(
        features: cpu.FeatureSet.Baseline,
        cluster_id: 1,
        blinding_seed: 0x1234_5678,
        step_budget: 0,
        spectre_index_mask: false,
    )
    var rt := LiveTierRuntime.New(sys.arena, sys.arena.Alloc(), pk, cfg)
    s := rt.StateMut().Must()

    glint_resv := tbl.ReserveCodeObject(trusted.CodeKindGlintFn).Must()
    glint_ci := glint_resv.Index()
    Assert(tbl.PublishReservedCodeObject(glint_resv, 0x2000_1000))
    helios_resv := tbl.ReserveCodeObject(trusted.CodeKindHeliosFn).Must()
    helios_ci := helios_resv.Index()
    Assert(tbl.PublishReservedCodeObject(helios_resv, 0x3000_1000))
    fn_idx := tbl.AllocRayFunction(0, 4).Must()
    Assert(tbl.UpdateFunctionTier(fn_idx, trusted.CodeKindFnGlint, 0x2000_1000, glint_ci))

    glint_osr := u64(0x2000_1040)
    helios_osr := u64(0x3000_1000)
    empty_sm := sys.arena.Slice[u32](0).Must()
    s.glint_fns.Push(LiveGlintFn(
        fn_index: fn_idx,
        code_index: glint_ci,
        range: vm.CodeRange(start: 0x2000_1000, end: 0x2000_1100, code_index: glint_ci, cluster_id: 1),
        osr_entry: glint_osr,
        ic_table: NewAtomicU64Slice(sys.arena, 0),
        smap_words: empty_sm[..],
        stack_bytes: 0,
        retired: false,
        freed: false,
    )).Must()

    // Case 1: Helios OSR occupies the function's OSR slot -> Glint fallback MUST return 0 (never EntInternal).
    s.PublishOsrEntryAt(fn_idx, helios_ci, helios_osr, 42)
    Assert(LiveGlintOsrFallbackAddr(mut *s, &tbl, fn_idx) == 0)

    // Case 2: OSR slot cleared -> Glint fallback republishes Glint OSR and returns glint_osr.
    s.ClearOsrEntry(fn_idx)
    Assert(LiveGlintOsrFallbackAddr(mut *s, &tbl, fn_idx) == glint_osr)
    cur := s.LookupOsrEntryLockFree(fn_idx)
    Assert(cur.code_index == glint_ci && cur.osr_addr == glint_osr)

    // Case 3: Matching Glint OSR already in slot -> returns glint_osr cleanly.
    Assert(LiveGlintOsrFallbackAddr(mut *s, &tbl, fn_idx) == glint_osr)

    // Case 4: CodeTable upgraded to Helios O2 -> Glint fallback MUST return 0 even while glint_fns entry is unretired.
    Assert(tbl.UpdateFunctionTier(fn_idx, trusted.CodeKindFnHeliosO2, 0x3000_1000, helios_ci))
    Assert(LiveGlintOsrFallbackAddr(mut *s, &tbl, fn_idx) == 0)

    // Case 5: Retired Glint code_index -> MUST return 0.
    Assert(tbl.UpdateFunctionTier(fn_idx, trusted.CodeKindFnGlint, 0x2000_1000, glint_ci))
    s.MarkCodeRetired(glint_ci)
    Assert(LiveGlintOsrFallbackAddr(mut *s, &tbl, fn_idx) == 0)

    LiveTierRuntime(alloc, state, empty_queue: _) := rt
    if box := state {
        FreeEmptyTierState(box.Take(alloc), alloc)
    }
}
