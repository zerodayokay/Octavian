// Why: prepared first-Helios code publication must enforce strict prefix ordering, snapshot identity, cluster ownership, and guarded retirement.
// What: unit tests verifying PrepareFreshHelios validation errors, cancel/publish transitions, InstalledHeliosGuard exclusivity, and FirstHeliosRetirement.
// How: sets up CodeSpaceGuard and CodeMapSnapshot fixtures with valid and invalid write prefixes and verifies every error and retirement state transition.

import oct_platform.vm
import std.proc

TestHeliosCodePrepareRefuses(ct: &CodeTable, g: mut vm.CodeSpaceGuard, snap: &vm.CodeMapSnapshot,
    reservations: &[3]&PreparedCodeObjectReservation, writes: &[3]vm.FreshCodeWrite, function: u32,
    image: ImageRef, cluster_id: u32): bool {
    w := ct.LockFirstHelios()
    defer w.Unlock()
    rel := w.PrepareFreshHelios(g, snap, reservations, writes, function, image, cluster_id) else err {
        return match err {
            vm.RangeError { true }
            _ { false }
        }
    }
    rel.Cancel()
    return false
}

TestHeliosRangeOrder(a: &vm.CodeRange, b: &vm.CodeRange): bool {
    return a.start < b.start
}

TestHeliosCancel(ct: &CodeTable, g: mut vm.CodeSpaceGuard, snap: &vm.CodeMapSnapshot,
    reservations: &[3]&PreparedCodeObjectReservation, writes: &[3]vm.FreshCodeWrite, function: u32,
    image: ImageRef, cluster_id: u32): vm.CodeSpaceError!void {
    w := ct.LockFirstHelios()
    defer w.Unlock()
    rel := try w.PrepareFreshHelios(g, snap, reservations, writes, function, image, cluster_id)
    rel.Cancel()
}

TestHeliosPublish(ct: &CodeTable, g: mut vm.CodeSpaceGuard, snap: &vm.CodeMapSnapshot,
    reservations: &[3]&PreparedCodeObjectReservation, writes: &[3]vm.FreshCodeWrite, function: u32,
    image: ImageRef, cluster_id: u32): vm.CodeSpaceError!FirstHeliosCode {
    w := ct.LockFirstHelios()
    defer w.Unlock()
    rel := try w.PrepareFreshHelios(g, snap, reservations, writes, function, image, cluster_id)
    return rel.Finish()
}

TestHeliosLockRefuses(published: &FirstHeliosCode, ct: &CodeTable): bool {
    if guard := published.LockInstalled(ct) {
        guard.Unlock()
        return false
    }
    return true
}

TestHeliosRetireRefuses(published: &FirstHeliosCode, ct: &CodeTable): bool {
    if ret := published.BeginRetirement(ct) {
        ret.Finish()
        return false
    }
    return true
}

test "L-505 PrepareFreshHelios enforces strict prefix, identity, ownership and ordered retirement" (sys: &System) {
    mode := "l505-trusted-first-helios-code"
    if sys.args.Len() != 3 || sys.args[2] != mode {
        Assert(sys.args.Len() >= 2)
        out := try proc.Run(sys.arena, sys.io, [sys.args[0], sys.args[1], mode][..], b"", 1 << 20)
        if out.code != 0 {
            err_msg := str.From(out.stderr) else { "" }
            sys.Print("child exit {code}: {err_msg}\n", (code: out.code, err_msg)) else {}
        }
        Assert(out.code == 0)
        return
    }
    a := sys.arena
    var res := vm.ReservationTable.New(a)
    defer res.Close()
    var space := try TrustedSpace.New(a, mut res, 41, 1024 * 1024)
    var pool := TrustedPool.New(mut space, &res)
    var alloc := ClusterTrustedAlloc.New(&pool, UnlimitedTrustedBytes)
    (table, cap) := CodeTable.NewPreparedWithVerifyCap(32, 16).Must()
    var ct := table
    (table: other_table, cap: other_cap) := CodeTable.NewPreparedWithVerifyCap(32, 16).Must()
    var other := other_table
    var legacy := CodeTable.New(16, 4).Must()

    fn_idx := ct.AllocLumenFunction(&alloc, b"\x10\x11", 2, 7).Must()
    unverified_idx := ct.AllocLumenFunction(&alloc, b"\x12", 1, 3).Must()
    native_idx := ct.AllocNativeFunction().Must()
    other_fn := other.AllocLumenFunction(&alloc, b"\x10\x11", 2, 7).Must()
    img := cap.Image(ct.States(), fn_idx).Must().Ref()
    other_img := other_cap.Image(other.States(), other_fn).Must().Ref()
    Assert(cap.SetVerified(ct.States(), fn_idx, img))
    Assert(other_cap.SetVerified(other.States(), other_fn, other_img))

    ray_slot := ct.ReservePreparedCodeObject(CodeKindSharedStubs).Must()
    entry_slot := ct.ReservePreparedCodeObject(CodeKindEntryStub).Must()
    helios_slot := ct.ReservePreparedCodeObject(CodeKindHeliosFn).Must()
    foreign_helios := other.ReservePreparedCodeObject(CodeKindHeliosFn).Must()
    canceled_slot := ct.ReservePreparedCodeObject(CodeKindHeliosFn).Must()
    Assert(ct.CancelPreparedCodeObjectReservation(&canceled_slot))

    page := Cast[int](vm.PageBytes)
    var buf: [4096]u8 = [0xCC; 4096]
    foreign_cs := vm.CodeSpace.NewFresh(1).Must()
    var fg := foreign_cs.Lock()
    fchunk := fg.NewChunk().Must().chunk
    fw2 := fg.WriteFreshCode(fchunk, 2 * page, buf[..], 96, 160).Must()
    fg.Unlock()
    foreign_cs.Release()

    cs := vm.CodeSpace.NewFresh(1).Must()
    var g := cs.Lock()
    chunk := g.NewChunk().Must().chunk
    w0 := g.WriteFreshCode(chunk, 0, buf[..], 96, 128).Must()
    w1 := g.WriteFreshCode(chunk, page, buf[..], 96, 64).Must()
    // Helios write seals 160 bytes (96 instructions + 64 padding/blinded pool).
    w2 := g.WriteFreshCode(chunk, 2 * page, buf[..], 96, 160).Must()

    (chunk: _, start: s0, end: e0) := w0.Extent()
    (chunk: _, start: s1, end: e1) := w1.Extent()
    (chunk: _, start: s2, end: e2) := w2.Extent()
    helios_instr_end := s2 + 96
    Assert(helios_instr_end > s2 && helios_instr_end < e2)

    good_ranges := [
        vm.CodeRange(start: s0, end: e0, code_index: ray_slot.Index(), cluster_id: 41),
        vm.CodeRange(start: s1, end: e1, code_index: entry_slot.Index(), cluster_id: 41),
        vm.CodeRange(start: s2, end: helios_instr_end, code_index: helios_slot.Index(), cluster_id: 41),
    ]
    good_snap := vm.CodeMapSnapshot.Of(good_ranges[..]).Must()
    good_res := [&ray_slot, &entry_slot, &helios_slot]
    writes := [w0, w1, w2]

    // Non-prepared table, short snapshot, wrong reservation kinds, unverified/native/wrong-image.
    Assert(TestHeliosCodePrepareRefuses(&legacy, mut g, &good_snap, &good_res, &writes, fn_idx, img, 41))
    short_snap := vm.CodeMapSnapshot.Of(good_ranges[..2]).Must()
    Assert(TestHeliosCodePrepareRefuses(&ct, mut g, &short_snap, &good_res, &writes, fn_idx, img, 41))
    wrong_k0 := [&entry_slot, &entry_slot, &helios_slot]
    wrong_k1 := [&ray_slot, &ray_slot, &helios_slot]
    glint_slot := ct.ReservePreparedCodeObject(CodeKindGlintFn).Must()
    wrong_k2 := [&ray_slot, &entry_slot, &glint_slot]
    Assert(TestHeliosCodePrepareRefuses(&ct, mut g, &good_snap, &wrong_k0, &writes, fn_idx, img, 41))
    Assert(TestHeliosCodePrepareRefuses(&ct, mut g, &good_snap, &wrong_k1, &writes, fn_idx, img, 41))
    Assert(TestHeliosCodePrepareRefuses(&ct, mut g, &good_snap, &wrong_k2, &writes, fn_idx, img, 41))
    Assert(ct.CancelPreparedCodeObjectReservation(&glint_slot))
    Assert(TestHeliosCodePrepareRefuses(&ct, mut g, &good_snap, &good_res, &writes, unverified_idx, img, 41))
    Assert(TestHeliosCodePrepareRefuses(&ct, mut g, &good_snap, &good_res, &writes, native_idx, img, 41))
    Assert(TestHeliosCodePrepareRefuses(&ct, mut g, &good_snap, &good_res, &writes, fn_idx, other_img, 41))

    // Foreign or canceled slot, foreign FreshCodeWrite, wrong cluster_id.
    Assert(TestHeliosCodePrepareRefuses(&ct, mut g, &good_snap, &[&ray_slot, &entry_slot, &foreign_helios], &writes, fn_idx, img, 41))
    Assert(TestHeliosCodePrepareRefuses(&ct, mut g, &good_snap, &[&ray_slot, &entry_slot, &canceled_slot], &writes, fn_idx, img, 41))
    Assert(TestHeliosCodePrepareRefuses(&ct, mut g, &good_snap, &good_res, &[w0, w1, fw2], fn_idx, img, 41))
    Assert(TestHeliosCodePrepareRefuses(&ct, mut g, &good_snap, &good_res, &writes, fn_idx, img, 42))

    // Exact match (mapped.end == write_end) or overshoot (mapped.end > write_end) for Helios must be rejected!
    full_end_ranges := [
        good_ranges[0],
        good_ranges[1],
        vm.CodeRange(start: s2, end: e2, code_index: helios_slot.Index(), cluster_id: 41),
    ]
    full_end_snap := vm.CodeMapSnapshot.Of(full_end_ranges[..]).Must()
    Assert(TestHeliosCodePrepareRefuses(&ct, mut g, &full_end_snap, &good_res, &writes, fn_idx, img, 41))
    over_end_ranges := [
        good_ranges[0],
        good_ranges[1],
        vm.CodeRange(start: s2, end: e2 + 8, code_index: helios_slot.Index(), cluster_id: 41),
    ]
    over_end_snap := vm.CodeMapSnapshot.Of(over_end_ranges[..]).Must()
    Assert(TestHeliosCodePrepareRefuses(&ct, mut g, &over_end_snap, &good_res, &writes, fn_idx, img, 41))
    // Non-matching start for Helios (or non-matching end for entry) must be rejected.
    shifted_start_ranges := [
        good_ranges[0],
        good_ranges[1],
        vm.CodeRange(start: s2 + 1, end: helios_instr_end, code_index: helios_slot.Index(), cluster_id: 41),
    ]
    shifted_start_snap := vm.CodeMapSnapshot.Of(shifted_start_ranges[..]).Must()
    Assert(TestHeliosCodePrepareRefuses(&ct, mut g, &shifted_start_snap, &good_res, &writes, fn_idx, img, 41))
    short_entry_ranges := [
        good_ranges[0],
        vm.CodeRange(start: s1, end: e1 - 1, code_index: entry_slot.Index(), cluster_id: 41),
        good_ranges[2],
    ]
    short_entry_snap := vm.CodeMapSnapshot.Of(short_entry_ranges[..]).Must()
    Assert(TestHeliosCodePrepareRefuses(&ct, mut g, &short_entry_snap, &good_res, &writes, fn_idx, img, 41))
    // Sealed pool/padding tail [mapped.end, end) must not overlap any range in snap.
    pool_overlap_ranges := [
        good_ranges[0],
        good_ranges[1],
        good_ranges[2],
        vm.CodeRange(start: helios_instr_end, end: helios_instr_end + 16, code_index: 99, cluster_id: 41),
    ]
    pool_overlap_snap := vm.CodeMapSnapshot.Of(pool_overlap_ranges[..]).Must()
    Assert(TestHeliosCodePrepareRefuses(&ct, mut g, &pool_overlap_snap, &good_res, &writes, fn_idx, img, 41))
    tail_overlap_ranges := [
        good_ranges[0],
        good_ranges[1],
        good_ranges[2],
        vm.CodeRange(start: e2 - 1, end: e2 + 16, code_index: 99, cluster_id: 41),
    ]
    tail_overlap_snap := vm.CodeMapSnapshot.Of(tail_overlap_ranges[..]).Must()
    Assert(TestHeliosCodePrepareRefuses(&ct, mut g, &tail_overlap_snap, &good_res, &writes, fn_idx, img, 41))

    // Cancel path leaves table, selectors, and map completely untouched.
    TestHeliosCancel(&ct, mut g, &good_snap, &good_res, &writes, fn_idx, img, 41).Must()
    Assert(ct.GetFunction(fn_idx).Must().Kind() == CodeKindRay)
    Assert(ct.GetCodeObject(ray_slot.Index()).IsNone() && ct.GetCodeObject(entry_slot.Index()).IsNone() &&
        ct.GetCodeObject(helios_slot.Index()).IsNone())
    Assert(vm.CodeMapLookup(s0).IsNone() && vm.CodeMapLookup(s1).IsNone() && vm.CodeMapLookup(s2).IsNone())

    // Finish path publishes all 3 objects, map, and O1 selector.
    published := TestHeliosPublish(&ct, mut g, &good_snap, &good_res, &writes, fn_idx, img, 41).Must()
    g.Unlock()

    Assert(published.Matches(&ct))
    Assert(!published.Matches(&other) && !published.Matches(&legacy))
    fn_entry := ct.GetFunction(fn_idx).Must()
    Assert(fn_entry.Kind() == CodeKindFnHeliosO1 && fn_entry.CodeIndex() == helios_slot.Index() &&
        fn_entry.EntryAddr() == s2 && fn_entry.Arity() == 2 && fn_entry.Regs() == 7)
    Assert(ct.GetCodeObject(ray_slot.Index()).Must().Kind() == CodeKindSharedStubs &&
        ct.GetCodeObject(ray_slot.Index()).Must().EntryAddr() == s0)
    Assert(ct.GetCodeObject(entry_slot.Index()).Must().Kind() == CodeKindEntryStub &&
        ct.GetCodeObject(entry_slot.Index()).Must().EntryAddr() == s1)
    Assert(ct.GetCodeObject(helios_slot.Index()).Must().Kind() == CodeKindHeliosFn &&
        ct.GetCodeObject(helios_slot.Index()).Must().EntryAddr() == s2)
    Assert(vm.CodeMapLookup(s2).Must().end == helios_instr_end)
    Assert(vm.CodeMapLookup(helios_instr_end).IsNone())

    // LockInstalled succeeds on ct and rejects other/legacy.
    Assert(TestHeliosLockRefuses(&published, &other) && TestHeliosLockRefuses(&published, &legacy))
    guard := published.LockInstalled(&ct).Must()
    Assert(guard.Index() == helios_slot.Index() && published.AdmitsGuard(&guard))
    guard.Unlock()

    // BeginRetirement rejects wrong table, succeeds on ct, restores Ray selector, and Finish clears all 3 objects.
    Assert(TestHeliosRetireRefuses(&published, &other) && TestHeliosRetireRefuses(&published, &legacy))
    ret := published.BeginRetirement(&ct).Must()
    Assert(ret.HeliosIndex() == helios_slot.Index())
    restored := ct.GetFunction(fn_idx).Must()
    Assert(restored.Kind() == CodeKindRay && restored.CodeIndex() == 0 && restored.Arity() == 2 && restored.Regs() == 7)
    Assert(!published.Matches(&ct))
    ret.Finish()
    Assert(TestHeliosLockRefuses(&published, &ct))

    Assert(ct.GetCodeObject(ray_slot.Index()).IsNone() && ct.GetCodeObject(entry_slot.Index()).IsNone() &&
        ct.GetCodeObject(helios_slot.Index()).IsNone())
    Assert(!ct.CancelPreparedCodeObjectReservation(&ray_slot))
    Assert(!ct.CancelPreparedCodeObjectReservation(&entry_slot))
    Assert(!ct.CancelPreparedCodeObjectReservation(&helios_slot))

    _ = other.CancelPreparedCodeObjectReservation(&foreign_helios)
    Assert(ct.FreeImages(&alloc) == 2 && other.FreeImages(&alloc) == 1)
    ct.ReleaseWithVerifyCap(cap)
    other.ReleaseWithVerifyCap(other_cap)
    legacy.Release()
    Assert(alloc.Release().leaked_blocks == 0)
    pool.Close()
    Assert(space.Teardown(mut res) == 0)
    cs.Release()
}
