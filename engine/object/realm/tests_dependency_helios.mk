// Why: the Helios dependency handoff must validate, invalidate, and retire code slots safely without lifetime or borrow conflicts.
// What: tests for PendingRealmNoDebug and InstalledRealmNoDebug validation refusal, dependency breaking, and retirement closure.
// How: exercises the full reservation, validation, break, and retirement sequence against a real Realm and CodeTable.

import oct_base.hash
import oct_heap.cx
import oct_heap.trusted
import oct_platform.vm
import protector
import shape
import std.proc

RealmTestInstallHelios(pending: &PendingRealmNoDebug, g: mut vm.CodeSpaceGuard, snap: &vm.CodeMapSnapshot,
    ray_slot: &trusted.PreparedCodeObjectReservation, entry_slot: &trusted.PreparedCodeObjectReservation,
    writes: &[3]vm.FreshCodeWrite, function: u32, image: trusted.ImageRef, cluster_id: u32): vm.CodeSpaceError!trusted.FirstHeliosCode {
    w := pending.LockFirstHelios()
    defer w.Unlock()
    res := [ray_slot, entry_slot, pending.Input().Reservation()]
    rel := try w.PrepareFreshHelios(g, snap, &res, writes, function, image, cluster_id)
    return rel.Finish()
}

RealmTestValidateRefuses(installed: mut InstalledRealmNoDebug, r: &Realm, guard: &trusted.InstalledHeliosGuard): bool {
    _ = installed.Validate(r, guard) else err {
        return match err {
            vm.RangeError { true }
            _ { false }
        }
    }
    return false
}

RealmTestCanMutBorrowRealm(r: mut Realm): bool {
    return r.Id() != InvalidRealmId
}

test "L-505 InstalledRealmNoDebug transfers custody without borrows, validates, breaks and closes with retirement" (sys: &System) {
    mode := "l505-realm-installed-nodebug"
    if sys.args.Len() != 3 || sys.args[2] != mode {
        Assert(sys.args.Len() >= 2)
        out := try proc.Run(sys.arena, sys.io, &[sys.args[0], sys.args[1], mode], b"", 1 << 20)
        if out.code != 0 {
            err_msg := str.From(out.stderr) else { "" }
            sys.Print("child exit {code}: {err_msg}\n", (code: out.code, err_msg)) else {}
        }
        Assert(out.code == 0)
        return
    }
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(&a, mut res_tbl, 1, 2_097_152)
    defer { _ = ts.Teardown(mut res_tbl) }
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()
    var store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer { _ = store.Release() }
    var ss := try shape.ShapeSpace.New(&pool, &store, 4096, 32, cx.NoChecksHooks)
    defer { _ = ss.Release() }
    secret := hash.Secret.New(13, 19)

    var r0 := try Realm.New(&a, &ss, none, 1, 0, 1, 0x8000_0001, secret)
    defer r0.Release()
    var foreign_same_id := try Realm.New(&a, &ss, none, 1, 0, 1, 0x8000_0001, secret)
    defer foreign_same_id.Release()
    var other_r := try Realm.New(&a, &ss, none, 2, 0, 1, 0x8000_0002, secret)
    defer other_r.Release()

    (table, cap) := trusted.CodeTable.NewPreparedWithVerifyCap(32, 16).Must()
    var ct := table
    fn_idx := ct.AllocLumenFunction(&store, b"\x10\x11", 0, 1).Must()
    fn_idx2 := ct.AllocLumenFunction(&store, b"\x10\x11", 0, 1).Must()
    img := cap.Image(ct.States(), fn_idx).Must().Ref()
    img2 := cap.Image(ct.States(), fn_idx2).Must().Ref()
    Assert(cap.SetVerified(ct.States(), fn_idx, img))
    Assert(cap.SetVerified(ct.States(), fn_idx2, img2))

    cs := vm.CodeSpace.NewFresh(1).Must()
    var g := cs.Lock()
    chunk := g.NewChunk().Must().chunk
    page := Cast[int](vm.PageBytes)
    var buf: [4096]u8 = [0xCC; 4096]

    // Case 1: TakeInstalled releases mut Realm and mut CodeTable borrows; Validate & Break work under InstalledHeliosGuard.
    var pending := r0.BindPendingNoDebug(&a, mut ct, fn_idx, img).Must()
    Assert(pending.IsUnvalidated())
    cell1 := AllocInstalledNoDebugCell(&a).Must()
    ray_slot := pending.ReserveAuxSlot(trusted.CodeKindSharedStubs).Must()
    entry_slot := pending.ReserveAuxSlot(trusted.CodeKindEntryStub).Must()
    helios_idx := pending.Input().Reservation().Index()
    w0 := g.WriteFreshCode(chunk, 0, &buf, 96, 128).Must()
    w1 := g.WriteFreshCode(chunk, page, &buf, 96, 64).Must()
    w2 := g.WriteFreshCode(chunk, 2 * page, &buf, 96, 160).Must()
    (chunk: _, start: s0, end: e0) := w0.Extent()
    (chunk: _, start: s1, end: e1) := w1.Extent()
    (chunk: _, start: s2, end: _) := w2.Extent()
    ranges := [
        vm.CodeRange(start: s0, end: e0, code_index: ray_slot.Index(), cluster_id: 1),
        vm.CodeRange(start: s1, end: e1, code_index: entry_slot.Index(), cluster_id: 1),
        vm.CodeRange(start: s2, end: s2 + 96, code_index: helios_idx, cluster_id: 1),
    ]
    snap := vm.CodeMapSnapshot.Of(&ranges).Must()
    // Pre-extract reservation index/finish via pending before releasing it.
    published := RealmTestInstallHelios(&pending, mut g, &snap, &ray_slot, &entry_slot, &[w0, w1, w2], fn_idx, img, 1).Must()
    g.Unlock()

    var installed := pending.TakeInstalled(cell1)
    Assert(installed.RealmId() == r0.Id() && installed.RealmRecord() == r0.RecordAddr() && installed.CodeIndex() == helios_idx)
    Assert(installed.MatchesRealm(&r0, helios_idx))
    Assert(!installed.MatchesRealm(&foreign_same_id, helios_idx) && !installed.MatchesRealm(&other_r, helios_idx) &&
        !installed.MatchesRealm(&r0, helios_idx + 1))
    // Confirm Realm and CodeTable borrows were released by mutating r0 and locking ct.
    Assert(RealmTestCanMutBorrowRealm(mut r0))
    Assert(published.Matches(&ct))

    {
        guard := published.LockInstalled(&ct).Must()
        defer guard.Unlock()
        Assert(RealmTestValidateRefuses(mut installed, &foreign_same_id, &guard))
        Assert(RealmTestValidateRefuses(mut installed, &other_r, &guard))
        Assert(!installed.Break(&foreign_same_id, &guard, 1))
        Assert(!installed.Break(&other_r, &guard, 1))
        Assert(installed.Validate(&r0, &guard).Must())
        Assert(!installed.Validate(&r0, &guard).Must())
        Assert(r0.ReadCommittedCodeDep(helios_idx).Must() == protector.DepValid)
        Assert(foreign_same_id.ReadCommittedCodeDep(helios_idx).Must() == protector.DepUnvalidated)
        Assert(installed.Break(&r0, &guard, 2))
        Assert(!installed.Break(&r0, &guard, 2))
        Assert(r0.ReadCommittedCodeDep(helios_idx).Must() == protector.DepInvalid)
    }

    var copy_pending := r0.BindPendingNoDebug(&a, mut ct, fn_idx2, img2).Must()
    copy_idx := copy_pending.Input().Reservation().Index()
    copy_cell := AllocInstalledNoDebugCell(&a).Must()
    wrong_installed := copy_pending.TakeInstalled(copy_cell)

    ret := published.BeginRetirement(&ct).Must()
    // Mismatched Realm returns false (and still releases AssumptionTable cleanly).
    Assert(!wrong_installed.CloseWithRetirement(&other_r, &ret, 3))
    Assert(r0.ReadCommittedCodeDep(copy_idx).Must() == protector.DepUnvalidated)
    Assert(installed.CloseWithRetirement(&r0, &ret, 3))
    ret.Finish()
    Assert(r0.ReadCommittedCodeDep(helios_idx).Must() == protector.DepInvalid)

    // Case 2: Unvalidated InstalledRealmNoDebug closes cleanly via CloseWithRetirement leaving UNVALIDATED.
    // Reuse second chunk for a second publication of fn_idx.
    var g2 := cs.Lock()
    chunk2 := g2.NewChunk().Must().chunk
    var p2 := r0.BindPendingNoDebug(&a, mut ct, fn_idx, img).Must()
    cell2 := AllocInstalledNoDebugCell(&a).Must()
    r2 := p2.ReserveAuxSlot(trusted.CodeKindSharedStubs).Must()
    e2_slot := p2.ReserveAuxSlot(trusted.CodeKindEntryStub).Must()
    h2_idx := p2.Input().Reservation().Index()
    pw0 := g2.WriteFreshCode(chunk2, 0, &buf, 96, 128).Must()
    pw1 := g2.WriteFreshCode(chunk2, page, &buf, 96, 64).Must()
    pw2 := g2.WriteFreshCode(chunk2, 2 * page, &buf, 96, 160).Must()
    (chunk: _, start: ps0, end: pe0) := pw0.Extent()
    (chunk: _, start: ps1, end: pe1) := pw1.Extent()
    (chunk: _, start: ps2, end: _) := pw2.Extent()
    ranges2 := [
        vm.CodeRange(start: ps0, end: pe0, code_index: r2.Index(), cluster_id: 1),
        vm.CodeRange(start: ps1, end: pe1, code_index: e2_slot.Index(), cluster_id: 1),
        vm.CodeRange(start: ps2, end: ps2 + 96, code_index: h2_idx, cluster_id: 1),
    ]
    snap2 := vm.CodeMapSnapshot.Of(&ranges2).Must()
    pub2 := RealmTestInstallHelios(&p2, mut g2, &snap2, &r2, &e2_slot, &[pw0, pw1, pw2], fn_idx, img, 1).Must()
    g2.Unlock()
    inst2 := p2.TakeInstalled(cell2)
    ret2 := pub2.BeginRetirement(&ct).Must()
    Assert(inst2.CloseWithRetirement(&r0, &ret2, 4))
    ret2.Finish()
    Assert(r0.ReadCommittedCodeDep(h2_idx).Must() == protector.DepUnvalidated)

    // Case 3: Validated InstalledRealmNoDebug closes directly via CloseWithRetirement without a prior Break.
    var g3 := cs.Lock()
    chunk3 := g3.NewChunk().Must().chunk
    var p3 := r0.BindPendingNoDebug(&a, mut ct, fn_idx, img).Must()
    cell3 := AllocInstalledNoDebugCell(&a).Must()
    r3 := p3.ReserveAuxSlot(trusted.CodeKindSharedStubs).Must()
    e3_slot := p3.ReserveAuxSlot(trusted.CodeKindEntryStub).Must()
    h3_idx := p3.Input().Reservation().Index()
    q0 := g3.WriteFreshCode(chunk3, 0, &buf, 96, 128).Must()
    q1 := g3.WriteFreshCode(chunk3, page, &buf, 96, 64).Must()
    q2 := g3.WriteFreshCode(chunk3, 2 * page, &buf, 96, 160).Must()
    (chunk: _, start: qs0, end: qe0) := q0.Extent()
    (chunk: _, start: qs1, end: qe1) := q1.Extent()
    (chunk: _, start: qs2, end: _) := q2.Extent()
    ranges3 := [
        vm.CodeRange(start: qs0, end: qe0, code_index: r3.Index(), cluster_id: 1),
        vm.CodeRange(start: qs1, end: qe1, code_index: e3_slot.Index(), cluster_id: 1),
        vm.CodeRange(start: qs2, end: qs2 + 96, code_index: h3_idx, cluster_id: 1),
    ]
    snap3 := vm.CodeMapSnapshot.Of(&ranges3).Must()
    pub3 := RealmTestInstallHelios(&p3, mut g3, &snap3, &r3, &e3_slot, &[q0, q1, q2], fn_idx, img, 1).Must()
    g3.Unlock()
    var inst3 := p3.TakeInstalled(cell3)
    {
        guard3 := pub3.LockInstalled(&ct).Must()
        defer guard3.Unlock()
        Assert(inst3.Validate(&r0, &guard3).Must())
    }
    Assert(r0.ReadCommittedCodeDep(h3_idx).Must() == protector.DepValid)
    ret3 := pub3.BeginRetirement(&ct).Must()
    Assert(inst3.CloseWithRetirement(&r0, &ret3, 5))
    ret3.Finish()
    Assert(r0.ReadCommittedCodeDep(h3_idx).Must() == protector.DepInvalid)

    // Case 4: TakeInstalled after pending registration must invalidate the pending byte and break the transferred cell.
    var g4 := cs.Lock()
    chunk4 := g4.NewChunk().Must().chunk
    var reg_p := r0.BindPendingNoDebug(&a, mut ct, fn_idx2, img2).Must()
    reg_idx := reg_p.Input().Reservation().Index()
    Assert(reg_p.Register().Must())
    Assert(!reg_p.IsUnvalidated() && !reg_p.Register().Must())
    reg_cell := AllocInstalledNoDebugCell(&a).Must()
    r4 := reg_p.ReserveAuxSlot(trusted.CodeKindSharedStubs).Must()
    e4_slot := reg_p.ReserveAuxSlot(trusted.CodeKindEntryStub).Must()
    z0 := g4.WriteFreshCode(chunk4, 0, &buf, 96, 128).Must()
    z1 := g4.WriteFreshCode(chunk4, page, &buf, 96, 64).Must()
    z2 := g4.WriteFreshCode(chunk4, 2 * page, &buf, 96, 160).Must()
    (chunk: _, start: zs0, end: ze0) := z0.Extent()
    (chunk: _, start: zs1, end: ze1) := z1.Extent()
    (chunk: _, start: zs2, end: _) := z2.Extent()
    ranges4 := [
        vm.CodeRange(start: zs0, end: ze0, code_index: r4.Index(), cluster_id: 1),
        vm.CodeRange(start: zs1, end: ze1, code_index: e4_slot.Index(), cluster_id: 1),
        vm.CodeRange(start: zs2, end: zs2 + 96, code_index: reg_idx, cluster_id: 1),
    ]
    snap4 := vm.CodeMapSnapshot.Of(&ranges4).Must()
    pub4 := RealmTestInstallHelios(&reg_p, mut g4, &snap4, &r4, &e4_slot, &[z0, z1, z2], fn_idx2, img2, 1).Must()
    g4.Unlock()
    var broken_inst := reg_p.TakeInstalled(reg_cell)
    Assert(r0.ReadCommittedCodeDep(reg_idx).Must() == protector.DepInvalid)
    {
        guard4 := pub4.LockInstalled(&ct).Must()
        defer guard4.Unlock()
        Assert(!broken_inst.Validate(&r0, &guard4).Must())
    }
    ret4 := pub4.BeginRetirement(&ct).Must()
    Assert(broken_inst.CloseWithRetirement(&r0, &ret4, 6))
    ret4.Finish()
    Assert(r0.ReadCommittedCodeDep(reg_idx).Must() == protector.DepInvalid)

    Assert(ct.FreeImages(&store) == 2)
    ct.ReleaseWithVerifyCap(cap)
    cs.Release()
}
