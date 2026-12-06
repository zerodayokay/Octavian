// Why: FnStateTable and VerifyCap must isolate unverified bytecode images, reject foreign VerifyCaps, mask out-of-range lookups safely, and retire freed entries until epoch.
// What: unit tests covering FnStateTable allocation, VerifyCap.SetVerified gating, cross-table VerifyCap rejection, masked out-of-bounds reads, and FreeEntry retirement.
// How: allocates bytecode and unbuilt entries in CodeTable and verifies 8-byte copy alignment, verification visibility, and retirement behavior.

import oct_platform.vm

/// Returns true iff `fn_index` has a live record whose image is an 8-aligned trusted copy equal to `want`.
ImageIs(ct: &CodeTable, cap: &VerifyCap, fn_index: u32, want: []u8): bool {
    img := cap.Image(ct.States(), fn_index) else {
        return false
    }
    got := img.Bytes()
    if (img.Ref().Addr() & 7) != 0 || got.Len() != want.Len() {
        return false
    }
    for i in 0..want.Len() {
        if got[i] != want[i] {
            return false
        }
    }
    return true
}

/// Returns `fn_index`'s image token through the table's VerifyCap, the verifier's read.
ImageOf(ct: &CodeTable, cap: &VerifyCap, fn_index: u32): ImageRef {
    // INVARIANT TEST-FN-STATE: callers pass a Lumen function they allocated in `ct` with `cap`, which has an image.
    return cap.Image(ct.States(), fn_index).Must().Ref()
}

test "function state records: one per Lumen function, at its code-table index, verified bit clear" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try TrustedSpace.New(&a, mut res_tbl, 22, 1024 * 1024)
    var pool := TrustedPool.New(mut ts, &res_tbl)
    var cta := ClusterTrustedAlloc.New(&pool, UnlimitedTrustedBytes)
    (table, cap) := CodeTable.NewWithVerifyCap(4096, 16).Must()
    var ct := table

    // One index space: the code table hands out every index, and a Lumen function's record sits at its entry's.
    i1 := ct.AllocLumenFunction(&cta, b"\x10\x11\xFE\x12", 1, 2).Must()
    n := ct.AllocNativeFunction().Must()
    i2 := ct.AllocLumenFunction(&cta, b"\x20", 0, 3).Must()
    Assert(n == i1 +% 1 && i2 == n +% 1)
    e1 := ct.GetFunction(i1).Must()
    Assert(e1.Kind() == CodeKindRay && e1.Arity() == 1 && e1.Regs() == 2)
    Assert(cta.LiveBlocks() == 2)

    // Each record names its own trusted copy of its image, and starts unverified.
    Assert(ImageIs(&ct, &cap, i1, b"\x10\x11\xFE\x12") && ImageIs(&ct, &cap, i2, b"\x20"))
    s1 := ct.States().Get(i1).Must()
    s2 := ct.States().Get(i2).Must()
    Assert(s1.HasImage() && s1.Image().Addr() != s2.Image().Addr())
    Assert(!s1.IsVerified() && !s2.IsVerified())

    // A native entry and a code-object entry have no record.
    co := ct.AllocCodeObject(CodeKindGlintFn, 0x1000).Must()
    Assert(ct.States().Get(n).IsNone() && ct.States().Get(co).IsNone())

    // Every Ray-kind entry has its record: a body not built yet has the null code pointer, no image
    // and nothing to verify.
    lazy := ct.AllocRayFunction(2, 5).Must()
    by_kind := ct.AllocFunction(CodeKindRay, 0, 0, 1, 1).Must()
    for i in [lazy, by_kind] {
        st := ct.States().Get(i).Must()
        Assert(!st.HasImage() && st.Image().Addr() == 0 && !st.IsVerified())
        Assert(cap.Image(ct.States(), i).IsNone())
        Assert(!cap.SetVerified(ct.States(), i, NoImage) && !cap.SetVerified(ct.States(), i, s1.Image()))
        Assert(!ct.States().Get(i).Must().IsVerified())
    }

    // The verifier's store sets the bit only for the image the record names, and only at that index (LB7).
    Assert(!cap.SetVerified(ct.States(), i1, s2.Image()))
    Assert(!cap.SetVerified(ct.States(), n, s1.Image()))
    Assert(!ct.States().Get(i1).Must().IsVerified())
    Assert(cap.SetVerified(ct.States(), i1, s1.Image()))
    Assert(cap.SetVerified(ct.States(), i1, s1.Image())) // idempotent
    v1 := ct.States().Get(i1).Must()
    Assert(v1.IsVerified() && v1.Image().Addr() == s1.Image().Addr())
    Assert(!ct.States().Get(i2).Must().IsVerified())

    Assert(ct.FreeImages(&cta) == 2)
    Assert(cta.LiveBlocks() == 0 && ct.States().Get(i1).IsNone())
    ct.ReleaseWithVerifyCap(cap)
    census := cta.Release()
    Assert(census.leaked_blocks == 0 && census.leaked_bytes == 0)
    pool.Close()
    Assert(ts.Teardown(mut res_tbl) == 0)
}

test "function state records: Verified returns an image only after the verifier's store, never an unverified one (LB7)" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try TrustedSpace.New(&a, mut res_tbl, 25, 1024 * 1024)
    var pool := TrustedPool.New(mut ts, &res_tbl)
    var cta := ClusterTrustedAlloc.New(&pool, UnlimitedTrustedBytes)
    (table, cap) := CodeTable.NewWithVerifyCap(16, 16).Must()
    var ct := table

    i0 := ct.AllocLumenFunction(&cta, b"\x30\x31", 0, 1).Must()
    i1 := ct.AllocLumenFunction(&cta, b"\x32", 0, 1).Must()
    lazy := ct.AllocRayFunction(0, 1).Must()
    native := ct.AllocNativeFunction().Must()

    // Before the store: a live record with an image, a body not built yet, an entry with no record, a masked alias,
    // an index never handed out. None of them answers.
    for i in [i0, i1, lazy, native, i0 +% 16, 15] {
        Assert(ct.States().Verified(i).IsNone())
    }

    // After the store, exactly the verified index answers, with the bytes its record names.
    img0 := ImageOf(&ct, &cap, i0)
    Assert(cap.SetVerified(ct.States(), i0, img0))
    got := ct.States().Verified(i0).Must()
    Assert(got.Ref().Addr() == img0.Addr() && got.Bytes().Len() == 2 && got.Bytes()[0] == 0x30 && got.Bytes()[1] == 0x31)
    Assert(ct.States().Verified(i1).IsNone() && ct.States().Verified(i0 +% 16).IsNone())

    // A retired record never answers, though its image stays allocated until FreeImages.
    Assert(ct.FreeEntry(i0))
    Assert(ct.States().Verified(i0).IsNone() && cta.LiveBlocks() == 2)

    Assert(ct.FreeImages(&cta) == 2)
    ct.ReleaseWithVerifyCap(cap)
    census := cta.Release()
    Assert(census.leaked_blocks == 0 && census.leaked_bytes == 0)
    pool.Close()
    Assert(ts.Teardown(mut res_tbl) == 0)
}

test "function state records: a VerifyCap reaches only its own table: another table's token neither reads nor blesses (LB7)" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try TrustedSpace.New(&a, mut res_tbl, 26, 1024 * 1024)
    var pool := TrustedPool.New(mut ts, &res_tbl)
    var cta := ClusterTrustedAlloc.New(&pool, UnlimitedTrustedBytes)
    (table, cap) := CodeTable.NewWithVerifyCap(16, 16).Must()
    var victim := table
    // The stranger mints its own table and its token, as any holder of the API can.
    (table: stranger_table, cap: stranger_cap) := CodeTable.NewPreparedWithVerifyCap(16, 16).Must()
    var stranger := stranger_table

    vi := victim.AllocLumenFunction(&cta, b"\x40", 0, 1).Must()
    si := stranger.AllocLumenFunction(&cta, b"\x41", 0, 1).Must()
    Assert(vi == si)
    vimg := ImageOf(&victim, &cap, vi)

    // The stranger's token sets bits only in its own table: not with the victim's live image, not with its own.
    Assert(stranger_cap.Image(victim.States(), vi).IsNone())
    Assert(!stranger_cap.SetVerified(victim.States(), vi, vimg))
    Assert(!stranger_cap.SetVerified(victim.States(), vi, ImageOf(&stranger, &stranger_cap, si)))
    Assert(!victim.States().Get(vi).Must().IsVerified() && victim.States().Verified(vi).IsNone())
    Assert(stranger_cap.SetVerified(stranger.States(), si, ImageOf(&stranger, &stranger_cap, si)))
    Assert(stranger.States().Verified(si).IsSome() && stranger.GetFunction(si).Must().Kind() == CodeKindRay)
    Assert(!victim.States().Get(vi).Must().IsVerified())

    // The victim's own token, which the root hands to the verifier alone, does set it.
    Assert(cap.SetVerified(victim.States(), vi, vimg) && victim.States().Verified(vi).Must().Ref().Addr() == vimg.Addr())

    Assert(stranger.FreeImages(&cta) == 1 && victim.FreeImages(&cta) == 1)
    stranger.ReleaseWithVerifyCap(stranger_cap)
    victim.ReleaseWithVerifyCap(cap)
    census := cta.Release()
    Assert(census.leaked_blocks == 0 && census.leaked_bytes == 0)
    pool.Close()
    Assert(ts.Teardown(mut res_tbl) == 0)
}

test "function state records: masked reads touch no uncommitted page and never answer for another index" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try TrustedSpace.New(&a, mut res_tbl, 23, 1024 * 1024)
    var pool := TrustedPool.New(mut ts, &res_tbl)
    var cta := ClusterTrustedAlloc.New(&pool, UnlimitedTrustedBytes)
    (table, cap) := CodeTable.NewWithVerifyCap(4096, 16).Must()
    var ct := table

    i0 := ct.AllocLumenFunction(&cta, b"\x01", 0, 1).Must()
    i1 := ct.AllocLumenFunction(&cta, b"\x02", 0, 1).Must()
    img1 := ImageOf(&ct, &cap, i1)

    // An index past the committed size is masked (SX8 rule 2), touches no uncommitted page, and its alias is not
    // its record: the code table masks it with its own size, so an alias could pair two functions.
    Assert(ct.fn_states.ptrs.CommittedLen() == 16)
    if vm.QuerySupported() {
        Assert(!ct.fn_states.ptrs.QueryPage(2048).is_committed)
    }
    Assert(ct.States().Get(i1 +% 16).IsNone() && ct.States().Get(i1 +% 2048).IsNone())
    Assert(cap.Image(ct.States(), i1 +% 16).IsNone() && ct.States().Verified(i1 +% 2048).IsNone())
    if vm.QuerySupported() {
        Assert(!ct.fn_states.ptrs.QueryPage(2048).is_committed)
    }
    Assert(!cap.SetVerified(ct.States(), i1 +% 16, img1))
    Assert(!ct.States().Get(i1).Must().IsVerified())

    // The code table doubles past native entries; their indexes still have no record, and a Lumen function made
    // past the state table's committed size grows it and reads exactly.
    var last := i1
    for last < 40 {
        last = ct.AllocNativeFunction().Must()
    }
    Assert(ct.CommittedLen() == 64 && ct.fn_states.ptrs.CommittedLen() == 16)
    Assert(ct.States().Get(last).IsNone() && ct.States().Get(i0 +% 32).IsNone())
    big := ct.AllocLumenFunction(&cta, b"\x03\x04", 0, 1).Must()
    Assert(big == last +% 1 && ct.fn_states.ptrs.CommittedLen() == 64)
    Assert(ImageIs(&ct, &cap, big, b"\x03\x04") && ImageIs(&ct, &cap, i0, b"\x01") && ImageIs(&ct, &cap, i1, b"\x02"))
    Assert(ct.States().Get(big +% 64).IsNone())

    Assert(ct.FreeImages(&cta) == 3)
    ct.ReleaseWithVerifyCap(cap)
    census := cta.Release()
    Assert(census.leaked_blocks == 0 && census.leaked_bytes == 0)
    pool.Close()
    Assert(ts.Teardown(mut res_tbl) == 0)
}

test "function state records: a freed function's index fails every use and nothing is reused before the epoch" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try TrustedSpace.New(&a, mut res_tbl, 24, 1024 * 1024)
    var pool := TrustedPool.New(mut ts, &res_tbl)
    var cta := ClusterTrustedAlloc.New(&pool, UnlimitedTrustedBytes)
    (table, cap) := CodeTable.NewWithVerifyCap(4, 2).Must()
    var ct := table

    i0 := ct.AllocLumenFunction(&cta, b"\x10", 0, 1).Must()
    i1 := ct.AllocLumenFunction(&cta, b"\x11", 0, 1).Must()
    img0 := ImageOf(&ct, &cap, i0)
    Assert(cap.SetVerified(ct.States(), i0, img0))

    // Freeing the function retires its record at once (SX8 rule 5): every use of the index fails.
    Assert(ct.FreeEntry(i0))
    Assert(ct.States().Get(i0).IsNone() && cap.Image(ct.States(), i0).IsNone() && ct.States().Verified(i0).IsNone())
    Assert(!cap.SetVerified(ct.States(), i0, img0))
    Assert(!ct.fn_states.Retire(i0))
    // Its image stays allocated, retired, until FreeImages; the index is never handed out again.
    Assert(cta.LiveBlocks() == 2)
    i2 := ct.AllocLumenFunction(&cta, b"\x12", 0, 1).Must()
    i3 := ct.AllocLumenFunction(&cta, b"\x13", 0, 1).Must()
    Assert(i2 != i0 && i3 != i0 && i2 != i1)
    for i in [i1, i2, i3] {
        Assert(ct.States().Get(i).Must().Image().Addr() != img0.Addr())
    }
    // An index slot is installed once: a second record at a used index is refused.
    var twice := false
    ct.fn_states.Install(i1, NoImage) else { twice = true }
    Assert(twice && ImageIs(&ct, &cap, i1, b"\x11"))

    // A full table fails cleanly: the refused copy is freed and the table is unchanged.
    var oom := false
    _ = ct.AllocLumenFunction(&cta, b"\x14\x15", 0, 1) else { oom = true }
    Assert(oom && cta.LiveBlocks() == 4)

    // The cluster's end frees every image, live or retired, and no index keeps a record.
    Assert(ct.FreeImages(&cta) == 4)
    Assert(cta.LiveBlocks() == 0 && ct.States().Get(i1).IsNone())
    ct.ReleaseWithVerifyCap(cap)
    census := cta.Release()
    Assert(census.leaked_blocks == 0 && census.leaked_bytes == 0)
    pool.Close()
    Assert(ts.Teardown(mut res_tbl) == 0)
}
