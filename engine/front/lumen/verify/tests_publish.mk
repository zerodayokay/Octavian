// Why: verify that VerifyAndPublish sets the trusted verified bit only after Verify succeeds on the
// stored trusted image.
//
// What: PublishRule, IsVerified, and VerifyAndPublish acceptance test.
//
// How: allocates both broken and valid functions via MakeFunction and checks verified-bit transitions
// in FnStateTable.

import lumen
import oct_heap.trusted
import oct_platform.vm
import spectrum.ops

// The rule VerifyAndPublish rejects function `fn_index` under, or none when it publishes the bit.
PublishRule(v: mut Verifier, a: &Arena, cap: &trusted.VerifyCap, states: &trusted.FnStateTable, fn_index: u32): ?Rule {
    VerifyAndPublish(v, a, cap, states, fn_index, &TestLimits, &Alone) else {
        return some(v.LastRejection().rule)
    }
    return none
}

// Whether `fn_index`'s live record is verified.
IsVerified(states: &trusted.FnStateTable, fn_index: u32): bool {
    if st := states.Get(fn_index) {
        return st.IsVerified()
    }
    return false
}

// The builder of LdInt r2, 5; Return r`ret`: LV4 rejects it for a `ret` past the frame (A = 1, R = 4:
// registers 0 to 5).
Returns(a: &Arena, ret: u32): lumen.LumenError!lumen.CodeBuilder from a {
    var cb := Strict(a)
    try E2(mut cb, ops.Op.LdInt, R(2), lumen.OpImm(5))
    try E1(mut cb, ops.Op.Return, R(ret))
    return cb
}

test "VerifyAndPublish: the bit is set only after Verify passes over the trusted image its record names (LB7)" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(&a, mut res_tbl, 41, 1024 * 1024)
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    var cta := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    (table, cap) := trusted.CodeTable.NewWithVerifyCap(16, 16).Must()
    var ct := table
    var v := Verifier.New(&a)

    // Two functions, then their arena records swap verdicts: Verify reads the trusted image, not the record.
    var good_cb := Returns(&a, 2).Must()
    var bad_cb := Returns(&a, 99).Must()
    var good_rec := good_cb.Build().Must()
    var bad_rec := bad_cb.Build().Must()
    good := lumen.MakeFunction(mut ct, &cta, &a, &good_rec).Must()
    bad := lumen.MakeFunction(mut ct, &cta, &a, &bad_rec).Must()
    n := good_rec.code.Len()
    good_rec.code.ItemsMut()[n - 1] = 99
    bad_rec.code.ItemsMut()[n - 1] = 2
    Assert(Is(RuleOf(mut v, &good_rec, &Alone), Rule.Registers) && RuleOf(mut v, &bad_rec, &Alone).IsNone())

    // The bad image is rejected, its bit stays clear, and the verified read never returns it.
    Assert(Is(PublishRule(mut v, &a, &cap, ct.States(), bad), Rule.Registers))
    Assert(!IsVerified(ct.States(), bad) && ct.States().Verified(bad).IsNone())
    Assert(ct.States().Verified(good).IsNone())
    // Another table's token publishes nothing here, though Verify would pass: the token is bound to its table.
    (table: other_table, cap: other_cap) := trusted.CodeTable.NewWithVerifyCap(16, 16).Must()
    Assert(Is(PublishRule(mut v, &a, &other_cap, ct.States(), good), Rule.HeaderBounds))
    Assert(!IsVerified(ct.States(), good))
    other_table.ReleaseWithVerifyCap(other_cap)
    // Publishing the good image sets its bit and no other; publishing again keeps it.
    Assert(PublishRule(mut v, &a, &cap, ct.States(), good).IsNone())
    Assert(IsVerified(ct.States(), good) && !IsVerified(ct.States(), bad))
    Assert(PublishRule(mut v, &a, &cap, ct.States(), good).IsNone() && IsVerified(ct.States(), good))
    // Another record's verified image cannot bless the bad one.
    good_image := ct.States().Verified(good).Must().Ref()
    Assert(!cap.SetVerified(ct.States(), bad, good_image))
    Assert(!IsVerified(ct.States(), bad) && ct.States().Verified(bad).IsNone())
    // The bit set means these bytes pass: decoding the verified image again and verifying it passes.
    again := lumen.ReadImage(&a, ct.States().Verified(good).Must().Bytes()).Must()
    Assert(RuleOf(mut v, &again, &Alone).IsNone())

    // Nothing to verify: a body not built yet, an index with no record, a freed function.
    lazy := ct.AllocRayFunction(1, 4).Must()
    native := ct.AllocNativeFunction().Must()
    Assert(ct.FreeEntry(good))
    for i in [lazy, native, good] {
        Assert(Is(PublishRule(mut v, &a, &cap, ct.States(), i), Rule.HeaderBounds))
        Assert(!IsVerified(ct.States(), i) && ct.States().Verified(i).IsNone())
    }

    Assert(ct.FreeImages(&cta) == 2)
    ct.ReleaseWithVerifyCap(cap)
    census := cta.Release()
    Assert(census.leaked_blocks == 0 && census.leaked_bytes == 0)
    pool.Close()
    Assert(ts.Teardown(mut res_tbl) == 0)
}
