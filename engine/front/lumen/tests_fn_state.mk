// Why: verify that MakeFunction allocates paired code-table entries and unverified function state
// records with clean rollback on failure.
//
// What: unit test exercising MakeFunction and code_table/FnStateTable indexing.
//
// How: compiles a tiny function through MakeFunction, confirms its function state starts unverified,
// and checks image size limits and failure cleanup.

import oct_heap.trusted
import oct_platform.vm
import spectrum.ops

// The builder of a strict normal function of `params` parameters and `regs` registers returning `value`.
Returning(a: &Arena, params: u16, regs: u16, value: i32): LumenError!CodeBuilder from a {
    var cb := CodeBuilder.New(a, FunctionKind.Normal, params)
    cb.SetFlags(FlagStrict)
    cb.SetRegisters(0, regs)
    r := u32(params) + 1
    _ = try cb.Emit(ops.Op.LdInt, [OpReg(r), OpImm(value)][..])
    _ = try cb.Emit(ops.Op.Return, [OpReg(r)][..])
    return cb
}

test "each code record made through lumen gets exactly one function state record, at its function entry's index" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(&a, mut res_tbl, 31, 1024 * 1024)
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    var cta := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    (table, cap) := trusted.CodeTable.NewWithVerifyCap(4, 2).Must()
    var ct := table

    var b0 := Returning(&a, 0, 2, 7).Must()
    var b1 := Returning(&a, 2, 3, -1).Must()
    var b2 := Returning(&a, 1, 5, 40000).Must()
    recs := [b0.Build().Must(), b1.Build().Must(), b2.Build().Must()]
    var got: [3]u32 = [0; 3]
    for i in 0..3 {
        rec := &recs[i]
        idx := MakeFunction(mut ct, &cta, &a, rec).Must()
        got[i] = idx
        // One function entry, Ray-kind, with the record's A and R, at the index the record's state record has.
        e := ct.GetFunction(idx).Must()
        Assert(e.Kind() == trusted.CodeKindRay && e.Arity() == rec.param_count && e.Regs() == rec.reg_count)
        st := ct.States().Get(idx).Must()
        Assert(!st.IsVerified() && st.HasImage() && ct.States().Verified(idx).IsNone())
        // Its code pointer names the record's image, which decodes back to the record.
        img := cap.Image(ct.States(), idx).Must()
        Assert(BytesEqual(img.Bytes(), WriteImage(&a, rec).Must()))
        back := ReadImage(&a, img.Bytes()).Must()
        Assert(BytesEqual(back.Encode(&a).Must().Items(), rec.Encode(&a).Must().Items()))
    }
    // Exactly one record each: three indexes, three entries, three trusted images.
    Assert(got[0] != got[1] && got[1] != got[2] && got[0] != got[2])
    Assert(ct.AllocatedCount() == 3 && cta.LiveBlocks() == 3)

    // A failure leaves nothing behind: the fourth fills the table and the fifth is refused with its copy freed.
    _ = MakeFunction(mut ct, &cta, &a, &recs[0]).Must()
    var full := false
    _ = MakeFunction(mut ct, &cta, &a, &recs[1]) else { full = true }
    Assert(full && cta.LiveBlocks() == 4 && ct.AllocatedCount() == 4)

    Assert(ct.FreeImages(&cta) == 4)
    ct.ReleaseWithVerifyCap(cap)
    census := cta.Release()
    Assert(census.leaked_blocks == 0 && census.leaked_bytes == 0)
    pool.Close()
    Assert(ts.Teardown(mut res_tbl) == 0)
}
