// Why: In-agent Glint tier-up needs tests verifying multi-function batch preparation and shared rollback when code space is exhausted.
// What: Test exercising TierUpGlint across two verified functions against a full CodeSpace.
// How: Fills CodeSpace chunks, stages two Glint compiles, and asserts that batch placement failure cleanly cancels both reservations.

import glint
import glint_gen
import layout
import oct_front.lumen
import oct_front.lumen.verify
import oct_front.spectrum.ops
import oct_heap.trusted
import oct_platform.cpu
import oct_platform.vm
import masm
import masm_x64
import tier
import tuning

struct TupNoChildren {
    unused: u8
}

impl verify.ChildCaptures for TupNoChildren {
    Captures(&self, fn_index: u32): ?[]lumen.CaptureDesc from self {
        return none
    }
}

TupFillCodeSpace(space: &vm.CodeSpace): vm.CodeSpaceError!void {
    var guard := space.Lock()
    defer guard.Unlock()
    // Chunk zero belongs to the region. Hold every remaining chunk until teardown.
    for _ in 1..vm.CodeRegionBytes / vm.CodeChunkBytes {
        _ = try guard.NewChunk()
    }
}

TupNoEmitter(op: ops.Op): ?glint.GlintEmitter {
    return none
}

TupCompileError(a: &Arena, table: &trusted.CodeTable, job: &tier.TierCompileRequest,
    reservation: trusted.CodeObjectReservation, input: &glint.GlintCompileInput, lookup: glint.GlintLookup): ?layout.CompileErrorKind {
    return match TierUpGlint(a, table, job, reservation, input, lookup) {
        ok(_) { none }
        err(e) { some(e.kind) }
    }
}

test "J03a in-agent Glint prepares two verified functions and fails both on one exhausted batch" (sys: &System) {
    a := sys.arena
    var res_table := vm.ReservationTable.New(a)
    var space := trusted.TrustedSpace.New(a, mut res_table, 41, 1024 * 1024).Must()
    var pool := trusted.TrustedPool.New(mut space, &res_table)
    var alloc := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    (table, cap) := trusted.CodeTable.NewWithVerifyCap(16, 16).Must()
    var ct := table
    var build := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 1)
    ret := [lumen.OpReg(1)]
    _ = build.Emit(ops.Op.Return, &ret).Must()
    record := build.Build().Must()
    first := lumen.MakeFunction(mut ct, &alloc, a, &record).Must()
    var build_second := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 1)
    build_second.SetRegisters(0, 1)
    tmp := [lumen.OpReg(2)]
    _ = build_second.Emit(ops.Op.LdUndef, &tmp).Must()
    _ = build_second.Emit(ops.Op.Return, &tmp).Must()
    other_record := build_second.Build().Must()
    second := lumen.MakeFunction(mut ct, &alloc, a, &other_record).Must()
    r1 := ct.ReserveCodeObject(trusted.CodeKindGlintFn).Must()
    r2 := ct.ReserveCodeObject(trusted.CodeKindGlintFn).Must()
    img := lumen.WriteImage(a, &other_record).Must()
    wrong_frame := ct.AllocLumenFunction(&alloc, img, other_record.param_count, 0).Must()

    // Both Ray functions cross the threshold before this agent drains its pending batch.
    var block := trusted.AgentBlock.NewUnpublished().Must()
    var agent := block.Split()
    budgets := trusted.TierBudgetTable.New(agent.AgentPoke(), ct.MaxLen(), ct.CommittedLen()).Must()
    Assert(budgets.Install(agent.CxMut()))
    s1 := budgets.SlotOf(agent.Cx(), first)
    s2 := budgets.SlotOf(agent.Cx(), second)
    state1 := tier.TierState.New()
    state2 := tier.TierState.New()
    opts := tier.TierOptions.Default()
    budget1 := tier.TierBudgetInput(function_index: first, prior_refill: 0, function_kind: trusted.CodeKindRay, has_debug_copy: false)
    budget2 := tier.TierBudgetInput(function_index: second, prior_refill: 0, function_kind: trusted.CodeKindRay, has_debug_copy: false)
    units := Trunc[i32](tuning.TierGlintThreshold)
    Assert(s1.Spend(units) && s2.Spend(units))
    d1 := tier.TierOnBudget(s1, &budget1, &opts, &state1).Must()
    d2 := tier.TierOnBudget(s2, &budget2, &opts, &state2).Must()
    q1 := d1.request.Must()
    q2 := d2.request.Must()

    // Compilation needs the exact, still-pending reservation and a live verified record.
    i1 := glint.GlintCompileInput(function_index: first, code_object_index: r1.Index(), ic_table: 0,
        features: cpu.FeatureSet.V2, scratch_slots: 0)
    i2 := glint.GlintCompileInput(function_index: second, code_object_index: r2.Index(), ic_table: 0,
        features: cpu.FeatureSet.V2, scratch_slots: 0)
    emitters := glint_gen.LookupGlintEmitter
    Assert(TupCompileError(a, &ct, &q1, r1, &i1, emitters).Must() == layout.CompileErrorKind.Verify)
    var verifier := verify.Verifier.New(a)
    limits := verify.Limits(intrinsics: 0, runtime_fns: 0, messages: 0, module_vars: 0)
    children := TupNoChildren(unused: 0)
    verify.VerifyAndPublish(mut verifier, a, &cap, ct.States(), first, &limits, &children).Must()
    verify.VerifyAndPublish(mut verifier, a, &cap, ct.States(), second, &limits, &children).Must()
    verify.VerifyAndPublish(mut verifier, a, &cap, ct.States(), wrong_frame, &limits, &children).Must()
    Assert(TupCompileError(a, &ct, &q1, r2, &i1, emitters).Must() == layout.CompileErrorKind.Internal)
    Assert(TupCompileError(a, &ct, &q1, r2, &i2, emitters).Must() == layout.CompileErrorKind.Internal)
    Assert(TupCompileError(a, &ct, &q2, r2, &i2, TupNoEmitter).Must() == layout.CompileErrorKind.Unsupported)

    {
        var foreign_table := trusted.CodeTable.New(16, 16).Must()
        defer foreign_table.Release()
        _ = foreign_table.AllocRayFunction(0, 0).Must()
        _ = foreign_table.AllocRayFunction(0, 0).Must()
        foreign := foreign_table.ReserveCodeObject(trusted.CodeKindGlintFn).Must()
        Assert(foreign.Index() == r1.Index())
        Assert(TupCompileError(a, &ct, &q1, foreign, &i1, emitters).Must() == layout.CompileErrorKind.Internal)
        Assert(foreign_table.CancelCodeObjectReservation(foreign))
    }

    var bad_input := i1
    bad_input.function_index = first + ct.CommittedLen()
    alias_job := tier.TierCompileRequest(function_index: bad_input.function_index)
    Assert(ct.GetFunction(bad_input.function_index).IsSome())
    Assert(TupCompileError(a, &ct, &alias_job, r1, &bad_input, emitters).Must() == layout.CompileErrorKind.Verify)
    bad_input.function_index = wrong_frame
    bad_job := tier.TierCompileRequest(function_index: wrong_frame)
    Assert(TupCompileError(a, &ct, &bad_job, r1, &bad_input, emitters).Must() == layout.CompileErrorKind.Verify)

    code1 := TierUpGlint(a, &ct, &q1, r1, &i1, emitters).Must()
    code2 := TierUpGlint(a, &ct, &q2, r2, &i2, emitters).Must()
    Assert(code1.features == i1.features && code2.features == i2.features)
    Assert(code1.pc_pairs.Len() == 1 && code2.pc_pairs.Len() == 2)

    {
        inst := CodeInstaller.New(sys.heap.Alloc(), 1).Must()
        defer inst.Release()
        var cluster := ClusterCode.New(sys.heap.Alloc(), 41).Must()
        TupFillCodeSpace(inst.Space()).Must()

        tables: [0]u64 = []
        objs := [
            InstallObject(kind: trusted.CodeKindGlintFn, code: code1.bytes, relocs: code1.relocs, record_tables: &tables,
                code_index: r1.Index(), lead_granules: 0),
            InstallObject(kind: trusted.CodeKindGlintFn, code: code2.bytes, relocs: code2.relocs, record_tables: &tables,
                code_index: r2.Index(), lead_granules: 0),
        ]
        reservations := [r1, r2]
        cluster.PlaceReserved(&inst, &ct, &objs, &reservations).Must()
        for placed in cluster.Placed() {
            Assert(placed.failed.Must() == layout.CompileErrorKind.CodeSpace && placed.start == 0)
        }
        cluster.Commit(&inst, mut ct).Must()
        Assert(cluster.Records().Len() == 0)
        Assert(ct.GetCodeObject(r1.Index()).IsNone() && ct.GetCodeObject(r2.Index()).IsNone())
        Assert(ct.CancelCodeObjectReservation(r1) && ct.CancelCodeObjectReservation(r2))
        Assert(TupCompileError(a, &ct, &q1, r1, &i1, emitters).Must() == layout.CompileErrorKind.Internal)
        Assert(ct.GetFunction(first).Must().Kind() == trusted.CodeKindRay && ct.GetFunction(second).Must().Kind() == trusted.CodeKindRay)
        cluster.Release()
    }

    state1.TierFinishGlint(true)
    state2.TierFinishGlint(true)
    d1.TierRefill()
    d2.TierRefill()
    Assert(state1.TierGlintFailures() == 1 && state2.TierGlintFailures() == 1)
    Assert(s1.Load().budget == d1.refill && s2.Load().budget == d2.refill)
    var retry_input := budget2
    retry_input.prior_refill = Trunc[u16](d2.refill)
    Assert(s2.Spend(tuning.TierBudgetRefill))
    retry := tier.TierOnBudget(s2, &retry_input, &opts, &state2).Must()
    retry_job := retry.request.Must()
    // Retry with a fresh index and check the staged code-object publication without entering it.
    reservation := ct.ReserveCodeObject(trusted.CodeKindGlintFn).Must()
    var compile_input := i2
    compile_input.code_object_index = reservation.Index()
    code_spectre := TierUpGlintWithOptions(
        a, &ct, &retry_job, reservation, &compile_input, emitters,
        glint.GlintCompileOptions(spectre_index_mask: true, abi: masm.ShimAbi.Win64, full_entry: false),
    ).Must()
    code := TierUpGlint(a, &ct, &retry_job, reservation, &compile_input, emitters).Must()
    Assert(code_spectre.bytes.Len() == code.bytes.Len())
    {
        var retry_inst := CodeInstaller.New(sys.heap.Alloc(), 1).Must()
        defer retry_inst.Release()
        shims := ShimBodyTable()
        retry_inst.SetShims(&shims).Must()
        var retry_cluster := ClusterCode.New(sys.heap.Alloc(), 41).Must()
        retry_cluster.SetSharedStubs(BuildAdapterStubs(a).Must()).Must()
        ic: [1]u64 = [0]
        ready := [InstallObject(kind: trusted.CodeKindGlintFn, code: code.bytes, relocs: code.relocs, record_tables: &ic,
            code_index: reservation.Index(), lead_granules: 0)]
        fresh := [reservation]
        retry_cluster.PlaceReserved(&retry_inst, &ct, &ready, &fresh).Must()
        placed := retry_cluster.Placed()[0]
        Assert(placed.failed.IsNone() && placed.code_index == reservation.Index() && placed.start != 0)
        Assert(ct.GetCodeObject(placed.code_index).IsNone() && vm.CodeMapLookup(placed.start).IsNone())
        retry_cluster.Commit(&retry_inst, mut ct).Must()
        range := vm.CodeMapLookup(placed.start).Must()
        Assert(range.code_index == reservation.Index() && range.cluster_id == 41 && range.start == placed.start)
        Assert(range.end - range.start == u64(placed.length) && ct.GetCodeObject(placed.code_index).Must().EntryAddr() == placed.start)
        Assert(ct.GetFunction(second).Must().Kind() == trusted.CodeKindRay)
        Assert(InstTestLeAt(placed.start + 5, 4) == u64(reservation.Index() | (layout.FrameKindGlint << layout.DescriptorKindShift)))
        var saw_function_index := false
        for r in code.relocs {
            if r.kind == masm_x64.RelocKind.Imm32Function {
                Assert(InstTestLeAt(placed.start + u64(r.at), 4) == u64(second))
                saw_function_index = true
            }
        }
        Assert(saw_function_index)
        retry_cluster.Release()
    }
    state2.TierFinishGlint(false)
    retry.TierRefill()
    Assert(budgets.Uninstall(agent.CxMut()))
    budgets.Release()
    _ = block.Free()
    Assert(ct.FreeImages(&alloc) == 3)
    ct.ReleaseWithVerifyCap(cap)
    Assert(alloc.Release().leaked_blocks == 0)
    pool.Close()
    Assert(space.Teardown(mut res_table) == 0)
    res_table.Close()
}
