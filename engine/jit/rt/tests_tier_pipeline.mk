// Why: The safe tiering pipeline connecting Helios, IC templates, and regex JIT needs end-to-end integration and guard tests.
// What: Tests for Helios O1/O2 CompileBytecodePipeline, icc TemplateCache/linking, rx Compile/TierRxSession, Spectre masking, and rollback on errors.
// How: Drives deterministic stepped compiles, verifies constant blinding and pool exclusion from CodeMap, tests cache-poisoning prevention, and checks interrupt/limit handling.

import helios
import helios_ir
import helios_x64
import icc
import layout
import oct_base.sync
import oct_exec.ic
import oct_exec.regex
import oct_exec.runtime
import oct_front.lumen
import oct_front.lumen.verify
import oct_front.prism.regexp
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.cx
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_platform.cpu
import oct_platform.vm
import masm_x64
import rx
import tier
import tuning
import verify_rel

struct TpNoChildren {
    unused: u8
}

impl verify.ChildCaptures for TpNoChildren {
    Captures(&self, fn_index: u32): ?[]lumen.CaptureDesc from self {
        _ = fn_index
        return none
    }
}

struct TpNoCallees {
    unused: u8
}

impl helios.InlineCallees for TpNoCallees {
    Callee(&self, fn_index: u32): ?helios.InlineCallee from self {
        _ = fn_index
        return none
    }
}

struct TpPlainLowering {
    unused: u8
}

impl helios.BuildLowering for TpPlainLowering {
    Lower[V: helios.ValidityCells](mut self, b: mut helios.Builder, g: mut helios_ir.Graph, cells: &V, ins: &lumen.DecodedInstr): layout.CompileError!helios_ir.NodeId {
        _ = cells
        blk := b.Block()
        if ins.op == ops.Op.LdInt {
            c := try g.AddImm(blk, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.BoxInt32(Trunc[i32](ins.operands[1].val)), helios_ir.NoInputs)
            try b.SetReg(int(ins.operands[0].val), c)
            return helios_ir.NoNode
        }
        if ins.op == ops.Op.AddImm {
            v := try b.Reg(int(ins.operands[1].val))
            ux := try g.Add(blk, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, &[v])
            k := try g.AddImm(blk, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, Trunc[u64](ins.operands[2].val) & 0xFFFF_FFFF, helios_ir.NoInputs)
            sum := try g.Add(blk, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, &[ux, k])
            bx := try g.Add(blk, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, &[sum])
            try b.SetReg(int(ins.operands[0].val), bx)
            return helios_ir.NoNode
        }
        fail layout.CompileError(kind: layout.CompileErrorKind.Unsupported)
    }
}

TpIcOp1(op: sem.StepOp, dst: u8, a0: icc.StubOpArg): icc.StubOp {
    return icc.MakeStubOp(op, dst, &[a0])
}

TpIcOp2(op: sem.StepOp, dst: u8, a0: icc.StubOpArg, a1: icc.StubOpArg): icc.StubOp {
    return icc.MakeStubOp(op, dst, &[a0, a1])
}

TpReadLe32(bs: []u8): i32 {
    u := u32(bs[0]) | (u32(bs[1]) << 8) | (u32(bs[2]) << 16) | (u32(bs[3]) << 24)
    return Trunc[i32](u)
}

TpHasBytes(haystack: []u8, needle: []u8): bool {
    if needle.Len() == 0 || haystack.Len() < needle.Len() {
        return false
    }
    end := haystack.Len() - needle.Len() + 1
    for i in 0..end {
        var eq := true
        for j in 0..needle.Len() {
            if haystack[i + j] != needle[j] {
                eq = false
                break
            }
        }
        if eq {
            return true
        }
    }
    return false
}

TpBytesEqual(x: []u8, y: []u8): bool {
    if x.Len() != y.Len() {
        return false
    }
    for i in 0..x.Len() {
        if x[i] != y[i] {
            return false
        }
    }
    return true
}

TpVerifyDisasm(sys: &System, a: &Arena, code: []u8, forbid_calls: bool): layout.CompileError!void {
    out := masm_x64.Disassemble(sys, code, false) else {
        fail layout.CompileError.Internal()
    }
    if !out.found {
        if masm_x64.ObjdumpRequired(sys) {
            fail layout.CompileError.Internal()
        }
        return
    }
    if out.text.Len() == 0 {
        fail layout.CompileError.Verify()
    }
    var sub := a.Sub() else {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    defer sub.Free()
    lines := masm_x64.Instructions(&sub, out.text) else {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    if lines.Len() == 0 {
        fail layout.CompileError.Verify()
    }
    for l in lines.Items() {
        if l == "<none>" || l == "" || (forbid_calls && l.StartsWith("call")) {
            fail layout.CompileError.Verify()
        }
    }
}

TpVerifyHeliosArtifact(sys: &System, a: &Arena, art: &helios_x64.CompiledPipelineCode, expect_keep_argc: bool): layout.CompileError!void {
    if art.code_len <= 0 || art.code_len > art.bytes.Len() {
        fail layout.CompileError.Verify()
    }
    try verify_rel.VerifyAlloc(&art.func, &art.alloc, a)
    try verify_rel.VerifyJ27(&art.func, &art.alloc)
    et := helios.ExitTable.Open(art.exit_bytes) else {
        fail layout.CompileError.Verify()
    }
    if et.Count() != art.exit_count {
        fail layout.CompileError.Verify()
    }
    maps := stack.StackMaps.Of(art.smap_words)
    var code_obj_relocs := 0
    for r in art.relocs {
        if r.kind == masm_x64.RelocKind.Imm32CodeObject {
            code_obj_relocs += 1
        } else if r.kind == masm_x64.RelocKind.ShimSlot && maps.Lookup(r.at + 4).IsNone() {
            fail layout.CompileError.Verify()
        }
    }
    if code_obj_relocs < 1 {
        fail layout.CompileError.Verify()
    }
    if expect_keep_argc {
        if art.exit_count < 1 || art.alloc.ExitCount() < 1 {
            fail layout.CompileError.Verify()
        }
        ex := art.alloc.ExitAt(0)
        recipes := art.alloc.ExitRecipes(ex)
        if recipes.Len() <= helios_ir.FsArgc || recipes[helios_ir.FsArgc].tag != helios_ir.RecipeTag.Keep {
            fail layout.CompileError.Verify()
        }
    }
    try TpVerifyDisasm(sys, a, art.Text(), false)
}

test "TierPipeline Helios O1/O2 CompileBytecodePipeline, EnterDefault Keep exits, budget=1, Limit, and CodeInstaller" (sys: &System) {
    a := sys.arena
    var res_table := vm.ReservationTable.New(a)
    var space := trusted.TrustedSpace.New(a, mut res_table, 51, 1024 * 1024).Must()
    var pool := trusted.TrustedPool.New(mut space, &res_table)
    var alloc := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    (table, cap) := trusted.CodeTable.NewWithVerifyCap(16, 16).Must()
    var ct := table

    // Function 0: 0 params, LdInt 17 + AddImm 19 + Return (folds in O1/O2).
    var cb_fold := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 0)
    cb_fold.SetRegisters(2, 2)
    sf := cb_fold.AllocSlot(sem.SlotKind.Arith).Must()
    _ = cb_fold.Emit(ops.Op.LdInt, &[lumen.OpReg(1), lumen.OpImm(17)]).Must()
    _ = cb_fold.Emit(ops.Op.AddImm, &[lumen.OpReg(1), lumen.OpReg(1), lumen.OpImm(19), lumen.OpSlot(sf)]).Must()
    _ = cb_fold.Emit(ops.Op.Return, &[lumen.OpReg(1)]).Must()
    rec_fold := cb_fold.Build().Must()
    fn_fold := lumen.MakeFunction(mut ct, &alloc, a, &rec_fold).Must()

    // Function 1: 1 param, AddImm with generic fallback (surviving CallGeneric exit with EnterDefault ParamArgc -> Keep).
    var cb_exit := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 1)
    cb_exit.SetRegisters(2, 2)
    se := cb_exit.AllocSlot(sem.SlotKind.Arith).Must()
    _ = cb_exit.Emit(ops.Op.AddImm, &[lumen.OpReg(2), lumen.OpReg(1), lumen.OpImm(1), lumen.OpSlot(se)]).Must()
    _ = cb_exit.Emit(ops.Op.Return, &[lumen.OpReg(2)]).Must()
    rec_exit := cb_exit.Build().Must()
    fn_exit := lumen.MakeFunction(mut ct, &alloc, a, &rec_exit).Must()

    // Function 2: unverified function to test panic-free compile refusal.
    fn_unverified := lumen.MakeFunction(mut ct, &alloc, a, &rec_exit).Must()

    var verifier := verify.Verifier.New(a)
    vlim := verify.Limits(intrinsics: 0, runtime_fns: 0, messages: 0, module_vars: 0)
    children := TpNoChildren(unused: 0)
    verify.VerifyAndPublish(mut verifier, a, &cap, ct.States(), fn_fold, &vlim, &children).Must()
    verify.VerifyAndPublish(mut verifier, a, &cap, ct.States(), fn_exit, &vlim, &children).Must()

    var prof_int := [helios.BuildEmptyProfile()]
    prof_int[0].types = sem.FbInt32
    var prof_gen := [helios.BuildEmptyProfile()]
    cells := helios.PipelineNoCells(unused: 0)
    src := helios.LowStubSource(unused: 0)

    // Unverified function fails cleanly with Verify without panicking.
    bad_job := TierHeliosJob.Default(fn_unverified, helios.PipelineMode.O2)
    match TierUpHeliosBytecode(a, &ct, &bad_job, &prof_gen, src, cells, 0) {
        ok(_) { Assert(false) }
        err(e) { Assert(e.kind == layout.CompileErrorKind.Verify) }
    }

    // Drive tier.TierOnBudget -> TierRunHeliosJob for O1 and O2 with EnterDefault surviving exits and budget=1 parity.
    var block := trusted.AgentBlock.NewUnpublished().Must()
    var agent := block.Split()
    budgets := trusted.TierBudgetTable.New(agent.AgentPoke(), ct.MaxLen(), ct.CommittedLen()).Must()
    Assert(budgets.Install(agent.CxMut()))
    slot_exit := budgets.SlotOf(agent.Cx(), fn_exit)
    state_exit := tier.TierState.New()
    topts := tier.TierOptions.Default()
    b_in := tier.TierBudgetInput(function_index: fn_exit, prior_refill: 0, function_kind: trusted.CodeKindRay, has_debug_copy: false)
    Assert(slot_exit.Spend(Trunc[i32](tuning.TierGlintThreshold)))
    dec := tier.TierOnBudget(slot_exit, &b_in, &topts, &state_exit).Must()
    req := dec.request.Must()
    dec.TierRefill()

    var inst := CodeInstaller.New(sys.heap.Alloc(), 2).Must()
    shims := ShimBodyTable()
    inst.SetShims(&shims).Must()
    var cluster := ClusterCode.New(sys.heap.Alloc(), 51).Must()
    cluster.SetSharedStubs(BuildAdapterStubs(a).Must()).Must()

    for mode in [helios.PipelineMode.O1, helios.PipelineMode.O2] {
        for abi in [helios_ir.Abi.Win64, helios_ir.Abi.SysV] {
            var job_step := TierHeliosJob.Default(fn_exit, mode)
            job_step.abi = abi
            job_step.default_entry = abi == helios_ir.Abi.Win64
            job_step.step_budget = 1

            var job_fast := job_step
            job_fast.step_budget = helios.DefaultStepBudget

            // First compile with budget=1 and verify surviving EnterDefault FsArgc=Keep exit!
            res_step := TierUpHeliosBytecode(a, &ct, &job_step, &prof_gen, src, cells, 0).Must()
            res_fast := TierUpHeliosBytecode(a, &ct, &job_fast, &prof_gen, src, cells, 0).Must()
            Assert(res_step.artifact.pipeline_work == res_fast.artifact.pipeline_work)
            Assert(TpBytesEqual(res_step.artifact.bytes, res_fast.artifact.bytes))
            TpVerifyHeliosArtifact(sys, a, &res_step.artifact, true).Must()
        }
    }

    // Mismatched request/job fails cleanly and marks TierState failure; tight work_limit abandons with Limit.
    wrong_req := tier.TierCompileRequest(function_index: fn_fold)
    var ok_job_o2 := TierHeliosJob.Default(fn_exit, helios.PipelineMode.O2)
    match TierRunHeliosJob(a, &ct, &wrong_req, &state_exit, &ok_job_o2, &prof_gen, src, cells, 0) {
        ok(_) { Assert(false) }
        err(e) { Assert(e.kind == layout.CompileErrorKind.Internal) }
    }
    Assert(state_exit.TierGlintFailures() == 1)

    Assert(slot_exit.Spend(tuning.TierBudgetRefill))
    var b_in2 := b_in
    b_in2.prior_refill = Trunc[u16](dec.refill)
    dec2 := tier.TierOnBudget(slot_exit, &b_in2, &topts, &state_exit).Must()
    req2 := dec2.request.Must()
    dec2.TierRefill()

    var tight_job := ok_job_o2
    tight_job.limits.work_limit = 2
    match TierRunHeliosJob(a, &ct, &req2, &state_exit, &tight_job, &prof_gen, src, cells, 0) {
        ok(_) { Assert(false) }
        err(e) { Assert(e.kind == layout.CompileErrorKind.Limit) }
    }
    Assert(state_exit.TierGlintFailures() == 2)

    // Successful TierUpHeliosBytecode + TierInstallHelios publishes CodeKindFnHeliosO2 in CodeTable & CodeMap
    // and patches the sealed Imm32CodeObject prologue descriptor to match placed.code_index.
    res_o2 := TierUpHeliosBytecode(a, &ct, &ok_job_o2, &prof_gen, src, cells, 0).Must()
    placed := TierInstallHelios(mut cluster, &inst, mut ct, &res_o2).Must()
    Assert(placed.failed.IsNone() && placed.start != 0 && placed.length == Trunc[u32](res_o2.artifact.code_len))
    want_desc := u64(placed.code_index | (layout.FrameKindHelios << layout.DescriptorKindShift))
    Assert(InstTestLeAt(placed.start + 5, 4) == want_desc)
    entry_o2 := ct.GetFunction(fn_exit).Must()
    Assert(entry_o2.Kind() == trusted.CodeKindFnHeliosO2 && entry_o2.EntryAddr() == placed.start && entry_o2.CodeIndex() == placed.code_index)
    range := vm.CodeMapLookup(placed.start).Must()
    Assert(range.code_index == placed.code_index && range.cluster_id == 51 && range.end - range.start == u64(placed.length))

    // Folded O1/O2 compile + stepped TierHeliosStepJob budget=1 & Limit abandonment.
    fold_job := TierHeliosJob.Default(fn_fold, helios.PipelineMode.O1)
    res_fold := TierUpHeliosBytecode(a, &ct, &fold_job, &prof_int, src, cells, 0).Must()
    TpVerifyHeliosArtifact(sys, a, &res_fold.artifact, false).Must()

    fold_input := helios.CompileInput(rec: &rec_fold, profiles: &prof_int)
    callees := TpNoCallees(unused: 0)
    low := TpPlainLowering(unused: 0)
    for mode in [helios.PipelineMode.O1, helios.PipelineMode.O2] {
        limits := match mode {
            .O1 { helios.PipelineLimits.O1() }
            .O2 { helios.PipelineLimits.O2() }
        }
        var sj := TierHeliosStepJob.New(a, &fold_input, low, &callees, cells, mode, DefaultHeliosAbi(), limits, fn_fold, 0).Must()
        for {
            if sj.Step(1).Must() == helios.StepResult.Done {
                break
            }
        }
        Assert(sj.IsDone() && sj.Work() > 0)

        tight_lim := helios.PipelineLimits(work_limit: 2, max_nodes: 20_000, bta_limit: helios.BacktrackWorkLimit)
        var sj_lim := TierHeliosStepJob.New(a, &fold_input, low, &callees, cells, mode, DefaultHeliosAbi(), tight_lim, fn_fold, 0).Must()
        var hit_limit := false
        for {
            _ = sj_lim.Step(1) else err {
                Assert(err.kind == layout.CompileErrorKind.Limit)
                hit_limit = true
                break
            }
        }
        Assert(hit_limit && !sj_lim.IsDone())
    }

    _ = req
    cluster.Release()
    inst.Release()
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

test "TierPipeline icc TemplateCache, CompileStub, RelocateTemplate, LinkStubChain, and ClusterCode" (sys: &System) {
    a := sys.arena

    ops_get := [
        TpIcOp1(sem.StepOp.GuardObject, 0, icc.OperandArg(0)),
        TpIcOp1(sem.StepOp.LoadShape, 1, icc.RegArg(0)),
        TpIcOp2(sem.StepOp.GuardShape, icc.NoStubReg, icc.RegArg(0), icc.ParamArg(0)),
        TpIcOp2(sem.StepOp.LoadSlot, 2, icc.RegArg(0), icc.ParamArg(1)),
        TpIcOp1(sem.StepOp.ReturnVal, icc.NoStubReg, icc.RegArg(2)),
    ]
    wire_get := icc.EncodeStubOps(a, &ops_get).Must()

    ops_str := [
        TpIcOp1(sem.StepOp.GuardString, 0, icc.OperandArg(0)),
        TpIcOp1(sem.StepOp.StrLen16, 1, icc.RegArg(0)),
        TpIcOp1(sem.StepOp.BoxInt32, 2, icc.RegArg(1)),
        TpIcOp1(sem.StepOp.ReturnVal, icc.NoStubReg, icc.RegArg(2)),
    ]
    wire_str := icc.EncodeStubOps(a, &ops_str).Must()

    no_args: [0]icc.StubOpArg = []
    ops_bool := [
        TpIcOp1(sem.StepOp.GuardBool, 0, icc.OperandArg(0)),
        TpIcOp1(sem.StepOp.GuardTrue, icc.NoStubReg, icc.RegArg(0)),
        icc.MakeStubOp(sem.StepOp.Null, 1, &no_args),
        TpIcOp1(sem.StepOp.ReturnVal, icc.NoStubReg, icc.RegArg(1)),
    ]
    wire_bool := icc.EncodeStubOps(a, &ops_bool).Must()

    var pool := List[u8].New(a)
    off_get := Trunc[u32](pool.Len())
    pool.Extend(wire_get.Items()).Must()
    off_str := Trunc[u32](pool.Len())
    pool.Extend(wire_str.Items()).Must()
    off_bool := Trunc[u32](pool.Len())
    pool.Extend(wire_bool.Items()).Must()

    rec_get0 := ic.StubRecord(next: ic.GenericStub, template: ic.UncompiledTemplate, ops: off_get, case_id: 1,
        kind: ic.StubKindGet, op_count: Trunc[u8](ops_get.Len()), param_count: 2, chain_len: 1, params: [10, 0, 0, 0, 0])
    rec_get1 := ic.StubRecord(next: ic.GenericStub, template: ic.UncompiledTemplate, ops: off_get, case_id: 2,
        kind: ic.StubKindGet, op_count: Trunc[u8](ops_get.Len()), param_count: 2, chain_len: 1, params: [20, 1, 0, 0, 0])
    rec_str := ic.StubRecord(next: ic.GenericStub, template: ic.UncompiledTemplate, ops: off_str, case_id: 3,
        kind: ic.StubKindGet, op_count: Trunc[u8](ops_str.Len()), param_count: 0, chain_len: 1, params: [0; 5])
    rec_bool := ic.StubRecord(next: ic.GenericStub, template: ic.UncompiledTemplate, ops: off_bool, case_id: 4,
        kind: ic.StubKindGet, op_count: Trunc[u8](ops_bool.Len()), param_count: 0, chain_len: 1, params: [0; 5])

    for abi in [icc.IcAbi.Win64, icc.IcAbi.SysV] {
        var cache := TierIcCache.NewWithCap(a, abi, icc.DefaultIcTargets(), 2)
        Assert(cache.Cap() == 2 && !cache.IsFull())

        c0 := cache.CompileRecord(a, &rec_get0, pool.Items()).Must()
        c1 := cache.CompileRecord(a, &rec_get1, pool.Items()).Must()
        c2 := cache.CompileRecord(a, &rec_str, pool.Items()).Must()
        c3 := cache.CompileRecord(a, &rec_bool, pool.Items()).Must()

        TierIcCompiled(lookup: l0, template: t0_opt) := c0
        TierIcCompiled(lookup: l1, template: t1_opt) := c1
        TierIcCompiled(lookup: l2, template: t2_opt) := c2
        Assert(l0.kind == icc.CacheLookupKind.Inserted && l1.kind == icc.CacheLookupKind.Hit && l1.template_id == l0.template_id)
        Assert(l2.kind == icc.CacheLookupKind.Inserted && l2.template_id != l0.template_id && cache.IsFull())
        Assert(c3.lookup.kind == icc.CacheLookupKind.InterpretFallback && c3.template.IsNone())

        t0 := t0_opt.Must()
        t1 := t1_opt.Must()
        t2 := t2_opt.Must()
        fb := cache.CompileInterpretFallback(a).Must()
        Assert(fb.miss_site.IsSome())

        // Relocate and link a 3-stub miss chain ending at fallback_addr.
        base: u64 = 0x2000_0000
        off0: u32 = 0
        off1: u32 = 0x100
        off2: u32 = 0x200
        fallback_addr: u64 = base + 0x3000
        var chunk := List[u8].New(a)
        chunk.Resize(0x400, 0xCC).Must()
        reach := masm_x64.Reach(chunk: base, chunk_len: 0x1_0000, far: false)

        var sh0 := List[u64].New(a)
        for _ in t0.Relocs() {
            sh0.Push(base + 0x1000).Must()
        }
        var sh1 := List[u64].New(a)
        for _ in t1.Relocs() {
            sh1.Push(base + 0x1000).Must()
        }
        var sh2 := List[u64].New(a)
        for _ in t2.Relocs() {
            sh2.Push(base + 0x1000).Must()
        }
        cb := chunk.ItemsMut()
        cache.Relocate(&t0, mut cb[0..t0.Bytes().Len()], base + u64(off0), sh0.Items(), &reach).Must()
        cache.Relocate(&t1, mut cb[0x100..0x100 + t1.Bytes().Len()], base + u64(off1), sh1.Items(), &reach).Must()
        cache.Relocate(&t2, mut cb[0x200..0x200 + t2.Bytes().Len()], base + u64(off2), sh2.Items(), &reach).Must()

        s0 := t0.miss_site.Must()
        s1 := t1.miss_site.Must()
        s2 := t2.miss_site.Must()
        offsets: [3]u32 = [off0, off1, off2]
        sites: [3]u32 = [s0, s1, s2]
        cache.LinkChain(cb, base, &offsets, &sites, fallback_addr).Must()

        want0 := masm_x64.Rel32(base + u64(off0 + s0), base + u64(off1)).Must()
        want1 := masm_x64.Rel32(base + u64(off1 + s1), base + u64(off2)).Must()
        want2 := masm_x64.Rel32(base + u64(off2 + s2), fallback_addr).Must()
        Assert(TpReadLe32(chunk.Items()[Cast[int](off0 + s0)..Cast[int](off0 + s0) + 4]) == want0)
        Assert(TpReadLe32(chunk.Items()[Cast[int](off1 + s1)..Cast[int](off1 + s1) + 4]) == want1)
        Assert(TpReadLe32(chunk.Items()[Cast[int](off2 + s2)..Cast[int](off2 + s2) + 4]) == want2)
        TpVerifyDisasm(sys, a, chunk.Items()[0..t0.code_len], false).Must()

        // Malformed StubRecord fails cleanly via IccError and increments compile_failures.
        bad_rec := ic.StubRecord(next: 0, template: 0, ops: 0, case_id: 1, kind: 99, op_count: 1, param_count: 0, chain_len: 1, params: [0; 5])
        match cache.CompileRecord(a, &bad_rec, pool.Items()) {
            ok(_) { Assert(false) }
            err(e) { Assert(e.kind == icc.IccErrorKind.InvalidStub) }
        }
        Assert(cache.metrics.lookups == 4 && cache.metrics.cache_hits == 1 && cache.metrics.cache_inserts == 2)
        Assert(cache.metrics.interpret_fallbacks == 1 && cache.metrics.compiled_stubs == 4)
        Assert(cache.metrics.relocated_templates == 3 && cache.metrics.linked_chains == 1 && cache.metrics.compile_failures == 1)
    }

    // Install compiled IC template into ClusterCode as CodeKindIcStub.
    inst_targets := icc.IcTargets(
        miss_stub: 0,
        interpret_stub: 1,
        accessor_stub: 2,
        chain_via_table: false,
        stub_table_id: icc.DefaultStubTableClusterId,
        stub_table_mask: icc.DefaultStubTableMask,
    )
    var cache_inst := TierIcCache.New(a, DefaultIcAbi(), inst_targets)
    comp := cache_inst.CompileRecord(a, &rec_get0, pool.Items()).Must()
    TierIcCompiled(lookup: _, template: tmpl_opt) := comp
    tmpl := tmpl_opt.Must()
    var ct := trusted.CodeTable.New(16, 16).Must()
    {
        var inst := CodeInstaller.New(sys.heap.Alloc(), 1).Must()
        defer inst.Release()
        shims := ShimBodyTable()
        inst.SetShims(&shims).Must()
        var cluster := ClusterCode.New(sys.heap.Alloc(), 52).Must()
        cluster.SetSharedStubs(BuildAdapterStubs(a).Must()).Must()
        empty_tables: [0]u64 = []
        objs := [TierIcInstallObject(&tmpl, &empty_tables)]
        cluster.Install(&inst, mut ct, &objs).Must()
        placed := cluster.Placed()[0]
        Assert(placed.failed.IsNone() && placed.start != 0)
        Assert(ct.GetCodeObject(placed.code_index).Must().Kind() == trusted.CodeKindIcStub)
        Assert(vm.CodeMapLookup(placed.start).Must().code_index == placed.code_index)
        cluster.Release()
    }
    ct.Release()
}

test "TierPipeline rx Compile, SX15 key check, StackFull/TERM/Budget hooks, G1 refusal, and TierHooks" (sys: &System) {
    a := sys.arena

    parsed_lit := regexp.Parse(a, "XYZ12345ABCD(\\d+)", "").Must()
    prog_lit := regex.Compile(a, &parsed_lit).Must()
    parsed_bt := regexp.Parse(a, "(z)((a+)?(b+)?(c))*", "").Must()
    prog_bt := regex.CompileBacktrack(a, &parsed_bt).Must()

    // 1. Blinding: blinding_key == 0 is refused cleanly with CompileErrorKind.Internal.
    zero_cfg := TierRxConfig.Default(rx.Abi.Win64, 0)
    match CompileRegexProgram(a, &prog_lit, &zero_cfg) {
        ok(_) { Assert(false) }
        err(e) { Assert(e.kind == layout.CompileErrorKind.Internal) }
    }

    // 2. Panic-free refusal on unsupported feature (case-insensitive backreference) and malformed program.
    parsed_bref := regexp.Parse(a, "(a)\\1", "i").Must()
    prog_bref := regex.CompileBacktrack(a, &parsed_bref).Must()
    cfg_host := TierRxConfig.ForHost(rx.DefaultBlindingKey)
    match CompileRegexProgram(a, &prog_bref, &cfg_host) {
        ok(_) { Assert(false) }
        err(e) { Assert(e.kind == layout.CompileErrorKind.Unsupported) }
    }
    no_insts: [0]regex.Inst = []
    no_sets: [0]regex.Set = []
    no_ranges: [0]regex.Range = []
    no_bytes: [0]u8 = []
    no_pool: [0]u32 = []
    bad_prog := regex.Program(
        engine: regex.Engine.Automaton,
        flags: prog_lit.flags,
        slots: 2,
        regs: 0,
        start: 0,
        insts: &no_insts,
        sets: &no_sets,
        ranges: &no_ranges,
        bytes: &no_bytes,
        pool: &no_pool,
        analysis: regex.Analysis(anchored_start: false, prefix: &no_bytes, required: none),
    )
    match CompileRegexProgram(a, &bad_prog, &cfg_host) {
        ok(_) { Assert(false) }
        err(e) { Assert(e.kind == layout.CompileErrorKind.Internal) }
    }

    // 3. Win64 + SysV compile + distinct blinding keys eliminate cleartext literals with zero external calls.
    for abi in [rx.Abi.Win64, rx.Abi.SysV] {
        var cfg_a := TierRxConfig.Default(abi, 0x517C_C1B7_2722_0A95)
        cfg_a.features = cpu.FeatureSet.V3
        cfg_a.ibt = true
        var cfg_b := cfg_a
        cfg_b.blinding_key = 0x0F1E_2D3C_4B5A_6978

        ca := CompileRegexProgram(a, &prog_lit, &cfg_a).Must()
        cb := CompileRegexProgram(a, &prog_lit, &cfg_b).Must()
        Assert(!TpBytesEqual(ca.bytes, cb.bytes))
        Assert(!TpHasBytes(ca.bytes, b"XYZ12345") && !TpHasBytes(ca.bytes, b"ABCD"))
        Assert(!TpHasBytes(cb.bytes, b"XYZ12345") && !TpHasBytes(cb.bytes, b"ABCD"))
        TpVerifyDisasm(sys, a, ca.bytes[0..ca.code_len], true).Must()

        cbt := CompileRegexProgram(a, &prog_bt, &cfg_a).Must()
        TpVerifyDisasm(sys, a, cbt.bytes[0..cbt.code_len], true).Must()
    }

    // 4. Install compiled regex into ClusterCode as CodeKindRegex.
    rx_bin := CompileRegexProgram(a, &prog_lit, &cfg_host).Must()
    {
        var ct := trusted.CodeTable.New(16, 16).Must()
        defer ct.Release()
        var inst := CodeInstaller.New(sys.heap.Alloc(), 1).Must()
        var cluster := ClusterCode.New(sys.heap.Alloc(), 53).Must()
        empty_tables: [0]u64 = []
        objs := [TierRxInstallObject(&rx_bin, &empty_tables)]
        cluster.Install(&inst, mut ct, &objs).Must()
        placed := cluster.Placed()[0]
        Assert(placed.failed.IsNone() && placed.start != 0)
        Assert(ct.GetCodeObject(placed.code_index).Must().Kind() == trusted.CodeKindRegex)
        Assert(vm.CodeMapLookup(placed.start).Must().code_index == placed.code_index)
        cluster.Release()
        inst.Release()
    }

    // 5. StackFull growth, Budget limit, and TERM (trusted.Agent) hook handling in TierRxSession.
    var block := trusted.AgentBlock.NewUnpublished().Must()
    var agent := block.Split()
    var sess := TierRxSession.New(a, &rx_bin, 0, false, 200, 50).Must()
    Assert(sess.stack.Len() == InitialRxStackCap && sess.stack_cap == Cast[u64](InitialRxStackCap))
    Assert(sess.vals.Len() == Cast[int](rx_bin.nslots + rx_bin.nregs))

    Assert(sess.HandleYield(rx.MatchResult.StackFull, &agent, 50) == TierRxYieldAction.Resume)
    Assert(sess.stack_grows == 1 && sess.stack.Len() == InitialRxStackCap * 2 && sess.resume == 1)

    sess.budget = 0
    Assert(sess.HandleYield(rx.MatchResult.Budget, &agent, 50) == TierRxYieldAction.Resume)
    Assert(sess.polls == 1 && sess.steps_used == 50 && !TierRxCheckTerm(&agent))

    sess.budget = -200
    Assert(sess.HandleYield(rx.MatchResult.Budget, &agent, 50) == TierRxYieldAction.StepLimit)

    agent.TailMut().MarkTerminated()
    Assert(TierRxCheckTerm(&agent))
    sess.budget = 0
    sess.step_limit = 0
    Assert(sess.HandleYield(rx.MatchResult.Interrupted, &agent, 50) == TierRxYieldAction.Interrupted)

    // 6. runtime.TierHooks round-trip construction without unsafe.
    def_hooks := TierDefaultHooks()
    Assert(def_hooks.OsrEntry(&*agent.Cx(), 0, 0) == 0)
    Assert(!def_hooks.CompileRegex(0))
    Assert(def_hooks.RunRegex(0, 0, 0) == -1)
    Assert(!def_hooks.WorkerStep())

    custom_hooks := BuildTierHooks(
        77,
        fn(c: uint, cx_ref: mut cx.Cx, fn_idx: u32) {
            _ = c
            _ = cx_ref
            _ = fn_idx
        },
        fn(c: uint, env: mut runtime.Env, addr: uint, fp: u64): word.Value {
            _ = c
            _ = env
            _ = addr
            _ = fp
            return word.Undefined
        },
        fn(c: uint, cx_ref: &cx.Cx, fn_idx: u32, pc: u32): uint {
            _ = cx_ref
            return c + Cast[uint](fn_idx + pc)
        },
        fn(c: uint, pat_id: u32): bool {
            return c == 77 && pat_id == 3
        },
        fn(c: uint, pat_id: u32, input_ptr: uint, start_pos: i32): i32 {
            _ = c
            _ = input_ptr
            return if pat_id == 3 { start_pos + 1 } else { -1 }
        },
        fn(c: uint): bool {
            return c == 77
        },
    )
    Assert(custom_hooks.OsrEntry(&*agent.Cx(), 2, 4) == 83)
    Assert(custom_hooks.CompileRegex(3))
    Assert(custom_hooks.RunRegex(3, 0, 10) == 11)
    Assert(custom_hooks.WorkerStep())
    _ = block.Free()
}

test "TierPipeline Helios install rollback, reservations, pool-CodeMap separation, and G1 guards" (sys: &System) {
    a := sys.arena
    var res_table := vm.ReservationTable.New(a)
    var space := trusted.TrustedSpace.New(a, mut res_table, 61, 1024 * 1024).Must()
    var pool := trusted.TrustedPool.New(mut space, &res_table)
    var alloc := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    (table, cap) := trusted.CodeTable.NewWithVerifyCap(32, 32).Must()
    var ct := table

    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 1)
    cb.SetRegisters(2, 2)
    sf := cb.AllocSlot(sem.SlotKind.Arith).Must()
    _ = cb.Emit(ops.Op.AddImm, &[lumen.OpReg(2), lumen.OpReg(1), lumen.OpImm(1), lumen.OpSlot(sf)]).Must()
    _ = cb.Emit(ops.Op.Return, &[lumen.OpReg(2)]).Must()
    rec := cb.Build().Must()
    fn_js := lumen.MakeFunction(mut ct, &alloc, a, &rec).Must()
    fn_js2 := lumen.MakeFunction(mut ct, &alloc, a, &rec).Must()
    fn_js3 := lumen.MakeFunction(mut ct, &alloc, a, &rec).Must()
    fn_native := ct.AllocNativeFunction().Must()

    var verifier := verify.Verifier.New(a)
    vlim := verify.Limits(intrinsics: 0, runtime_fns: 0, messages: 0, module_vars: 0)
    children := TpNoChildren(unused: 0)
    verify.VerifyAndPublish(mut verifier, a, &cap, ct.States(), fn_js, &vlim, &children).Must()
    verify.VerifyAndPublish(mut verifier, a, &cap, ct.States(), fn_js2, &vlim, &children).Must()
    verify.VerifyAndPublish(mut verifier, a, &cap, ct.States(), fn_js3, &vlim, &children).Must()

    var prof_gen := [helios.BuildEmptyProfile()]
    cells := helios.PipelineNoCells(unused: 0)
    src := helios.LowStubSource(unused: 0)

    // 1. TierUpHeliosBytecode input guards: huge code_index, step_budget <= 0, alias index, native target.
    ok_job := TierHeliosJob.Default(fn_js, helios.PipelineMode.O2)
    Assert(match TierUpHeliosBytecode(a, &ct, &ok_job, &prof_gen, src, cells, trusted.CodeIndexMask + 1) {
        ok(_) { false }
        err(e) { e.kind == layout.CompileErrorKind.Internal }
    })
    var bad_step_job := ok_job
    bad_step_job.step_budget = 0
    Assert(match TierUpHeliosBytecode(a, &ct, &bad_step_job, &prof_gen, src, cells, 0) {
        ok(_) { false }
        err(e) { e.kind == layout.CompileErrorKind.Internal }
    })
    var alias_job := ok_job
    alias_job.function_index = fn_js + ct.CommittedLen()
    Assert(match TierUpHeliosBytecode(a, &ct, &alias_job, &prof_gen, src, cells, 0) {
        ok(_) { false }
        err(e) { e.kind == layout.CompileErrorKind.Verify }
    })
    var native_job := ok_job
    native_job.function_index = fn_native
    Assert(match TierUpHeliosBytecode(a, &ct, &native_job, &prof_gen, src, cells, 0) {
        ok(_) { false }
        err(e) { e.kind == layout.CompileErrorKind.Verify }
    })

    // 2. Build a real Helios artifact with a trailing constant-pool extent (`bytes.Len() > code_len`) to test pool separation.
    var pool_res := TierUpHeliosBytecode(a, &ct, &ok_job, &prof_gen, src, cells, 0).Must()
    orig_code_len := pool_res.artifact.code_len
    Assert(orig_code_len > 0 && pool_res.artifact.bytes.Len() >= orig_code_len)
    var with_pool := List[u8].New(a)
    with_pool.Extend(pool_res.artifact.bytes[0..orig_code_len]).Must()
    for _ in 0..16 {
        with_pool.Push(0x5A).Must()
    }
    pool_res.artifact.bytes = with_pool.Items()
    pool_res.artifact.code_len = orig_code_len
    orig_bytes_len := pool_res.artifact.bytes.Len()
    Assert(orig_bytes_len == orig_code_len + 16)

    var inst := CodeInstaller.New(sys.heap.Alloc(), 1).Must()
    shims := ShimBodyTable()
    inst.SetShims(&shims).Must()
    {
        var cluster := ClusterCode.New(sys.heap.Alloc(), 61).Must()
        defer cluster.Release()
        cluster.SetSharedStubs(BuildAdapterStubs(a).Must()).Must()

        // 3. Refused TierInstallHelios leaves CodeTable, ClusterCode.Records, and CodeMap untouched (zero orphan leaks).
        alloc_before := ct.AllocatedCount()
        pool_res.fn_kind = trusted.CodeKindNative
        Assert(match TierInstallHelios(mut cluster, &inst, mut ct, &pool_res) {
            ok(_) { false }
            err(e) { e.kind == layout.CompileErrorKind.Internal }
        })
        pool_res.fn_kind = trusted.CodeKindFnHeliosO2
        pool_res.function_index = fn_native
        Assert(match TierInstallHelios(mut cluster, &inst, mut ct, &pool_res) {
            ok(_) { false }
            err(e) { e.kind == layout.CompileErrorKind.Internal }
        })
        pool_res.function_index = fn_js + ct.CommittedLen()
        Assert(match TierInstallHelios(mut cluster, &inst, mut ct, &pool_res) {
            ok(_) { false }
            err(e) { e.kind == layout.CompileErrorKind.Internal }
        })
        pool_res.function_index = fn_js
        pool_res.artifact.code_len = orig_bytes_len + 1
        Assert(match TierInstallHelios(mut cluster, &inst, mut ct, &pool_res) {
            ok(_) { false }
            err(e) { e.kind == layout.CompileErrorKind.Verify }
        })
        pool_res.artifact.code_len = orig_code_len
        Assert(ct.AllocatedCount() == alloc_before && cluster.Records().Len() == 0)

        // 4. Successful TierInstallHelios patches Imm32CodeObject descriptor and keeps constant pool copied yet outside CodeMap.
        placed_pool := TierInstallHelios(mut cluster, &inst, mut ct, &pool_res).Must()
        Assert(placed_pool.length == Trunc[u32](orig_code_len))
        Assert(InstTestLeAt(placed_pool.start + 5, 4) == u64(placed_pool.code_index | (layout.FrameKindHelios << layout.DescriptorKindShift)))
        pool_map_end := placed_pool.start + Cast[u64](orig_code_len)
        Assert(InstTestByteAt(pool_map_end) == 0x5A && InstTestByteAt(pool_map_end + 15) == 0x5A)
        Assert(vm.CodeMapLookup(pool_map_end - 1).Must().code_index == placed_pool.code_index)
        Assert(vm.CodeMapLookup(pool_map_end).IsNone() && vm.CodeMapLookup(pool_map_end + 15).IsNone())

        // 5. TierInstallHeliosReserved enforces reservation match and cancels reservation cleanly on refusal / CodeSpaceFull.
        ok_job2 := TierHeliosJob.Default(fn_js2, helios.PipelineMode.O2)
        resv := ct.ReserveCodeObject(trusted.CodeKindHeliosFn).Must()
        res_bad_idx := TierUpHeliosBytecode(a, &ct, &ok_job2, &prof_gen, src, cells, resv.Index() + 1).Must()
        Assert(match TierInstallHeliosReserved(mut cluster, &inst, mut ct, resv, &res_bad_idx) {
            ok(_) { false }
            err(e) { e.kind == layout.CompileErrorKind.Internal }
        })
        Assert(ct.HasCodeObjectReservation(resv, trusted.CodeKindHeliosFn))
        res_good_idx := TierUpHeliosBytecode(a, &ct, &ok_job2, &prof_gen, src, cells, resv.Index()).Must()
        placed_resv := TierInstallHeliosReserved(mut cluster, &inst, mut ct, resv, &res_good_idx).Must()
        Assert(placed_resv.code_index == resv.Index())
        Assert(InstTestLeAt(placed_resv.start + 5, 4) == u64(resv.Index() | (layout.FrameKindHelios << layout.DescriptorKindShift)))
        Assert(!ct.HasCodeObjectReservation(resv, trusted.CodeKindHeliosFn))
    }
    inst.Release()

    // CodeSpaceFull rollback leaves reservation canceled and records/CodeMap clean.
    ok_job3 := TierHeliosJob.Default(fn_js3, helios.PipelineMode.O2)
    resv_full := ct.ReserveCodeObject(trusted.CodeKindHeliosFn).Must()
    res_full := TierUpHeliosBytecode(a, &ct, &ok_job3, &prof_gen, src, cells, resv_full.Index()).Must()
    {
        var full_inst := CodeInstaller.New(sys.heap.Alloc(), 1).Must()
        defer full_inst.Release()
        full_inst.SetShims(&shims).Must()
        var full_cluster := ClusterCode.New(sys.heap.Alloc(), 62).Must()
        var g_space := full_inst.Space().Lock()
        for _ in 1..vm.CodeRegionBytes / vm.CodeChunkBytes {
            _ = g_space.NewChunk().Must()
        }
        g_space.Unlock()
        Assert(match TierInstallHeliosReserved(mut full_cluster, &full_inst, mut ct, resv_full, &res_full) {
            ok(_) { false }
            err(e) { e.kind == layout.CompileErrorKind.CodeSpace }
        })
        Assert(!ct.HasCodeObjectReservation(resv_full, trusted.CodeKindHeliosFn))
        Assert(ct.GetCodeObject(resv_full.Index()).IsNone() && full_cluster.Records().Len() == 0)

        full_cluster.Release()
    }
    Assert(ct.FreeImages(&alloc) == 3)
    ct.ReleaseWithVerifyCap(cap)
    Assert(alloc.Release().leaked_blocks == 0)
    pool.Close()
    Assert(space.Teardown(mut res_table) == 0)
    res_table.Close()
}

test "TierPipeline icc cache-poisoning prevention on failing CompileRecord" (sys: &System) {
    a := sys.arena
    no_args: [0]icc.StubOpArg = []
    ops_bool := [
        TpIcOp1(sem.StepOp.GuardBool, 0, icc.OperandArg(0)),
        TpIcOp1(sem.StepOp.GuardTrue, icc.NoStubReg, icc.RegArg(0)),
        icc.MakeStubOp(sem.StepOp.Null, 1, &no_args),
        TpIcOp1(sem.StepOp.ReturnVal, icc.NoStubReg, icc.RegArg(1)),
    ]
    wire_bool := icc.EncodeStubOps(a, &ops_bool).Must()
    // Malformed op sequence (missing ReturnVal / wrong RegTy) that passes DecodeStubOps but fails ValidateOpSequence inside CompileStubWithTargets.
    ops_no_ret := [
        TpIcOp1(sem.StepOp.GuardBool, 0, icc.OperandArg(0)),
        TpIcOp1(sem.StepOp.ReturnVal, icc.NoStubReg, icc.RegArg(0)),
    ]
    wire_no_ret := icc.EncodeStubOps(a, &ops_no_ret).Must()

    var pool := List[u8].New(a)
    off_bool := Trunc[u32](pool.Len())
    pool.Extend(wire_bool.Items()).Must()
    off_no_ret := Trunc[u32](pool.Len())
    pool.Extend(wire_no_ret.Items()).Must()

    var cache := TierIcCache.NewWithCap(a, DefaultIcAbi(), icc.DefaultIcTargets(), 1)
    // 1. Excessive param_count fails CompileStubWithTargets; must NOT poison cap=1 cache or increment cache_inserts.
    bad_params := ic.StubRecord(next: 0, template: 0, ops: off_bool, case_id: 1, kind: ic.StubKindGet,
        op_count: Trunc[u8](ops_bool.Len()), param_count: 99, chain_len: 1, params: [0; 5])
    Assert(match cache.CompileRecord(a, &bad_params, pool.Items()) {
        ok(_) { false }
        err(e) { e.kind == icc.IccErrorKind.BadParam }
    })
    // 2. Missing terminal ReturnVal passes DecodeStubOps but fails CompileStubWithTargets; must NOT poison cache.
    bad_seq := ic.StubRecord(next: 0, template: 0, ops: off_no_ret, case_id: 2, kind: ic.StubKindGet,
        op_count: Trunc[u8](ops_no_ret.Len()), param_count: 0, chain_len: 1, params: [0; 5])
    Assert(match cache.CompileRecord(a, &bad_seq, pool.Items()) {
        ok(_) { false }
        err(e) { e.kind == icc.IccErrorKind.InvalidStub }
    })
    Assert(cache.Len() == 0 && !cache.IsFull() && cache.metrics.lookups == 0 && cache.metrics.cache_inserts == 0)
    Assert(cache.metrics.compile_failures == 2)

    // 3. Valid record still inserts cleanly into the cap=1 cache.
    good_rec := ic.StubRecord(next: 0, template: 0, ops: off_bool, case_id: 3, kind: ic.StubKindGet,
        op_count: Trunc[u8](ops_bool.Len()), param_count: 0, chain_len: 1, params: [0; 5])
    ok_comp := cache.CompileRecord(a, &good_rec, pool.Items()).Must()
    Assert(ok_comp.lookup.kind == icc.CacheLookupKind.Inserted && ok_comp.template.IsSome() && cache.IsFull())

    // 4. Even when the cache is full, malformed StubRecords still fail IccError instead of returning InterpretFallback.
    Assert(match cache.CompileRecord(a, &bad_params, pool.Items()) {
        ok(_) { false }
        err(e) { e.kind == icc.IccErrorKind.BadParam }
    })
    Assert(cache.metrics.interpret_fallbacks == 0 && cache.metrics.compile_failures == 3)
}

test "TierPipeline rx TierInstallRegex pool exclusion, StackFull cap refusal, TERM-only check, and G1 overflow safety" (sys: &System) {
    a := sys.arena
    parsed_lit := regexp.Parse(a, "XYZ12345ABCD(\\d+)", "").Must()
    prog_lit := regex.Compile(a, &parsed_lit).Must()
    var cfg := TierRxConfig.ForHost(0x243F_6A88_85A3_08D3)
    cfg.ibt = true
    var rx_bin := CompileRegexProgram(a, &prog_lit, &cfg).Must()
    orig_rx_code_len := rx_bin.code_len
    orig_rx_bytes_len := rx_bin.bytes.Len()
    orig_rx_slots := rx_bin.nslots
    orig_rx_regs := rx_bin.nregs

    // 1. Install regex into a non-empty CodeTable via TierInstallRegex: updates Imm32CodeObject descriptor & separates pool.
    {
        var ct := trusted.CodeTable.New(16, 16).Must()
        defer ct.Release()
        _ = ct.AllocRayFunction(1, 2).Must()
        _ = ct.AllocRayFunction(2, 3).Must()
        var inst := CodeInstaller.New(sys.heap.Alloc(), 1).Must()
        var cluster := ClusterCode.New(sys.heap.Alloc(), 63).Must()
        empty_tables: [0]u64 = []
        placed := TierInstallRegex(mut cluster, &inst, mut ct, &rx_bin, &empty_tables).Must()
        Assert(placed.code_index >= 2 && placed.length == Trunc[u32](orig_rx_code_len))
        desc_off: u64 = if rx_bin.ibt { 9 } else { 5 }
        Assert(InstTestLeAt(placed.start + desc_off, 4) == u64(placed.code_index | (layout.FrameKindRegex << layout.DescriptorKindShift)))
        Assert(vm.CodeMapLookup(placed.start + Cast[u64](orig_rx_code_len) - 1).Must().code_index == placed.code_index)
        if orig_rx_bytes_len > orig_rx_code_len {
            Assert(vm.CodeMapLookup(placed.start + Cast[u64](orig_rx_code_len)).IsNone())
        }

        // 2. Corrupted code_len refuses without allocating/mutating CodeTable or ClusterCode.Records.
        before_recs := cluster.Records().Len()
        before_alloc := ct.AllocatedCount()
        rx_bin.code_len = orig_rx_bytes_len + 4
        Assert(match TierInstallRegex(mut cluster, &inst, mut ct, &rx_bin, &empty_tables) {
            ok(_) { false }
            err(e) { e.kind == layout.CompileErrorKind.Verify }
        })
        rx_bin.code_len = orig_rx_code_len
        Assert(cluster.Records().Len() == before_recs && ct.AllocatedCount() == before_alloc)

        cluster.Release()
        inst.Release()
    }

    // 3. TierRxSession.New input refusal on nslots+nregs u32 overflow, invalid slot parity, bad code_len, slice_budget <= 0.
    rx_bin.nslots = 0xFFFF_FFFF
    rx_bin.nregs = 10
    Assert(match TierRxSession.New(a, &rx_bin, 0, false, 0, 50) {
        ok(_) { false }
        err(e) { e.kind == layout.CompileErrorKind.Verify }
    })
    rx_bin.nslots = 3
    rx_bin.nregs = orig_rx_regs
    Assert(match TierRxSession.New(a, &rx_bin, 0, false, 0, 50) {
        ok(_) { false }
        err(e) { e.kind == layout.CompileErrorKind.Verify }
    })
    rx_bin.nslots = orig_rx_slots
    Assert(match TierRxSession.New(a, &rx_bin, 0, false, 0, 0) {
        ok(_) { false }
        err(e) { e.kind == layout.CompileErrorKind.Verify }
    })

    // 4. TERM-only vs benign interrupt bits (0x02 GC vs 0x01 TERM), StackFull MaxRxStackCap refusal, signed/saturating steps.
    var block := trusted.AgentBlock.NewUnpublished().Must()
    var agent := block.Split()
    var sy := sync.EngineSync.New()
    _ = agent.AgentPoke().RaiseForTest(mut sy, 0x02)
    Assert(agent.Pending() && !TierRxCheckTerm(&agent))

    var sess := TierRxSession.New(a, &rx_bin, 0, false, 10_000, 50).Must()
    Assert(sess.HandleYield(rx.MatchResult.Interrupted, &agent, 50) == TierRxYieldAction.Resume)

    // Invalid slice_budget <= 0 on resume yields refuses via StepLimit instead of looping with non-positive budget.
    Assert(sess.HandleYield(rx.MatchResult.Budget, &agent, 0) == TierRxYieldAction.StepLimit)

    // Signed i64 overflow check (`50 - (i64::MIN + 8)` must not panic) and u64 steps_used saturation check.
    sess.budget = -9223372036854775800
    Assert(sess.HandleYield(rx.MatchResult.Budget, &agent, 50) == TierRxYieldAction.StepLimit)
    sess.steps_used = 0xFFFF_FFFF_FFFF_FFF0
    sess.step_limit = 200
    sess.budget = 0
    Assert(sess.HandleYield(rx.MatchResult.Budget, &agent, 50) == TierRxYieldAction.StepLimit)
    Assert(sess.steps_used == 0xFFFF_FFFF_FFFF_FFFF)

    // StackFull cap refusal at MaxRxStackCap.
    var sess_cap := TierRxSession.New(a, &rx_bin, 0, false, 0, 50).Must()
    sess_cap.stack.Resize(MaxRxStackCap / 2, rx.StackEntry(op: 0, idx: 0, loc: 0)).Must()
    sess_cap.stack_cap = Cast[u64](MaxRxStackCap / 2)
    Assert(sess_cap.HandleYield(rx.MatchResult.StackFull, &agent, 50) == TierRxYieldAction.Resume)
    Assert(sess_cap.stack_cap == Cast[u64](MaxRxStackCap))
    Assert(sess_cap.HandleYield(rx.MatchResult.StackFull, &agent, 50) == TierRxYieldAction.StepLimit)
    Assert(match sess_cap.GrowStack() {
        ok(_) { false }
        err(e) { e.kind == layout.CompileErrorKind.Limit }
    })

    // Raising TERM bit (bit 0 = 1) triggers Interrupted even on StackFull or Interrupted yields.
    _ = agent.AgentPoke().RaiseForTest(mut sy, 1)
    Assert(TierRxCheckTerm(&agent))
    Assert(sess_cap.HandleYield(rx.MatchResult.Interrupted, &agent, 50) == TierRxYieldAction.Interrupted)
    Assert(sess_cap.HandleYield(rx.MatchResult.StackFull, &agent, 50) == TierRxYieldAction.Interrupted)
    _ = block.Free()
}

test "L8-06 rt: TierIcCache.NewWithOptions and TierUpHeliosBytecodeWithSpectre propagate spectre_index_mask" (sys: &System) {
    a := sys.arena
    elem_ops := [
        TpIcOp1(sem.StepOp.GuardObject, 0, icc.OperandArg(0)),
        TpIcOp1(sem.StepOp.GuardInt32, 1, icc.OperandArg(1)),
        TpIcOp1(sem.StepOp.LoadElems, 2, icc.RegArg(0)),
        TpIcOp2(sem.StepOp.LoadElem, 3, icc.RegArg(2), icc.RegArg(1)),
        TpIcOp1(sem.StepOp.ReturnVal, icc.NoStubReg, icc.RegArg(3)),
    ]
    wire := icc.EncodeStubOps(a, &elem_ops).Must()
    var pool := List[u8].New(a)
    off := Trunc[u32](pool.Len())
    pool.Extend(wire.Items()).Must()
    rec := ic.StubRecord(
        next: 0, template: 0, ops: off, case_id: 1, kind: ic.StubKindGet,
        op_count: Trunc[u8](elem_ops.Len()), param_count: 0, chain_len: 1, params: [0; 5],
    )

    var cache_off := TierIcCache.New(a, DefaultIcAbi(), icc.DefaultIcTargets())
    var cache_on := TierIcCache.NewWithOptions(a, DefaultIcAbi(), icc.DefaultIcTargets(), true)
    Assert(!cache_off.spectre_index_mask && cache_on.spectre_index_mask)
    c_off := cache_off.CompileRecord(a, &rec, pool.Items()).Must()
    c_on := cache_on.CompileRecord(a, &rec, pool.Items()).Must()
    TierIcCompiled(lookup: _, template: t_off_opt) := c_off
    TierIcCompiled(lookup: _, template: t_on_opt) := c_on
    t_off := t_off_opt.Must()
    t_on := t_on_opt.Must()
    Assert(t_off.code_len > 0 && t_on.code_len > t_off.code_len)

    // TierUpHeliosBytecodeWithSpectre compiles verified Lumen through O1/O2 with spectre_index_mask.
    var res_table := vm.ReservationTable.New(a)
    var space := trusted.TrustedSpace.New(a, mut res_table, 47, 1024 * 1024).Must()
    var tpool := trusted.TrustedPool.New(mut space, &res_table)
    var alloc := trusted.ClusterTrustedAlloc.New(&tpool, trusted.UnlimitedTrustedBytes)
    (table, cap) := trusted.CodeTable.NewWithVerifyCap(16, 16).Must()
    var ct := table
    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 1)
    _ = cb.Emit(ops.Op.Return, &[lumen.OpReg(1)]).Must()
    lrec := cb.Build().Must()
    fn_js := lumen.MakeFunction(mut ct, &alloc, a, &lrec).Must()
    var verifier := verify.Verifier.New(a)
    vlim := verify.Limits(intrinsics: 0, runtime_fns: 0, messages: 0, module_vars: 0)
    children := TpNoChildren(unused: 0)
    verify.VerifyAndPublish(mut verifier, a, &cap, ct.States(), fn_js, &vlim, &children).Must()
    var prof_gen := [helios.BuildEmptyProfile()]
    cells := helios.PipelineNoCells(unused: 0)
    src := helios.LowStubSource(unused: 0)
    job := TierHeliosJob.Default(fn_js, helios.PipelineMode.O2)
    h_off := TierUpHeliosBytecodeWithSpectre(a, &ct, &job, &prof_gen, src, cells, 0, false).Must()
    h_on := TierUpHeliosBytecodeWithSpectre(a, &ct, &job, &prof_gen, src, cells, 0, true).Must()
    Assert(h_off.artifact.code_len > 0 && h_on.artifact.code_len == h_off.artifact.code_len)
    Assert(ct.FreeImages(&alloc) == 1)
    ct.ReleaseWithVerifyCap(cap)
    Assert(alloc.Release().leaked_blocks == 0)
    tpool.Close()
    Assert(space.Teardown(mut res_table) == 0)
    res_table.Close()
}
