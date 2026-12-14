// Why: DebugCopy patching must respect instruction prefixes and quickened opcodes, map
// UTF-16 line/col positions accurately, and prevent Break leakage into clean exports.
// What: unit tests for DebugCopy, ResolveBreakLocation, ClusterDebugState, and exports.
// How: compiles multi-byte and Wide/ExtraWide bytecode, sets/removes breakpoints, runs
// FlushAll, and checks ExportCleanImage and ExportCleanRecords.

import oct_front.lumen
import oct_front.lumen.cache
import oct_front.lumen.verify
import oct_front.prism
import oct_front.spectrum.ops
import oct_heap.trusted
import oct_platform.vm

struct TestNoKids {
    unused: u8
}

impl verify.ChildCaptures for TestNoKids {
    Captures(&self, fn_index: u32): ?[]lumen.CaptureDesc from self {
        return none
    }
}

type DebugPublishError = lumen.LumenError | verify.VerifyError

DebugPublish(
    ct: mut trusted.CodeTable,
    cap: &trusted.VerifyCap,
    cta: &trusted.ClusterTrustedAlloc,
    a: &Arena,
    cb: mut lumen.CodeBuilder,
): DebugPublishError!u32 {
    rec := try cb.Build()
    idx := try lumen.MakeFunction(ct, cta, a, &rec)
    var v := verify.Verifier.New(a)
    kids := TestNoKids(unused: 0)
    lim := verify.Limits(intrinsics: 4, runtime_fns: 4, messages: 4, module_vars: 4)
    try verify.VerifyAndPublish(mut v, a, cap, ct.States(), idx, &lim, &kids)
    return idx
}

test "debug copy preserves Wide/ExtraWide prefix bytes, quickened opcodes, and restores original bytecode on last removal" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()

    // Build a function with:
    // 0: Narrow  LdInt r1, 7             (3 bytes: op, r1, 7)
    // 3: Wide    LdInt r2, -300          (6 bytes: 0xFE, op, r2(2), -300(2))
    // 9: XWide   LdInt r3, 100_000       (10 bytes: 0xFF, op, r3(4), 100000(4))
    // 19: Narrow Return r3
    var cb := lumen.CodeBuilder.New(&a, lumen.FunctionKind.Normal, 0)
    cb.SetFlags(lumen.FlagStrict)
    cb.SetRegisters(4, 4)
    _ = try cb.Emit(ops.Op.LdInt, &[lumen.OpReg(1), lumen.OpImm(7)])
    _ = try cb.Emit(ops.Op.LdInt, &[lumen.OpReg(2), lumen.OpImm(-300)])
    _ = try cb.Emit(ops.Op.LdInt, &[lumen.OpReg(3), lumen.OpImm(100_000)])
    _ = try cb.Emit(ops.Op.Return, &[lumen.OpReg(3)])
    rec := try cb.Build()
    base := rec.code.Items()
    pc_narrow: u32 = 0
    ins0 := try lumen.DecodeInstruction(base, pc_narrow)
    pc_wide := ins0.len
    ins1 := try lumen.DecodeInstruction(base, pc_wide)
    pc_xwide := pc_wide + ins1.len

    Assert(base[Cast[int](pc_narrow)] == ops.OpCode(ops.Op.LdInt))
    Assert(base[Cast[int](pc_wide)] == lumen.PrefixWide)
    Assert(base[Cast[int](pc_wide + 1)] == ops.OpCode(ops.Op.LdInt))
    Assert(base[Cast[int](pc_xwide)] == lumen.PrefixExtraWide)
    Assert(base[Cast[int](pc_xwide + 1)] == ops.OpCode(ops.Op.LdInt))

    var cluster := ClusterDebugState.New(&a)
    var agent1 := AgentDebugState.New(&a, 1)
    var agent2 := AgentDebugState.New(&a, 2)

    // Pre-seed a quickened opcode at pc_narrow (0xC5) while keeping base opcode at pc_wide & pc_xwide.
    var qbuf := List[u8].New(&a)
    for b in base {
        try qbuf.Push(b)
    }
    quick_add_like: u8 = 0xC5
    qbuf.ItemsMut()[Cast[int](pc_narrow)] = quick_add_like
    Assert(try cluster.PublishQuickenedCopy(10, qbuf.Items()))
    Assert(cluster.HasQuickenedCopy(10))

    // Agent 1 sets breakpoints on narrow (quickened), wide, and extrawide instructions.
    try cluster.SetBreakpoint(mut agent1, 10, base, pc_narrow)
    try cluster.SetBreakpoint(mut agent1, 10, base, pc_wide)
    try cluster.SetBreakpoint(mut agent1, 10, base, pc_xwide)
    // Agent 2 shares the breakpoint at pc_wide.
    try cluster.SetBreakpoint(mut agent2, 10, base, pc_wide)

    Assert(cluster.HasDebugCopy(10))
    Assert(!cluster.NoDebugValid(10))
    epoch1 := cluster.DebugEpoch()
    Assert(epoch1 >= 1)

    active := cluster.ActiveCode(10, base)
    brk := ops.OpCode(ops.Op.Break)
    // Prefix bytes strictly preserved; Break placed immediately after prefix!
    Assert(active[Cast[int](pc_narrow)] == brk)
    Assert(active[Cast[int](pc_wide)] == lumen.PrefixWide)
    Assert(active[Cast[int](pc_wide + 1)] == brk)
    Assert(active[Cast[int](pc_xwide)] == lumen.PrefixExtraWide)
    Assert(active[Cast[int](pc_xwide + 1)] == brk)

    // Side table holds original opcodes (including the quickened opcode at pc_narrow!).
    e_narrow := cluster.LookupOpcode(10, pc_narrow).Must()
    Assert(e_narrow.orig_opcode == quick_add_like && e_narrow.opcode_off == pc_narrow)
    e_wide := cluster.LookupOpcode(10, pc_wide).Must()
    Assert(e_wide.orig_opcode == ops.OpCode(ops.Op.LdInt) && e_wide.opcode_off == pc_wide + 1 && e_wide.ref_count == 2)
    e_xwide := cluster.LookupOpcode(10, pc_xwide).Must()
    Assert(e_xwide.orig_opcode == ops.OpCode(ops.Op.LdInt) && e_xwide.opcode_off == pc_xwide + 1)

    // Removing agent1's shared breakpoint at pc_wide keeps Break active for agent2.
    Assert(!cluster.RemoveBreakpoint(mut agent1, 10, pc_wide))
    Assert(cluster.HasDebugCopy(10))
    Assert(cluster.ActiveCode(10, base)[Cast[int](pc_wide + 1)] == brk)

    // Removing agent1's remaining breakpoints leaves agent2's pc_wide still active.
    Assert(!cluster.RemoveBreakpoint(mut agent1, 10, pc_narrow))
    Assert(!cluster.RemoveBreakpoint(mut agent1, 10, pc_xwide))
    Assert(cluster.HasDebugCopy(10))
    // pc_narrow restored back to quickened byte inside debug copy, pc_xwide restored to base LdInt.
    Assert(cluster.ActiveCode(10, base)[Cast[int](pc_narrow)] == quick_add_like)
    Assert(cluster.ActiveCode(10, base)[Cast[int](pc_xwide + 1)] == ops.OpCode(ops.Op.LdInt))

    // Removing agent2's breakpoint (the LAST breakpoint on function 10) restores original bytecode and no-debug!
    Assert(cluster.RemoveBreakpoint(mut agent2, 10, pc_wide))
    Assert(!cluster.HasDebugCopy(10))
    Assert(cluster.NoDebugValid(10))
    Assert(cluster.DebugEpoch() > epoch1)
    restored := cluster.ActiveCode(10, base)
    Assert(restored[Cast[int](pc_narrow)] == quick_add_like)
    Assert(restored[Cast[int](pc_wide + 1)] == ops.OpCode(ops.Op.LdInt))
    Assert(restored[Cast[int](pc_xwide + 1)] == ops.OpCode(ops.Op.LdInt))
}

test "debug location resolution maps ASCII and UTF-16 line/col across statement source maps and Wide/ExtraWide instructions" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()

    // Line 1: ascii; Line 2: surrogate pair "😀" (2 UTF-16 code units, 4 UTF-8 bytes) before "x = 1;"
    src_text := "let a = 1;\n// 😀\nlet x = -300;\nlet y = 100000;"
    src := try prism.Source.FromStr(&a, "test.js", src_text, prism.SourceKind.Script, prism.ParseGoal.ScriptGoal)
    lines := try prism.LineTable.FromBytes(&a, src.bytes)

    var cb := lumen.CodeBuilder.New(&a, lumen.FunctionKind.Normal, 0)
    cb.SetFlags(lumen.FlagStrict)
    cb.SetRegisters(4, 4)

    // Find byte offsets of each statement in `src.bytes`.
    p1: u32 = 0
    p2: u32 = 17                                                           // "let x = -300;" starts after "// 😀\n" (11 + 3 + 4 + 1? wait: let's look up line 3 col 1!)
    off_line2_after_emoji := try LineColToSourceOffset(&src, &lines, 2, 6) // "// "(3) + emoji(2 UTF-16) = col 6 (1-based)
    Assert(off_line2_after_emoji == lines.entries[2].start - 1)
    off_line3 := try LineColToSourceOffset(&src, &lines, 3, 1)
    off_line4 := try LineColToSourceOffset(&src, &lines, 4, 1)

    try cb.MarkSource(p1, true)
    _ = try cb.Emit(ops.Op.LdInt, &[lumen.OpReg(1), lumen.OpImm(1)])
    try cb.MarkSource(off_line3, true)
    _ = try cb.Emit(ops.Op.LdInt, &[lumen.OpReg(2), lumen.OpImm(-300)])
    try cb.MarkSource(off_line4, true)
    _ = try cb.Emit(ops.Op.LdInt, &[lumen.OpReg(3), lumen.OpImm(100_000)])
    _ = try cb.Emit(ops.Op.Return, &[lumen.OpReg(3)])
    rec := try cb.Build()
    code_bytes := rec.code.Items()
    pc1: u32 = 0
    pc2 := (try lumen.DecodeInstruction(code_bytes, pc1)).len
    pc3 := pc2 + (try lumen.DecodeInstruction(code_bytes, pc2)).len

    // Request breakpoint on line 2 col 1 (comment-only line) -> slides forward to line 3 Wide instruction pc2.
    var cluster := ClusterDebugState.New(&a)
    var agent := AgentDebugState.New(&a, 1)
    loc_slide := try cluster.SetBreakpointAtLocation(mut agent, 5, rec.code.Items(), rec.positions.Items(), &src, &lines, 2, 1)
    Assert(loc_slide.pc == pc2)
    Assert(loc_slide.opcode_off == pc2 + 1)
    Assert(loc_slide.line == 3)

    // Request breakpoint directly on line 4 col 5 -> resolves to ExtraWide instruction pc3, Break after 0xFF!
    loc4 := try cluster.SetBreakpointAtLocation(mut agent, 5, rec.code.Items(), rec.positions.Items(), &src, &lines, 4, 5)
    Assert(loc4.pc == pc3)
    Assert(loc4.opcode_off == pc3 + 1)
    Assert(loc4.line == 4)

    _ = p2
    active := cluster.ActiveCode(5, rec.code.Items())
    Assert(active[Cast[int](pc1)] == ops.OpCode(ops.Op.LdInt))
    Assert(active[Cast[int](pc2)] == lumen.PrefixWide && active[Cast[int](pc2 + 1)] == ops.OpCode(ops.Op.Break))
    Assert(active[Cast[int](pc3)] == lumen.PrefixExtraWide && active[Cast[int](pc3 + 1)] == ops.OpCode(ops.Op.Break))
}

test "debug copies block quickening under budget interim, skip flush-all (LB12), and exclude Break from images and LUMA cache (03 2.10)" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()

    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := trusted.TrustedSpace.New(&a, mut res_tbl, 31, 1024 * 1024).Must()
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    var cta := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    (table, cap) := trusted.CodeTable.NewWithVerifyCap(16, 16).Must()
    var ct := table

    // Function A (debugged) and Function B (clean, quickened).
    var cba := lumen.CodeBuilder.New(&a, lumen.FunctionKind.Normal, 0)
    cba.SetFlags(lumen.FlagStrict)
    cba.SetRegisters(2, 2)
    _ = cba.Emit(ops.Op.LdInt, &[lumen.OpReg(1), lumen.OpImm(11)]).Must()
    _ = cba.Emit(ops.Op.Return, &[lumen.OpReg(1)]).Must()
    fn_a := DebugPublish(mut ct, &cap, &cta, &a, mut cba).Must()

    var cbb := lumen.CodeBuilder.New(&a, lumen.FunctionKind.Normal, 0)
    cbb.SetFlags(lumen.FlagStrict)
    cbb.SetRegisters(2, 2)
    _ = cbb.Emit(ops.Op.LdInt, &[lumen.OpReg(1), lumen.OpImm(22)]).Must()
    _ = cbb.Emit(ops.Op.Return, &[lumen.OpReg(1)]).Must()
    fn_b := DebugPublish(mut ct, &cap, &cta, &a, mut cbb).Must()

    img_a := ct.States().Verified(fn_a).Must()
    img_b := ct.States().Verified(fn_b).Must()
    base_a := CodeOf(img_a.Bytes())
    base_b := CodeOf(img_b.Bytes())

    var cluster := ClusterDebugState.New(&a)
    var agent := AgentDebugState.New(&a, 1)

    // Set breakpoint on fn_a -> TierStep becomes Debug; quickener & OnBudgetInterim leave fn_a alone.
    cluster.SetBreakpoint(mut agent, fn_a, base_a, 0).Must()
    Assert(cluster.StepOf(fn_a) == TierStep.Debug)
    Assert(!cluster.PublishQuickenedCopy(fn_a, base_a).Must())

    var blk := trusted.AgentBlock.NewUnpublished().Must()
    defer {
        _ = blk.Free()
    }
    var ab := blk.Split()
    {
        tbl := trusted.TierBudgetTable.New(ab.AgentPoke(), 16, 16).Must()
        defer tbl.Release()
        Assert(tbl.Install(ab.CxMut()))
        slot_a := tbl.SlotOf(ab.Cx(), fn_a)
        slot_a.Reset(0, 0)
        if slot_a.Spend(1) {
            OnBudgetInterim(slot_a, fn_a, mut cluster)
        }
        Assert(cluster.StepOf(fn_a) == TierStep.Debug)
    }

    // Meanwhile fn_b publishes a quickened copy.
    var qb := List[u8].New(&a)
    for b in base_b {
        qb.Push(b).Must()
    }
    qb.ItemsMut()[0] = 0xC1
    Assert(cluster.PublishQuickenedCopy(fn_b, qb.Items()).Must())
    Assert(cluster.StepOf(fn_b) == TierStep.Quickened)

    // flush-all skips fn_a (has debug copy, LB12) and flushes fn_b!
    var flushed := List[u32].New(&a)
    var skipped := List[u32].New(&a)
    count := cluster.FlushAll(&[fn_a, fn_b], mut flushed, mut skipped).Must()
    Assert(count == 1)
    Assert(flushed.Len() == 1 && flushed.Items()[0] == fn_b)
    Assert(skipped.Len() == 1 && skipped.Items()[0] == fn_a)
    Assert(cluster.HasDebugCopy(fn_a))
    Assert(!cluster.HasQuickenedCopy(fn_b))
    Assert(cluster.StepOf(fn_b) == TierStep.Cold)

    // Clean image export and LUMA cache entry build exclude Op.Break & quickened opcodes even with fn_a debugged.
    clean_img_a := ExportCleanImage(&a, &ct, fn_a).Must()
    Assert(VerifyCleanCode(CodeSectionOf(clean_img_a).Must()))
    parse_opts := prism.ParseOptions.Default()
    key := cache.KeyOf("test".AsBytes(), prism.SourceKind.Script, prism.ParseGoal.ScriptGoal, &parse_opts, &prism.VxNoTypeDeps, &[7; 32])
    var build_id: cache.BuildId = [9; 32]
    lookup := cache.MapAtomLookup.New(&a)
    sink := CleanVerifySink(next_idx: 0, saw_dirty: false)
    var writer := cache.LumaWriter.New(&a, sink, lookup).Must()
    root := ExportCleanRecords(&a, &ct, &[fn_a, fn_b], fn_b, mut writer).Must()
    (entry: sealed, inner) := writer.Seal(root, &key, &build_id)
    Assert(!inner.saw_dirty)
    entry := sealed.Must()
    header := cache.VerifyLumaWithBuild(entry, some(&build_id)).Must()
    Assert(!header.is_module && header.magic == cache.LumaMagic)
    var atoms := cache.AtomTableBuilder.New(&a)
    var loaded := CleanVerifySink(next_idx: 0, saw_dirty: false)
    loaded_root := cache.LoadScript(&a, entry, some(&key), &build_id, mut loaded, mut atoms).Must().Must()
    Assert(loaded_root == root && loaded.next_idx == 2 && !loaded.saw_dirty)

    _ = ct.FreeImages(&cta)
    ct.ReleaseWithVerifyCap(cap)
    census := cta.Release()
    Assert(census.leaked_blocks == 0)
    pool.Close()
    Assert(ts.Teardown(mut res_tbl) == 0)
}

// RecordSink adapter used to verify loaded `LUMA` cache entries contain zero `Op.Break` / quickened opcodes.
view struct CleanVerifySink {
    next_idx: u32
    saw_dirty: bool
}

impl lumen.RecordSink for CleanVerifySink {
    Make(mut self, rec: &lumen.CodeRecord, body_id: u32): lumen.LumenError!u32 {
        if !VerifyCleanCode(rec.code.Items()) {
            self.saw_dirty = true
        }
        idx := self.next_idx
        self.next_idx += 1
        return idx
    }
}
