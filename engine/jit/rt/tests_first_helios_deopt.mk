// Why: First-Helios forced deoptimization needs tests for args-only frame reconstruction, save-area validation, exit link security, and ResumeInRay.
// What: Tests for ReconstructExitFrame, StageFirstHeliosDeoptBundle, LockInstalledExitLink, and ResumeInRay.
// How: Verifies overflow argument shifting across arity boundaries, constant blinding of guard/fold values, alignment checks on ExitSaveArea, and DepInvalid rejection.

import glint
import helios
import helios_ir
import layout
import oct_base.hash
import oct_exec.ic
import oct_exec.runtime
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.barrier
import oct_heap.cage
import oct_heap.cx
import oct_heap.halo
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_platform.cpu
import oct_platform.vm
import masm
import std.raw

DeoptTestGuardedScript(): str {
    return "'use strict'; var side = 0; var captured = null; function guardedFold(x) { if (x === 17) { return 17 + 19; } side = side + 1; captured = x; return x.v + 19; }"
}

test "L3 FirstHeliosDeopt exit frame reconstruction admits valid args-only exit and rejects forged forms" (sys: &System) {
    a := sys.arena
    var tbl := vm.ReservationTable.New(a)
    defer tbl.Close()
    var space := try trusted.TrustedSpace.New(a, mut tbl, 1, 8_388_608)
    defer { _ = space.Teardown(mut tbl) }
    var pool := trusted.TrustedPool.New(mut space, &tbl)
    defer pool.Close()
    var alloc := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer { Assert(alloc.Release().leaked_blocks == 0) }
    (table: created, cap) := try trusted.CodeTable.NewPreparedWithVerifyCap(64, 16)
    var ct := created
    defer {
        _ = ct.FreeImages(&alloc)
        ct.ReleaseWithVerifyCap(cap)
    }

    rec := glint.DrvVerifiedFunction(a, DeoptTestGuardedScript()).Must()
    index := lumen.MakeFunction(mut ct, &alloc, a, &rec).Must()
    Assert(FirstGlintTestVerify(a, &ct, &cap, index))
    fn_entry := ct.GetFunction(index).Must()
    verified := ct.States().Verified(index).Must()

    plan := PrepareFirstHeliosDeoptExitPlan(a, a, &ct, index, verified.Ref(), verified.Bytes(), &fn_entry).Must()
    Assert(plan.fn_index == index && plan.arity == 1 && plan.slow_pc > plan.guard_pc)
    exits := DeoptStageExitRecords(a, a, &ct, &plan).Must()

    var vs := try stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes)
    defer vs.Release()
    var ctx := cx.NewCx()
    ctx.vm_base = Trunc[uint](vs.Base())
    ctx.vm_limit = vs.CommittedBytes()
    ctx.js_depth = 1
    ctx.js_depth_limit = 4
    fp := FirstHeliosMarkerBytes
    // Caller pushed 2 arguments for a 1-arg function so extra argument must be shifted to overflow cell.
    ctx.vm_sp = fp +% stack.LumenFrameBytes(fn_entry.Arity(), fn_entry.Regs(), 2)
    ctx.lumen_fp = fp
    code_cell := stack.EncodeLumenCodeCell(index, true)
    vs.WriteFrameHeader(fp, stack.LumenFrameHeader(
        caller_vm_sp: 0,
        code_cell: code_cell,
        return_state: 77,
        argc: 2,
        caller_realm: 0,
    ))
    closure := word.EncodeObject(1).Must()
    other_closure := word.EncodeObject(2).Must()
    arg0_deopt := word.EncodeObject(3).Must()
    arg1_extra := word.BoxInt32(99)
    vs.WriteFrameCell(fp, stack.CellCallee, closure)
    vs.WriteFrameCell(fp, stack.CellNewTarget, word.Undefined)
    vs.WriteFrameCell(fp, stack.CellThis, word.Undefined)
    vs.WriteFrameCell(fp, stack.CellArgsBase, word.BoxInt32(17))
    vs.WriteFrameCell(fp, stack.CellArgsBase +% 1, arg1_extra)

    var save: [helios.ExitSaveAreaBytes / 8]u64 = [0; helios.ExitSaveAreaBytes / 8]
    save[helios.ExitSaveGprWord(u8(helios_ir.Gpr.Rdx)).Must()] = arg0_deopt
    empty_spill: [0]u64 = []
    saved := ExitSavedWords(closure: closure, spill: &empty_spill, save: &save)

    // Negative cases: Full form, out-of-range descriptor, forged closure, forged new_target, bad caller_vm_sp, bad vm_sp.
    Assert(exits.ReconstructExitFrame(0, &saved, ExitFrameForm.Full, mut ctx, mut vs).IsNone())
    Assert(exits.ReconstructExitFrame(1, &saved, ExitFrameForm.ArgsOnly, mut ctx, mut vs).IsNone())
    bad_closure := ExitSavedWords(closure: other_closure, spill: &empty_spill, save: &save)
    Assert(exits.ReconstructExitFrame(0, &bad_closure, ExitFrameForm.ArgsOnly, mut ctx, mut vs).IsNone())
    vs.WriteFrameCell(fp, stack.CellNewTarget, word.False)
    Assert(exits.ReconstructExitFrame(0, &saved, ExitFrameForm.ArgsOnly, mut ctx, mut vs).IsNone())
    vs.WriteFrameCell(fp, stack.CellNewTarget, word.Undefined)
    saved_sp := ctx.vm_sp
    ctx.vm_sp = saved_sp - 8
    Assert(exits.ReconstructExitFrame(0, &saved, ExitFrameForm.ArgsOnly, mut ctx, mut vs).IsNone())
    ctx.vm_sp = saved_sp

    // Positive reconstruction (argc == 2 > arity): shifts extra arg to overflow cell, writes arg0 from Rdx save, clears ArgsOnly last.
    recon := exits.ReconstructExitFrame(0, &saved, ExitFrameForm.ArgsOnly, mut ctx, mut vs).Must()
    Assert(recon.fn_index == index && recon.resume_pc == plan.slow_pc && recon.fp == fp &&
        recon.vm_sp == ctx.vm_sp && recon.js_depth == 1)
    ledger := recon.ledger.Must()
    Assert(ledger.fn_index == index && ledger.offset == plan.guard_pc && ledger.kind == helios_ir.CheckKind.Int32)
    h_after := vs.ReadFrameHeader(fp)
    Assert(h_after.code_cell != code_cell &&
        h_after.code_cell == stack.EncodeLumenCodeCell(index, false) &&
        h_after.argc == 2 && h_after.return_state == 77)
    Assert(vs.ReadFrameCell(fp, stack.CellCallee) == closure &&
        vs.ReadFrameCell(fp, stack.CellNewTarget) == word.Undefined &&
        vs.ReadFrameCell(fp, stack.CellThis) == word.Undefined &&
        vs.ReadFrameCell(fp, stack.CellArgsBase) == arg0_deopt &&
        vs.ReadFrameCell(fp, stack.CellArgsBase +% u64(fn_entry.Regs()) +% 1) == arg1_extra)
    for loc in 1..u64(fn_entry.Regs()) {
        Assert(vs.ReadFrameCell(fp, stack.CellArgsBase +% loc) == word.Undefined)
    }

    // Already-reconstructed frame cannot be reconstructed a second time.
    Assert(exits.ReconstructExitFrame(0, &saved, ExitFrameForm.ArgsOnly, mut ctx, mut vs).IsNone())

    // Boundary case: argc == 0 (< arity), stale dirty cells cleared, missing fixed arg filled from Rdx.
    ctx.vm_sp = fp +% stack.LumenFrameBytes(fn_entry.Arity(), fn_entry.Regs(), 0)
    vs.WriteFrameHeader(fp, stack.LumenFrameHeader(
        caller_vm_sp: 0, code_cell: code_cell, return_state: 78, argc: 0, caller_realm: 0,
    ))
    vs.WriteFrameCell(fp, stack.CellArgsBase, word.BoxInt32(123))
    vs.WriteFrameCell(fp, stack.CellArgsBase +% 1, word.BoxInt32(456))
    recon0 := exits.ReconstructExitFrame(0, &saved, ExitFrameForm.ArgsOnly, mut ctx, mut vs).Must()
    Assert(recon0.fn_index == index && vs.ReadFrameCell(fp, stack.CellArgsBase) == arg0_deopt)
    for loc in 1..u64(fn_entry.Regs()) {
        Assert(vs.ReadFrameCell(fp, stack.CellArgsBase +% loc) == word.Undefined)
    }

    // Boundary case: argc == 1 (== arity).
    ctx.vm_sp = fp +% stack.LumenFrameBytes(fn_entry.Arity(), fn_entry.Regs(), 1)
    vs.WriteFrameHeader(fp, stack.LumenFrameHeader(
        caller_vm_sp: 0, code_cell: code_cell, return_state: 79, argc: 1, caller_realm: 0,
    ))
    vs.WriteFrameCell(fp, stack.CellArgsBase, word.BoxInt32(17))
    recon1 := exits.ReconstructExitFrame(0, &saved, ExitFrameForm.ArgsOnly, mut ctx, mut vs).Must()
    Assert(recon1.fn_index == index && vs.ReadFrameCell(fp, stack.CellArgsBase) == arg0_deopt)
    for loc in 1..u64(fn_entry.Regs()) {
        Assert(vs.ReadFrameCell(fp, stack.CellArgsBase +% loc) == word.Undefined)
    }

    // Boundary case: overlapping overflow shift (argc > arity + regs).
    over_argc := u64(fn_entry.Regs()) + 3
    ctx.vm_sp = fp +% stack.LumenFrameBytes(fn_entry.Arity(), fn_entry.Regs(), over_argc)
    vs.WriteFrameHeader(fp, stack.LumenFrameHeader(
        caller_vm_sp: 0, code_cell: code_cell, return_state: 80, argc: over_argc, caller_realm: 0,
    ))
    vs.WriteFrameCell(fp, stack.CellArgsBase, word.BoxInt32(17))
    for k in 1..over_argc {
        vs.WriteFrameCell(fp, stack.CellArgsBase +% k, word.BoxInt32(Trunc[i32](100 +% k)))
    }
    recon_over := exits.ReconstructExitFrame(0, &saved, ExitFrameForm.ArgsOnly, mut ctx, mut vs).Must()
    Assert(recon_over.fn_index == index && vs.ReadFrameCell(fp, stack.CellArgsBase) == arg0_deopt)
    for loc in 1..u64(fn_entry.Regs()) {
        Assert(vs.ReadFrameCell(fp, stack.CellArgsBase +% loc) == word.Undefined)
    }
    for k in 1..over_argc {
        Assert(vs.ReadFrameCell(fp, stack.CellArgsBase +% u64(fn_entry.Regs()) +% k) == word.BoxInt32(Trunc[i32](100 +% k)))
    }
}

test "L3 FirstHeliosDeopt staged native code seals guarded SX15 body and rejects unaligned save reads" (sys: &System) {
    a := sys.arena
    native := StageFirstHeliosDeoptNative(a, 7, FirstHeliosTestSeed).Must()
    bytes := native.Bytes()
    storage := native.Storage()
    Assert(bytes.Len() > 0 && storage.Len() > bytes.Len() &&
        native.exit_return > 0 && native.resume_return > native.exit_return &&
        native.validate_return > native.resume_return && native.detour_jump > native.validate_return)
    // Neither guard target 17 nor fast result 36 may appear in clear in staged bytes or the blinded pool.
    Assert(!masm.HasScriptConstant(storage, word.BoxInt32(DeoptGuardTarget), masm.Width.W64))
    Assert(!masm.HasScriptConstant(storage, word.BoxInt32(DeoptFoldResult), masm.Width.W64))
    Assert(native.Relocs().Len() == 12)

    // Save-area reader must validate bounds, alignment, and exit_fp relative save_addr/closure slots.
    var vs := try stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes)
    defer vs.Release()
    var ctx := cx.NewCx()
    ctx.vm_base = Trunc[uint](vs.Base())
    ctx.vm_limit = vs.CommittedBytes()
    var out_save: [helios.ExitSaveAreaBytes / 8]u64 = [0; helios.ExitSaveAreaBytes / 8]
    save_words_below_fp := (-DeoptSaveOffset) / 8
    closure_words_below_fp := (-layout.HeliosClosure) / 8
    var buf: [68]u64 = [0; 68]
    base_addr := u64(raw.Addr(raw.Of(&buf[0])))
    var fp_idx := save_words_below_fp + 6
    if ((base_addr +% Trunc[u64](8 * fp_idx)) & 15) != 0 {
        fp_idx += 1
    }
    save_idx := fp_idx - save_words_below_fp
    closure_idx := fp_idx - closure_words_below_fp
    buf[closure_idx] = word.EncodeObject(5).Must()
    buf[save_idx + helios.ExitSaveGprWord(u8(helios_ir.Gpr.Rdx)).Must()] = word.BoxInt32(42)
    exit_fp_addr := u64(raw.Addr(raw.Of(&buf[fp_idx])))
    expected_save_addr := u64(raw.Addr(raw.Of(&buf[save_idx])))
    Assert((exit_fp_addr & 15) == 0)
    Assert(FirstHeliosDeoptReadSave(&ctx, expected_save_addr, mut out_save).IsNone())
    // 8-byte aligned but not 16-byte aligned exit_fp, and small exit_fp below save_neg must be rejected.
    ctx.exit_fp = Trunc[uint](exit_fp_addr + 8)
    Assert(FirstHeliosDeoptReadSave(&ctx, expected_save_addr + 8, mut out_save).IsNone())
    ctx.exit_fp = 16
    Assert(FirstHeliosDeoptReadSave(&ctx, expected_save_addr, mut out_save).IsNone())
    // entry_top bounds: exit_fp >= entry_top or out-of-bounds entry_top must be rejected.
    ctx.exit_fp = Trunc[uint](exit_fp_addr)
    ctx.entry_top = Trunc[uint](exit_fp_addr)
    Assert(FirstHeliosDeoptReadSave(&ctx, expected_save_addr, mut out_save).IsNone())
    ctx.entry_top = Trunc[uint](u64(0) -% 16)
    Assert(FirstHeliosDeoptReadSave(&ctx, expected_save_addr, mut out_save).IsNone())
    ctx.entry_top = Trunc[uint](exit_fp_addr + 16)
    Assert(FirstHeliosDeoptReadSave(&ctx, expected_save_addr + 4, mut out_save).IsNone())
    Assert(FirstHeliosDeoptReadSave(&ctx, expected_save_addr + 8, mut out_save).IsNone())
    Assert(FirstHeliosDeoptReadSave(&ctx, 0, mut out_save).IsNone())
    got_closure := FirstHeliosDeoptReadSave(&ctx, expected_save_addr, mut out_save).Must()
    Assert(got_closure == buf[closure_idx] &&
        out_save[helios.ExitSaveGprWord(u8(helios_ir.Gpr.Rdx)).Must()] == word.BoxInt32(42))
}

test "L3 FirstHeliosDeopt installed exit link rejects DepUnvalidated, wrong exit_pc, wrong CodeTable and retires clean" (sys: &System) {
    a := sys.arena
    secret := hash.Secret.New(13, 19)
    var tbl := vm.ReservationTable.New(a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(a, mut tbl, 1, 16_777_216)
    ts_base := ts.Base()
    defer { _ = ts.Teardown(mut tbl) }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(8192, 128)
    defer bt.Release(&pool)
    var chunks := halo.ChunkPool.New(a, &c)
    defer chunks.Close()
    var old := halo.OldAllocator.New(a, 1, 1)
    defer old.Close()
    var large := halo.LargeAllocator.New(a, 1, 3)
    defer large.Close()
    var public := halo.PublicBlockAllocator.New(a, 3)
    defer public.Close()
    var blk := try trusted.AgentBlock.NewUnpublished()
    defer { _ = blk.Free() }
    var views := blk.Split()
    pk := views.AgentPoke()
    agent_cx := views.CxMut()
    agent_cx.cage_base = c.ObjBase()
    var nursery := halo.Nursery.New(a, 1)
    defer { _ = nursery.Release(&c, &tbl, mut bt, mut chunks, mut *agent_cx, none) }
    var talloc := trusted.AgentTrustedAlloc.New(&pool, 262_144)
    defer { _ = talloc.Release() }
    var state := try halo.AgentObjectState.New(&talloc, ts_base, 1, 0, mut *agent_cx)
    defer state.Release(mut *agent_cx)
    var bctx := try barrier.BarrierContext.New(a, &pool, mut *agent_cx)
    defer bctx.Release()
    var atoms := try string.AtomTable.New(&pool)
    defer atoms.Release(&pool)
    hasher := cell.AgentHashGen.New(&state, 1, secret)

    var store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    ss := shape.ShapeSpace.New(&pool, &store, 4096, 64, cx.NoChecksHooks) else err {
        _ = store.Release()
        fail err
    }
    defer {
        kept := ss.Release()
        Assert(store.Release().Excluding(kept).leaked_blocks == 0)
    }

    (table: created, cap) := try trusted.CodeTable.NewPreparedWithVerifyCap(64, 16)
    var table := created
    defer {
        _ = table.FreeImages(&store)
        table.ReleaseWithVerifyCap(cap)
    }
    rec := glint.DrvVerifiedFunction(a, DeoptTestGuardedScript()).Must()
    index := lumen.MakeFunction(mut table, &store, a, &rec).Must()
    Assert(FirstGlintTestVerify(a, &table, &cap, index))
    fn_entry := table.GetFunction(index).Must()
    image := table.States().Verified(index).Must().Ref()
    Assert(table.BindClusterJitEntropy(&cap, mut c, some(FirstHeliosTestSeed)))

    var s := string.StrHeap(
        c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, agent_cx: mut *agent_cx,
        nursery: mut nursery, old: mut old, large: mut large, public: mut public,
        bctx: mut bctx, state: &state, secret: secret,
    )
    h := string.HeapEnv(atoms: &atoms, pool: &pool, hasher: &hasher, pk: pk)
    s.agent_cx.agent_id = 1
    var cycle := try halo.OldCycle.New(a, h.pool, 1, s.old.SweepEpoch(), 1024)
    defer cycle.Release()
    var r := try realm.Realm.New(a, &ss, none, 1, 0, 1, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), s.secret)
    defer r.Release()
    runtime.EnterRealm(mut *s.agent_cx, &r)
    defer { s.agent_cx.realm = 0 }
    names := try runtime.InternNames(mut s, h.atoms)
    var vs := try stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes)
    defer vs.Release()
    s.agent_cx.vm_base = Trunc[uint](vs.Base())
    s.agent_cx.vm_limit = vs.CommittedBytes()
    var env_scratch := try a.Sub()
    defer env_scratch.Free()
    fns: [0]runtime.NativeFn = []
    natives := try runtime.RegisterNatives(mut table, &fns)
    var out := List[u8].New(a)
    var embed_buf := List[u8].New(a)
    var jobs := runtime.JobQueue.New(a)
    var rem := halo.TrustedRemembered.New(a)
    defer rem.Close()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    try cell.PopulateInstanceTypeTable(mut types)
    try elements.RegisterStoreTypes(mut types)
    try string.RegisterTypes(mut types)
    try closure.RegisterClosureTypes(mut types)
    var env := runtime.Env(s: mut s, pk: h.pk, cycle: mut cycle, ss: &ss, agent: none, atoms: h.atoms,
        realm: mut r, names: names, call: FirstGlintFixtureNoCall, vs: mut vs, code: mut table,
        ray: none, tier: none, first_glint_budget: none, natives: natives, out: mut out, embed_buf: mut embed_buf, script: none,
        scratch: &env_scratch, jobs: mut jobs, trusted_rem: mut rem, types: &types, after_collect: none, proxy: none, clock: none, symbol_reg: none, hash_gen: none, pinned_syms: none, random_state: runtime.RandomState.Default(), global_object: word.Undefined, root_scope: none, interrupt_hooks: trusted.NoInterruptHooks, host_event_loop: none, module_hooks: none)

    alloc_heap := a.Alloc()
    var inst := NewFirstHeliosDeoptInstaller(alloc_heap).Must()
    var cc := ClusterCode.New(alloc_heap, env.s.c.ClusterId()).Must()
    v_live := env.code.States().Verified(index).Must()
    rec_check := lumen.ReadImage(a, v_live.Bytes()).Must()
    bad_exact_pc := Trunc[u32](rec_check.code.Len())
    plan := PrepareFirstHeliosDeoptExitPlan(a, a, &*env.code, index, image, v_live.Bytes(), &fn_entry).Must()
    slow_pc := plan.slow_pc
    owner := StageActiveHeliosRealmDep(a, mut env, index, image).Must()
    (owner: live_opt, refusal: live_why) := InstallFirstHeliosDeopt(a, a, mut cc, &inst, owner, plan, 1)
    var installed := live_opt else {
        Assert((Target.os != Os.Windows || Target.arch != Arch.X64 || !vm.QuerySupported()) && live_why.Must() == layout.CompileErrorKind.Unsupported)
        cc.Release()
        inst.Release()
        return
    }

    // Before Validate, dep is DepUnvalidated so LockInstalledExitLink must refuse even if exit_pc matches.
    cx_addr := raw.Addr(raw.Of(&*env.s.agent_cx))
    {
        other_table := trusted.CodeTable.NewPrepared(32, 16).Must()
        defer other_table.Release()
        if l := installed.LockInstalledExitLink(&env, &*env.code, cx_addr) {
            l.Unlock()
            Assert(false)
        }
        if l := installed.LockInstalledExitLink(&env, &other_table, cx_addr) {
            l.Unlock()
            Assert(false)
        }
    }

    saved_exit_pc := env.s.agent_cx.exit_pc
    env.s.agent_cx.exit_pc = Trunc[uint](installed.published.exit_return)
    if l := installed.LockInstalledExitLink(&env, &*env.code, cx_addr) {
        l.Unlock()
        Assert(false)
    }

    // Transition DepUnvalidated -> DepValid via Validate, then verify LockInstalledExitLink refuses
    // forged exit_pc, wrong cx_addr, wrong CodeTable, and unbacked frames even when DepValid.
    vguard := installed.published.code.LockInstalled(&*env.code).Must()
    vlink := FirstHeliosValidateLink(guard: vguard, realm_record: installed.nodebug.RealmRecord())
    Assert(installed.Validate(&*env.realm, &vlink).Must())
    vlink.Unlock()

    for bad_pc in [u64(0), installed.published.validate_return, installed.published.resume_return, installed.published.exit_return] {
        env.s.agent_cx.exit_pc = Trunc[uint](bad_pc)
        if l := installed.LockInstalledExitLink(&env, &*env.code, cx_addr) {
            l.Unlock()
            Assert(false)
        }
    }
    env.s.agent_cx.exit_pc = Trunc[uint](installed.published.exit_return)
    if l := installed.LockInstalledExitLink(&env, &*env.code, cx_addr + 8) {
        l.Unlock()
        Assert(false)
    }
    env.s.agent_cx.exit_pc = saved_exit_pc

    // ResumeInRay negative tests: reject PC beyond SecCode, ArgsOnly frame, and js_depth == 0 without leaking js_depth.
    fp := FirstHeliosMarkerBytes
    env.vs.WriteNativeMarker(0, 0, 0)
    env.vs.WriteFrameCell(0, stack.CellCodeRecord, stack.EncodeNativeMarkerCell())
    env.s.agent_cx.lumen_fp = fp
    env.s.agent_cx.vm_sp = fp +% stack.LumenFrameBytes(fn_entry.Arity(), fn_entry.Regs(), 1)
    env.s.agent_cx.js_depth = 1
    env.s.agent_cx.js_depth_limit = 4
    env.vs.WriteFrameHeader(fp, stack.LumenFrameHeader(
        caller_vm_sp: 0, code_cell: stack.EncodeLumenCodeCell(index, false), return_state: 0, argc: 1, caller_realm: u64(env.s.agent_cx.realm),
    ))
    Assert(ResumeInRay(mut env, fp, bad_exact_pc) == word.Exc)
    Assert(env.s.agent_cx.js_depth == 0 && env.s.agent_cx.lumen_fp == 0 && env.s.agent_cx.vm_sp == fp &&
        env.s.agent_cx.pending != word.Undefined)
    env.s.agent_cx.pending = word.Undefined
    // Calling ResumeInRay with js_depth == 0 must refuse without underflowing js_depth.
    Assert(ResumeInRay(mut env, fp, slow_pc) == word.Exc)
    Assert(env.s.agent_cx.js_depth == 0 && env.s.agent_cx.pending != word.Undefined)
    env.s.agent_cx.pending = word.Undefined
    // ArgsOnly flag still set must be refused and cleanly pop the frame.
    env.s.agent_cx.lumen_fp = fp
    env.s.agent_cx.vm_sp = fp +% stack.LumenFrameBytes(fn_entry.Arity(), fn_entry.Regs(), 1)
    env.s.agent_cx.js_depth = 1
    env.vs.WriteFrameHeader(fp, stack.LumenFrameHeader(
        caller_vm_sp: 0, code_cell: stack.EncodeLumenCodeCell(index, true), return_state: 0, argc: 1, caller_realm: u64(env.s.agent_cx.realm),
    ))
    Assert(ResumeInRay(mut env, fp, slow_pc) == word.Exc)
    Assert(env.s.agent_cx.js_depth == 0 && env.s.agent_cx.lumen_fp == 0 && env.s.agent_cx.vm_sp == fp &&
        env.s.agent_cx.pending != word.Undefined)
    env.s.agent_cx.pending = word.Undefined
    env.s.agent_cx.vm_sp = 0

    // Break NoDebug cell (DepInvalid) -> LockInstalledExitLink must now refuse even with exact exit_pc.
    guard := installed.published.code.LockInstalled(&*env.code).Must()
    blink := FirstHeliosValidateLink(guard: guard, realm_record: installed.nodebug.RealmRecord())
    Assert(installed.Break(&*env.realm, &blink, 2))
    blink.Unlock()
    env.s.agent_cx.exit_pc = Trunc[uint](installed.published.exit_return)
    if l := installed.LockInstalledExitLink(&env, &*env.code, cx_addr) {
        l.Unlock()
        Assert(false)
    }
    env.s.agent_cx.exit_pc = saved_exit_pc

    installed.Close(&*env.code, &*env.realm, 3, FirstBundleRetain)
    restored := env.code.GetFunction(index).Must()
    Assert(restored.Kind() == trusted.CodeKindRay && restored.CodeIndex() == 0 && restored.EntryAddr() == 0)
    cc.Release()
    inst.Release()
    Assert(vm.CodeRegionCount() == 0)
}

RematTestPutVarint(out: mut List[u8], v_in: u32) {
    var v := v_in
    for {
        b := Trunc[u8](v & 0x7F)
        v = v >> 7
        if v == 0 {
            out.Push(b) else {}
            break
        }
        out.Push(b | 0x80) else {}
    }
}

RematTestBuildStream(
    a: &Arena,
    resume_pc: u32,
    nregs: u32,
    s0: u32,
    s0_nfields: u32,
    s1: u32,
    s1_nfields: u32,
    callee_is_remat: bool,
): []u8 from a {
    var body := List[u8].New(a)
    // Header: flags=0, kind=ExitNoKind, nobjects=2, nfields=s0_nfields+s1_nfields, nframes=1.
    body.Push(0) else {}
    body.Push(helios.ExitNoKind) else {}
    RematTestPutVarint(mut body, 2)
    RematTestPutVarint(mut body, s0_nfields +% s1_nfields)
    RematTestPutVarint(mut body, 1)
    // Frame 0: code=0, offset=resume_pc, pending=0, nregs=nregs.
    RematTestPutVarint(mut body, 0)
    RematTestPutVarint(mut body, resume_pc)
    RematTestPutVarint(mut body, 0)
    RematTestPutVarint(mut body, nregs)
    // Header recipes: FsCallee, FsArgc (Const 0), FsNewTarget (Undef), FsThis (Undef).
    if callee_is_remat {
        body.Push(u8(helios_ir.RecipeTag.Remat)) else {}
        body.Push(0) else {}
    } else {
        body.Push(u8(helios_ir.RecipeTag.Slot)) else {}
        body.Push(5) else {} // zigzag(-3) = 5 -> closure slot
    }
    body.Push(u8(helios_ir.RecipeTag.Const)) else {}
    body.Push(0) else {}
    body.Push(u8(helios_ir.RecipeTag.Undefined)) else {}
    body.Push(u8(helios_ir.RecipeTag.Undefined)) else {}
    // Register recipes: reg 0 = Remat(0), reg 1 = Remat(1), reg 2 = Arguments, rest = Undefined.
    for ri in 0..Cast[int](nregs) {
        if ri == 0 {
            body.Push(u8(helios_ir.RecipeTag.Remat)) else {}
            body.Push(0) else {}
        } else if ri == 1 {
            body.Push(u8(helios_ir.RecipeTag.Remat)) else {}
            body.Push(1) else {}
        } else if ri == 2 {
            body.Push(u8(helios_ir.RecipeTag.Arguments)) else {}
        } else {
            body.Push(u8(helios_ir.RecipeTag.Undefined)) else {}
        }
    }
    // Object 0: (s0, s0_nfields) -> field 0 = Reg(Rdx) [live nursery obj], field 1 = Remat(1).
    RematTestPutVarint(mut body, s0)
    RematTestPutVarint(mut body, s0_nfields)
    for fi in 0..Cast[int](s0_nfields) {
        if fi == 0 {
            body.Push(u8(helios_ir.RecipeTag.Reg)) else {}
            body.Push(u8(helios_ir.Gpr.Rdx)) else {}
        } else {
            body.Push(u8(helios_ir.RecipeTag.Remat)) else {}
            body.Push(1) else {}
        }
    }
    // Object 1: (s1, s1_nfields) -> field 0 = Remat(0) [cycle!], field 1 = Const(1) [Int32(42)].
    RematTestPutVarint(mut body, s1)
    RematTestPutVarint(mut body, s1_nfields)
    for fi in 0..Cast[int](s1_nfields) {
        if fi == 0 {
            body.Push(u8(helios_ir.RecipeTag.Remat)) else {}
            body.Push(0) else {}
        } else {
            body.Push(u8(helios_ir.RecipeTag.Const)) else {}
            body.Push(1) else {}
        }
    }
    // Wrap in ExitTable header: count=1 (u32 LE), offset[0]=8 (u32 LE).
    b := body.Items()
    var out := a.Slice[u8](8 + b.Len()) else {
        // INVARIANT test-alloc: test arena has headroom for 1-entry exit table
        Assert(false)
        return body.Done()[0..0]
    }
    out[0] = 1
    out[1] = 0
    out[2] = 0
    out[3] = 0
    out[4] = 8
    out[5] = 0
    out[6] = 0
    out[7] = 0
    (mut out[8..]).CopyFrom(b)
    return out[..]
}

test "V2 CT4.3 AdmitExitWithRemat + ReconstructExitFrameWithRemat + MaterializeExitRemat cyclic graph + Arguments under moving nursery GC & HV1" (sys: &System) {
    a := sys.arena
    secret := hash.Secret.New(31, 37)
    var tbl := vm.ReservationTable.New(a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(a, mut tbl, 1, 16_777_216)
    ts_base := ts.Base()
    defer { _ = ts.Teardown(mut tbl) }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(8192, 128)
    defer bt.Release(&pool)
    var chunks := halo.ChunkPool.New(a, &c)
    defer chunks.Close()
    var old := halo.OldAllocator.New(a, 1, 1)
    defer old.Close()
    var large := halo.LargeAllocator.New(a, 1, 3)
    defer large.Close()
    var public := halo.PublicBlockAllocator.New(a, 3)
    defer public.Close()
    var blk := try trusted.AgentBlock.NewUnpublished()
    defer { _ = blk.Free() }
    var views := blk.Split()
    pk := views.AgentPoke()
    agent_cx := views.CxMut()
    agent_cx.cage_base = c.ObjBase()
    var nursery := halo.Nursery.New(a, 1)
    defer { _ = nursery.Release(&c, &tbl, mut bt, mut chunks, mut *agent_cx, none) }
    var talloc := trusted.AgentTrustedAlloc.New(&pool, 262_144)
    defer { _ = talloc.Release() }
    var state := try halo.AgentObjectState.New(&talloc, ts_base, 1, 0, mut *agent_cx)
    defer state.Release(mut *agent_cx)
    var bctx := try barrier.BarrierContext.New(a, &pool, mut *agent_cx)
    defer bctx.Release()
    var atoms := try string.AtomTable.New(&pool)
    defer atoms.Release(&pool)
    hasher := cell.AgentHashGen.New(&state, 1, secret)

    var store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    ss := shape.ShapeSpace.New(&pool, &store, 4096, 64, cx.NoChecksHooks) else err {
        _ = store.Release()
        fail err
    }
    defer {
        kept := ss.Release()
        Assert(store.Release().Excluding(kept).leaked_blocks == 0)
    }

    (table: created, cap) := try trusted.CodeTable.NewPreparedWithVerifyCap(64, 16)
    var table := created
    defer {
        _ = table.FreeImages(&store)
        table.ReleaseWithVerifyCap(cap)
    }
    rec := glint.DrvVerifiedFunction(a, "'use strict'; function rematTarget(a, b, c) { var d = a + b + c; return d; }").Must()
    index := lumen.MakeFunction(mut table, &store, a, &rec).Must()
    Assert(FirstGlintTestVerify(a, &table, &cap, index))
    fn_entry := table.GetFunction(index).Must()
    resume_pc: u32 = 0

    var s := string.StrHeap(
        c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, agent_cx: mut *agent_cx,
        nursery: mut nursery, old: mut old, large: mut large, public: mut public,
        bctx: mut bctx, state: &state, secret: secret,
    )
    h := string.HeapEnv(atoms: &atoms, pool: &pool, hasher: &hasher, pk: pk)
    s.agent_cx.agent_id = 1
    var cycle := try halo.OldCycle.New(a, h.pool, 1, s.old.SweepEpoch(), 1024)
    defer cycle.Release()
    var r := try realm.Realm.New(a, &ss, none, 1, 0, 1, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), s.secret)
    defer r.Release()
    runtime.EnterRealm(mut *s.agent_cx, &r)
    defer { s.agent_cx.realm = 0 }
    names := try runtime.InternNames(mut s, h.atoms)
    var vs := try stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes)
    defer vs.Release()
    s.agent_cx.vm_base = Trunc[uint](vs.Base())
    s.agent_cx.vm_limit = vs.CommittedBytes()
    var env_scratch := try a.Sub()
    defer env_scratch.Free()
    fns: [0]runtime.NativeFn = []
    natives := try runtime.RegisterNatives(mut table, &fns)
    var out := List[u8].New(a)
    var embed_buf := List[u8].New(a)
    var jobs := runtime.JobQueue.New(a)
    var rem := halo.TrustedRemembered.New(a)
    defer rem.Close()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    try cell.PopulateInstanceTypeTable(mut types)
    try elements.RegisterStoreTypes(mut types)
    try string.RegisterTypes(mut types)
    try closure.RegisterClosureTypes(mut types)
    var env := runtime.Env(s: mut s, pk: h.pk, cycle: mut cycle, ss: &ss, agent: none, atoms: h.atoms,
        realm: mut r, names: names, call: FirstGlintFixtureNoCall, vs: mut vs, code: mut table,
        ray: none, tier: none, first_glint_budget: none, natives: natives, out: mut out, embed_buf: mut embed_buf, script: none,
        scratch: &env_scratch, jobs: mut jobs, trusted_rem: mut rem, types: &types, after_collect: none, proxy: none, clock: none, symbol_reg: none, hash_gen: none, pinned_syms: none, random_state: runtime.RandomState.Default(), global_object: word.Undefined, root_scope: none, interrupt_hooks: trusted.NoInterruptHooks, host_event_loop: none, module_hooks: none)

    // Create two ordinary 2-property inline shapes `s0` ({a, b}) and `s1` ({back, num}), plus a 1-prop nursery cell.
    root_k := shape.MakeRootShapeKey(shape.InstanceOrdinary, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), 4, 0, env.realm.Subspace(), 0)
    root_sid := try env.ss.GetOrCreateRootShape(none, root_k)
    ka := try env.s.InternBytes(env.atoms, "a".AsBytes())
    kb := try env.s.InternBytes(env.atoms, "b".AsBytes())
    kback := try env.s.InternBytes(env.atoms, "back".AsBytes())
    knum := try env.s.InternBytes(env.atoms, "num".AsBytes())
    s0_a := try env.ss.AddDataProperty(root_sid, ka, shape.AttrDefaultData)
    s0 := try env.ss.AddDataProperty(s0_a, kb, shape.AttrDefaultData)
    s1_a := try env.ss.AddDataProperty(root_sid, kback, shape.AttrDefaultData)
    s1 := try env.ss.AddDataProperty(s1_a, knum, shape.AttrDefaultData)

    // Attach nursery so all object allocations live in nursery and evacuate on CollectNursery!
    env.s.nursery.Attach(&c, mut *env.s.agent_cx)
    // Allocate a genuine nursery object cell `live_nursery` with inline slot 0 = Int32(999) + a real closure object.
    s0a_rec := env.ss.GetShape(s0_a)
    live_init: [1]word.Value = [word.BoxInt32(999)]
    var obj_h := runtime.HeapOf(mut *env.s)
    live_cell := try closure.NewObjectCell(mut obj_h, s0_a, &s0a_rec, elements.KindPackedInt32, &live_init)
    live_w := word.EncodeObject(live_cell.idx).Must()
    root_rec := env.ss.GetShape(root_sid)
    cl_cell := try closure.NewObjectCell(mut obj_h, root_sid, &root_rec, elements.KindPackedInt32, &closure.NoSlots)
    cl_w := word.EncodeObject(cl_cell.idx).Must()

    nregs := u32(fn_entry.Arity()) +% u32(fn_entry.Regs())
    Assert(nregs >= 3)
    constants := [
        helios_ir.MachConst(rep: helios_ir.Rep.Word64, bits: 1),
        helios_ir.MachConst(rep: helios_ir.Rep.Int32, bits: 42),
    ]
    slots := try ExitTestAlloc(a, 0)
    valid_bytes := RematTestBuildStream(a, resume_pc, nregs, s0, 2, s1, 2, false)
    exits := try StageExitRecords(a, a, &*env.code, &[index], valid_bytes, &constants, &slots)

    // Prepare ArgsOnly caller frame on VmStack.
    fp := FirstHeliosMarkerBytes
    env.vs.WriteNativeMarker(0, 0, 0)
    env.vs.WriteFrameCell(0, stack.CellCodeRecord, stack.EncodeNativeMarkerCell())
    env.s.agent_cx.lumen_fp = fp
    env.s.agent_cx.vm_sp = fp +% stack.LumenFrameBytes(fn_entry.Arity(), fn_entry.Regs(), 1)
    env.s.agent_cx.js_depth = 1
    env.s.agent_cx.js_depth_limit = 8
    env.vs.WriteFrameHeader(fp, stack.LumenFrameHeader(
        caller_vm_sp: 0, code_cell: stack.EncodeLumenCodeCell(index, true), return_state: 0, argc: 1, caller_realm: u64(env.s.agent_cx.realm),
    ))
    env.vs.WriteFrameCell(fp, stack.CellCallee, cl_w)
    env.vs.WriteFrameCell(fp, stack.CellNewTarget, word.Undefined)
    env.vs.WriteFrameCell(fp, stack.CellThis, word.Undefined)
    env.vs.WriteFrameCell(fp, stack.CellArgsBase, word.BoxInt32(7))

    var save: [helios.ExitSaveAreaBytes / 8]u64 = [0; helios.ExitSaveAreaBytes / 8]
    save[helios.ExitSaveGprWord(u8(helios_ir.Gpr.Rdx)).Must()] = live_w
    empty_spill: [0]u64 = []
    saved := ExitSavedWords(closure: cl_w, spill: &empty_spill, save: &save)

    // Negative 1: Plain `AdmitExit` (without ShapeSpace) must reject Remat/Arguments descriptors.
    Assert(exits.AdmitExit(0, &saved, ExitFrameForm.ArgsOnly, &*env.s.agent_cx, &*env.vs).IsNone())
    // Negative 2: Bad shape id rejected by `AdmitExitWithRemat`.
    bad_shape_bytes := RematTestBuildStream(a, resume_pc, nregs, 999999, 2, s1, 2, false)
    bad_shape_exits := try StageExitRecords(a, a, &*env.code, &[index], bad_shape_bytes, &constants, &slots)
    Assert(bad_shape_exits.AdmitExitWithRemat(0, &saved, ExitFrameForm.ArgsOnly, &*env.s.agent_cx, &*env.vs, env.ss).IsNone())
    // Negative 3: `nfields != shape.prop_count` rejected by `AdmitExitWithRemat`.
    bad_nf_bytes := RematTestBuildStream(a, resume_pc, nregs, s0, 1, s1, 2, false)
    bad_nf_exits := try StageExitRecords(a, a, &*env.code, &[index], bad_nf_bytes, &constants, &slots)
    Assert(bad_nf_exits.AdmitExitWithRemat(0, &saved, ExitFrameForm.ArgsOnly, &*env.s.agent_cx, &*env.vs, env.ss).IsNone())
    // Negative 4: `Remat` in `FsCallee` rejected by `AdmitExitWithRemat`.
    bad_callee_bytes := RematTestBuildStream(a, resume_pc, nregs, s0, 2, s1, 2, true)
    match StageExitRecords(a, a, &*env.code, &[index], bad_callee_bytes, &constants, &slots) {
        ok(bad_callee_exits) {
            Assert(bad_callee_exits.AdmitExitWithRemat(0, &saved, ExitFrameForm.ArgsOnly, &*env.s.agent_cx, &*env.vs, env.ss).IsNone())
        }
        err(_) {}
    }

    // Positive: Reconstruct frame + materialize cyclic RematObject graph + Arguments under moving nursery GC & HV1!
    env.s.agent_cx.stress = halo.StressNurseryEverySafepoint | halo.StressEvacuateAll | halo.StressVerifyHeap
    var remat := ExitRematBuf.New(a)
    recon := exits.ReconstructExitFrameWithRemat(0, &saved, ExitFrameForm.ArgsOnly,
        mut *env.s.agent_cx, mut *env.vs, env.ss, mut remat, string.Cells(c: env.s.c, bt: &*env.s.bt)).Must()
    Assert(recon.fn_index == index && recon.resume_pc == resume_pc && remat.NeedsMaterialize())
    Assert(MaterializeExitRemat(mut env, &remat))
    // Force an actual moving nursery collection + HV1 verify over the reconstructed frame + materialized cyclic graph!
    before_evac_o0 := env.vs.ReadFrameCell(fp, stack.CellArgsBase)
    Assert(word.IsObject(before_evac_o0))
    col_stats := runtime.CollectNursery(a, mut env) else {
        Assert(false)
        return
    }
    Assert(col_stats.copied +% col_stats.promoted >= 4)

    // Verify reconstructed regs (updated by moving GC!): reg 0 = obj0, reg 1 = obj1, reg 2 = unmapped Arguments object!
    o0_w := env.vs.ReadFrameCell(fp, stack.CellArgsBase)
    o1_w := env.vs.ReadFrameCell(fp, stack.CellArgsBase +% 1)
    args_w := env.vs.ReadFrameCell(fp, stack.CellArgsBase +% 2)
    Assert(word.IsObject(o0_w) && word.IsObject(o1_w) && word.IsObject(args_w) && o0_w != before_evac_o0)
    o0_idx := word.RefIndex(o0_w)
    o1_idx := word.RefIndex(o1_w)
    args_idx := word.RefIndex(args_w)
    Assert(env.s.bt.CellLoadShapeId(env.s.c, o0_idx, cage.ObjectHeaderBytes) == s0)
    Assert(env.s.bt.CellLoadShapeId(env.s.c, o1_idx, cage.ObjectHeaderBytes) == s1)
    args_sid := env.s.bt.CellLoadShapeId(env.s.c, args_idx, cage.ObjectHeaderBytes)
    Assert(env.ss.GetShape(args_sid).instance_type == cell.InstanceUnmappedArguments)

    // Verify `arguments[0]` captured the patched `Remat` object `o0_w` (B1: not the pre-patch `undefined` placeholder!).
    arg0_from_args := runtime.GenericGetKeyed(mut env, args_w, word.BoxInt32(0))
    Assert(arg0_from_args == o0_w)

    // Verify cyclic fields and evacuated live nursery object cell (`slot 0 == 999`)!
    s0_rec := env.ss.GetShape(s0)
    s1_rec := env.ss.GetShape(s1)
    sz0 := cell.ObjectCellSize(u32(s0_rec.internal_words), u32(s0_rec.inline_cap))
    sz1 := cell.ObjectCellSize(u32(s1_rec.internal_words), u32(s1_rec.inline_cap))
    o0_f0 := env.s.bt.CellLoadValue(env.s.c, o0_idx, sz0, cell.InlineSlotOffset(u32(s0_rec.internal_words), 0))
    o0_f1 := env.s.bt.CellLoadValue(env.s.c, o0_idx, sz0, cell.InlineSlotOffset(u32(s0_rec.internal_words), 1))
    o1_f0 := env.s.bt.CellLoadValue(env.s.c, o1_idx, sz1, cell.InlineSlotOffset(u32(s1_rec.internal_words), 0))
    o1_f1 := env.s.bt.CellLoadValue(env.s.c, o1_idx, sz1, cell.InlineSlotOffset(u32(s1_rec.internal_words), 1))
    Assert(word.IsObject(o0_f0) && o0_f1 == o1_w && o1_f0 == o0_w && o1_f1 == word.BoxInt32(42))
    // Read the evacuated nursery object's own slot 0 to prove moving GC kept it intact!
    live_idx := word.RefIndex(o0_f0)
    Assert(env.s.bt.CellLoadShapeId(env.s.c, live_idx, cage.ObjectHeaderBytes) == s0_a)
    sz_live := cell.ObjectCellSize(u32(s0a_rec.internal_words), u32(s0a_rec.inline_cap))
    live_slot0 := env.s.bt.CellLoadValue(env.s.c, live_idx, sz_live, cell.InlineSlotOffset(u32(s0a_rec.internal_words), 0))
    Assert(live_slot0 == word.BoxInt32(999))
}

test "V2 B3 EmitGlintCallDirect uses LOCK CMPXCHG for atomic 0->target call sampling" (sys: &System) {
    a := sys.arena
    rec := glint.DrvVerifiedFunction(a, "'use strict'; function callDriver(f, x) { return f(x); }").Must()
    input := glint.GlintCompileInput(
        function_index: 1,
        code_object_index: 1,
        ic_table: 0,
        features: cpu.Read(),
        scratch_slots: 2,
    )
    compiled := try glint.CompileGlintFull(a, &rec, &input, glint.GlintCompileOptions.Default(), none)
    // Verify emitted Glint call-site sampling contains two LOCK CMPXCHG QWORD ([rcx + disp], r8) instructions:
    // encoding: 0xF0 (LOCK), 0x4C (REX.WR), 0x0F, 0xB1 (CMPXCHG r/m64, r64).
    bytes := compiled.bytes
    var lock_cmpxchg_count := 0
    for i in 0..bytes.Len() - 3 {
        if bytes[i] == 0xF0 && bytes[i + 1] == 0x4C && bytes[i + 2] == 0x0F && bytes[i + 3] == 0xB1 {
            lock_cmpxchg_count += 1
        }
    }
    Assert(lock_cmpxchg_count >= 2)
}

test "V2 B2 CollectAddInlineProtoCells rejects cross-realm prototype and non-plain prototype shapes" (sys: &System) {
    a := sys.arena
    secret := hash.Secret.New(41, 43)
    var tbl := vm.ReservationTable.New(a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(a, mut tbl, 1, 16_777_216)
    ts_base := ts.Base()
    defer { _ = ts.Teardown(mut tbl) }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(8192, 128)
    defer bt.Release(&pool)
    var chunks := halo.ChunkPool.New(a, &c)
    defer chunks.Close()
    var old := halo.OldAllocator.New(a, 1, 1)
    defer old.Close()
    var large := halo.LargeAllocator.New(a, 1, 3)
    defer large.Close()
    var public := halo.PublicBlockAllocator.New(a, 3)
    defer public.Close()
    var blk := try trusted.AgentBlock.NewUnpublished()
    defer { _ = blk.Free() }
    var views := blk.Split()
    pk := views.AgentPoke()
    agent_cx := views.CxMut()
    agent_cx.cage_base = c.ObjBase()
    var nursery := halo.Nursery.New(a, 1)
    defer { _ = nursery.Release(&c, &tbl, mut bt, mut chunks, mut *agent_cx, none) }
    var talloc := trusted.AgentTrustedAlloc.New(&pool, 262_144)
    defer { _ = talloc.Release() }
    var state := try halo.AgentObjectState.New(&talloc, ts_base, 1, 0, mut *agent_cx)
    defer state.Release(mut *agent_cx)
    var bctx := try barrier.BarrierContext.New(a, &pool, mut *agent_cx)
    defer bctx.Release()
    var atoms := try string.AtomTable.New(&pool)
    defer atoms.Release(&pool)
    hasher := cell.AgentHashGen.New(&state, 1, secret)
    var store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    ss := shape.ShapeSpace.New(&pool, &store, 4096, 64, cx.NoChecksHooks) else err {
        _ = store.Release()
        fail err
    }
    defer {
        kept := ss.Release()
        Assert(store.Release().Excluding(kept).leaked_blocks == 0)
    }
    (table: created, cap) := try trusted.CodeTable.NewPreparedWithVerifyCap(64, 16)
    var table := created
    defer {
        _ = table.FreeImages(&store)
        table.ReleaseWithVerifyCap(cap)
    }
    var s := string.StrHeap(
        c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, agent_cx: mut *agent_cx,
        nursery: mut nursery, old: mut old, large: mut large, public: mut public,
        bctx: mut bctx, state: &state, secret: secret,
    )
    h := string.HeapEnv(atoms: &atoms, pool: &pool, hasher: &hasher, pk: pk)
    s.agent_cx.agent_id = 1
    var cycle := try halo.OldCycle.New(a, h.pool, 1, s.old.SweepEpoch(), 1024)
    defer cycle.Release()
    var r := try realm.Realm.New(a, &ss, none, 1, 0, 1, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), s.secret)
    defer r.Release()
    runtime.EnterRealm(mut *s.agent_cx, &r)
    defer { s.agent_cx.realm = 0 }
    names := try runtime.InternNames(mut s, h.atoms)
    var vs := try stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes)
    defer vs.Release()
    s.agent_cx.vm_base = Trunc[uint](vs.Base())
    s.agent_cx.vm_limit = vs.CommittedBytes()
    var env_scratch := try a.Sub()
    defer env_scratch.Free()
    fns: [0]runtime.NativeFn = []
    natives := try runtime.RegisterNatives(mut table, &fns)
    var out := List[u8].New(a)
    var embed_buf := List[u8].New(a)
    var jobs := runtime.JobQueue.New(a)
    var rem := halo.TrustedRemembered.New(a)
    defer rem.Close()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    try cell.PopulateInstanceTypeTable(mut types)
    var env := runtime.Env(s: mut s, pk: h.pk, cycle: mut cycle, ss: &ss, agent: none, atoms: h.atoms,
        realm: mut r, names: names, call: FirstGlintFixtureNoCall, vs: mut vs, code: mut table,
        ray: none, tier: none, first_glint_budget: none, natives: natives, out: mut out, embed_buf: mut embed_buf, script: none,
        scratch: &env_scratch, jobs: mut jobs, trusted_rem: mut rem, types: &types, after_collect: none, proxy: none, clock: none, symbol_reg: none, hash_gen: none, pinned_syms: none, random_state: runtime.RandomState.Default(), global_object: word.Undefined, root_scope: none, interrupt_hooks: trusted.NoInterruptHooks, host_event_loop: none, module_hooks: none)

    // Create a foreign-realm prototype object (`realm_subspace = env.realm.Subspace() + 1`, proto = null).
    foreign_k := shape.MakeRootShapeKey(shape.InstanceOrdinary, word.Null, 4, 0, env.realm.Subspace() +% 1, 0)
    foreign_proto_sid := try env.ss.GetOrCreateRootShape(none, foreign_k)
    foreign_proto_rec := env.ss.GetShape(foreign_proto_sid)
    var oh := runtime.HeapOf(mut *env.s)
    foreign_proto := try closure.NewObjectCell(mut oh, foreign_proto_sid, &foreign_proto_rec, elements.KindPackedInt32, &closure.NoSlots)
    foreign_proto_w := word.EncodeObject(foreign_proto.idx).Must()
    // Receiver shape inheriting from `foreign_proto` (same realm subspace as `env.realm`, prototype is cross-realm!).
    recv_k := shape.MakeRootShapeKey(shape.InstanceOrdinary, foreign_proto_w, 4, 0, env.realm.Subspace(), 0)
    recv_sid := try env.ss.GetOrCreateRootShape(none, recv_k)

    // Build a minimal verified function `SetNamed o, "p", v` using a real interned atom `"p"`.
    key_atom := try env.s.InternBytes(env.atoms, "p".AsBytes())
    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 2)
    k_p := try cb.consts.AddAtom(key_atom, "p")
    sl_p := try cb.AllocSlot(sem.SlotKind.Prop)
    set_pc: u32 = 0
    _ = try cb.Emit(ops.Op.SetNamed, &[lumen.OpReg(1), lumen.OpConst(k_p), lumen.OpReg(2), lumen.OpSlot(sl_p)])
    _ = try cb.Emit(ops.Op.Return, &[lumen.OpReg(2)])
    rec := try cb.Build()
    fn_idx: u32 = 10
    target_sid := try env.ss.AddDataProperty(recv_sid, key_atom, shape.AttrDefaultData)
    var ent := ic.EmptyPropIcEntry
    ent.kind = ic.PropKindAddInline
    ent.shape_id = recv_sid
    ent.target_shape_id = target_sid
    ent.chain_len = 1
    ent.writable = true
    ent.proto_version = env.realm.ProtoVersion()
    ent.proto_shapes[0] = foreign_proto_sid
    slot := env.jobs.ray_ic.PropSlot(fn_idx, set_pc)
    env.jobs.ray_ic.AttachPropEntry(slot, fn_idx, set_pc, key_atom, env.realm.Id(), ent)
    callees := LiveCallees(targets: List[LiveInlineTarget].New(a))
    pcells := CollectAddInlineProtoCells(a, mut env, fn_idx, &rec, &callees)
    // Cross-realm prototype MUST be rejected (0 LowProtoCells emitted)!
    Assert(pcells.Len() == 0)
}
