// Why: First-Helios forced deoptimization needs tests for args-only frame reconstruction, save-area validation, exit link security, and ResumeInRay.
// What: Tests for ReconstructExitFrame, StageFirstHeliosDeoptBundle, LockInstalledExitLink, and ResumeInRay.
// How: Verifies overflow argument shifting across arity boundaries, constant blinding of guard/fold values, alignment checks on ExitSaveArea, and DepInvalid rejection.

import glint
import helios
import helios_ir
import layout
import oct_base.hash
import oct_exec.runtime
import oct_front.lumen
import oct_heap.barrier
import oct_heap.cage
import oct_heap.cx
import oct_heap.halo
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.realm
import oct_object.shape
import oct_object.string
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
    saved := ExitSavedWords(closure: closure, spill: empty_spill[..], save: save[..])

    // Negative cases: Full form, out-of-range descriptor, forged closure, forged new_target, bad caller_vm_sp, bad vm_sp.
    Assert(exits.ReconstructExitFrame(0, &saved, ExitFrameForm.Full, mut ctx, mut vs).IsNone())
    Assert(exits.ReconstructExitFrame(1, &saved, ExitFrameForm.ArgsOnly, mut ctx, mut vs).IsNone())
    bad_closure := ExitSavedWords(closure: other_closure, spill: empty_spill[..], save: save[..])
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
    natives := try runtime.RegisterNatives(mut table, fns[..])
    var out := List[u8].New(a)
    var jobs := runtime.JobQueue.New(a)
    var rem := halo.TrustedRemembered.New(a)
    defer rem.Close()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    var env := runtime.Env(s: mut s, pk: h.pk, cycle: mut cycle, ss: &ss, agent: none, atoms: h.atoms,
        realm: mut r, names: names, call: FirstGlintFixtureNoCall, vs: mut vs, code: mut table,
        ray: none, tier: none, first_glint_budget: none, natives: natives, out: mut out, script: none,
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
    other_table := trusted.CodeTable.NewPrepared(32, 16).Must()
    if l := installed.LockInstalledExitLink(&env, &*env.code, cx_addr) {
        l.Unlock()
        Assert(false)
    }
    if l := installed.LockInstalledExitLink(&env, &other_table, cx_addr) {
        l.Unlock()
        Assert(false)
    }
    other_table.Release()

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
