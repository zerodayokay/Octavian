// Why: First-Helios blinded bundle installation needs comprehensive tests for constant blinding, page sealing, validation links, and retirement.
// What: Integration test exercising StageActiveHeliosRealmDep, InstallFirstHelios, LockInstalledValidateLink, Validate, Break, and Close.
// How: Checks refusal of unseeded tables, wrong shims, and forged frames, scans sealed pages for cleartext leaks, and asserts Env mutability while installed.

import glint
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
import oct_object.protector
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_platform.native
import oct_platform.vm
import masm
import std.proc
import std.raw

const FirstHeliosTestSeed: hash.Secret = hash.Secret(k0: 0x1357_9BDF_2468_ACE0, k1: 0x5313_3C21_A054_F3EA)
const FirstHeliosTestEntrySpan: u64 = 304
const FirstHeliosTestEntryRbpGap: u64 = 48
const FirstHeliosTestModeNormal: str = "first-helios-publish-no-entry"
const FirstHeliosTestModeRetainTable: str = "first-helios-publish-retain-table"
const FirstHeliosTestModeRetainRealm: str = "first-helios-publish-retain-realm"
const FirstHeliosTestModeRetainSameIdRealm: str = "first-helios-publish-retain-same-id-realm"
const FirstHeliosTestModeCloseValid: str = "first-helios-publish-close-valid"

FirstHeliosTestDummyValidate(cx_addr: uint): u64 {
    _ = cx_addr
    return 0
}

BuildFirstHeliosTestShims(): layout.CompileError![masm.ShimCount]u64 {
    var addrs := try BuildFirstGlintShimTable()
    addrs[masm.ShimId.TierCheck.Slot()] = 0
    val: EntShimOne = FirstHeliosTestDummyValidate
    addrs[masm.ShimId.Validate.Slot()] = EntBodyAddr(&val)
    return addrs
}

NewFirstHeliosTestInstaller(a: &Alloc): layout.CompileError!CodeInstaller from a {
    shims := try BuildFirstHeliosTestShims()
    var inst := CodeInstaller.NewFresh(a, 1) else err { fail InstSpaceError(err) }
    onerr inst.Release()
    try inst.SetShims(&shims)
    return inst
}

FirstHeliosTestRefusesPlace(a: &Arena, cc: mut ClusterCode, inst: &CodeInstaller, owner: &ActiveHeliosRealmDep): bool {
    bundle := StageFirstHeliosBundle(a, owner) else { return false }
    bad := cc.PlaceFirstHeliosBundle(a, inst, bundle) else err {
        return bundle.Cancel() && err.kind == layout.CompileErrorKind.Verify
    }
    _ = bad.Cancel()
    return false
}

FirstHeliosTestCheckEnvFree(env: mut runtime.Env, installed: &FirstHeliosInstalled): bool {
    return installed.MatchesTable(&*env.code) && env.realm.Id() != realm.InvalidRealmId
}

FirstHeliosTestLinkRefuses(installed: &FirstHeliosInstalled, env: &runtime.Env, cx_addr: uint): bool {
    if link := installed.LockInstalledValidateLink(env, cx_addr) {
        link.Unlock()
        return false
    }
    return true
}

FirstHeliosTestRefusesPublish(placed: &FirstHeliosBundlePlacement, a: &Arena, expected: layout.CompileErrorKind): bool {
    live := placed.Publish(a) else err {
        return err.kind == expected
    }
    (code, unwind_chunk, cell) := live
    _ = code
    {
        var g := placed.installer.space.Lock()
        defer g.Unlock()
        _ = g.UnregisterUnwind(unwind_chunk)
    }
    cell.Release()
    return false
}

FirstHeliosTestPublishedMatches(table: &trusted.CodeTable, ranges: &[3]vm.CodeRange, function: u32, storage_end: u64): bool {
    kinds := [trusted.CodeKindSharedStubs, trusted.CodeKindEntryStub, trusted.CodeKindHeliosFn]
    for i in 0..ranges.Len() {
        r := ranges[i]
        published := table.GetCodeObject(r.code_index) else { return false }
        map := vm.CodeMapLookup(r.start) else { return false }
        if published.Kind() != kinds[i] || published.EntryAddr() != r.start || map.start != r.start ||
            map.end != r.end || map.code_index != r.code_index || map.cluster_id != 1 ||
            vm.CodeMapLookup(r.start - 1).IsSome() || vm.CodeMapLookup(r.end).IsSome() {
            return false
        }
    }
    // Blinded pool and alignment padding after the instruction extent must NOT appear in CodeMap.
    if storage_end <= ranges[2].end || vm.CodeMapLookup(storage_end - 1).IsSome() {
        return false
    }
    f := table.GetFunction(function) else { return false }
    return f.Kind() == trusted.CodeKindFnHeliosO1 && f.CodeIndex() == ranges[2].code_index && f.EntryAddr() == ranges[2].start
}

FirstHeliosTestOsRows(chunk: vm.Chunk, ranges: &[3]vm.CodeRange, lengths: &[5]int, storage_end: u64, live: bool): bool {
    ray_split := ranges[0].start + Trunc[u64](lengths[0])
    helios_split := ranges[2].start + Trunc[u64](lengths[3])
    starts := [ranges[0].start, ray_split, ranges[1].start, ranges[2].start, helios_split]
    ends := [ray_split, ranges[0].start + Trunc[u64](lengths[1]), ranges[1].end, helios_split,
        ranges[2].start + Trunc[u64](lengths[4])]
    region := chunk.RegionChunk().Base()
    rows := chunk.Base() + Trunc[u64](vm.CodePageBytes()) - Trunc[u64](FirstUnwindRowsBytes)
    for i in 0..FirstUnwindRowCount {
        row := if live { rows + Trunc[u64](i * UnwRuntimeFunctionBytes) } else { 0 }
        for pc in starts[i]..ends[i] {
            if !native.TestFixedUnwindLookup(pc, region, row) {
                return false
            }
        }
    }
    // Every byte of padding and blinded pool after instruction end must be rejected by the Windows unwind table.
    for pc in ends[4]..storage_end {
        if !native.TestFixedUnwindLookup(pc, region, 0) {
            return false
        }
    }
    for pc in [starts[0] - 1, ends[1], starts[2] - 1, ends[2], starts[3] - 1, rows] {
        if !native.TestFixedUnwindLookup(pc, region, 0) {
            return false
        }
    }
    return true
}

FirstHeliosTestSealed(installed: &FirstHeliosInstalled, chunk: vm.Chunk): bool {
    var guard := installed.installer.Space().Lock()
    defer guard.Unlock()
    return guard.CodeViewsSealed(chunk, 0, 3 * vm.CodePageBytes()) else { false }
}

FirstHeliosTestSetFrame(env: mut runtime.Env, fn_idx: u32, helios_idx: u32, entry_raw: u64,
    env_addr: u64, validate_return: u64, entry_return: u64, native_buf: mut []u64, ep: int, fp_idx: int): bool {
    fn_entry := env.code.GetFunction(fn_idx) else { return false }
    marker_bytes := stack.NativeMarkerCells * stack.VmStackCellBytes
    frame_bytes := stack.LumenFrameBytes(fn_entry.Arity(), fn_entry.Regs(), 0)
    exit_fp := entry_raw - FirstHeliosTestEntryRbpGap
    c := mut *env.s.agent_cx
    c.vm_sp = marker_bytes + frame_bytes
    c.vm_limit = env.vs.CommittedBytes()
    c.lumen_fp = marker_bytes
    c.entry_top = Trunc[uint](entry_raw)
    c.exit_fp = Trunc[uint](exit_fp)
    c.exit_pc = Trunc[uint](validate_return)
    c.js_depth = 1
    c.js_depth_limit = 8
    realm_word := u64(c.realm)
    vm_sp := c.vm_sp

    env.vs.WriteFrameCell(0, stack.CellCallerVmSp, 0)
    env.vs.WriteFrameCell(0, stack.CellCodeRecord, stack.EncodeNativeMarkerCell())
    env.vs.WriteFrameCell(0, stack.CellReturnState, entry_raw)
    env.vs.WriteFrameCell(marker_bytes, stack.CellCallerVmSp, 0)
    env.vs.WriteFrameCell(marker_bytes, stack.CellCodeRecord, stack.EncodeLumenCodeCell(fn_idx, true))
    env.vs.WriteFrameCell(marker_bytes, stack.CellReturnState, 0)
    env.vs.WriteFrameCell(marker_bytes, stack.CellArgc, 0)
    env.vs.WriteFrameCell(marker_bytes, stack.CellCallerRealm, realm_word)

    native_buf[ep + 0] = vm_sp
    native_buf[ep + 1] = 0
    native_buf[ep + 2] = 0
    native_buf[ep + 3] = 0
    native_buf[ep + 4] = realm_word
    native_buf[ep + 5] = entry_raw
    native_buf[ep + 6] = env_addr
    native_buf[fp_idx - 1] = (u64(layout.FrameKindHelios) << layout.DescriptorKindShift) | u64(helios_idx)
    native_buf[fp_idx] = entry_raw
    native_buf[fp_idx + 1] = entry_return
    return true
}

FirstHeliosTestValidateRangeRefuses(installed: mut FirstHeliosInstalled, r: &realm.Realm,
    link: &FirstHeliosValidateLink): bool {
    _ = installed.Validate(r, link) else err {
        return match err {
            vm.RangeError { true }
            _ { false }
        }
    }
    return false
}

FirstHeliosTestExerciseValidateLink(env: mut runtime.Env, foreign_same_id: &realm.Realm, other_realm: &realm.Realm,
    cross_link: &FirstHeliosValidateLink, installed: mut FirstHeliosInstalled, break_after: bool): bool {
    if Target.os != Os.Windows || Target.arch != Arch.X64 {
        return true
    }
    env_addr := u64(raw.Addr(raw.OfMut(env)))
    cx_addr := raw.Addr(raw.OfMut(mut *env.s.agent_cx))
    helios_idx := installed.published.ranges[2].code_index
    fn_idx := installed.published.function
    fn_entry := env.code.GetFunction(fn_idx) else { return false }
    marker_bytes := stack.NativeMarkerCells * stack.VmStackCellBytes
    frame_bytes := stack.LumenFrameBytes(fn_entry.Arity(), fn_entry.Regs(), 0)
    if marker_bytes + frame_bytes > env.vs.CommittedBytes() {
        return false
    }

    saved_vm_sp := env.s.agent_cx.vm_sp
    saved_vm_limit := env.s.agent_cx.vm_limit
    saved_lumen_fp := env.s.agent_cx.lumen_fp
    saved_entry_top := env.s.agent_cx.entry_top
    saved_exit_fp := env.s.agent_cx.exit_fp
    saved_exit_pc := env.s.agent_cx.exit_pc
    saved_js_depth := env.s.agent_cx.js_depth
    saved_js_limit := env.s.agent_cx.js_depth_limit
    saved_realm := env.s.agent_cx.realm
    saved_cage_base := env.s.agent_cx.cage_base

    var native_buf: [128]u64 = [0; 128]
    buf_base := u64(raw.Addr(raw.Of(&native_buf[0])))
    entry_raw := (buf_base + 512 + 15) & ~u64(15)
    ep := Cast[int]((entry_raw - buf_base) / 8)
    fp_idx := ep - Cast[int](FirstHeliosTestEntryRbpGap / 8)
    if env_addr < entry_raw + FirstHeliosTestEntrySpan {
        return false
    }

    if !FirstHeliosTestSetFrame(env, fn_idx, helios_idx, entry_raw, env_addr, installed.published.validate_return,
        installed.published.entry_return, mut native_buf, ep, fp_idx) {
        return false
    }

    var ok := true
    // Negative checks on LockInstalledValidateLink (cx_addr, cage_base, exit_pc, route_pc, foreign_same_id, other_realm).
    if !FirstHeliosTestLinkRefuses(&*installed, &*env, cx_addr + 8) {
        ok = false
    }
    env.s.agent_cx.cage_base = 0
    if !FirstHeliosTestLinkRefuses(&*installed, &*env, cx_addr) {
        ok = false
    }
    env.s.agent_cx.cage_base = saved_cage_base
    env.s.agent_cx.exit_pc = Trunc[uint](installed.published.validate_return + 1)
    if !FirstHeliosTestLinkRefuses(&*installed, &*env, cx_addr) {
        ok = false
    }
    env.s.agent_cx.exit_pc = Trunc[uint](installed.published.validate_return)
    native_buf[fp_idx + 1] = installed.published.entry_return + 1
    if !FirstHeliosTestLinkRefuses(&*installed, &*env, cx_addr) {
        ok = false
    }
    native_buf[fp_idx + 1] = installed.published.entry_return
    env.s.agent_cx.realm = Trunc[uint](foreign_same_id.RecordAddr())
    if !FirstHeliosTestLinkRefuses(&*installed, &*env, cx_addr) {
        ok = false
    }
    env.s.agent_cx.realm = Trunc[uint](other_realm.RecordAddr())
    if !FirstHeliosTestLinkRefuses(&*installed, &*env, cx_addr) {
        ok = false
    }
    env.s.agent_cx.realm = saved_realm

    // Positive check + cross-CodeTable / wrong-Realm link enforcement -> Validate -> optional Break -> subsequent lock refuses.
    if link := installed.LockInstalledValidateLink(&*env, cx_addr) {
        if link.guard.Index() != helios_idx || link.realm_record != env.realm.RecordAddr() ||
            cross_link.guard.Index() != helios_idx || cross_link.realm_record != env.realm.RecordAddr() {
            ok = false
        }
        if !FirstHeliosTestValidateRangeRefuses(mut *installed, &*env.realm, cross_link) ||
            installed.Break(&*env.realm, cross_link, 2) ||
            !FirstHeliosTestValidateRangeRefuses(mut *installed, foreign_same_id, &link) ||
            !FirstHeliosTestValidateRangeRefuses(mut *installed, other_realm, &link) ||
            installed.Break(foreign_same_id, &link, 2) ||
            installed.Break(other_realm, &link, 2) {
            ok = false
        }
        validated := installed.Validate(&*env.realm, &link) else { false }
        dep_valid := (env.realm.ReadCommittedCodeDep(helios_idx) else { protector.DepInvalid }) == protector.DepValid
        foreign_dep := (foreign_same_id.ReadCommittedCodeDep(helios_idx) else { protector.DepInvalid }) == protector.DepUnvalidated
        other_dep := (other_realm.ReadCommittedCodeDep(helios_idx) else { protector.DepInvalid }) == protector.DepUnvalidated
        if !validated || !dep_valid || !foreign_dep || !other_dep {
            ok = false
        }
        if break_after {
            broke := installed.Break(&*env.realm, &link, 2)
            dep_invalid := (env.realm.ReadCommittedCodeDep(helios_idx) else { protector.DepValid }) == protector.DepInvalid
            if !broke || !dep_invalid {
                ok = false
            }
        }
        link.Unlock()
        if !FirstHeliosTestLinkRefuses(&*installed, &*env, cx_addr) {
            ok = false
        }
    } else {
        ok = false
    }

    env.s.agent_cx.vm_sp = saved_vm_sp
    env.s.agent_cx.vm_limit = saved_vm_limit
    env.s.agent_cx.lumen_fp = saved_lumen_fp
    env.s.agent_cx.entry_top = saved_entry_top
    env.s.agent_cx.exit_fp = saved_exit_fp
    env.s.agent_cx.exit_pc = saved_exit_pc
    env.s.agent_cx.js_depth = saved_js_depth
    env.s.agent_cx.js_depth_limit = saved_js_limit
    env.s.agent_cx.realm = saved_realm
    env.s.agent_cx.cage_base = saved_cage_base
    return ok
}

test "L-505 first Helios blinded bundle seals protected pages, publishes O1, validates link and retires" (sys: &System) {
    if sys.args.Len() != 3 || (sys.args[2] != FirstHeliosTestModeNormal &&
        sys.args[2] != FirstHeliosTestModeRetainTable && sys.args[2] != FirstHeliosTestModeRetainRealm &&
        sys.args[2] != FirstHeliosTestModeRetainSameIdRealm && sys.args[2] != FirstHeliosTestModeCloseValid) {
        Assert(sys.args.Len() >= 2)
        out := try proc.Run(sys.arena, sys.io, &[sys.args[0], sys.args[1], FirstHeliosTestModeNormal], b"", 1 << 20)
        if out.code != 0 {
            err_msg := str.From(out.stderr) else { "" }
            sys.Print("first Helios publication child exit {code}: {err_msg}\n", (code: out.code, err_msg)) else {}
        }
        Assert(out.code == 0)
        out_valid := try proc.Run(sys.arena, sys.io, &[sys.args[0], sys.args[1], FirstHeliosTestModeCloseValid], b"", 1 << 20)
        if out_valid.code != 0 {
            err_msg := str.From(out_valid.stderr) else { "" }
            sys.Print("first Helios close-valid child exit {code}: {err_msg}\n", (code: out_valid.code, err_msg)) else {}
        }
        Assert(out_valid.code == 0)
        if Target.os == Os.Windows && Target.arch == Arch.X64 {
            r1 := try proc.Run(sys.arena, sys.io, &[sys.args[0], sys.args[1], FirstHeliosTestModeRetainTable], b"", 1 << 20)
            Assert(r1.code == 25)
            r2 := try proc.Run(sys.arena, sys.io, &[sys.args[0], sys.args[1], FirstHeliosTestModeRetainRealm], b"", 1 << 20)
            Assert(r2.code == 25)
            r3 := try proc.Run(sys.arena, sys.io, &[sys.args[0], sys.args[1], FirstHeliosTestModeRetainSameIdRealm], b"", 1 << 20)
            Assert(r3.code == 25)
        }
        return
    }
    a := sys.arena
    run_mode := sys.args[2]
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
    rec := glint.DrvVerifiedFunction(a, "'use strict'; function fold() { return 17 + 19 }") else { fail vm.RangeError }
    index := lumen.MakeFunction(mut table, &store, a, &rec) else { fail vm.RangeError }
    if !FirstGlintTestVerify(a, &table, &cap, index) {
        fail vm.RangeError
    }
    image := table.States().Verified(index).Must().Ref()

    (table: cross_created, cap: cross_cap) := try trusted.CodeTable.NewPreparedWithVerifyCap(64, 16)
    var cross_table := cross_created
    defer {
        _ = cross_table.FreeImages(&store)
        cross_table.ReleaseWithVerifyCap(cross_cap)
    }
    cross_fn := lumen.MakeFunction(mut cross_table, &store, a, &rec) else { fail vm.RangeError }
    if !FirstGlintTestVerify(a, &cross_table, &cross_cap, cross_fn) {
        fail vm.RangeError
    }
    cross_img := cross_table.States().Verified(cross_fn).Must().Ref()

    (table: unseeded_created, cap: unseeded_cap) := try trusted.CodeTable.NewPreparedWithVerifyCap(32, 16)
    var unseeded_table := unseeded_created
    defer {
        _ = unseeded_table.FreeImages(&store)
        unseeded_table.ReleaseWithVerifyCap(unseeded_cap)
    }
    unseeded_idx := lumen.MakeFunction(mut unseeded_table, &store, a, &rec) else { fail vm.RangeError }
    if !FirstGlintTestVerify(a, &unseeded_table, &unseeded_cap, unseeded_idx) {
        fail vm.RangeError
    }
    unseeded_img := unseeded_table.States().Verified(unseeded_idx).Must().Ref()

    // Bind ClusterJitSeed to the live Cage BEFORE sharing &c with StrHeap.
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
    var foreign_same_id := try realm.Realm.New(a, &ss, none, 1, 0, 1, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), s.secret)
    defer foreign_same_id.Release()
    var other_realm := try realm.Realm.New(a, &ss, none, 2, 0, 1, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), s.secret)
    defer other_realm.Release()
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
    natives := try runtime.RegisterNatives(mut unseeded_table, &fns)
    var out := List[u8].New(a)
    var embed_buf := List[u8].New(a)
    var jobs := runtime.JobQueue.New(a)
    var rem := halo.TrustedRemembered.New(a)
    defer rem.Close()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()

    // 1. Unseeded table must refuse StageActiveHeliosRealmDep with Unsupported.
    var unseeded_env := runtime.Env(s: mut s, pk: h.pk, cycle: mut cycle, ss: &ss, agent: none, atoms: h.atoms,
        realm: mut r, names: names, call: FirstGlintFixtureNoCall, vs: mut vs, code: mut unseeded_table,
        ray: none, tier: none, first_glint_budget: none, natives: natives, out: mut out, embed_buf: mut embed_buf, script: none,
        scratch: &env_scratch, jobs: mut jobs, trusted_rem: mut rem, types: &types, after_collect: none, proxy: none,
        clock: none, symbol_reg: none, hash_gen: none, pinned_syms: none,
        random_state: runtime.RandomState.Default(), global_object: word.Undefined, root_scope: none,
        interrupt_hooks: trusted.NoInterruptHooks, host_event_loop: none, module_hooks: none)
    unseeded := match StageActiveHeliosRealmDep(a, mut unseeded_env, unseeded_idx, unseeded_img) {
        ok(bad) {
            _ = bad.Close(1)
            false
        }
        err(e) {
            match e {
                vm.Unsupported { true }
                _ { false }
            }
        }
    }
    Assert(unseeded)

    // Reconstruct Env with the seeded CodeTable.
    runtime.Env(s: s_live, pk: _, cycle: cycle_live, ss: _, agent: _, atoms: _, realm: r_live, names: _,
        call: _, vs: vs_live, code: _, ray: _, tier: _, first_glint_budget: _, natives: _, out: out_live, embed_buf: embed_buf_live,
        script: _, scratch: _, jobs: jobs_live, trusted_rem: rem_live, types: _, after_collect: _, proxy: _,
        clock: _, symbol_reg: _, hash_gen: _, pinned_syms: _, random_state: _, global_object: _, root_scope: _,
        interrupt_hooks: _, host_event_loop: _, module_hooks: _) := unseeded_env
    seeded_natives := try runtime.RegisterNatives(mut table, &fns)
    var env := runtime.Env(s: s_live, pk: h.pk, cycle: cycle_live, ss: &ss, agent: none, atoms: h.atoms,
        realm: r_live, names: names, call: FirstGlintFixtureNoCall, vs: vs_live, code: mut table,
        ray: none, tier: none, first_glint_budget: none, natives: seeded_natives, out: out_live, embed_buf: embed_buf_live, script: none,
        scratch: &env_scratch, jobs: jobs_live, trusted_rem: rem_live, types: &types, after_collect: none, proxy: none,
        clock: none, symbol_reg: none, hash_gen: none, pinned_syms: none,
        random_state: runtime.RandomState.Default(), global_object: word.Undefined, root_scope: none,
        interrupt_hooks: trusted.NoInterruptHooks, host_event_loop: none, module_hooks: none)

    alloc_heap := a.Alloc()
    var inst := NewFirstHeliosTestInstaller(alloc_heap).Must()
    var cc := ClusterCode.New(alloc_heap, env.s.c.ClusterId()).Must()

    // 2. Wrong shims (missing Validate) must be refused before any region is created.
    shims := BuildFirstHeliosTestShims().Must()
    var missing_validate := shims
    missing_validate[masm.ShimId.Validate.Slot()] = 0
    inst.SetShims(&missing_validate).Must()
    rejected_owner := StageActiveHeliosRealmDep(a, mut env, index, image).Must()
    Assert(FirstHeliosTestRefusesPlace(a, mut cc, &inst, &rejected_owner) && vm.CodeRegionCount() == 0)
    Assert(rejected_owner.Close(1))
    inst.SetShims(&shims).Must()

    // 3. Region hook refusal must leave no live region.
    inst.SetRegionHook(some(InstTestRefuseRegion), 0)
    hook_owner := StageActiveHeliosRealmDep(a, mut env, index, image).Must()
    Assert(FirstHeliosTestRefusesPlace(a, mut cc, &inst, &hook_owner) && vm.CodeRegionCount() == 0)
    Assert(hook_owner.Close(1))
    inst.SetRegionHook(none, 0)

    // 4. Stage, Place, inspect staging/unwind/constant blinding, and Cancel before Publish.
    staged_owner := StageActiveHeliosRealmDep(a, mut env, index, image).Must()
    staged_bundle := StageFirstHeliosBundle(a, &staged_owner).Must()
    Assert(staged_bundle.StillLive())
    helios_slot_id := staged_owner.target.Input().Reservation().Index()
    slots := [staged_bundle.ray_slot.Index(), staged_bundle.entry_slot.Index(), helios_slot_id]
    p := cc.PlaceFirstHeliosBundle(a, &inst, staged_bundle).Must()
    ranges := p.Ranges()
    (chunk, start: helios_start, end: helios_storage_end) := p.helios.Extent()
    (chunk: ray_chunk, start: ray_start, end: ray_end) := p.ray.Extent()
    (chunk: entry_chunk, start: entry_start, end: entry_end) := p.entry.Extent()
    base := chunk.Base()
    region := chunk.RegionChunk().Base()
    page := vm.CodePageBytes()
    lead := FirstUnwindPrefixBytes
    Assert(ray_chunk.Base() == base && entry_chunk.Base() == base)
    Assert(ray_start - base == Trunc[u64](lead) && ray_end > ray_start &&
        entry_start - base == Trunc[u64](page + lead) && entry_end > entry_start &&
        helios_start - base == Trunc[u64](2 * page + lead))
    Assert(ranges[2].start == helios_start && ranges[2].end == helios_start + Trunc[u64](p.helios_len))
    Assert(ranges[2].end < helios_storage_end && helios_storage_end <= base + Trunc[u64](3 * page))
    row_base := base + Trunc[u64](page - FirstUnwindRowsBytes)
    Assert(InstTestLeAt(row_base + Trunc[u64](4 * UnwRuntimeFunctionBytes) + 4, 4) == ranges[2].end - region)
    staging := p.cluster.st.batch.staging.Items()
    // Scan the entire staged page 2 (unwind prefix, instructions, alignment pad, blinded pool, and 0xCC tail).
    Assert(!masm.HasScriptConstant(staging[2 * page..3 * page], word.BoxInt32(36), masm.Width.W64))
    for i in 0..3 * page {
        Assert(InstTestByteAt(base + Trunc[u64](i)) == staging[i])
    }
    earlier_entry := p.entry
    Assert(p.Cancel())
    Assert(staged_owner.Close(1))
    for slot in slots {
        Assert(env.code.GetCodeObject(slot).IsNone() && vm.CodeMapLookup(helios_start).IsNone())
    }
    Assert(env.code.GetFunction(index).Must().Kind() == trusted.CodeKindRay)

    // 5. Refuses mismatched FreshCodeWrite in Publish.
    mix_owner := StageActiveHeliosRealmDep(a, mut env, index, image).Must()
    mix_bundle := StageFirstHeliosBundle(a, &mix_owner).Must()
    var misplaced := cc.PlaceFirstHeliosBundle(a, &inst, mix_bundle).Must()
    misplaced.entry = earlier_entry
    mix_ranges := misplaced.Ranges()
    refused_mix := FirstHeliosTestRefusesPublish(&misplaced, a, layout.CompileErrorKind.Verify)
    mix_cancelled := misplaced.Cancel()
    mix_closed := mix_owner.Close(1)
    Assert(refused_mix && mix_cancelled && mix_closed)
    for r_mix in mix_ranges {
        Assert(env.code.GetCodeObject(r_mix.code_index).IsNone() && vm.CodeMapLookup(r_mix.start).IsNone())
    }

    // 6. Refuses revoked auxiliary slot without publishing anything.
    rev_owner := StageActiveHeliosRealmDep(a, mut env, index, image).Must()
    rev_bundle := StageFirstHeliosBundle(a, &rev_owner).Must()
    rev_slots := [rev_bundle.ray_slot.Index(), rev_bundle.entry_slot.Index(),
        rev_owner.target.Input().Reservation().Index()]
    Assert(rev_owner.target.CancelAuxSlot(&rev_bundle.ray_slot))
    rev_placed := cc.PlaceFirstHeliosBundle(a, &inst, rev_bundle).Must()
    want_rev_err := if Target.os == Os.Windows { layout.CompileErrorKind.Internal } else { layout.CompileErrorKind.Unsupported }
    rev_refused := FirstHeliosTestRefusesPublish(&rev_placed, a, want_rev_err)
    rev_cancelled := rev_placed.Cancel()
    rev_closed := rev_owner.Close(1)
    Assert(rev_refused && !rev_cancelled && rev_closed)
    Assert(cc.st.records.Len() == 0 && env.code.GetFunction(index).Must().Kind() == trusted.CodeKindRay)
    for slot in rev_slots {
        Assert(env.code.GetCodeObject(slot).IsNone())
    }

    // 7. Refuses non-current Realm.
    bad_realm_owner := StageActiveHeliosRealmDep(a, mut env, index, image).Must()
    bad_realm_owner.context.realm = Trunc[uint](other_realm.RecordAddr())
    (owner: bad_owner, refusal: bad_why) := InstallFirstHelios(a, mut cc, &inst, bad_realm_owner, 1)
    if b := bad_owner {
        _ = &b
        proc.Exit(24)
    }
    Assert(bad_why.Must() == layout.CompileErrorKind.Verify && cc.st.records.Len() == 0)
    env.s.agent_cx.realm = Trunc[uint](env.realm.RecordAddr())

    // 8. Live publication! First arm a real cross-CodeTable guard at the exact same helios code_index.
    cluster_id := env.s.c.ClusterId()
    realm_record := env.realm.RecordAddr()
    live_owner := StageActiveHeliosRealmDep(a, mut env, index, image).Must()
    target_idx := live_owner.target.Input().Reservation().Index()
    cross_ray := cross_table.ReservePreparedCodeObject(trusted.CodeKindSharedStubs).Must()
    cross_entry := cross_table.ReservePreparedCodeObject(trusted.CodeKindEntryStub).Must()
    var cross_helios := cross_table.ReservePreparedCodeObject(trusted.CodeKindHeliosFn).Must()
    for cross_helios.Index() < target_idx {
        Assert(cross_table.CancelPreparedCodeObjectReservation(&cross_helios))
        cross_helios = cross_table.ReservePreparedCodeObject(trusted.CodeKindHeliosFn).Must()
    }
    Assert(cross_helios.Index() == target_idx)
    var cross_buf: [4096]u8 = [0xCC; 4096]
    var cross_g := inst.Space().Lock()
    cross_chunk := cross_g.NewChunk().Must().chunk
    cw0 := cross_g.WriteFreshCode(cross_chunk, 0, &cross_buf, 96, 128).Must()
    cw1 := cross_g.WriteFreshCode(cross_chunk, page, &cross_buf, 96, 64).Must()
    cw2 := cross_g.WriteFreshCode(cross_chunk, 2 * page, &cross_buf, 96, 160).Must()
    (chunk: _, start: cs0, end: ce0) := cw0.Extent()
    (chunk: _, start: cs1, end: ce1) := cw1.Extent()
    (chunk: _, start: cs2, end: _) := cw2.Extent()
    cross_ranges := [
        vm.CodeRange(start: cs0, end: ce0, code_index: cross_ray.Index(), cluster_id: cluster_id),
        vm.CodeRange(start: cs1, end: ce1, code_index: cross_entry.Index(), cluster_id: cluster_id),
        vm.CodeRange(start: cs2, end: cs2 + 96, code_index: cross_helios.Index(), cluster_id: cluster_id),
    ]
    cross_snap := vm.CodeMapSnapshot.Of(&cross_ranges).Must()
    cw := cross_table.LockFirstHelios()
    crel := cw.PrepareFreshHelios(mut cross_g, &cross_snap, &[&cross_ray, &cross_entry, &cross_helios],
        &[cw0, cw1, cw2], cross_fn, cross_img, cluster_id).Must()
    cross_pub := crel.Finish()
    cw.Unlock()
    cross_g.Unlock()
    cross_link := FirstHeliosValidateLink(guard: cross_pub.LockInstalled(&cross_table).Must(),
        realm_record: realm_record)

    preview := live_owner.Compile(a).Must()
    preview_adp := StageFirstAdapterStubs(a).Must()
    lengths := [
        preview_adp.ray.cold.limit_start,
        preview_adp.ray.end,
        preview_adp.entry_end - preview_adp.entry_start,
        preview.Fold().Native().cold_unwind.limit_start,
        preview.Fold().Native().Bytes().Len(),
    ]
    (owner: live_opt, refusal: live_why) := InstallFirstHelios(a, mut cc, &inst, live_owner, 1)
    var installed := live_opt else {
        Assert((Target.os != Os.Windows || Target.arch != Arch.X64 || !vm.QuerySupported()) && live_why.Must() == layout.CompileErrorKind.Unsupported)
        cross_link.Unlock()
        cross_ret := cross_pub.BeginRetirement(&cross_table).Must()
        cross_ret.Finish()
        cc.Release()
        inst.Release()
        return
    }

    // mut env must remain unborrowed while FirstHeliosInstalled is live.
    Assert(FirstHeliosTestCheckEnvFree(mut env, &installed))

    final_ranges := installed.published.ranges
    final_storage_end := installed.published.helios_storage_end
    records := installed.cluster.Records()
    Assert(records.Len() == 3)
    installed_chunk := records[0].chunk
    other := trusted.CodeTable.NewPrepared(32, 16) else { proc.Exit(24) }
    Assert(!installed.MatchesTable(&other))
    Assert(installed.nodebug.MatchesRealm(&*env.realm, final_ranges[2].code_index))
    Assert(!installed.nodebug.MatchesRealm(&foreign_same_id, final_ranges[2].code_index))
    Assert(!installed.nodebug.MatchesRealm(&other_realm, final_ranges[2].code_index))
    if invalid := installed.published.code.BeginRetirement(&other) {
        _ = &invalid
        FirstBundleRetain()
    }
    Assert(FirstHeliosTestPublishedMatches(&*env.code, &final_ranges, index, final_storage_end))
    Assert(installed.cluster.MatchesRetainedEntryRoute(&*env.code, installed.published.entry_return, 1))
    Assert(FirstHeliosTestSealed(&installed, installed_chunk))
    Assert(FirstHeliosTestOsRows(installed_chunk, &final_ranges, &lengths, final_storage_end, true))

    if run_mode == FirstHeliosTestModeRetainTable {
        installed.Close(&other, &*env.realm, 2, FirstBundleExpectedRefusal)
        FirstBundleRetain()
    }
    if run_mode == FirstHeliosTestModeRetainRealm {
        installed.Close(&*env.code, &other_realm, 2, FirstBundleExpectedRefusal)
        FirstBundleRetain()
    }
    if run_mode == FirstHeliosTestModeRetainSameIdRealm {
        installed.Close(&*env.code, &foreign_same_id, 2, FirstBundleExpectedRefusal)
        FirstBundleRetain()
    }
    other.Release()

    // Exercise LockInstalledValidateLink + cross-table refusal + Validate + Break while installed is live.
    break_after := run_mode != FirstHeliosTestModeCloseValid
    Assert(FirstHeliosTestExerciseValidateLink(mut env, &foreign_same_id, &other_realm, &cross_link, mut installed, break_after))
    cross_link.Unlock()
    cross_ret := cross_pub.BeginRetirement(&cross_table).Must()
    cross_ret.Finish()
    if !break_after {
        Assert(env.realm.ReadCommittedCodeDep(final_ranges[2].code_index).Must() == protector.DepValid)
    }
    // Cold-exit validation must reject forged exit metadata when no matching live activation exists.
    saved_entry := env.s.agent_cx.entry_top
    saved_lumen := env.s.agent_cx.lumen_fp
    saved_exit_pc := env.s.agent_cx.exit_pc
    env.s.agent_cx.entry_top = Trunc[uint](raw.Addr(raw.Of(&env)))
    env.s.agent_cx.lumen_fp = FirstHeliosMarkerBytes
    env.s.agent_cx.exit_pc = Trunc[uint](final_ranges[2].start + u64(installed.published.helios_maps[2]))
    Assert(!FirstHeliosCheckColdExit(mut env, &installed.published))
    env.s.agent_cx.entry_top = saved_entry
    env.s.agent_cx.lumen_fp = saved_lumen
    env.s.agent_cx.exit_pc = saved_exit_pc

    // Close and verify retirement, unwind deletion, selector restoration, and slot clearing.
    installed.Close(&*env.code, &*env.realm, 3, FirstBundleRetain)
    Assert(env.realm.ReadCommittedCodeDep(final_ranges[2].code_index).Must() == protector.DepInvalid)
    if !FirstHeliosTestOsRows(installed_chunk, &final_ranges, &lengths, final_storage_end, false) {
        proc.Exit(24)
    }
    restored := env.code.GetFunction(index).Must()
    Assert(restored.Kind() == trusted.CodeKindRay && restored.EntryAddr() == 0 && restored.CodeIndex() == 0)
    for r_final in final_ranges {
        Assert(env.code.GetCodeObject(r_final.code_index).IsNone())
        Assert(vm.CodeMapLookup(r_final.start).IsSome())
    }
    cc.Release()
    inst.Release()
    for r_final in final_ranges {
        Assert(vm.CodeMapLookup(r_final.start).IsNone())
    }
}
