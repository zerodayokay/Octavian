// Focused unit & live-execution regression tests for Lane RegExp turbo pipeline:
// - Unified `LiveRxStackMicroCap == 16`, `LiveRxValsMicroCap == 12` zero-overflow execution + `ExecFlagHasReqHit` + `LiveTierExecRegexMicroVals`
// - Direct `MachLift` lifting of 3-arg `LowHostRegExpDirect` `CallFast` as `InstCallShim | InstSafepoint` with `ShimCallClobbers(abi)` & `ShimArgGpr(abi, k + 1)`
// - `HeliosClusterRegExpDirect` wiring and cycle-safe `PipeEmitDirectCallArgs3` compilation
// - `HeliosLeafRegExpDirect` / `TryHeliosRegExpDirectWords` / `TryDirectRegExpInModule` live execution & all fallback cases
// (overwritten `re.exec`, non-RegExp `this`, throwing `toString` arg, GC during MatchArray alloc, >32 KiB nursery refill)

import helios
import helios_ir
import helios_x64
import oct_base.hash
import oct_exec.builtins.regexp
import oct_exec.regex
import oct_exec.runtime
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
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_platform.cpu
import oct_platform.vm
import std.simd

test "W3B: LiveRxStackMicroCap == 16 zero-overflow execution, ExecFlagHasReqHit, and LiveTierExecRegexMicroVals" (sys: &System) {
    Assert(LiveRxStackMicroCap == 16)
    Assert(LiveRxValsMicroCap == 12)
    Assert(LiveRxStackTinyCap == 16)
    Assert(LiveRxValsTinyCap == 12)
    if Target.os != Os.Windows || Target.arch != Arch.X64 {
        return
    }
    a := sys.arena
    var tbl := trusted.CodeTable.New(64, 16).Must()
    defer tbl.Release()
    var blk := trusted.AgentBlock.NewUnpublished().Must()
    defer { _ = blk.Free() }
    var ag := blk.Split()
    pk := ag.AgentPoke()
    cfg := LiveTierConfig(
        features: cpu.Read(),
        cluster_id: 1,
        blinding_seed: 0x3579_2468,
        step_budget: 0,
        spectre_index_mask: false,
    )
    var reservations := vm.ReservationTable.New(a)
    defer reservations.Close()
    var space := trusted.TrustedSpace.New(a, mut reservations, 43, 2 * 1024 * 1024).Must()
    defer { _ = space.Teardown(mut reservations) }
    var pool := trusted.TrustedPool.New(mut space, &reservations)
    defer pool.Close()
    var alloc := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer { _ = alloc.Release() }
    var shapes := shape.ShapeSpace.New(&pool, &alloc, 4096, 32, cx.NoChecksHooks).Must()
    defer { _ = shapes.Release() }
    secret := hash.Secret.New(31, 37)
    proto := realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto)
    var live := realm.Realm.New(a, &shapes, none, 9, 0, 1, proto, secret).Must()
    defer live.Release()

    var rt := LiveTierRuntime.New(a, a.Alloc(), pk, cfg)
    defer rt.Close(mut tbl, mut live)
    hooks := rt.Hooks()

    re1_pat := "([a-zA-Z0-9._%+-]+)@([a-zA-Z0-9.-]+)\\.([a-zA-Z]{2,})"
    re2_pat := "(?:https?|ftp):\\/\\/([a-z0-9.-]+)(?::(\\d+))?(\\/[^\\s]*)?"
    s0 := "contact: alice.smith99@example.co.uk for details"
    s1 := "visit https://bench.octavian.dev:8443/v1/engine?tier=helios now"
    s4 := "http://localhost/index.html"

    // Compile both regexes and capture their `(code_idx, nregs)` hints.
    var caps1: [9]u32 = [0; 9]
    Assert(hooks.ExecRegex(mut tbl, re1_pat.AsBytes(), ExecFlagSubjectAscii | ExecFlagReturnCodeHint, s0.AsBytes(), 0, false, 0, false, 0, mut caps1[..]) == 0)
    Assert(caps1[0] == 9 && caps1[1] == 36 && caps1[2] == 9 && caps1[3] == 22 && caps1[6] == 34 && caps1[7] == 36)
    hint1 := caps1[8]
    code1 := hint1 >> 4
    nregs1 := hint1 & 0xF
    Assert(code1 != 0 && nregs1 == 0)

    var caps2: [9]u32 = [0; 9]
    Assert(hooks.ExecRegex(mut tbl, re2_pat.AsBytes(), ExecFlagSubjectAscii | ExecFlagReturnCodeHint, s1.AsBytes(), 0, false, 0, false, 0, mut caps2[..]) == 0)
    Assert(caps2[0] == 6 && caps2[1] == 59 && caps2[2] == 14 && caps2[3] == 32 && caps2[4] == 33 && caps2[5] == 37 && caps2[6] == 37 && caps2[7] == 59)
    hint2 := caps2[8]
    code2 := hint2 >> 4
    nregs2 := hint2 & 0xF
    Assert(code2 != 0 && nregs2 == 0)

    // Execute with `ExecFlagHasReqHit` carrying pre-scanned `@` / `/` offsets.
    caps1[0] = Trunc[u32](simd.IndexByte(s0.AsBytes(), 0x40).Must())
    f1 := ExecFlagSubjectAscii | ExecFlagHasCodeHint | ExecFlagHasReqHit | (nregs1 << 11) | (code1 << 15)
    Assert(hooks.ExecRegex(mut tbl, "".AsBytes(), f1, s0.AsBytes(), 0, false, 0, false, 0, mut caps1[0..8]) == 0)
    Assert(caps1[0] == 9 && caps1[1] == 36 && caps1[2] == 9 && caps1[3] == 22)

    caps2[0] = Trunc[u32](simd.IndexByte(s4.AsBytes(), 0x2F).Must())
    f2 := ExecFlagSubjectAscii | ExecFlagHasCodeHint | ExecFlagHasReqHit | (nregs2 << 11) | (code2 << 15)
    Assert(hooks.ExecRegex(mut tbl, "".AsBytes(), f2, s4.AsBytes(), 0, false, 0, false, 0, mut caps2[0..8]) == 0)
    Assert(caps2[0] == 0 && caps2[1] == 27 && caps2[2] == 7 && caps2[3] == 16 && caps2[4] == regex.NoPos && caps2[6] == 16 && caps2[7] == 27)

    // Direct in-module `LiveTierExecRegexMicroVals` over both email and URL (exact raw `Loc` results).
    var vals: [LiveRxValsMicroCap]u64 = [regex.NoLoc; LiveRxValsMicroCap]
    Assert(LiveTierExecRegexMicroVals(hooks.ctx, &tbl, code1, 8, nregs1, s0.AsBytes(), 0, false, true, 22, mut vals) == 0)
    Assert((vals[0] >> 1) == 9 && (vals[1] >> 1) == 36 && (vals[2] >> 1) == 9 && (vals[3] >> 1) == 22)

    vals = [regex.NoLoc; LiveRxValsMicroCap]
    Assert(LiveTierExecRegexMicroVals(hooks.ctx, &tbl, code2, 8, nregs2, s1.AsBytes(), 0, false, true, 12, mut vals) == 0)
    Assert((vals[0] >> 1) == 6 && (vals[1] >> 1) == 59 && (vals[4] >> 1) == 33 && (vals[5] >> 1) == 37)

    // Adversarial false `/` before URL: MUST find the real match and never skip it!
    adv := "a/b https://ok.io/p"
    vals = [regex.NoLoc; LiveRxValsMicroCap]
    Assert(LiveTierExecRegexMicroVals(hooks.ctx, &tbl, code2, 8, nregs2, adv.AsBytes(), 0, false, true, 1, mut vals) == 0)
    Assert((vals[0] >> 1) == 4 && (vals[1] >> 1) == 19 && (vals[2] >> 1) == 12 && (vals[3] >> 1) == 17)

    // Exact telemetry count: 2 initial compiles + 2 `ExecRegex` + 3 `LiveTierExecRegexMicroVals` = 7 (zero double runs!).
    Assert(rt.Stats().rx_jit_runs == 7)
}

test "W3B: MachLift lifts 3-arg LowHostRegExpDirect CallFast as InstCallShim with ShimCallClobbers and ShimArgGpr" (sys: &System) {
    a := sys.arena
    Assert(HeliosClusterHelperAddr(helios_x64.HeliosClusterRegExpDirect) != 0)

    no_blocks: [0]helios_ir.BlockId = []
    abis: [2]helios_ir.Abi = [helios_ir.Abi.Win64, helios_ir.Abi.SysV]
    for abi in abis {
        var g := helios_ir.Graph.New(a)
        blk := try g.AddBlock()
        p_callee := try g.AddImm(blk, helios_ir.Op.Param, helios_ir.Rep.Tagged, 0, helios_ir.NoInputs)
        p_this := try g.AddImm(blk, helios_ir.Op.Param, helios_ir.Rep.Tagged, 1, helios_ir.NoInputs)
        p_arg0 := try g.AddImm(blk, helios_ir.Op.Param, helios_ir.Rep.Tagged, 2, helios_ir.NoInputs)
        p_arg1 := try g.AddImm(blk, helios_ir.Op.Param, helios_ir.Rep.Tagged, 3, helios_ir.NoInputs)
        call_imm := helios.LowHostEntryBit | u64(helios.LowHostRegExpDirect)
        call_flags := helios_ir.CallMayCollect | helios_ir.CallMayThrow | helios_ir.CallMayRunScript
        c1 := try g.AddImm(blk, helios_ir.Op.CallFast, helios_ir.Rep.Tagged, call_imm, [p_callee, p_this, p_arg0][..])
        try g.SetFlags(c1, call_flags)
        // Second call uses `p_callee`, `p_this`, and `p_arg1` across `c1`, proving callee-saved register preservation across `InstCallShim`.
        c2 := try g.AddImm(blk, helios_ir.Op.CallFast, helios_ir.Rep.Tagged, call_imm, [p_callee, p_this, p_arg1][..])
        try g.SetFlags(c2, call_flags)
        _ = try g.SetTerminator(blk, helios_ir.Op.Return, [c2][..], no_blocks[..])

        order: [1]u32 = [blk]
        mf := try helios_ir.MachLift(&g, order[..], abi, a)
        var found := 0
        for ii in 0..mf.InstCount() {
            idx := Trunc[u32](ii)
            ins := mf.InstAt(idx)
            if ins.node == c1 || ins.node == c2 {
                found += 1
                Assert((ins.flags & helios_ir.InstCallShim) != 0)
                Assert((ins.flags & helios_ir.InstSafepoint) != 0)
                Assert((ins.flags & helios_ir.InstCallJs) == 0)
                want_clobbers := helios_ir.ShimCallClobbers(abi).Minus(helios_ir.RegSet.OfGpr(helios_ir.Gpr.Rax))
                Assert(ins.clobbers.bits == want_clobbers.bits)
                ops_s := mf.Operands(idx)
                Assert(ops_s.Len() >= 3)
                for k in 0..3 {
                    want_r := helios_ir.ShimArgGpr(abi, k + 1).Must()
                    Assert(ops_s[k].constraint == helios_ir.Constraint.Fixed)
                    Assert(ops_s[k].loc.Same(helios_ir.Location.InGpr(want_r)))
                }
            }
        }
        Assert(found == 2)

        // Full Helios x86-64 codegen (`CompileGraphPipeline`) compiles `HeliosClusterRegExpDirect` cleanly for both ABIs!
        empty_ledger := helios.ReprLedger.Empty()
        opts := helios_x64.CompilePipelineOptions.Default(helios.PipelineMode.O2, abi, 11)
        code := try helios_x64.CompileGraphPipeline(a, mut g, &empty_ledger, opts)
        Assert(code.code_len > 0)
        var rx_relocs := 0
        for r in code.relocs {
            if r.arg == helios_x64.HeliosClusterRegExpDirect {
                rx_relocs += 1
            }
        }
        // `masm_x64.Enc.Abs64` deduplicates identical cluster helper slots across both call sites -> 1 shared reloc.
        Assert(rx_relocs == 1)
    }
}

W3bCustomExec(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    s := env.s.NewFlatTrustedAscii("custom-override".AsBytes()) else { return runtime.InternalIn(env) }
    return word.EncodeStringUnchecked(s)
}

W3bThrowingToString(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "toString-boom")
}

W3bMakeNativeObj(env: mut runtime.Env, fn_index: u32): word.Value {
    root := env.ss.GetOrCreateRootShape(
        none,
        shape.MakeRootShapeKey(cell.InstanceMethodFunction, realm.EncodeIntrinsicProto(realm.IntrinsicId.FunctionProto), 0, Trunc[u8](closure.FunctionInternalWords(0)), env.realm.Subspace(), 0),
    ) else { return word.Undefined }
    rec := env.ss.GetShape(root)
    var h := runtime.HeapOf(mut *env.s)
    o := closure.NewFunction(mut h, root, &rec, fn_index, word.Undefined, closure.NoSlots[..]) else { return word.Undefined }
    return word.EncodeObjectUnchecked(o)
}

W3bNewTestRegExp(env: mut runtime.Env, pat: str, flags: str): word.Value {
    p_idx := env.s.NewFlatTrustedAscii(pat.AsBytes()) else { return word.Undefined }
    f_idx := env.s.NewFlatTrustedAscii(flags.AsBytes()) else { return word.Undefined }
    return regexp.RegExpCreate(env, word.EncodeStringUnchecked(p_idx), word.EncodeStringUnchecked(f_idx))
}

W3bStrEquals(env: &runtime.Env, w: word.Value, want: str): bool {
    if !word.IsString(w) {
        return false
    }
    cl := env.s.Cells()
    res := cl.Resolve(word.RefIndex(w))
    sp := cl.SpanIn(res) else { return false }
    bs := cl.SpanBytes(sp) else { return false }
    return simd.Equal(bs, want.AsBytes())
}

W3bGetElem(env: mut runtime.Env, arr: word.Value, idx: u32): word.Value {
    return runtime.GenericGetKeyed(env, arr, word.BoxInt32(Trunc[i32](idx)))
}

test "W3B: TryHeliosRegExpDirectWords / TryDirectRegExpInModule live execution, nursery refill, GC, and all fallbacks" (sys: &System) {
    if Target.os != Os.Windows || Target.arch != Arch.X64 {
        return
    }
    a := sys.arena
    secret := hash.Secret.New(53, 59)
    var tbl := vm.ReservationTable.New(a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(a, mut tbl, 1, 16_777_216)
    ts_base := ts.Base()
    defer { _ = ts.Teardown(mut tbl) }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(8192, 8192)
    defer bt.Release(&pool)
    host_first := c.FirstHeapChunk()
    var chunks := halo.ChunkPool.NewRange(a, &c, host_first, host_first +% 2)
    defer chunks.Close()
    var old := halo.OldAllocator.New(a, 1, 1)
    defer old.Close()
    var large := halo.LargeAllocator.New(a, 1, 3)
    defer large.Close()
    var public := halo.PublicBlockAllocator.New(a, 3)
    defer public.Close()

    var ab := try trusted.AgentBlock.NewUnpublished()
    defer { _ = ab.Free() }
    var ag := ab.Split()
    pk := ag.AgentPoke()
    cx_slot := ag.CxMut()
    cx_slot.cage_base = c.ObjBase()
    cx_slot.agent_id = 1
    cx_slot.js_depth_limit = 64
    var nursery := halo.Nursery.New(a, 1)
    defer { _ = nursery.Release(&c, &tbl, mut bt, mut chunks, mut *cx_slot, none) }
    var talloc := trusted.AgentTrustedAlloc.New(&pool, 262_144)
    defer { _ = talloc.Release() }
    var state := try halo.AgentObjectState.New(&talloc, ts_base, 1, 0, mut *cx_slot)
    defer state.Release(mut *cx_slot)
    var bctx := try barrier.BarrierContext.New(a, &pool, mut *cx_slot)
    defer bctx.Release()

    var atoms := try string.AtomTable.New(&pool)
    defer atoms.Release(&pool)
    var store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    var ss := shape.ShapeSpace.New(&pool, &store, 4096, 64, cx.NoChecksHooks) else err {
        _ = store.Release()
        fail err
    }
    defer {
        kept := ss.Release()
        Assert(store.Release().Excluding(kept).leaked_blocks == 0)
    }
    var code_tbl := trusted.CodeTable.New(64, 16).Must()
    defer code_tbl.Release()
    var s := string.StrHeap(
        c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, agent_cx: mut *cx_slot,
        nursery: mut nursery, old: mut old, large: mut large, public: mut public,
        bctx: mut bctx, state: &state, secret: secret,
    )
    var cycle := try halo.OldCycle.New(a, &pool, 1, s.old.SweepEpoch(), 1024)
    defer cycle.Release()
    var r := try realm.Realm.New(a, &ss, none, 1, 0, 1, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), secret)
    defer r.Release()
    runtime.EnterRealm(mut *s.agent_cx, &r)
    defer { s.agent_cx.realm = 0 }
    names := try runtime.InternNames(mut s, &atoms)
    var vs := try stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes)
    defer vs.Release()
    Assert(runtime.StartAgentLimits(mut *s.agent_cx, pk, &vs))
    var env_scratch := try a.Sub()
    defer env_scratch.Free()

    // Register native functions: 1=exec, 2=test, 3=RegExpConstructor, 4=customExec, 5=throwingToString.
    fns: [5]runtime.NativeFn = [
        regexp.RegExpProtoExec,
        regexp.RegExpProtoTest,
        regexp.RegExpConstructor,
        W3bCustomExec,
        W3bThrowingToString,
    ]
    natives := try runtime.RegisterNatives(mut code_tbl, fns[..])
    var out := List[u8].New(a)
    var jobs := runtime.JobQueue.New(a)
    var rem := halo.TrustedRemembered.New(a)
    defer rem.Close()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    var live_rt := LiveTierRuntime.New(a, a.Alloc(), pk, LiveTierConfig(
        features: cpu.Read(),
        cluster_id: c.ClusterId(),
        blinding_seed: 0x1357_2468,
        step_budget: 0,
        spectre_index_mask: false,
    ))
    hooks := live_rt.Hooks()
    var env := runtime.Env(
        s: mut s, pk: pk, cycle: mut cycle, ss: &ss, agent: none, atoms: &atoms,
        realm: mut r, names: names, call: runtime.Call, vs: mut vs, code: mut code_tbl,
        ray: none, tier: some(hooks), first_glint_budget: none, natives: natives, out: mut out, script: none,
        scratch: &env_scratch, jobs: mut jobs, trusted_rem: mut rem, types: &types, after_collect: none, proxy: none,
        clock: none, symbol_reg: none, hash_gen: none, pinned_syms: none,
        random_state: runtime.RandomState.Default(), global_object: word.Undefined, root_scope: none,
        interrupt_hooks: trusted.NoInterruptHooks, host_event_loop: none, module_hooks: none,
    )
    defer { live_rt.Close(mut *env.code, mut *env.realm) }

    // Set up minimal intrinsics needed by RegExp (`RegExpProto`, `ArrayProto`, `ErrorProto`, `TypeErrorProto`, `FunctionProto`, `ObjectProto`).
    obj_root := try env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, realm.ProtoNull, 4, 0, env.realm.Subspace(), 0))
    obj_rec := env.ss.GetShape(obj_root)
    var h0 := runtime.HeapOf(mut *env.s)
    obj_proto := try closure.NewObjectCell(mut h0, obj_root, &obj_rec, elements.KindPackedInt32, closure.NoSlots[..])
    arr_proto := try closure.NewObjectCell(mut h0, obj_root, &obj_rec, elements.KindPackedInt32, closure.NoSlots[..])
    fn_proto := try closure.NewObjectCell(mut h0, obj_root, &obj_rec, elements.KindPackedInt32, closure.NoSlots[..])
    re_proto := try closure.NewObjectCell(mut h0, obj_root, &obj_rec, elements.KindPackedInt32, closure.NoSlots[..])
    err_proto := try closure.NewObjectCell(mut h0, obj_root, &obj_rec, elements.KindPackedInt32, closure.NoSlots[..])
    te_proto := try closure.NewObjectCell(mut h0, obj_root, &obj_rec, elements.KindPackedInt32, closure.NoSlots[..])
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.ObjectProto, word.EncodeObjectUnchecked(obj_proto.idx))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.ArrayProto, word.EncodeObjectUnchecked(arr_proto.idx))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.FunctionProto, word.EncodeObjectUnchecked(fn_proto.idx))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.RegExpProto, word.EncodeObjectUnchecked(re_proto.idx))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.ErrorProto, word.EncodeObjectUnchecked(err_proto.idx))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.TypeErrorProto, word.EncodeObjectUnchecked(te_proto.idx))

    exec_fn_obj := W3bMakeNativeObj(mut env, natives.Index(0))
    test_fn_obj := W3bMakeNativeObj(mut env, natives.Index(1))
    custom_fn_obj := W3bMakeNativeObj(mut env, natives.Index(3))
    throw_ts_obj := W3bMakeNativeObj(mut env, natives.Index(4))
    // Define `RegExp.prototype.exec = exec_fn_obj` so `.test` fast path sees unmodified `%RegExp.prototype%.exec`.
    exec_atom := env.s.InternBytes(env.atoms, "exec".AsBytes()).Must()
    exec_desc := runtime.PropertyDescriptor(present: runtime.DescValue | runtime.DescWritable | runtime.DescConfigurable, attrs: shape.AttrWritable | shape.AttrConfigurable, value: exec_fn_obj, get: word.Undefined, set: word.Undefined)
    _ = runtime.DefineOwnProperty(mut env, re_proto.idx, prop.AtomPropertyKey(env.s.Cells(), exec_atom), &exec_desc)
    env.realm.SealIntrinsics()
    env.s.nursery.Attach(env.s.c, mut *env.s.agent_cx)

    // Create URL regex `re2` + subject string and root them across allocations & GC.
    re := W3bNewTestRegExp(mut env, "(?:https?|ftp):\\/\\/([a-z0-9.-]+)(?::(\\d+))?(\\/[^\\s]*)?", "")
    Assert(word.IsObject(re))
    subj_s := "visit https://bench.octavian.dev:8443/v1/engine?tier=helios now"
    subj_idx := env.s.NewFlatTrustedAscii(subj_s.AsBytes()).Must()
    miss_idx := env.s.NewFlatTrustedAscii("no match here 1234567890".AsBytes()).Must()
    roots_arr: [6]word.Value = [
        exec_fn_obj,
        test_fn_obj,
        custom_fn_obj,
        re,
        word.EncodeStringUnchecked(subj_idx),
        word.EncodeStringUnchecked(miss_idx),
    ]
    rt_roots := runtime.ReserveTopWith(mut env, roots_arr[..]).Must()
    defer runtime.Release(mut env, rt_roots)

    // Warm up MetaValid + MatchArray shape + CodeTable RxCode hint via 1 normal call.
    warm_args: [1]word.Value = [rt_roots.Load(&*env.vs, 4)]
    warm_m := runtime.Call(mut env, rt_roots.Load(&*env.vs, 0), rt_roots.Load(&*env.vs, 3), warm_args[..])
    Assert(W3bStrEquals(&env, W3bGetElem(mut env, warm_m, 1), "bench.octavian.dev"))
    Assert(W3bStrEquals(&env, W3bGetElem(mut env, warm_m, 2), "8443"))

    // 1. Direct `TryHeliosRegExpDirectWords` (hits `TryDirectRegExpInModule` + `LiveTierExecRegexMicroVals`!)
    // across 260 matches (> 32 KiB nursery block -> exercises `TryStampMatchFromValsRefill` with ZERO double runs!).
    runs_before := live_rt.Stats().rx_jit_runs
    for i in 0..260 {
        if env.s.agent_cx.collect_due != 0 {
            runtime.SafepointIfDue(mut env)
        }
        got := TryHeliosRegExpDirectWords(mut env, rt_roots.Load(&*env.vs, 0), rt_roots.Load(&*env.vs, 3), rt_roots.Load(&*env.vs, 4))
        Assert(got.IsSome())
        if arr := got {
            if i == 0 || i == 259 {
                Assert(W3bStrEquals(&env, W3bGetElem(mut env, arr, 1), "bench.octavian.dev"))
                Assert(W3bStrEquals(&env, W3bGetElem(mut env, arr, 2), "8443"))
                Assert(W3bStrEquals(&env, W3bGetElem(mut env, arr, 3), "/v1/engine?tier=helios"))
            }
        }
    }
    // Exact 260 native regex runs (0 double executions across nursery block boundaries!).
    Assert(live_rt.Stats().rx_jit_runs - runs_before == 260)

    // 2. Miss fast path via `TryHeliosRegExpDirectWords` (`simd.IndexByte` miss -> 0 native regex runs!).
    miss_got := TryHeliosRegExpDirectWords(mut env, rt_roots.Load(&*env.vs, 0), rt_roots.Load(&*env.vs, 3), rt_roots.Load(&*env.vs, 5))
    Assert(miss_got.IsSome() && miss_got.Must() == word.Null)
    Assert(live_rt.Stats().rx_jit_runs - runs_before == 260)

    // 3. Fallback: overwritten `re.exec` (`custom_fn_obj`) MUST return `none` from `TryHeliosRegExpDirectWords` so
    // `HeliosLeafRegExpDirect` falls back to `runtime.Call` and returns `"custom-override"`!
    Assert(TryHeliosRegExpDirectWords(mut env, rt_roots.Load(&*env.vs, 2), rt_roots.Load(&*env.vs, 3), rt_roots.Load(&*env.vs, 4)).IsNone())
    fb_args: [1]word.Value = [rt_roots.Load(&*env.vs, 4)]
    fb_res := runtime.Call(mut env, rt_roots.Load(&*env.vs, 2), rt_roots.Load(&*env.vs, 3), fb_args[..])
    Assert(W3bStrEquals(&env, fb_res, "custom-override"))

    // 4. Fallback: non-RegExp `this` (`{}`) MUST return `none` and `runtime.Call` throws `TypeError` (`word.Exc`)!
    var h1 := runtime.HeapOf(mut *env.s)
    plain_o := try closure.NewObjectCell(mut h1, obj_root, &obj_rec, elements.KindPackedInt32, closure.NoSlots[..])
    plain_w := word.EncodeObjectUnchecked(plain_o.idx)
    Assert(TryHeliosRegExpDirectWords(mut env, rt_roots.Load(&*env.vs, 0), plain_w, rt_roots.Load(&*env.vs, 4)).IsNone())
    bad_this_res := runtime.Call(mut env, rt_roots.Load(&*env.vs, 0), plain_w, fb_args[..])
    Assert(bad_this_res == word.Exc)
    env.s.agent_cx.pending = word.Undefined

    // 5. Fallback: object argument with throwing `toString` MUST return `none` and propagate exception!
    var h2 := runtime.HeapOf(mut *env.s)
    bad_arg := try closure.NewObjectCell(mut h2, obj_root, &obj_rec, elements.KindPackedInt32, closure.NoSlots[..])
    ts_desc := runtime.PropertyDescriptor(present: runtime.DescValue | runtime.DescWritable | runtime.DescConfigurable, attrs: shape.AttrWritable | shape.AttrConfigurable, value: throw_ts_obj, get: word.Undefined, set: word.Undefined)
    _ = runtime.DefineOwnProperty(mut env, bad_arg.idx, prop.AtomPropertyKey(env.s.Cells(), env.names.to_string), &ts_desc)
    bad_arg_w := word.EncodeObjectUnchecked(bad_arg.idx)
    Assert(TryHeliosRegExpDirectWords(mut env, rt_roots.Load(&*env.vs, 0), rt_roots.Load(&*env.vs, 3), bad_arg_w).IsNone())
    bad_arg_slice: [1]word.Value = [bad_arg_w]
    bad_arg_res := runtime.Call(mut env, rt_roots.Load(&*env.vs, 0), rt_roots.Load(&*env.vs, 3), bad_arg_slice[..])
    Assert(bad_arg_res == word.Exc)
    env.s.agent_cx.pending = word.Undefined

    // 6. Fallback: `collect_due = 1` MUST return `none` so `runtime.Call` triggers GC cleanly and returns exact match!
    env.s.agent_cx.collect_due = 1
    Assert(TryHeliosRegExpDirectWords(mut env, rt_roots.Load(&*env.vs, 0), rt_roots.Load(&*env.vs, 3), rt_roots.Load(&*env.vs, 4)).IsNone())
    gc_args: [1]word.Value = [rt_roots.Load(&*env.vs, 4)]
    gc_m := runtime.Call(mut env, rt_roots.Load(&*env.vs, 0), rt_roots.Load(&*env.vs, 3), gc_args[..])
    Assert(W3bStrEquals(&env, W3bGetElem(mut env, gc_m, 1), "bench.octavian.dev"))
}
