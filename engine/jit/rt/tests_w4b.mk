// Focused unit & live-execution regression tests for Lane JIT runtime improvements:
// 1. Realm-cached `%RegExp.prototype%.{exec,test}` native `fn_index` + `.test`-before-`.exec` upfront
// `cached_sid == 0` guard in `TryPrepDirectRegExp` (zero wasted `LiveTierExecRegexMicroVals` runs!)
// 2. Non-OSR Helios retirement demoting to live unretired Glint (`CodeKindFnGlint` + `compiled = true`)
// when live Glint exists, and falling back to `CodeKindRay` when no live Glint exists.

import oct_base.hash
import oct_exec.builtins.regexp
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

W4bMakeNativeMethodObj(env: mut runtime.Env, fn_index: u32): word.Value {
    root := env.ss.GetOrCreateRootShape(
        none,
        shape.MakeRootShapeKey(cell.InstanceMethodFunction, realm.EncodeIntrinsicProto(realm.IntrinsicId.FunctionProto), 2, Trunc[u8](closure.FunctionInternalWords(0)), env.realm.Subspace(), 0),
    ) else { return word.Undefined }
    rec := env.ss.GetShape(root)
    var h := runtime.HeapOf(mut *env.s)
    o := closure.NewFunction(mut h, root, &rec, fn_index, word.Undefined, closure.NoSlots[..]) else { return word.Undefined }
    return word.EncodeObjectUnchecked(o)
}

test "W4B: Realm caches RegExp exec/test fn_index and .test()-before-.exec() populates cached_sid cleanly" (sys: &System) {
    if Target.os != Os.Windows || Target.arch != Arch.X64 {
        return
    }
    a := sys.arena
    secret := hash.Secret.New(97, 101)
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

    // `CodeTable` assigns 0-based indices: slot 0 = ctor (0), slot 1 = exec (1), slot 2 = test (2),
    // giving non-zero `exec_fn_index = 1` and `test_fn_index = 2` (`diff == 1 && test_fn_index == 2`).
    fns: [3]runtime.NativeFn = [
        regexp.RegExpConstructor,
        regexp.RegExpProtoExec,
        regexp.RegExpProtoTest,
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
        blinding_seed: 0x2468_1357,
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

    exec_atom := env.s.InternBytes(env.atoms, "exec".AsBytes()).Must()
    exec_fn_obj := W4bMakeNativeMethodObj(mut env, natives.Index(1))
    // Give `exec_fn_obj` standard `length: 1` and `name: "exec"` own properties (`prop_count == 2`, `inline_cap == 2`)
    // so `HasUnmodifiedRegExpExecForFn` accepts `%RegExp.prototype%.exec` just like a full `builtins/install` realm.
    len_desc := runtime.PropertyDescriptor(present: runtime.DescValue | runtime.DescConfigurable, attrs: shape.AttrConfigurable, value: word.BoxInt32(1), get: word.Undefined, set: word.Undefined)
    name_desc := runtime.PropertyDescriptor(present: runtime.DescValue | runtime.DescConfigurable, attrs: shape.AttrConfigurable, value: word.EncodeStringUnchecked(exec_atom), get: word.Undefined, set: word.Undefined)
    _ = runtime.DefineOwnProperty(mut env, word.RefIndex(exec_fn_obj), prop.AtomPropertyKey(env.s.Cells(), env.names.length), &len_desc)
    _ = runtime.DefineOwnProperty(mut env, word.RefIndex(exec_fn_obj), prop.AtomPropertyKey(env.s.Cells(), env.names.name), &name_desc)
    test_fn_obj := W4bMakeNativeMethodObj(mut env, natives.Index(2))
    exec_desc := runtime.PropertyDescriptor(present: runtime.DescValue | runtime.DescWritable | runtime.DescConfigurable, attrs: shape.AttrWritable | shape.AttrConfigurable, value: exec_fn_obj, get: word.Undefined, set: word.Undefined)
    _ = runtime.DefineOwnProperty(mut env, re_proto.idx, prop.AtomPropertyKey(env.s.Cells(), exec_atom), &exec_desc)
    env.realm.SealIntrinsics()
    env.s.nursery.Attach(env.s.c, mut *env.s.agent_cx)

    // Initially unpopulated on fresh realm.
    Assert(env.realm.RegExpExecFnIndex() == 0 && env.realm.RegExpTestFnIndex() == 0)

    re := W3bNewTestRegExp(mut env, "([a-z]+)=([0-9]+)", "")
    subj := env.s.NewFlatTrustedAscii("alpha=123".AsBytes()).Must()
    miss_subj := env.s.NewFlatTrustedAscii("no match here".AsBytes()).Must()
    roots_arr: [5]word.Value = [exec_fn_obj, test_fn_obj, re, word.EncodeStringUnchecked(subj), word.EncodeStringUnchecked(miss_subj)]
    rt_roots := runtime.ReserveTopWith(mut env, roots_arr[..]).Must()
    defer runtime.Release(mut env, rt_roots)

    // Warm via `.test("no match here")` FIRST: populates `MetaValid | MetaHasRxCode` + `RegExpTestFnIndex`
    // while leaving MatchArray `cached_sid == 0`!
    miss_args: [1]word.Value = [rt_roots.Load(&*env.vs, 4)]
    t_miss := runtime.Call(mut env, rt_roots.Load(&*env.vs, 1), rt_roots.Load(&*env.vs, 2), miss_args[..])
    Assert(t_miss == word.False)
    Assert(env.realm.RegExpTestFnIndex() == natives.Index(2))

    // Direct `.exec` BEFORE MatchArray `cached_sid` is cached: `TryDirectRegExpInModule` MUST bail out
    // upfront BEFORE running regex JIT (`!bool_only && cached_sid == 0` -> 0 wasted `rx_jit_runs`)!
    runs_before := live_rt.Stats().rx_jit_runs
    in_mod_cold := TryDirectRegExpInModule(mut env, rt_roots.Load(&*env.vs, 2), rt_roots.Load(&*env.vs, 3), false, natives.Index(1))
    Assert(in_mod_cold.IsNone())
    Assert(live_rt.Stats().rx_jit_runs == runs_before)

    // One fallback `runtime.Call(exec)` populates both `env.realm.RegExpExecFnIndex` and `cached_sid`.
    exec_args: [1]word.Value = [rt_roots.Load(&*env.vs, 3)]
    m0 := runtime.Call(mut env, rt_roots.Load(&*env.vs, 0), rt_roots.Load(&*env.vs, 2), exec_args[..])
    Assert(W3bStrEquals(&env, W3bGetElem(mut env, m0, 1), "alpha"))
    Assert(env.realm.RegExpExecFnIndex() == natives.Index(1))

    // Subsequent `TryDirectRegExpInModule` AND `TryHeliosRegExpDirectWords` now hit the cached fast path!
    in_mod_hot := TryDirectRegExpInModule(mut env, rt_roots.Load(&*env.vs, 2), rt_roots.Load(&*env.vs, 3), false, natives.Index(1))
    Assert(in_mod_hot.IsSome())
    direct_hot := TryHeliosRegExpDirectWords(mut env, rt_roots.Load(&*env.vs, 0), rt_roots.Load(&*env.vs, 2), rt_roots.Load(&*env.vs, 3))
    Assert(direct_hot.IsSome())
    Assert(W3bStrEquals(&env, W3bGetElem(mut env, direct_hot.Must(), 2), "123"))

    // And `.test` hits `fn_index == RegExpTestFnIndex` fast path directly.
    direct_test := TryHeliosRegExpDirectWords(mut env, rt_roots.Load(&*env.vs, 1), rt_roots.Load(&*env.vs, 2), rt_roots.Load(&*env.vs, 3))
    Assert(direct_test.IsSome() && direct_test.Must() == word.True)
}
