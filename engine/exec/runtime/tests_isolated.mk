// Why: isolated functions must resolve ImportCell captures per agent, handle TDZ throws,
// survive nursery collection, and preserve primary-realm prototypes across realms.
// What: unit tests for CompileIsolatedBody, ImportCell dispatch, and cross-realm protos.
// How: runs compiled isolated bytecode in two agents with distinct ImportCell tables,
// triggers nursery GC, and compares Object.getPrototypeOf across primary/peer realms.

import oct_front.lumen
import oct_front.lumen.verify
import oct_front.prism
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.barrier
import oct_heap.cage
import oct_heap.cx
import oct_heap.halo
import oct_heap.roots
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.exotic
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_platform.vm

const IsoKids: NoKids = NoKids(unused: 0)
const IsoLimits: verify.Limits = verify.Limits(intrinsics: 8, runtime_fns: 8, messages: 8, module_vars: 8)

/// Ray step helper executing `LdCellChecked` through `PerformEnvExit` -> `Perform` -> `LoadCellOrImportAt`
/// in both dispatch shapes (`RayDispatchDefault`, `RayFallbackOnly`), returning the loaded register on resume or
/// the thrown `raise` value on ReferenceError.
IsoTestRayStep(
    run_frame: FrameLoop,
    h: mut roots.Heap,
    vs: mut stack.VmStack,
    ct: &trusted.CodeTable,
    ih: &trusted.InterruptHooks,
    base: u64,
    start_fp: u64,
    pc: u32,
    raise: word.Value,
    exit: mut EnvExit,
): word.Value {
    _ = run_frame
    _ = ih
    _ = start_fp
    if raise != word.Undefined {
        _ = PopFrame(h.CxMut(), &*vs, base)
        return raise
    }
    img := FrameImage(ct, &*vs, base) else {
        _ = PopFrame(h.CxMut(), &*vs, base)
        return InternalError(h)
    }
    bytes := img.Bytes()
    code := CodeOf(bytes)
    var cur_pc := pc
    var steps := 0
    for cur_pc < Cast[u32](code.Len()) && steps < 64 {
        ins := lumen.DecodeInstruction(code, cur_pc) else {
            _ = PopFrame(h.CxMut(), &*vs, base)
            return InternalError(h)
        }
        if ins.op == ops.Op.LdCellChecked {
            exit.fp = base
            exit.pc = cur_pc
            return sem.FallbackWord
        }
        if ins.op == ops.Op.Return {
            res := vs.ReadReg(base, Trunc[u32](ins.operands[0].val))
            _ = PopFrame(h.CxMut(), &*vs, base)
            return res
        }
        cur_pc = cur_pc +% ins.len
        steps += 1
    }
    _ = PopFrame(h.CxMut(), &*vs, base)
    return InternalError(h)
}

const IsoTestRayEntry: RayEntry = RayEntry(step: IsoTestRayStep, frame: NoFrameLoop, run_env: none)

BuildIsolatedImportFn(
    env: mut Env,
    a: &Arena,
    cap: &trusted.VerifyCap,
    store: &trusted.ClusterTrustedAlloc,
    src: str,
    mod_id: u32,
    exp_idx: u32,
): ?u32 {
    unit := prism.ParseModule(a, "test.mjs", src, prism.ParseOptions.Default()) else { return none }
    // Body 0 is module root; body 1 is the exported function declaration.
    fn_body_id: u32 = 1
    ana := prism.CheckIsolatedBody(a, &unit, fn_body_id) else { return none }
    var imports := List[lumen.ImportBindingMapEntry].New(a)
    for c in ana.captures {
        if c.is_import {
            _ = imports.Push(lumen.ImportBindingMapEntry(
                local_atom: c.name_atom,
                module_id: mod_id,
                export_index: exp_idx,
            )) else { return none }
        }
    }
    sc := ScriptCode(cap: cap, store: store)
    fn_idx := CompileIsolatedBody(env, &sc, a, &unit, fn_body_id, imports.Items()) else { return none }
    return some(fn_idx)
}

CallFnOneShot(env: mut Env, fn_idx: u32): word.Value {
    e := env.code.GetFunction(fn_idx) else { return InternalIn(env) }
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceFunction, realm.EncodeIntrinsicProto(realm.IntrinsicId.FunctionProto), 0, Trunc[u8](closure.FunctionInternalWords(0)), 0, 0)) else {
        return InternalIn(env)
    }
    rec := env.ss.GetShape(sid)
    var h_obj := HeapOf(mut *env.s)
    f_idx := closure.NewFunction(mut h_obj, sid, &rec, fn_idx, word.Undefined, &closure.NoSlots) else {
        return InternalIn(env)
    }
    callee := word.EncodeObjectUnchecked(f_idx)
    t := ReserveTopWith(env, &[callee]) else { return word.Exc }
    defer Release(env, t)
    var hp := roots.Heap.New(mut *env.s.agent_cx, env.pk) else {
        return InternalIn(env)
    }
    fp := hp.Cx().vm_sp
    cf := CallFrame(
        fn_index: fn_idx,
        arity: e.Arity(),
        regs: e.Regs(),
        argc: 0,
        return_state: 0,
        callee: t.Load(&*env.vs, 0),
        new_target: word.Undefined,
        this: word.Undefined,
        realm: hp.Cx().realm,
    )
    if PushFrame(mut hp, mut *env.vs, &cf) != word.Undefined {
        return InternalIn(env)
    }
    Prologue(mut *env.vs, fp, e.Arity(), e.Regs(), 0)
    return IsoTestRayEntry.RunIn(env, fp, 0)
}

IsRefError(env: mut Env, w: word.Value): bool {
    if k := PlaceholderKind(w) {
        return k == ErrorKind.ReferenceError
    }
    if word.IsObject(w) {
        h := HeapOf(mut *env.s)
        rec := env.ss.GetShape(h.ShapeId(word.RefIndex(w)))
        return rec.instance_type == cell.InstanceError &&
            rec.prototype == realm.EncodeIntrinsicProto(realm.IntrinsicId.ReferenceErrorProto)
    }
    return false
}

RunAgent1IsoChecks(
    a: &Arena,
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    pool: &trusted.TrustedPool,
    bt: mut trusted.BlockTable,
    chunks: mut halo.ChunkPool,
    cx1: mut cx.Cx,
    pk1: trusted.AgentPoke,
    nur1: mut halo.Nursery,
    old1: mut halo.OldAllocator,
    large1: mut halo.LargeAllocator,
    pub1: mut halo.PublicBlockAllocator,
    bctx1: mut barrier.BarrierContext,
    talloc1: &trusted.AgentTrustedAlloc,
    st1: &halo.AgentObjectState,
    atoms: &string.AtomTable,
    ss: &shape.ShapeSpace,
    ss_store: &trusted.ClusterTrustedAlloc,
    cap: &trusted.VerifyCap,
    ct: mut trusted.CodeTable,
    natives: NativeTable,
    types: &trusted.InstanceTypeTable,
    fn_idx_out: mut u32,
    x_atom_out: mut u32,
): string.HeapError!bool {
    sec := TestSecret
    var sh1 := string.StrHeap(c: c, tbl: tbl, pool: pool, bt: bt, chunks: chunks, agent_cx: cx1, nursery: nur1, old: old1, large: large1, public: pub1, bctx: bctx1, state: st1, secret: sec)
    var ag1 := try shape.AgentShapes.New(talloc1, st1, 1)
    defer ag1.Release()
    var cyc1 := try halo.OldCycle.New(a, pool, 1, sh1.old.SweepEpoch(), 256)
    defer cyc1.Release()
    var r1 := try realm.Realm.New(a, ss, none, 1, 0, 1, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), sec)
    defer r1.Release()
    names := try InternNames(mut sh1, atoms)
    var vs1 := try stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes)
    defer vs1.Release()
    if !StartAgentLimits(mut *sh1.agent_cx, pk1, &vs1) {
        return false
    }
    var out1 := List[u8].New(a)
    var embed_buf1 := List[u8].New(a)
    var trem1 := halo.TrustedRemembered.New(a)
    defer trem1.Close()
    var jobs1 := JobQueue.New(a)
    var env1 := Env(s: mut sh1, pk: pk1, cycle: mut cyc1, ss: ss, agent: some(&ag1), atoms: atoms, realm: mut r1, names: names, call: Call, vs: mut vs1, code: ct, ray: some(IsoTestRayEntry), tier: none, first_glint_budget: none, natives: natives, out: mut out1, embed_buf: mut embed_buf1, script: none, scratch: a, jobs: mut jobs1, trusted_rem: mut trem1, types: types, after_collect: none, proxy: none, clock: none, symbol_reg: none, hash_gen: none, pinned_syms: none, random_state: RandomState.Default(), global_object: word.Undefined, root_scope: none, interrupt_hooks: trusted.NoInterruptHooks, host_event_loop: none, module_hooks: none)

    src := "import { x } from \"./m.js\"; export function readX() { return x; }"
    fn_idx := BuildIsolatedImportFn(mut env1, a, cap, ss_store, src, 7, 0) else {
        return false
    }
    x_atom := env1.s.InternBytes(env1.atoms, "x".AsBytes()) else {
        return false
    }
    *fn_idx_out = fn_idx
    *x_atom_out = x_atom

    // 1. Before linking in Agent 1 -> synchronous ReferenceError naming `x`.
    res_unlinked := CallFnOneShot(mut env1, fn_idx)
    if !(res_unlinked == word.Exc && IsRefError(mut env1, env1.s.agent_cx.pending)) {
        return false
    }
    env1.s.agent_cx.pending = word.Undefined

    // 2. TDZ in Agent 1 -> ReferenceError.
    if !InitImportCellTdz(mut env1, 7, 0, x_atom) {
        return false
    }
    res_tdz := CallFnOneShot(mut env1, fn_idx)
    if !(res_tdz == word.Exc && IsRefError(mut env1, env1.s.agent_cx.pending)) {
        return false
    }
    env1.s.agent_cx.pending = word.Undefined

    // 3. Link 42 in Agent 1, run cluster-shared fn_idx -> reads 42.
    if !LinkImportCell(mut env1, 7, 0, x_atom, word.BoxInt32(42)) {
        return false
    }
    if CallFnOneShot(mut env1, fn_idx) != word.BoxInt32(42) {
        return false
    }

    // 4. Test nursery GC moving an object stored in Agent 1's ImportCellSlot via RangeImportCells (`A10`).
    nur_sid := env1.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, realm.ProtoNull, 0, 0, 0, 0)) else {
        return false
    }
    nur_rec := env1.ss.GetShape(nur_sid)
    var nh := HeapOf(mut *env1.s)
    nur_obj := closure.NewObjectCell(mut nh, nur_sid, &nur_rec, elements.KindPackedInt32, &closure.NoSlots) else {
        return false
    }
    if !LinkImportCell(mut env1, 7, 0, x_atom, word.EncodeObjectUnchecked(nur_obj.idx)) {
        return false
    }
    env1.s.agent_cx.collect_due = 1
    Safepoint(mut env1)
    got_after_gc := CallFnOneShot(mut env1, fn_idx)
    if !(word.IsObject(got_after_gc) && word.RefIndex(got_after_gc) != nur_obj.idx) {
        return false
    }
    if (env1.s.bt.CellLoadGc(env1.s.c, word.RefIndex(got_after_gc), cage.CellHeaderBytes) & cage.GcPublic) != 0 {
        return false
    }
    return true
}

test "L6-09 A10 runtime: two agents run one isolated fn with private ImportCell tables + ReferenceError when unlinked/TDZ" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()

    // Agent 1 environment + shared CodeTable & ShapeSpace
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(&a, mut tbl, 1, 16_777_216)
    ts_base := ts.Base()
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(2048, 256)
    defer bt.Release(&pool)
    var chunks := halo.ChunkPool.New(&a, &c)
    defer chunks.Close()
    var pub_pool := try halo.PublicBlockPool.New()
    defer pub_pool.Release()

    // Agent 1
    var old1 := halo.OldAllocator.New(&a, 1, 1)
    defer old1.Close()
    var large1 := halo.LargeAllocator.New(&a, 1, 1)
    defer large1.Close()
    var pub1 := halo.PublicBlockAllocator.NewWithPool(&a, 1, &pub_pool)
    defer pub1.Close()
    var blk1 := try trusted.AgentBlock.NewUnpublished()
    defer {
        _ = blk1.Free()
    }
    var v1 := blk1.Split()
    pk1 := v1.AgentPoke()
    cx1 := v1.CxMut()
    cx1.cage_base = c.ObjBase()
    var nur1 := halo.Nursery.New(&a, 1)
    defer {
        _ = nur1.Release(&c, &tbl, mut bt, mut chunks, mut *cx1, none)
    }
    nur1.Attach(&c, mut *cx1)
    var talloc1 := trusted.AgentTrustedAlloc.New(&pool, 524_288)
    defer {
        _ = talloc1.Release()
    }
    var st1 := try halo.AgentObjectState.New(&talloc1, ts_base, 1, 0, mut *cx1)
    defer st1.Release(mut *cx1)
    var bctx1 := try barrier.BarrierContext.New(&a, &pool, mut *cx1)
    defer bctx1.Release()

    // Agent 2 (separate agent id 2, separate nursery/old/JobQueue, same cluster Cage + CodeTable + ShapeSpace)
    var old2 := halo.OldAllocator.New(&a, 2, 1)
    defer old2.Close()
    var large2 := halo.LargeAllocator.New(&a, 2, 1)
    defer large2.Close()
    var pub2 := halo.PublicBlockAllocator.NewWithPool(&a, 2, &pub_pool)
    defer pub2.Close()
    var blk2 := try trusted.AgentBlock.NewUnpublished()
    defer {
        _ = blk2.Free()
    }
    var v2 := blk2.Split()
    pk2 := v2.AgentPoke()
    cx2 := v2.CxMut()
    cx2.cage_base = c.ObjBase()
    var nur2 := halo.Nursery.New(&a, 2)
    defer {
        _ = nur2.Release(&c, &tbl, mut bt, mut chunks, mut *cx2, none)
    }
    nur2.Attach(&c, mut *cx2)
    var talloc2 := trusted.AgentTrustedAlloc.New(&pool, 524_288)
    defer {
        _ = talloc2.Release()
    }
    var st2 := try halo.AgentObjectState.New(&talloc2, ts_base, 2, 0, mut *cx2)
    defer st2.Release(mut *cx2)
    var bctx2 := try barrier.BarrierContext.New(&a, &pool, mut *cx2)
    defer bctx2.Release()

    var atoms := try string.AtomTable.New(&pool)
    defer atoms.Release(&pool)
    sec := TestSecret

    var ss_store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ss_store.Release()
    }
    var ss := try shape.ShapeSpace.New(&pool, &ss_store, 2048, 64, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }
    (table, cap) := try trusted.CodeTable.NewWithVerifyCap(128, 128)
    var ct := table
    defer ct.ReleaseWithVerifyCap(cap)

    no_fns: [0]NativeFn = []
    natives := try RegisterNatives(mut ct, &no_fns)

    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    try cell.PopulateInstanceTypeTable(mut types)
    try closure.RegisterClosureTypes(mut types)
    try exotic.RegisterExoticTypes(mut types)
    try string.RegisterTypes(mut types)
    try elements.RegisterStoreTypes(mut types)

    var fn_idx: u32 = 0
    var x_atom: u32 = 0

    Assert(try RunAgent1IsoChecks(
        &a,
        &c,
        &tbl,
        &pool,
        mut bt,
        mut chunks,
        mut *cx1,
        pk1,
        mut nur1,
        mut old1,
        mut large1,
        mut pub1,
        mut bctx1,
        &talloc1,
        &st1,
        &atoms,
        &ss,
        &ss_store,
        &cap,
        mut ct,
        natives,
        &types,
        mut fn_idx,
        mut x_atom,
    ))

    // Agent 2 shares the EXACT same cluster CodeTable (`fn_idx`) & ShapeSpace with its own private ImportCell table (`99`).
    var sh2 := string.StrHeap(c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, agent_cx: mut *cx2, nursery: mut nur2, old: mut old2, large: mut large2, public: mut pub2, bctx: mut bctx2, state: &st2, secret: sec)
    var ag2 := try shape.AgentShapes.New(&talloc2, &st2, 2)
    defer ag2.Release()
    var cyc2 := try halo.OldCycle.New(&a, &pool, 2, sh2.old.SweepEpoch(), 256)
    defer cyc2.Release()
    var r2 := try realm.Realm.New(&a, &ss, none, 2, 0, 2, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), sec)
    defer r2.Release()
    names2 := try InternNames(mut sh2, &atoms)
    var vs2 := try stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes)
    defer vs2.Release()
    Assert(StartAgentLimits(mut *sh2.agent_cx, pk2, &vs2))
    var out2 := List[u8].New(&a)
    var embed_buf2 := List[u8].New(&a)
    var trem2 := halo.TrustedRemembered.New(&a)
    defer trem2.Close()
    var jobs2 := JobQueue.New(&a)
    var env2 := Env(s: mut sh2, pk: pk2, cycle: mut cyc2, ss: &ss, agent: some(&ag2), atoms: &atoms, realm: mut r2, names: names2, call: Call, vs: mut vs2, code: mut ct, ray: some(IsoTestRayEntry), tier: none, first_glint_budget: none, natives: natives, out: mut out2, embed_buf: mut embed_buf2, script: none, scratch: &a, jobs: mut jobs2, trusted_rem: mut trem2, types: &types, after_collect: none, proxy: none, clock: none, symbol_reg: none, hash_gen: none, pinned_syms: none, random_state: RandomState.Default(), global_object: word.Undefined, root_scope: none, interrupt_hooks: trusted.NoInterruptHooks, host_event_loop: none, module_hooks: none)
    Assert(LinkImportCell(mut env2, 7, 0, x_atom, word.BoxInt32(99)))
    Assert(CallFnOneShot(mut env2, fn_idx) == word.BoxInt32(99))
}

TestA47Body(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    // Primary realm (subspace 0) intrinsics
    AttachPrimaryRealm(env)
    p_obj_proto := env.realm.GetIntrinsic(realm.IntrinsicId.ObjectProto)
    p_arr_proto := env.realm.GetIntrinsic(realm.IntrinsicId.ArrayProto)

    // Secondary realm (subspace 1) in the same agent with distinct Object.prototype and Array.prototype
    sec_id: u32 = 2
    ag_ref := env.agent else {
        ck.That(false)
        return
    }
    var sec := realm.Realm.New(fx.a, env.ss, some(ag_ref), sec_id, 1, TestAgent, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), TestSecret) else {
        ck.That(false)
        return
    }
    defer sec.Release()
    env.realm.LinkPeerRealm(mut sec) else {
        ck.That(false)
        return
    }

    // Install distinct secondary Object.prototype and Array.prototype
    sec_op_sid := env.ss.GetOrCreateRootShape(env.agent, shape.MakeRootShapeKey(cell.InstanceOrdinary, realm.ProtoNull, 0, 0, 1, 0)) else {
        ck.That(false)
        return
    }
    sec_op_rec := env.ss.GetShape(sec_op_sid)
    var h := HeapOf(mut *env.s)
    sec_op := closure.NewObjectCell(mut h, sec_op_sid, &sec_op_rec, elements.KindPackedInt32, &closure.NoSlots) else {
        ck.That(false)
        return
    }
    _ = sec.SetIntrinsic(realm.IntrinsicId.ObjectProto, word.EncodeObjectUnchecked(sec_op.idx))

    sec_ap_sid := env.ss.GetOrCreateRootShape(env.agent, shape.MakeRootShapeKey(cell.InstanceArray, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), 0, 1, 1, 0)) else {
        ck.That(false)
        return
    }
    sec_ap_rec := env.ss.GetShape(sec_ap_sid)
    var h2 := HeapOf(mut *env.s)
    sec_ap := exotic.ArrayCreate(mut h2, sec_ap_sid, &sec_ap_rec, 0) else {
        ck.That(false)
        return
    }
    _ = sec.SetIntrinsic(realm.IntrinsicId.ArrayProto, word.EncodeObjectUnchecked(sec_ap))

    // Shared object (subspace 0 shape) & shared array (subspace 0 shape)
    sh_obj_sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), 0, 0, 0, 0)) else {
        ck.That(false)
        return
    }
    sh_obj_sid_frozen := env.ss.Transition(none, sh_obj_sid, trusted.ShapeEdge(kind: shape.EdgeFreeze, attrs: 0, key: 0), false) else {
        ck.That(false)
        return
    }
    sh_obj_rec := env.ss.GetShape(sh_obj_sid_frozen)
    var h3 := HeapOf(mut *env.s)
    sh_obj := closure.NewObjectCell(mut h3, sh_obj_sid_frozen, &sh_obj_rec, elements.KindPackedInt32, &closure.NoSlots) else {
        ck.That(false)
        return
    }

    sh_arr_sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceArray, realm.EncodeIntrinsicProto(realm.IntrinsicId.ArrayProto), 0, 1, 0, 0)) else {
        ck.That(false)
        return
    }
    sh_arr_sid_frozen := env.ss.Transition(none, sh_arr_sid, trusted.ShapeEdge(kind: shape.EdgeFreeze, attrs: 0, key: 0), false) else {
        ck.That(false)
        return
    }
    sh_arr_rec := env.ss.GetShape(sh_arr_sid_frozen)
    var h4 := HeapOf(mut *env.s)
    sh_arr := exotic.ArrayCreate(mut h4, sh_arr_sid_frozen, &sh_arr_rec, 0) else {
        ck.That(false)
        return
    }

    // Non-shared object from secondary realm (subspace 1)
    sec_priv_sid := env.ss.GetOrCreateRootShape(env.agent, shape.MakeRootShapeKey(cell.InstanceOrdinary, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), 0, 0, 1, 0)) else {
        ck.That(false)
        return
    }
    sec_priv_rec := env.ss.GetShape(sec_priv_sid)
    var h5 := HeapOf(mut *env.s)
    sec_priv := closure.NewObjectCell(mut h5, sec_priv_sid, &sec_priv_rec, elements.KindPackedInt32, &closure.NoSlots) else {
        ck.That(false)
        return
    }

    // Read prototypes in Primary realm
    p_got_obj := GetPrototypeOf(env, sh_obj.idx)
    p_got_arr := GetPrototypeOf(env, sh_arr)
    ck.That(p_got_obj == p_obj_proto && p_got_arr == p_arr_proto)

    // Switch env.realm to Secondary realm (subspace 1) -> shared object & array STILL return primary prototypes!
    var sec_env := Env(
        s: mut *env.s,
        pk: env.pk,
        cycle: mut *env.cycle,
        ss: env.ss,
        agent: env.agent,
        atoms: env.atoms,
        realm: mut sec,
        names: env.names,
        call: env.call,
        vs: mut *env.vs,
        code: mut *env.code,
        ray: env.ray,
        tier: env.tier,
        first_glint_budget: env.first_glint_budget,
        natives: env.natives,
        out: mut *env.out, embed_buf: mut *env.embed_buf,
        script: env.script,
        scratch: env.scratch,
        jobs: mut *env.jobs,
        trusted_rem: mut *env.trusted_rem,
        types: env.types,
        after_collect: env.after_collect,
        proxy: env.proxy,
        clock: env.clock,
        symbol_reg: env.symbol_reg,
        hash_gen: env.hash_gen,
        pinned_syms: none,
        random_state: env.random_state,
        global_object: env.global_object,
        root_scope: env.root_scope,
        interrupt_hooks: env.interrupt_hooks,
        host_event_loop: env.host_event_loop,
        module_hooks: env.module_hooks,
    )
    s_got_obj := GetPrototypeOf(mut sec_env, sh_obj.idx)
    s_got_arr := GetPrototypeOf(mut sec_env, sh_arr)
    s_got_priv := GetPrototypeOf(mut sec_env, sec_priv.idx)

    ck.That(s_got_obj == p_got_obj && s_got_obj == p_obj_proto)
    ck.That(s_got_arr == p_got_arr && s_got_arr == p_arr_proto)
    // Secondary-realm private object resolves to secondary Object.prototype (!= primary).
    ck.That(s_got_priv == word.EncodeObjectUnchecked(sec_op.idx) && s_got_priv != p_obj_proto)
    // SetPrototypeOf on frozen shared object in secondary realm agrees only with primary prototype.
    ck.That(SetPrototypeOf(mut sec_env, sh_obj.idx, p_obj_proto) == word.True)
    ck.That(SetPrototypeOf(mut sec_env, sh_obj.idx, word.EncodeObjectUnchecked(sec_op.idx)) == word.False)
}

test "L6-09 A47: Object.getPrototypeOf of shared object and array is identical across primary and secondary realms" (sys: &System) {
    Assert(try WithEnv(sys, TestA47Body))
}
