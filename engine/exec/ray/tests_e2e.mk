// Why: Runs end-to-end compiled JavaScript tests in Ray for shared structs, debugger execution, and interrupt hook dispatch.
// What: Three `test` blocks covering `SharedStruct`/`SharedArray` JS execution, `RunInWithDebug` over multi-function JS, and `Env.interrupt_hooks` forwarding.
// How: Compiles JS source with Prism/Lumen and drives `runtime.ScriptEvaluation`, `RunInWithDebug`, and `RayEntry.RunIn` against a full single-agent heap.

import oct_base.hash
import oct_base.sync
import oct_front.lumen
import oct_front.lumen.verify
import oct_front.prism
import oct_heap.cage
import oct_heap.cx
import oct_heap.halo
import oct_heap.roots
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.bigint
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.exotic
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_platform.vm
import ray_gen
import rt
import runtime

const E2ESecret: hash.Secret = hash.Secret(k0: 0x4532_455F_5241_595F, k1: 0x5445_5354_5F4C_3632)
const E2EAgent: u32 = 1

type E2EBody = fn(env: mut runtime.Env, sc: &runtime.ScriptCode, a: &Arena, ck: mut string.Checks): void

struct E2ERun {
    body: E2EBody
    ck: string.Checks
}

WithRayJsEnv(sys: &System, body: E2EBody): string.HeapError!bool {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var no_input: [1]u8 = [0]
    var run := E2ERun(body: body, ck: string.Checks.New())
    try string.RunOnHeap(&a, no_input[0..0], E2ESecret, RayJsEnvOnHeap, mut run)
    return run.ck.AllHeld()
}

InstallRayTestIntrinsics(env: mut runtime.Env): string.HeapError!bool {
    op_sid := try env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, realm.ProtoNull, 4, 0, env.realm.Subspace(), 0))
    op_rec := env.ss.GetShape(op_sid)
    var h := runtime.HeapOf(mut *env.s)
    op := try closure.NewObjectCell(mut h, op_sid, &op_rec, elements.KindPackedInt32, &closure.NoSlots)
    if !env.realm.SetIntrinsic(realm.IntrinsicId.ObjectProto, word.EncodeObjectUnchecked(op.idx)) {
        return false
    }
    proto_sid := try env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), 4, 0, env.realm.Subspace(), 0))
    proto_rec := env.ss.GetShape(proto_sid)
    for id in [realm.IntrinsicId.FunctionProto, realm.IntrinsicId.StringProto, realm.IntrinsicId.NumberProto, realm.IntrinsicId.BooleanProto, realm.IntrinsicId.SymbolProto, realm.IntrinsicId.BigIntProto, realm.IntrinsicId.TypeErrorProto, realm.IntrinsicId.RangeErrorProto, realm.IntrinsicId.ReferenceErrorProto, realm.IntrinsicId.SyntaxErrorProto, realm.IntrinsicId.UriErrorProto, realm.IntrinsicId.EvalErrorProto] {
        var h2 := runtime.HeapOf(mut *env.s)
        o := try closure.NewObjectCell(mut h2, proto_sid, &proto_rec, elements.KindPackedInt32, &closure.NoSlots)
        if !env.realm.SetIntrinsic(id, word.EncodeObjectUnchecked(o.idx)) {
            return false
        }
    }
    return true
}

RayJsEnvOnHeap(input: []u8, a: &Arena, s: mut string.StrHeap, henv: &string.HeapEnv, run: mut E2ERun): string.HeapError!void {
    _ = input
    var ss_store := trusted.ClusterTrustedAlloc.New(henv.pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ss_store.Release()
    }
    var ss := try shape.ShapeSpace.New(henv.pool, &ss_store, 4096, 64, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }
    var talloc := trusted.AgentTrustedAlloc.New(henv.pool, 262_144)
    defer {
        _ = talloc.Release()
    }
    s.agent_cx.agent_id = E2EAgent
    state := s.state
    var agent := try shape.AgentShapes.New(&talloc, state, E2EAgent)
    defer agent.Release()
    var cyc := try halo.OldCycle.New(a, henv.pool, E2EAgent, s.old.SweepEpoch(), 1024)
    defer cyc.Release()
    var r1 := try realm.Realm.NewWithStores(a, &ss, none, 1, 0, E2EAgent, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), E2ESecret, s.c, 256)
    defer r1.Release()
    names := try runtime.InternNames(mut *s, henv.atoms)
    var vs := try stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes)
    defer vs.Release()
    (table, cap) := try trusted.CodeTable.NewWithVerifyCap(256, 256)
    var ct := table
    defer {
        _ = ct.FreeImages(&ss_store)
        ct.ReleaseWithVerifyCap(cap)
    }
    if !runtime.StartAgentLimits(mut *s.agent_cx, henv.pk, &vs) {
        fail vm.Unsupported
    }
    fns := [rt.SharedArrayConstructor]
    natives := try runtime.RegisterNatives(mut ct, &fns)
    var out := List[u8].New(a)
    var embed_buf := List[u8].New(a)
    var trem := halo.TrustedRemembered.New(a)
    defer trem.Close()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    try cell.PopulateInstanceTypeTable(mut types)
    try closure.RegisterClosureTypes(mut types)
    try exotic.RegisterExoticTypes(mut types)
    try string.RegisterTypes(mut types)
    try bigint.RegisterTypes(mut types)
    try elements.RegisterStoreTypes(mut types)
    var jobs := runtime.JobQueue.New(a)
    var env := runtime.Env(
        s: mut *s,
        pk: henv.pk,
        cycle: mut cyc,
        ss: &ss,
        agent: some(&agent),
        atoms: henv.atoms,
        realm: mut r1,
        names: names,
        call: runtime.Call,
        vs: mut vs,
        code: mut ct,
        ray: some(runtime.RayEntry(step: Step, frame: ray_gen.RunFrame, run_env: some(RunInEnv))),
        tier: none,
        first_glint_budget: none,
        natives: natives,
        out: mut out,
        embed_buf: mut embed_buf,
        script: none,
        scratch: a,
        jobs: mut jobs,
        trusted_rem: mut trem,
        types: &types,
        after_collect: none,
        proxy: none,
        clock: none,
        symbol_reg: none,
        hash_gen: none,
        pinned_syms: none,
        random_state: runtime.RandomState.Default(),
        global_object: word.Undefined,
        root_scope: none,
        interrupt_hooks: trusted.NoInterruptHooks,
        host_event_loop: none,
        module_hooks: none,
    )
    run.ck.That(try InstallRayTestIntrinsics(mut env))

    // Install global `SharedArray` constructor onto the realm for end-to-end JS testing.
    sa_atom := try env.s.InternBytes(env.atoms, "SharedArray".AsBytes())
    sa_ctor := try runtime.NewBuiltinFunction(mut env, env.natives.Index(0), sa_atom, 1, true)
    sa_shape := env.s.bt.CellLoadShapeId(env.s.c, word.RefIndex(sa_ctor), cage.ObjectHeaderBytes)
    _ = try env.realm.SetGlobalBinding(sa_atom, sa_ctor, sa_shape, true, 0)

    sc := runtime.ScriptCode(cap: &cap, store: &ss_store)
    env.script = some(runtime.HostScript(code: sc, a: a))
    run.body(mut env, &sc, a, mut run.ck)
}

BodyE2ESharedStructJs(env: mut runtime.Env, sc: &runtime.ScriptCode, a: &Arena, ck: mut string.Checks): void {
    env.jobs.SetExperimentalStructs(true)

    js_src := "shared struct Vec2 { x; y; }\nlet v1 = new Vec2();\nv1.x = 12;\nv1['y'] = 'pub_' + 'ok';\nconst Ctor = Vec2;\nlet v2 = new Ctor();\nv2.x = 30;\nlet callThrew = 0;\ntry { Vec2(); } catch (e) { callThrew = 1; }\nlet objThrew = 0;\ntry { v1.x = { bad: 1 }; } catch (e) { objThrew = 1; }\nlet strictThrew = 0;\ntry { (function() { 'use strict'; v1.missing = 1; })(); } catch (e) { strictThrew = 1; }\nlet sa = new SharedArray(3);\nsa[1] = 7;\nlet saObjThrew = 0;\ntry { sa[0] = { nope: 2 }; } catch (e) { saObjThrew = 1; }\nlet saLenThrew = 0;\ntry { (function() { 'use strict'; sa.length = 99; })(); } catch (e) { saLenThrew = 1; }\nfunction makeFakeCtor(sid) { const tag = 0x53485354; return () => tag - tag + sid - sid + 4; }\nlet fakeRes = makeFakeCtor(1)();\n(v1.x + v2.x + sa[1] + sa.length) * 100000 + callThrew * 10000 + objThrew * 1000 + strictThrew * 100 + saObjThrew * 10 + saLenThrew + fakeRes * 10000000;"

    res := runtime.ScriptEvaluation(env, sc, a, "shared_e2e.js", js_src) else err {
        _ = err
        ck.That(false)
        return
    }
    // fakeRes(4)*1e7 + (52)*1e5 + 11111 = 45211111!
    ck.That(res == word.BoxInt32(45_211_111))

    // Also confirm prototype inheritance over `sa` enforces read-only `SharedArray.length` in strict JS.
    sa_atom := env.s.InternBytes(env.atoms, "sa".AsBytes()) else {
        ck.That(false)
        return
    }
    sa_val := runtime.GenericGetGlobal(env, sa_atom)
    ck.That(runtime.IsSharedStructOrArray(&*env, sa_val))
    _ = runtime.ScriptEvaluation(env, sc, a, "shared_e2e_inh_obj.js", "let inh = {}; 0;") else err {
        _ = err
        ck.That(false)
        return
    }
    inh_atom := env.s.InternBytes(env.atoms, "inh".AsBytes()) else {
        ck.That(false)
        return
    }
    inh_val := runtime.GenericGetGlobal(env, inh_atom)
    ck.That(word.IsObject(inh_val))
    ck.That(runtime.SetPrototypeOf(env, word.RefIndex(inh_val), sa_val) == word.True)
    inh_res := runtime.ScriptEvaluation(env, sc, a, "shared_e2e_inh.js", "let inhLenThrew = 0; try { (function() { 'use strict'; inh.length = 5; })(); } catch (e) { inhLenThrew = 1; } inhLenThrew;") else err {
        _ = err
        ck.That(false)
        return
    }
    ck.That(inh_res == word.BoxInt32(1))

    // Also confirm `v1.y` was published into public space (`GcPublic` set) and holds "pub_ok".
    v1_atom := env.s.InternBytes(env.atoms, "v1".AsBytes()) else {
        ck.That(false)
        return
    }
    v1_val := runtime.GenericGetGlobal(env, v1_atom)
    ck.That(runtime.IsSharedStructOrArray(&*env, v1_val))
    y_atom := env.s.InternBytes(env.atoms, "y".AsBytes()) else {
        ck.That(false)
        return
    }
    yv := runtime.GenericGetNamed(env, v1_val, y_atom)
    ck.That(word.IsString(yv))
    ck.That((env.s.bt.CellLoadGc(env.s.c, word.RefIndex(yv), cage.CellHeaderBytes) & cage.GcPublic) != 0)
    want_y := env.s.NewFlat("pub_ok".AsBytes()) else {
        ck.That(false)
        return
    }
    ck.That(runtime.SameValue(mut *env.s, yv, word.EncodeStringUnchecked(want_y)) else { false })
}

test "L6-28 end-to-end JS execution in Ray: shared struct, SharedArray, Call/Construct, A13 TypeError, and nursery publish" (sys: &System) {
    Assert(try WithRayJsEnv(sys, BodyE2ESharedStructJs))
}

view struct E2EDebugSink {
    inner: lumen.TrustedSink
    made: List[u32]
    cap_end: List[u32]
    caps: List[lumen.CaptureDesc]
}

impl lumen.RecordSink for E2EDebugSink {
    Make(mut self, rec: &lumen.CodeRecord, body_id: u32): lumen.LumenError!u32 {
        idx := try self.inner.Make(rec, body_id)
        for c in rec.captures.Items() {
            try self.caps.Push(c)
        }
        try self.made.Push(idx)
        try self.cap_end.Push(Trunc[u32](self.caps.Len()))
        return idx
    }
}

impl verify.ChildCaptures for E2EDebugSink {
    Captures(&self, fn_index: u32): ?[]lumen.CaptureDesc from self {
        made := self.made.Items()
        for i in 0..made.Len() {
            if made[i] == fn_index {
                start := if i == 0 { 0 } else { Cast[int](self.cap_end.Items()[i - 1]) }
                return some(self.caps.Items()[start..Cast[int](self.cap_end.Items()[i])])
            }
        }
        return none
    }
}

view struct E2EDebugLogger {
    hits: List[u32]
    fns: List[u32]
    remove_on_hit: u32
    remove_fn: u32
    remove_pc: u32
}

impl DebugPauseHandler for E2EDebugLogger {
    OnPause(
        mut self,
        cluster: mut runtime.ClusterDebugState,
        agent: mut runtime.AgentDebugState,
        vs: &stack.VmStack,
        ct: &trusted.CodeTable,
        info: &DebugPauseInfo,
    ): DebugAction {
        _ = vs
        _ = ct
        self.hits.Push(info.pc) else {}
        self.fns.Push(info.fn_index) else {}
        if self.remove_on_hit > 0 && Cast[u32](self.hits.Len()) == self.remove_on_hit {
            _ = cluster.RemoveBreakpoint(agent, self.remove_fn, self.remove_pc)
        }
        return DebugAction.Continue
    }
}

PushTopScriptFrame(env: mut runtime.Env, fn_index: u32): ?u64 {
    e := env.code.GetFunction(fn_index) else {
        return none
    }
    var h := roots.Heap.New(mut *env.s.agent_cx, env.pk) else {
        return none
    }
    fp := h.Cx().vm_sp
    f := runtime.CallFrame(
        fn_index: fn_index,
        arity: e.Arity(),
        regs: e.Regs(),
        argc: 0,
        return_state: 0,
        callee: word.Undefined,
        new_target: word.Undefined,
        this: word.Undefined,
        realm: h.Cx().realm,
    )
    if runtime.PushFrame(mut h, mut *env.vs, &f) != word.Undefined {
        return none
    }
    runtime.Prologue(mut *env.vs, fp, e.Arity(), e.Regs(), 0)
    return some(fp)
}

BodyE2ERunInWithDebug(env: mut runtime.Env, sc: &runtime.ScriptCode, a: &Arena, ck: mut string.Checks): void {
    src_text := "function addLoop(n) {\n  let acc = 0;\n  for (let i = 1; i <= n; i++) {\n    acc += i;\n  }\n  return acc;\n}\naddLoop(4);"

    src := prism.Source.FromStr(a, "dbg_e2e.js", src_text, prism.SourceKind.Script, prism.ParseGoal.ScriptGoal) else {
        ck.That(false)
        return
    }
    lines := prism.LineTable.FromBytes(a, src.bytes) else {
        ck.That(false)
        return
    }
    unit := prism.ParseScript(a, "dbg_e2e.js", src_text, prism.ParseOptions.Default()) else {
        ck.That(false)
        return
    }
    ck.That(unit.canonical_error.IsNone())
    n_atoms := unit.atoms.Count()
    ids := a.Slice[u32](n_atoms) else {
        ck.That(false)
        return
    }
    if n_atoms > 0 {
        ids[0] = lumen.ImageNoAtom
    }
    for i in 1..n_atoms {
        ids[i] = env.s.InternBytes(env.atoms, unit.atoms.Name(Trunc[u32](Cast[u64](i))).AsBytes()) else {
            ck.That(false)
            return
        }
    }
    lits := unit.lits.strings.Items()
    str_ids := a.Slice[u32](lits.Len()) else {
        ck.That(false)
        return
    }
    for i in 0..lits.Len() {
        str_ids[i] = env.s.InternBytes(env.atoms, lits[i].cooked) else {
            ck.That(false)
            return
        }
    }
    qs := unit.lits.quasis.Items()
    q_ids := a.Slice[u32](qs.Len()) else {
        ck.That(false)
        return
    }
    for i in 0..qs.Len() {
        q_ids[i] = lumen.ImageNoAtom
        if c := qs[i].cooked {
            q_ids[i] = env.s.InternBytes(env.atoms, c) else {
                ck.That(false)
                return
            }
        }
    }
    amap := lumen.AtomMap(
        ids: ids[..],
        strings: str_ids[..],
        quasis: q_ids[..],
        length: env.names.length,
        prototype: env.names.prototype,
        done: lumen.ImageNoAtom,
        value: lumen.ImageNoAtom,
        throw_atom: lumen.ImageNoAtom,
        return_atom: lumen.ImageNoAtom,
        default_atom: lumen.ImageNoAtom,
    )
    var sink := E2EDebugSink(
        inner: lumen.TrustedSink(code_table: mut *env.code, store: sc.store, a: a),
        made: List[u32].New(a),
        cap_end: List[u32].New(a),
        caps: List[lumen.CaptureDesc].New(a),
    )
    top_fn := lumen.GenerateScriptWith(a, &unit, mut sink, &amap) else {
        ck.That(false)
        return
    }
    var v := verify.Verifier.New(a)
    limits := verify.Limits(intrinsics: realm.IntrinsicCount, runtime_fns: 0, messages: 1, module_vars: 0)
    for idx in sink.made.Items() {
        verify.VerifyAndPublish(mut v, a, sc.cap, sink.inner.code_table.States(), idx, &limits, &sink) else {
            ck.That(false)
            return
        }
    }
    ck.That(sink.made.Len() == 2)
    loop_fn := sink.made.Items()[0]
    ck.That(loop_fn != top_fn)

    img_loop := env.code.States().Verified(loop_fn) else {
        ck.That(false)
        return
    }
    base_loop := runtime.CodeSectionOf(img_loop.Bytes()) else {
        ck.That(false)
        return
    }
    rec_loop := lumen.ReadImage(a, img_loop.Bytes()) else {
        ck.That(false)
        return
    }

    var cluster := runtime.ClusterDebugState.New(a)
    var agent1 := runtime.AgentDebugState.New(a, 1)
    var agent2 := runtime.AgentDebugState.New(a, 2)

    // Set line/col breakpoint inside `addLoop` body (line 4: `acc += i;`) for agent1 only.
    loc := cluster.SetBreakpointAtLocation(mut agent1, loop_fn, base_loop, rec_loop.positions.Items(), &src, &lines, 4, 5) else {
        ck.That(false)
        return
    }
    ck.That(cluster.HasDebugCopy(loop_fn))

    // Agent 2 executes the shared DebugCopy via RunInWithDebug without stopping (0 pauses, result = 10)!
    var log2 := E2EDebugLogger(hits: List[u32].New(a), fns: List[u32].New(a), remove_on_hit: 0, remove_fn: 0, remove_pc: 0)
    fp2 := PushTopScriptFrame(env, top_fn) else {
        ck.That(false)
        return
    }
    res2 := RunInWithDebug(ray_gen.RunFrame, env, mut cluster, mut agent2, mut log2, fp2, 0)
    ck.That(res2 == word.BoxInt32(10))
    ck.That(log2.hits.Len() == 0)
    ck.That(cluster.HasDebugCopy(loop_fn))

    // Agent 1 runs via RunInWithDebug under a live C frame: completes 10 with 0 immediate pauses,
    // records deferred hit, and pauses on PollDebug once C frame exits!
    var log_c := E2EDebugLogger(hits: List[u32].New(a), fns: List[u32].New(a), remove_on_hit: 0, remove_fn: 0, remove_pc: 0)
    agent1.EnterCFrame()
    fp_c := PushTopScriptFrame(env, top_fn) else {
        ck.That(false)
        return
    }
    res_c := RunInWithDebug(ray_gen.RunFrame, env, mut cluster, mut agent1, mut log_c, fp_c, 0)
    ck.That(res_c == word.BoxInt32(10))
    ck.That(log_c.hits.Len() == 0)
    ck.That(agent1.HasDeferredHit())
    agent1.ExitCFrame()
    ck.That(PollDebug(mut cluster, mut agent1, &*env.vs, &*env.code, 0, 0, mut log_c) == DebugAction.Continue)
    ck.That(log_c.hits.Len() == 1 && log_c.fns.Items()[0] == loop_fn && log_c.hits.Items()[0] == loc.pc)
    ck.That(!agent1.HasDeferredHit())

    // Agent 1 runs via RunInWithDebug: hits line 4 twice, removes last breakpoint on hit 2, finishes at 10 with DebugCopy retired!
    var log1 := E2EDebugLogger(hits: List[u32].New(a), fns: List[u32].New(a), remove_on_hit: 2, remove_fn: loop_fn, remove_pc: loc.pc)
    fp1 := PushTopScriptFrame(env, top_fn) else {
        ck.That(false)
        return
    }
    res1 := RunInWithDebug(ray_gen.RunFrame, env, mut cluster, mut agent1, mut log1, fp1, 0)
    ck.That(res1 == word.BoxInt32(10))
    ck.That(log1.hits.Len() == 2)
    ck.That(log1.fns.Items()[0] == loop_fn && log1.hits.Items()[0] == loc.pc)
    ck.That(!cluster.HasDebugCopy(loop_fn))
    ck.That(cluster.NoDebugValid(loop_fn))
}

test "L8-14 end-to-end RunInWithDebug over compiled JS: line/col breakpoints across Call/Loop, multi-agent PassThrough, and restoration" (sys: &System) {
    Assert(try WithRayJsEnv(sys, BodyE2ERunInWithDebug))
}

TestInterruptHandler(ctx: uint, a: trusted.Agent): word.Value {
    var ag := a
    var s := sync.EngineSync.New()
    bits := ag.Take(mut s)
    if ctx == 0x5150 && (bits & 4) != 0 {
        ag.CxMut().pending = word.BoxInt32(777)
        return word.Exc
    }
    return word.Undefined
}

BodyE2EInterruptHooks(env: mut runtime.Env, sc: &runtime.ScriptCode, a: &Arena, ck: mut string.Checks) {
    // ScriptEvaluation -> RayEntry.RunIn -> ray.Step -> EntryPoll -> rt.PollSlow dispatches custom Env.interrupt_hooks.
    // 1. With custom InterruptHooks and pending non-TERM bit (4), EntryPoll invokes TestInterruptHandler -> Exc(777),
    // which ScriptEvaluation surfaces as a runtime ScriptError with `cx.pending == 777`.
    env.interrupt_hooks = trusted.InterruptHooks(ctx: 0x5150, handle: some(TestInterruptHandler))
    var sy := sync.EngineSync.New()
    _ = env.pk.RaiseForTest(mut sy, 4)
    threw := match runtime.ScriptEvaluation(env, sc, a, "interrupt_exc.js", "1 + 2") {
        ok(_) { false }
        err(_) { true }
    }
    ck.That(threw && env.s.agent_cx.pending == word.BoxInt32(777))
    env.s.agent_cx.pending = word.Undefined

    // 2. With ctx != 0x5150 (returns Undefined after taking bit), execution completes normally (3).
    env.interrupt_hooks = trusted.InterruptHooks(ctx: 0x1111, handle: some(TestInterruptHandler))
    _ = env.pk.RaiseForTest(mut sy, 4)
    res2 := runtime.ScriptEvaluation(env, sc, a, "interrupt_ok.js", "1 + 2") else {
        ck.That(false)
        return
    }
    ck.That(res2 == word.BoxInt32(3))
    env.interrupt_hooks = trusted.NoInterruptHooks
}

test "O01 ray/rt interrupt dispatch: RunIn forwards Env.interrupt_hooks through ray.Step and EntryPoll to rt.PollSlow" (sys: &System) {
    Assert(try WithRayJsEnv(sys, BodyE2EInterruptHooks))
}
