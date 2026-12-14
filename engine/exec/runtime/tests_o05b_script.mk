// Why: script evaluation must detect TypeScript and module extensions, propagate cluster
// hash seeds, round-trip bytecode caches, and pass the classic global_object receiver.
// What: unit tests for SourceKindForName, ScriptEvaluation, and ScriptEvaluationWithCache.
// How: tests MemoryBytecodeCache and HostBytecodeCache hit/miss/corruption fallback and
// verifies receiver `this` binding for scripts versus ES modules.

import oct_base.hash
import oct_front.lumen
import oct_front.lumen.cache
import oct_front.prism
import oct_front.spectrum.ops
import oct_front.spectrum.sem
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
import std.dyn
import std.simd

test "O05B SourceKindForName auto-detects .ts, .tsx, .mts, .mtsx, .cts, .mjs, and .js case-insensitively" (sys: &System) {
    _ = sys
    ts := SourceKindForName("app/main.ts")
    Assert(ts.kind == prism.SourceKind.TypeScript && ts.goal == prism.ParseGoal.ScriptGoal)
    cts := SourceKindForName("lib/util.CTS")
    Assert(cts.kind == prism.SourceKind.TypeScript && cts.goal == prism.ParseGoal.ScriptGoal)
    tsx := SourceKindForName("ui/App.tsx")
    Assert(tsx.kind == prism.SourceKind.Tsx && tsx.goal == prism.ParseGoal.ScriptGoal)
    mts := SourceKindForName("mod/index.mts")
    Assert(mts.kind == prism.SourceKind.TypeScriptModule && mts.goal == prism.ParseGoal.ModuleGoal)
    mtsx := SourceKindForName("mod/View.MTSX")
    Assert(mtsx.kind == prism.SourceKind.TsxModule && mtsx.goal == prism.ParseGoal.ModuleGoal)
    mjs := SourceKindForName("mod/entry.mjs")
    Assert(mjs.kind == prism.SourceKind.Module && mjs.goal == prism.ParseGoal.ModuleGoal)
    js := SourceKindForName("classic.js")
    Assert(js.kind == prism.SourceKind.Script && js.goal == prism.ParseGoal.ScriptGoal)
    ev := SourceKindForName("<eval>")
    Assert(ev.kind == prism.SourceKind.Script && ev.goal == prism.ParseGoal.ScriptGoal)
}

// Helper: runs a body with a live `Env`, real `ScriptCode` (`VerifyCap` + `ClusterTrustedAlloc`),
// and `ScriptTestRay` which returns the frame's `CellThis` after asserting the function is verified (LB7).
ScriptTestRay(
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
    fn_idx := stack.DecodeFrameFnIndex(vs.ReadFrameCell(base, stack.CellCodeRecord))
    var expected: u32 = 0
    // Return control to the actual declaration-instantiation handler. The
    // module body must then start at the instruction following the marker.
    if img := ct.States().Verified(fn_idx) {
        code := CodeOf(img.Bytes())
        var at: u32 = 0
        for Cast[int](at) < code.Len() {
            ins := lumen.DecodeInstruction(code, at) else { break }
            if ins.op == ops.Op.ModuleBody {
                if pc == 0 && start_fp == base && raise == word.Undefined {
                    exit.fp = base
                    exit.pc = at
                    return sem.FallbackWord
                }
                expected = at +% ins.len
                break
            }
            at += ins.len
        }
    }
    ok := pc == expected && start_fp == base && raise == word.Undefined && ct.States().Verified(fn_idx).IsSome()
    this_w := vs.ReadFrameCell(base, stack.CellThis)
    _ = PopFrame(h.CxMut(), &*vs, base)
    if !ok {
        return InternalError(h)
    }
    return this_w
}

const ScriptTestRayEntry: RayEntry = RayEntry(step: ScriptTestRay, frame: NoFrameLoop, run_env: none)

// Host disk-cache hook test double backed by an arena-owned byte slice (Share, zero `Io`).
plain view struct TestHostDiskStore {
    has: bool
    key: cache.Key
    bytes: []u8
}

HostDiskGet(host: ?dyn.SharedRef, ctx: u64, a: &Arena, key: &cache.Key): OutOfMemory!?[]u8 from a {
    _ = ctx
    sr := host else { return none }
    if !sr.Is[TestHostDiskStore]() {
        return none
    }
    st := sr.Get[TestHostDiskStore]()
    if st.has && simd.Equal(&st.key, key) {
        dup := try a.Slice[u8](st.bytes.Len())
        (mut dup[..]).CopyFrom(st.bytes)
        return some(dup[..])
    }
    return none
}

test "O05B ScriptEvaluation: TS/TSX/MTS auto-detection, cluster hash_key, --experimental-structs, global_object, and cache hook" (sys: &System) {
    var a := Arena.New(sys.heap).Must()
    defer a.Free()
    var no_input: [1]u8 = [0]
    var ck := string.Checks.New()
    string.RunOnHeap(&a, no_input[0..0], TestSecret, RunScriptO05BChecks, mut ck).Must()
    Assert(ck.AllHeld())
}

RunScriptO05BChecks(input: []u8, a: &Arena, s: mut string.StrHeap, henv: &string.HeapEnv, ck: mut string.Checks): string.HeapError!void {
    _ = input
    var ss_store := trusted.ClusterTrustedAlloc.New(henv.pool, trusted.UnlimitedTrustedBytes)
    defer { _ = ss_store.Release() }
    var ss := try shape.ShapeSpace.New(henv.pool, &ss_store, 4096, 64, cx.NoChecksHooks)
    defer { _ = ss.Release() }
    var talloc := trusted.AgentTrustedAlloc.New(henv.pool, 262_144)
    defer { _ = talloc.Release() }
    s.agent_cx.agent_id = TestAgent
    state := s.state
    var agent := try shape.AgentShapes.New(&talloc, state, TestAgent)
    defer agent.Release()
    var cyc := try halo.OldCycle.New(a, henv.pool, TestAgent, s.old.SweepEpoch(), 1024)
    defer cyc.Release()
    var r1 := try realm.Realm.New(a, &ss, none, 1, 0, TestAgent, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), TestSecret)
    defer r1.Release()
    names := try InternNames(mut *s, henv.atoms)
    var vs := try stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes)
    defer vs.Release()
    (table, cap) := try trusted.CodeTable.NewWithVerifyCap(1024, 1024)
    var ct := table
    defer ct.ReleaseWithVerifyCap(cap)
    if !StartAgentLimits(mut *s.agent_cx, henv.pk, &vs) {
        fail vm.Unsupported
    }
    fns := TestNatives
    natives := try RegisterNatives(mut ct, &fns)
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
    var jobs := JobQueue.New(a)
    var env := Env(
        s: mut *s,
        pk: henv.pk,
        cycle: mut cyc,
        ss: &ss,
        agent: some(&agent),
        atoms: henv.atoms,
        realm: mut r1,
        names: names,
        call: StubCall,
        vs: mut vs,
        code: mut ct,
        ray: some(ScriptTestRayEntry),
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
        random_state: RandomState.Default(),
        global_object: word.Undefined,
        root_scope: none,
        interrupt_hooks: trusted.NoInterruptHooks,
        host_event_loop: none,
        module_hooks: none,
    )
    ck.That(try InstallTestIntrinsics(mut env))
    code := ScriptCode(cap: &cap, store: &ss_store)

    // 1. Cluster hash_key uses env.s.secret (HashDoS protection) and experimental_structs propagates.
    po0 := ScriptParseOptions(&env)
    hk_got := hash.Sip13WithHashKey(b"hashdos_probe", po0.hash_key)
    hk_want := hash.Sip13WithHashKey(b"hashdos_probe", TestSecret.AsHashKey())
    hk_zero := hash.Sip13WithHashKey(b"hashdos_probe", HashKey.Of(0, 0))
    ck.That(hk_got == hk_want && hk_got != hk_zero && !po0.experimental_structs)
    env.jobs.SetExperimentalStructs(true)
    po1 := ScriptParseOptions(&env)
    ck.That(po1.experimental_structs)

    // 2. Classic script with global_object unset falls back cleanly to word.Undefined.
    r_undef := ScriptEvaluation(mut env, &code, a, "a.js", "var x = 1; x;") else {
        ck.That(false)
        return
    }
    ck.That(word.IsObject(r_undef) && r_undef == env.global_object)

    // 3. When Env.global_object is installed, classic scripts (.js/.ts/.tsx/.cts) receive it as `this`,
    //    while ES modules (.mts/.mjs) still receive `word.Undefined` per ECMA-262 16.2.1.6.4.
    gobj := word.EncodeObjectUnchecked(try NewObj(mut env))
    env.global_object = gobj
    r_ts := ScriptEvaluation(mut env, &code, a, "calc.ts", "const add = (a: number, b: number): number => a + b; add(1, 2);") else {
        ck.That(false)
        return
    }
    ck.That(r_ts == gobj)

    r_tsx := ScriptEvaluation(mut env, &code, a, "view.tsx", "function h(t: any, p: any, c: any) { return c; } const el = <div>hi</div>;") else {
        ck.That(false)
        return
    }
    ck.That(r_tsx == gobj)

    r_struct := ScriptEvaluation(mut env, &code, a, "s.cts", "shared struct P { x = 1; y = 2; } new P(1, 2);") else {
        ck.That(false)
        return
    }
    ck.That(r_struct == gobj)

    r_mts := ScriptEvaluation(mut env, &code, a, "mod.mts", "export const answer: number = 42; export function getMeta() { return import.meta; }") else {
        ck.That(false)
        return
    }
    ck.That(r_mts == word.Undefined)

    // 4. Bytecode cache hook (`MemoryBytecodeCache`): miss -> store -> verified hit -> corrupt fallback!
    var bcache := MemoryBytecodeCache.New(a)
    bid := DefaultCacheBuildId()
    src := "function* gen(n: number) { const a = yield n; return yield* [a, 2]; } gen(1);"

    // First call: cache miss -> compile, verify, store portable "LUMA" entry.
    c1 := ScriptEvaluationWithCache(mut env, &code, a, "gen.ts", src, mut bcache, &bid) else {
        ck.That(false)
        return
    }
    ck.That(c1 == gobj && bcache.misses == 1 && bcache.hits == 0 && bcache.stores == 1 && bcache.corruptions == 0)

    // Second call: cache hit -> load with atom remapping + VerifyAndPublish -> instant execute!
    c2 := ScriptEvaluationWithCache(mut env, &code, a, "gen.ts", src, mut bcache, &bid) else {
        ck.That(false)
        return
    }
    ck.That(c2 == gobj && bcache.misses == 1 && bcache.hits == 1 && bcache.stores == 1 && bcache.corruptions == 0)

    // Corrupt cached bytes: triggers OnCorrupt, falls back transparently to source compilation, and re-caches!
    bcache.blob.ItemsMut()[0] ^= 0xFF
    c3 := ScriptEvaluationWithCache(mut env, &code, a, "gen.ts", src, mut bcache, &bid) else {
        ck.That(false)
        return
    }
    ck.That(c3 == gobj && bcache.hits == 2 && bcache.corruptions == 1 && bcache.stores == 2)

    // Subsequent call hits the freshly repaired cache entry cleanly.
    c4 := ScriptEvaluationWithCache(mut env, &code, a, "gen.ts", src, mut bcache, &bid) else {
        ck.That(false)
        return
    }
    ck.That(c4 == gobj && bcache.hits == 3 && bcache.corruptions == 1 && bcache.stores == 2)

    // 5. HostBytecodeCache (zero-Io disk hook adapter) reads a pre-sealed entry via function pointer hook.
    sk := SourceKindForName("gen.ts")
    k_gen := cache.KeyOf(src.AsBytes(), sk.kind, sk.goal, &po1, &prism.VxNoTypeDeps, &bid)
    sealed_copy := try bcache.Get(a, &k_gen)
    ck.That(sealed_copy.IsSome())
    if sb := sealed_copy {
        var hstore := TestHostDiskStore(has: true, key: k_gen, bytes: sb)
        var hcache := HostBytecodeCache(hooks: DiskCacheHooks(
            host: some(dyn.SharedRef.Of(&hstore)),
            ctx: 0,
            get: some(HostDiskGet),
            put: none,
            on_corrupt: none,
        ))
        c5 := ScriptEvaluationWithCache(mut env, &code, a, "gen.ts", src, mut hcache, &bid) else {
            ck.That(false)
            return
        }
        ck.That(c5 == gobj)
    }
}
