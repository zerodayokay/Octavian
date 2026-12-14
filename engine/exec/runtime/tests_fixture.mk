// Why: runtime unit tests need an isolated Env, test realms, minimal intrinsic objects,
// and a non-panicking stub call seam without importing higher engine layers.
// What: internal test helpers WithEnv, StubCall, EnvOnHeap, InstallTestIntrinsics,
// PlainRoot, NewPlain, NewObj, Atom, Str, and Key.
// How: wraps string.RunOnHeap with a ShapeSpace, AgentShapes, JobQueue, and plain
// intrinsic roots while recording assertions via string.Checks.

import oct_base.hash
import oct_heap.cx
import oct_heap.halo
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.bigint
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.exotic
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_platform.vm

/// The tests' cluster secret (HS1).
const TestSecret: hash.Secret = hash.Secret(k0: 0x5254_4D45_5F50_524F, k1: 0x5053_5F4C_3136_3420)

/// The tests' agent id (S12: never 0).
const TestAgent: u32 = 1

/// What a test body gets besides the environment: the arena the environment lives in (for lists and a second
/// realm), and the agent's identity-hash generator a new symbol draws from (HS3).
view struct Fixture {
    a: &Arena
    hasher: &cell.AgentHashGen
}

/// A test body: the environment, the fixture, and the checks it records.
type EnvBody = fn(env: mut Env, fx: &Fixture, ck: mut string.Checks): void

/// What RunOnHeap carries to the body: the test's body and its checks.
struct Run {
    body: EnvBody
    ck: string.Checks
}

/// Runs `body` over a fresh environment whose current realm is realm 1 (subspace 0), its test intrinsics installed
/// (InstallTestIntrinsics). True when the body recorded checks and every one held.
WithEnv(sys: &System, body: EnvBody): string.HeapError!bool {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var no_input: [1]u8 = [0]
    var run := Run(body: body, ck: string.Checks.New())
    try string.RunOnHeap(&a, no_input[0..0], TestSecret, EnvOnHeap, mut run)
    return run.ck.AllHeld()
}

/// The stub callee of the call seam: a "function" is a boxed int32 naming what it does.
/// 1: return `this`. 2: throw (a TypeError placeholder is pending). 3: a setter that records its argument in
/// `cx.pending` (a test reads it back and clears it) and returns undefined. 4: a getter that reads property `x` of
/// `this` through the environment (a re-entrant call). Anything else returns undefined.
StubCall(env: mut Env, f: word.Value, this: word.Value, args: []word.Value): word.Value {
    if f == word.BoxInt32(1) {
        return this
    }
    if f == word.BoxInt32(2) {
        env.s.agent_cx.pending = PlaceholderError(ErrorKind.TypeError)
        return word.Exc
    }
    if f == word.BoxInt32(3) && args.Len() == 1 {
        env.s.agent_cx.pending = args[0]
    }
    if f == word.BoxInt32(4) {
        x := Atom(env, "x") else {
            return word.Exc
        }
        return GenericGetNamed(env, this, x)
    }
    return word.Undefined
}

/// RunOnHeap's body: the shape space, the agent's shapes, the old space and realm 1 around the test's body.
EnvOnHeap(input: []u8, a: &Arena, s: mut string.StrHeap, henv: &string.HeapEnv, run: mut Run): string.HeapError!void {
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
    s.agent_cx.agent_id = TestAgent
    state := s.state
    var agent := try shape.AgentShapes.New(&talloc, state, TestAgent)
    defer agent.Release()
    // The agent's old-space cycle beside its one old allocator (H5's NurseryParts); a small worklist, no cycle runs.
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
    // The test Lumen function follows the natives: TestRayIndex (tests_calls.mk).
    test_fn := PublishTestFn(mut ct, &cap, &ss_store, a) else { 0 }
    run.ck.That(test_fn == TestRayIndex)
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
        ray: some(TestRayEntry),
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
    run.ck.That(try InstallTestIntrinsics(mut env))
    fx := Fixture(a: a, hasher: henv.hasher)
    run.body(mut env, &fx, mut run.ck)
}

/// Makes the intrinsics the tests use as plain objects of the current realm: %Object.prototype% (prototype null),
/// and %String.prototype%, %Number.prototype% and the four %NativeError.prototype%s over it, each with no properties
/// (the full intrinsic installer sits above this layer). True when all were made.
InstallTestIntrinsics(env: mut Env): string.HeapError!bool {
    op := try NewPlain(env, realm.ProtoNull)
    if !env.realm.SetIntrinsic(realm.IntrinsicId.ObjectProto, word.EncodeObjectUnchecked(op)) {
        return false
    }
    for id in [realm.IntrinsicId.StringProto, realm.IntrinsicId.NumberProto, realm.IntrinsicId.BooleanProto, realm.IntrinsicId.SymbolProto, realm.IntrinsicId.BigIntProto, realm.IntrinsicId.TypeErrorProto, realm.IntrinsicId.RangeErrorProto, realm.IntrinsicId.ReferenceErrorProto, realm.IntrinsicId.SyntaxErrorProto, realm.IntrinsicId.UriErrorProto, realm.IntrinsicId.EvalErrorProto] {
        o := try NewPlain(env, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto))
        if !env.realm.SetIntrinsic(id, word.EncodeObjectUnchecked(o)) {
            return false
        }
    }
    return true
}

/// The ordinary root shape with prototype word `proto` (S3: an intrinsic number, an object, or null) and 4 inline
/// slots in the current realm's subspace; agent-local when the prototype is an object (S12).
PlainRoot(env: mut Env, proto: u64): string.HeapError!u32 {
    if realm.IsObjectProto(proto) {
        return try env.ss.GetOrCreateRootShape(env.agent, shape.MakeRootShapeKey(cell.InstanceOrdinary, proto, 4, 0, env.realm.Subspace(), TestAgent))
    }
    return try env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, proto, 4, 0, env.realm.Subspace(), 0))
}

/// A new ordinary object with prototype word `proto` and no properties (OrdinaryObjectCreate's object side).
NewPlain(env: mut Env, proto: u64): string.HeapError!u32 {
    sid := try PlainRoot(env, proto)
    rec := env.ss.GetShape(sid)
    var h := HeapOf(mut *env.s)
    o := try closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, &closure.NoSlots)
    return o.idx
}

/// A new ordinary object whose prototype is %Object.prototype%.
NewObj(env: mut Env): string.HeapError!u32 {
    return try NewPlain(env, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto))
}

/// The atom of `b`.
Atom(env: mut Env, b: str): string.StrError!u32 {
    return try env.s.InternBytes(env.atoms, b.AsBytes())
}

/// A String of `b`.
Str(env: mut Env, b: str): string.StrError!word.Value {
    return word.EncodeStringUnchecked(try env.s.NewFlat(b.AsBytes()))
}

/// The key of the atom of `b` (PR1: an index for an array-index string).
Key(env: mut Env, b: str): string.StrError!prop.PropertyKey {
    atom := try Atom(env, b)
    return prop.AtomPropertyKey(env.s.Cells(), atom)
}

/// True when `w` is a String holding exactly `b`.
IsStr(env: mut Env, w: word.Value, b: str): bool {
    if !word.IsString(w) {
        return false
    }
    want := Str(env, b) else {
        return false
    }
    return SameValue(mut *env.s, w, want) else { false }
}

/// The word of a named key, 0 for an index.
KeyWord(key: prop.PropertyKey): word.Value {
    return match key {
        .Named(k) { k.word }
        .Index(i: _) { word.Value(0) }
    }
}

/// True when the pending exception is an object whose `message` is a String holding `want`.
PendingMessageIs(env: mut Env, want: str): bool {
    e := env.s.agent_cx.pending
    if !word.IsObject(e) {
        return false
    }
    key := prop.AtomPropertyKey(env.s.Cells(), env.names.message)
    return IsStr(env, GetProperty(env, word.RefIndex(e), key, e), want)
}
