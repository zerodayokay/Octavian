import oct_base.hash
import oct_heap.cx
import oct_heap.halo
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
import runtime
import builtins.array

// The JSON builtins' test fixture, as `builtins/array`'s (an environment whose call seam is `runtime.Call`, the
// family's natives and the test callbacks below registered, the intrinsics the builtins read made as plain objects).

/// The tests' cluster secret (HS1).
const TestSecret: hash.Secret = hash.Secret(k0: 0x4152_5241_595F_5445, k1: 0x5354_5F4C_3137_3220)

/// The tests' agent id (S12: never 0).
const TestAgent: u32 = 1

/// A test body.
type Body = fn(env: mut runtime.Env, ck: mut string.Checks): void

/// A body that reads an input's bytes (the fuzz target's, tests_fuzz.mk).
type InputBody = fn(env: mut runtime.Env, input: []u8, ck: mut string.Checks): void

/// What RunOnHeap carries to the body: exactly one of `body` and `input_body`.
struct TestRun {
    body: ?Body
    input_body: ?InputBody
    ck: string.Checks
}

/// Runs `body` over a fresh environment (realm 1, the fixture's intrinsics installed): true when it recorded checks
/// and every one held.
WithEnv(sys: &System, body: Body): string.HeapError!bool {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var no_input: [1]u8 = [0]
    return try RunEnv(&a, no_input[0..0], TestRun(body: some(body), input_body: none, ck: string.Checks.New()))
}

/// Runs `body` with `input` over a fresh environment whose lists live in `a`: true when it recorded checks and every
/// one held.
WithInputEnv(a: &Arena, input: []u8, body: InputBody): string.HeapError!bool {
    return try RunEnv(a, input, TestRun(body: none, input_body: some(body), ck: string.Checks.New()))
}

/// RunOnHeap over EnvOnHeap with `run`: true when its body recorded checks and every one held.
RunEnv(a: &Arena, input: []u8, run: TestRun): string.HeapError!bool {
    var r := run
    try string.RunOnHeap(a, input, TestSecret, EnvOnHeap, mut r)
    return r.ck.AllHeld()
}

// The test callbacks, registered after the family's natives (Callback gives their function objects).

/// Callback 0: a reviver that returns `context.source` when the context has one, else the value.
CbSource(env: mut runtime.Env, fp: u64): word.Value {
    context := runtime.Arg(&*env, fp, 2)
    atom := array.Atom(env, "source") else {
        return word.Exc
    }
    s := runtime.GenericGetNamed(env, context, atom)
    return if word.IsUndefined(s) { runtime.Arg(&*env, fp, 1) } else { s }
}

/// Callback 1: a reviver that drops the value 2 (returns undefined for it), keeping every other value.
CbDrop(env: mut runtime.Env, fp: u64): word.Value {
    v := runtime.Arg(&*env, fp, 1)
    return if v == word.BoxInt32(2) { word.Undefined } else { v }
}

/// Callback 2: a replacer that drops the member keyed "b".
CbReplacer(env: mut runtime.Env, fp: u64): word.Value {
    k := runtime.Arg(&*env, fp, 0)
    if IsText(env, k, "b".AsBytes()) {
        return word.Undefined
    }
    return runtime.Arg(&*env, fp, 1)
}

/// Callback 3: a toJSON method that returns the String "X".
CbToJson(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    return array.AtomString(env, "X")
}

/// The test callbacks, in Callback's order.
const Callbacks: [8]runtime.NativeFn = [CbSource, CbDrop, CbReplacer, CbToJson, CbMove, CbMoveHolder, CbCount, CbMoveChunk]

/// RunOnHeap's body: the shape space, the agent's shapes, the old space, realm 1, the VM stack and the code table with
/// the natives around the test's body.
EnvOnHeap(input: []u8, a: &Arena, s: mut string.StrHeap, henv: &string.HeapEnv, run: mut TestRun): string.HeapError!void {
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
    state := s.state
    var agent := try shape.AgentShapes.New(&talloc, state, TestAgent)
    defer agent.Release()
    // The agent's old-space cycle beside its one old allocator (H5's NurseryParts); a small worklist, no cycle runs.
    var cyc := try halo.OldCycle.New(a, henv.pool, TestAgent, s.old.SweepEpoch(), 1024)
    defer cyc.Release()
    var r1 := try realm.Realm.New(a, &ss, none, 1, 0, TestAgent, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), TestSecret)
    defer r1.Release()
    names := try runtime.InternNames(mut *s, henv.atoms)
    var vs := try stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes)
    defer vs.Release()
    var ct := try trusted.CodeTable.New(1024, 1024)
    defer ct.Release()
    if !runtime.StartAgentLimits(mut *s.agent_cx, henv.pk, &vs) {
        fail vm.Unsupported
    }
    var fns := List[runtime.NativeFn].New(a)
    for n in Natives {
        try fns.Push(n.call)
    }
    for f in Callbacks {
        try fns.Push(f)
    }
    natives := try runtime.RegisterNatives(mut ct, fns.Items())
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
        ray: none,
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
    run.ck.That(try InstallIntrinsics(mut env))
    if b := run.input_body {
        b(mut env, input, mut run.ck)
    }
    if b := run.body {
        b(mut env, mut run.ck)
    }
}

/// Makes the intrinsics the builtins read: %Object.prototype% (prototype null), %Function.prototype%, the error
/// prototypes and %String.prototype% and %Number.prototype% as plain objects over it, and %Array.prototype% as an array
/// over it. True when all were made.
InstallIntrinsics(env: mut runtime.Env): string.HeapError!bool {
    op := try NewPlain(env, realm.ProtoNull)
    if !env.realm.SetIntrinsic(realm.IntrinsicId.ObjectProto, word.EncodeObjectUnchecked(op)) {
        return false
    }
    for id in [realm.IntrinsicId.FunctionProto, realm.IntrinsicId.StringProto, realm.IntrinsicId.NumberProto, realm.IntrinsicId.TypeErrorProto, realm.IntrinsicId.RangeErrorProto, realm.IntrinsicId.ReferenceErrorProto, realm.IntrinsicId.SyntaxErrorProto] {
        o := try NewPlain(env, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto))
        if !env.realm.SetIntrinsic(id, word.EncodeObjectUnchecked(o)) {
            return false
        }
    }
    sid := try env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceArray, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), 0, 1, env.realm.Subspace(), 0))
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    ap := try exotic.ArrayCreate(mut h, sid, &rec, 0)
    if !env.realm.SetIntrinsic(realm.IntrinsicId.ArrayProto, word.EncodeObjectUnchecked(ap)) {
        return false
    }
    return true
}

/// A new ordinary object with prototype word `proto` and 4 inline slots.
NewPlain(env: mut runtime.Env, proto: u64): string.HeapError!u32 {
    var sid: u32 = 0
    if realm.IsObjectProto(proto) {
        sid = try env.ss.GetOrCreateRootShape(env.agent, shape.MakeRootShapeKey(cell.InstanceOrdinary, proto, 4, 0, env.realm.Subspace(), TestAgent))
    } else {
        sid = try env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, proto, 4, 0, env.realm.Subspace(), 0))
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := try closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, &closure.NoSlots)
    return o.idx
}

/// The function object of registered native `i`, a constructor when `ctor`, its prototype %Function.prototype%.
FnObj(env: mut runtime.Env, i: u32, ctor: bool): string.HeapError!word.Value {
    t := if ctor { cell.InstanceFunction } else { cell.InstanceMethodFunction }
    sid := try env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(t, realm.EncodeIntrinsicProto(realm.IntrinsicId.FunctionProto), 0, Trunc[u8](closure.FunctionInternalWords(0)), env.realm.Subspace(), 0))
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    f := try closure.NewFunction(mut h, sid, &rec, env.natives.Index(i), word.Undefined, &closure.NoSlots)
    return word.EncodeObjectUnchecked(f)
}

/// The function object of the family's builtin `name` (natives.mk); undefined when there is none.
Method(env: mut runtime.Env, name: str): word.Value {
    for i in 0..Natives.Len() {
        if Natives[i].name == name {
            return FnObj(env, Trunc[u32](Cast[u64](i)), false) else { word.Undefined }
        }
    }
    return word.Undefined
}

/// The function object of test callback `j` (Callbacks).
Callback(env: mut runtime.Env, j: u32): word.Value {
    return FnObj(env, Trunc[u32](Cast[u64](Natives.Len())) +% j, false) else { word.Undefined }
}

/// Calls the family's builtin `name` with `args` (`this` is undefined: the JSON functions ignore it).
CallJ(env: mut runtime.Env, name: str, args: []word.Value): word.Value {
    f := Method(env, name)
    return runtime.Call(env, f, word.Undefined, args)
}

/// A String of WTF-8 bytes `b`.
T(env: mut runtime.Env, b: str): word.Value {
    return array.NewString(env, b.AsBytes())
}

/// The most bytes a Repeated String holds.
const RepeatedBytes: int = 16384

/// A flat String of WTF-8 bytes `head`, `n` copies of `unit`, then `tail` (an input longer than the parser's window or
/// the builder's chunk, made at the top level, where no native frame roots a builder); a sentinel past
/// RepeatedBytes.
Repeated(env: mut runtime.Env, head: []u8, unit: []u8, n: int, tail: []u8): word.Value {
    var buf: [RepeatedBytes]u8 = [0; RepeatedBytes]
    if head.Len() + n * unit.Len() + tail.Len() > RepeatedBytes {
        return runtime.InternalIn(env)
    }
    var at := 0
    for b in head {
        buf[at] = b
        at += 1
    }
    for _ in 0..n {
        for b in unit {
            buf[at] = b
            at += 1
        }
    }
    for b in tail {
        buf[at] = b
        at += 1
    }
    return array.NewString(env, buf[0..at])
}

/// True when `w` is a String of the same code units as WTF-8 `text`.
IsText(env: mut runtime.Env, w: word.Value, text: []u8): bool {
    if !word.IsString(w) {
        return false
    }
    want := array.NewString(env, text)
    return !word.IsSentinel(want) && runtime.SameValueZero(env, w, want) == word.True
}

/// Property `name` of object `o`.
Prop(env: mut runtime.Env, o: word.Value, name: str): word.Value {
    atom := array.Atom(env, name) else {
        return word.Exc
    }
    return runtime.GenericGetNamed(env, o, atom)
}

/// True when the result is EXC with an Error of `proto` pending; clears it.
Threw(env: mut runtime.Env, r: word.Value, proto: realm.IntrinsicId): bool {
    e := env.s.agent_cx.pending
    env.s.agent_cx.pending = word.Undefined
    if r != word.Exc || !word.IsObject(e) {
        return false
    }
    return runtime.GetPrototypeOf(env, word.RefIndex(e)) == env.realm.GetIntrinsic(proto)
}
