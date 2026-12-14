// Why: Provides an isolated `runtime.Env` test fixture with RegExp and error intrinsics wired for builtin unit and GC tests.
// What: Test fixture helpers (`WithEnv`, `WithNurseryEnv`, `EnvOnHeap`, `InstallTestIntrinsics`, and mock native callbacks).
// How: Builds a single-agent heap with `%RegExp%`, `%RegExp.prototype%`, `%Array.prototype%`, and error prototypes so tests exercise real frame rooting and moving-GC evacuation.

import builtins.object
import oct_base.hash
import oct_heap.cage
import oct_heap.cx
import oct_heap.halo
import oct_heap.stack
import oct_heap.trusted
import oct_heap.verify
import oct_heap.walk
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.exotic
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_object.value
import oct_platform.vm
import runtime

const TestSecret: hash.Secret = hash.Secret(k0: 0x5245_4745_5850_4234, k1: 0x4C55_584A_5331_3233)
const TestAgent: u32 = 1

/// Native indices registered in `TestNatives`.
const NCtor: u32 = 0
const NExec: u32 = 1
const NTest: u32 = 2
const NToString: u32 = 3
const NCompile: u32 = 4
const NSource: u32 = 5
const NFlags: u32 = 6
const NGlobal: u32 = 7
const NIgnoreCase: u32 = 8
const NMultiline: u32 = 9
const NDotAll: u32 = 10
const NUnicode: u32 = 11
const NUnicodeSets: u32 = 12
const NSticky: u32 = 13
const NHasIndices: u32 = 14
const NSpecies: u32 = 15
const NObjectToString: u32 = 16
const NMoverGetter: u32 = 17
const NCustomExec: u32 = 18
const NBadExec: u32 = 19
const NThrowGetter: u32 = 20
const NLimitExec: u32 = 21
const NSafepointGetter: u32 = 22
const NEscape: u32 = 23
const NSymMatch: u32 = 24
const NSymMatchAll: u32 = 25
const NReIterNext: u32 = 26
const NSymReplace: u32 = 27
const NSymSearch: u32 = 28
const NSymSplit: u32 = 29
const NStrReplace: u32 = 30
const NStrReplaceAll: u32 = 31
const NStrSplit: u32 = 32

/// Helper native: moves `callee.from` -> `callee.to` across all roots (`runtime.RewriteRoots`) and returns `callee.ret`.
TestMoverGetter(env: mut runtime.Env, fp: u64): word.Value {
    from_atom := env.s.InternBytes(env.atoms, "from".AsBytes()) else { return runtime.InternalIn(env) }
    to_atom := env.s.InternBytes(env.atoms, "to".AsBytes()) else { return runtime.InternalIn(env) }
    ret_atom := env.s.InternBytes(env.atoms, "ret".AsBytes()) else { return runtime.InternalIn(env) }
    moved_atom := env.s.InternBytes(env.atoms, "moved".AsBytes()) else { return runtime.InternalIn(env) }
    from := runtime.GenericGetNamed(env, runtime.CalleeArg(&*env, fp), from_atom)
    to := runtime.GenericGetNamed(env, runtime.CalleeArg(&*env, fp), to_atom)
    if !word.IsUndefined(from) {
        n := runtime.RewriteRoots(env, from, to)
        _ = runtime.GenericDefineNamed(env, runtime.CalleeArg(&*env, fp), moved_atom, word.BoxInt32(Trunc[i32](n)))
        _ = runtime.GenericDefineNamed(env, runtime.CalleeArg(&*env, fp), from_atom, word.Undefined)
    }
    return runtime.GenericGetNamed(env, runtime.CalleeArg(&*env, fp), ret_atom)
}

/// Helper native: custom `exec` override that returns `callee.custom_ret` and sets `callee.called = true`.
TestCustomExec(env: mut runtime.Env, fp: u64): word.Value {
    called_atom := env.s.InternBytes(env.atoms, "called".AsBytes()) else { return runtime.InternalIn(env) }
    ret_atom := env.s.InternBytes(env.atoms, "custom_ret".AsBytes()) else { return runtime.InternalIn(env) }
    _ = runtime.GenericDefineNamed(env, runtime.CalleeArg(&*env, fp), called_atom, word.True)
    return runtime.GenericGetNamed(env, runtime.CalleeArg(&*env, fp), ret_atom)
}

/// Helper native: custom `exec` override returning primitive `42` (triggers TypeError in `RegExp.prototype.test`).
TestBadExec(env: mut runtime.Env, fp: u64): word.Value {
    _ = env
    _ = fp
    return word.BoxInt32(42)
}

/// Helper native: getter that throws TypeError("getter boom").
TestThrowGetter(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "getter boom")
}

/// Helper native: wraps `RegExpBuiltinExecWithLimit(this, arg0, 50)` for step-limit tests.
TestLimitExec(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 1, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    s := runtime.ToString(env, runtime.Arg(&*env, fp, 0))
    if word.IsSentinel(s) {
        return s
    }
    t.Store(mut *env.vs, 1, s)
    return RegExpBuiltinExecWithLimit(env, t.Load(&*env.vs, 0), t.Load(&*env.vs, 1), 50)
}

/// Helper native: forces a real nursery collection safepoint and returns `callee.ret`.
TestSafepointGetter(env: mut runtime.Env, fp: u64): word.Value {
    ret_atom := env.s.InternBytes(env.atoms, "ret".AsBytes()) else { return runtime.InternalIn(env) }
    env.s.agent_cx.collect_due = 1
    runtime.Safepoint(env)
    return runtime.GenericGetNamed(env, runtime.CalleeArg(&*env, fp), ret_atom)
}

const TestNatives: [33]runtime.NativeFn = [
    RegExpConstructor,
    RegExpProtoExec,
    RegExpProtoTest,
    RegExpProtoToString,
    RegExpProtoCompile,
    RegExpProtoSource,
    RegExpProtoFlags,
    RegExpProtoGlobal,
    RegExpProtoIgnoreCase,
    RegExpProtoMultiline,
    RegExpProtoDotAll,
    RegExpProtoUnicode,
    RegExpProtoUnicodeSets,
    RegExpProtoSticky,
    RegExpProtoHasIndices,
    RegExpSpecies,
    object.ObjectToStringNative,
    TestMoverGetter,
    TestCustomExec,
    TestBadExec,
    TestThrowGetter,
    TestLimitExec,
    TestSafepointGetter,
    RegExpEscape,
    RegExpProtoSymbolMatch,
    RegExpProtoSymbolMatchAll,
    RegExpStringIteratorNext,
    RegExpProtoSymbolReplace,
    RegExpProtoSymbolSearch,
    RegExpProtoSymbolSplit,
    StringProtoReplace,
    StringProtoReplaceAll,
    StringProtoSplit,
]

/// A test body receiving the environment, scratch arena, and check accumulator.
type EnvBody = fn(env: mut runtime.Env, a: &Arena, ck: mut string.Checks): void

struct EnvRun {
    body: EnvBody
    ck: string.Checks
    attach_nursery: bool
}

/// Runs `body` in a fresh environment with `%RegExp%` and `%RegExp.prototype%` installed.
WithEnv(sys: &System, body: EnvBody): string.HeapError!bool {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var no_input: [1]u8 = [0]
    var run := EnvRun(body: body, ck: string.Checks.New(), attach_nursery: false)
    try string.RunOnHeap(&a, no_input[0..0], TestSecret, EnvOnHeap, mut run)
    return run.ck.AllHeld()
}

/// Runs `body` with the moving nursery attached (`nursery.Attach`), enabling real nursery evacuation safepoints.
WithNurseryEnv(sys: &System, body: EnvBody): string.HeapError!bool {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var no_input: [1]u8 = [0]
    var run := EnvRun(body: body, ck: string.Checks.New(), attach_nursery: true)
    try string.RunOnHeap(&a, no_input[0..0], TestSecret, EnvOnHeap, mut run)
    return run.ck.AllHeld()
}

EnvOnHeap(input: []u8, a: &Arena, s: mut string.StrHeap, henv: &string.HeapEnv, run: mut EnvRun): string.HeapError!void {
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
    var agent := try shape.AgentShapes.New(&talloc, s.state, TestAgent)
    defer agent.Release()
    var cyc := try halo.OldCycle.New(a, henv.pool, TestAgent, s.old.SweepEpoch(), 1024)
    defer cyc.Release()
    var r1 := try realm.Realm.New(a, &ss, some(&agent), 1, 0, TestAgent, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), TestSecret)
    defer r1.Release()
    names := try runtime.InternNames(mut *s, henv.atoms)
    var vs := try stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes)
    defer vs.Release()
    var ct := try trusted.CodeTable.New(1024, 1024)
    defer ct.Release()
    if !runtime.StartAgentLimits(mut *s.agent_cx, henv.pk, &vs) {
        fail vm.Unsupported
    }
    fns := TestNatives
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
    try InstallTestIntrinsics(mut env)
    if run.attach_nursery {
        env.realm.SealIntrinsics()
        env.s.nursery.Attach(env.s.c, mut *env.s.agent_cx)
    }
    run.body(mut env, a, mut run.ck)
}

InstallTestIntrinsics(env: mut runtime.Env): vm.Error!void {
    // Install ObjectProto, ArrayProto, FunctionProto, SyntaxErrorProto, TypeErrorProto, RegExpProto, RegExp.
    obj_proto := try MakeOrd(env, realm.ProtoNull)
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.ObjectProto, obj_proto)
    fn_proto := try MakeOrd(env, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.FunctionProto, fn_proto)
    arr_proto := try MakeOrd(env, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.ArrayProto, arr_proto)
    syn_proto := try MakeOrd(env, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.SyntaxErrorProto, syn_proto)
    type_proto := try MakeOrd(env, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.TypeErrorProto, type_proto)
    range_proto := try MakeOrd(env, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.RangeErrorProto, range_proto)
    re_proto := try MakeOrd(env, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.RegExpProto, re_proto)
    re_iter_proto := try MakeOrd(env, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.RegExpStringIteratorProto, re_iter_proto)

    re_ctor_atom := env.s.InternBytes(env.atoms, "RegExp".AsBytes()) else { fail OutOfMemory }
    re_ctor := try runtime.NewBuiltinFunction(env, env.natives.Index(NCtor), re_ctor_atom, 2, true)
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.RegExp, re_ctor)

    // Wire RegExp.prototype <-> RegExp.
    proto_desc := runtime.PropertyDescriptor(present: runtime.DescValue, attrs: 0, value: re_proto, get: word.Undefined, set: word.Undefined)
    _ = runtime.DefineOwnProperty(env, word.RefIndex(re_ctor), prop.AtomPropertyKey(env.s.Cells(), env.names.prototype), &proto_desc)
    ctor_desc := runtime.PropertyDescriptor(present: runtime.DescValue | runtime.DescWritable | runtime.DescConfigurable, attrs: shape.AttrWritable | shape.AttrConfigurable, value: re_ctor, get: word.Undefined, set: word.Undefined)
    _ = runtime.DefineOwnProperty(env, word.RefIndex(re_proto), prop.AtomPropertyKey(env.s.Cells(), env.names.constructor), &ctor_desc)

    // Wire RegExp.prototype methods: exec, test, toString, compile.
    try InstallMethod(env, re_proto, "exec", NExec, 1)
    try InstallMethod(env, re_proto, "test", NTest, 1)
    try InstallMethod(env, re_proto, "toString", NToString, 0)
    try InstallMethod(env, re_proto, "compile", NCompile, 2)

    // Wire RegExp.prototype getters.
    try InstallGetter(env, re_proto, "source", NSource)
    try InstallGetter(env, re_proto, "flags", NFlags)
    try InstallGetter(env, re_proto, "global", NGlobal)
    try InstallGetter(env, re_proto, "ignoreCase", NIgnoreCase)
    try InstallGetter(env, re_proto, "multiline", NMultiline)
    try InstallGetter(env, re_proto, "dotAll", NDotAll)
    try InstallGetter(env, re_proto, "unicode", NUnicode)
    try InstallGetter(env, re_proto, "unicodeSets", NUnicodeSets)
    try InstallGetter(env, re_proto, "sticky", NSticky)
    try InstallGetter(env, re_proto, "hasIndices", NHasIndices)
}

MakeOrd(env: mut runtime.Env, proto_key: u64): vm.Error!word.Value {
    root := try env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, proto_key, 24, 0, env.realm.Subspace(), 0))
    rec := env.ss.GetShape(root)
    var h := runtime.HeapOf(mut *env.s)
    o := try closure.NewObjectCell(mut h, root, &rec, elements.KindPackedInt32, &closure.NoSlots)
    return word.EncodeObjectUnchecked(o.idx)
}

InstallMethod(env: mut runtime.Env, holder: word.Value, name: str, native_i: u32, length: u32): vm.Error!void {
    atom := env.s.InternBytes(env.atoms, name.AsBytes()) else { fail OutOfMemory }
    fn_obj := try runtime.NewBuiltinFunction(env, env.natives.Index(native_i), atom, length, false)
    d := runtime.DataDescriptor(fn_obj, shape.AttrWritable | shape.AttrConfigurable)
    _ = runtime.DefineOwnProperty(env, word.RefIndex(holder), prop.AtomPropertyKey(env.s.Cells(), atom), &d)
}

InstallGetter(env: mut runtime.Env, holder: word.Value, name: str, native_i: u32): vm.Error!void {
    atom := env.s.InternBytes(env.atoms, name.AsBytes()) else { fail OutOfMemory }
    fn_obj := try runtime.NewBuiltinFunction(env, env.natives.Index(native_i), atom, 0, false)
    d := runtime.PropertyDescriptor(present: runtime.DescGet | runtime.DescConfigurable, attrs: shape.AttrConfigurable, value: word.Undefined, get: fn_obj, set: word.Undefined)
    _ = runtime.DefineOwnProperty(env, word.RefIndex(holder), prop.AtomPropertyKey(env.s.Cells(), atom), &d)
}

/// Creates a builtin function object for `TestNatives[i]`.
NativeObject(env: mut runtime.Env, i: u32, ctor: bool): ?word.Value {
    t := if ctor { cell.InstanceFunction } else { cell.InstanceMethodFunction }
    key := shape.MakeRootShapeKey(t, realm.EncodeIntrinsicProto(realm.IntrinsicId.FunctionProto), 4, Trunc[u8](closure.FunctionInternalWords(0)), env.realm.Subspace(), 0)
    sid := env.ss.GetOrCreateRootShape(none, key) else {
        return none
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    f := closure.NewFunction(mut h, sid, &rec, env.natives.Index(i), word.Undefined, &closure.NoSlots) else {
        return none
    }
    return word.EncodeObject(f)
}

/// Calls `TestNatives[i]` through `runtime.Call`.
CallNative(env: mut runtime.Env, i: u32, this: word.Value, args: []word.Value): word.Value {
    f := NativeObject(env, i, false) else {
        return word.Exc
    }
    return runtime.Call(env, f, this, args)
}

/// Calls `%RegExp%` as a constructor (`new RegExp(...args)`).
NewRegExp(env: mut runtime.Env, args: []word.Value): word.Value {
    ctor := env.realm.GetIntrinsic(realm.IntrinsicId.RegExp)
    return runtime.Construct(env, ctor, args, ctor)
}

/// Calls `%RegExp%` as a function (`RegExp(...args)`).
CallRegExp(env: mut runtime.Env, args: []word.Value): word.Value {
    ctor := env.realm.GetIntrinsic(realm.IntrinsicId.RegExp)
    return runtime.Call(env, ctor, word.Undefined, args)
}

/// Calls `Construct(ctor, args, new_target)` with custom `new_target`.
ConstructRegExpAs(env: mut runtime.Env, args: []word.Value, new_target: word.Value): word.Value {
    ctor := env.realm.GetIntrinsic(realm.IntrinsicId.RegExp)
    return runtime.Construct(env, ctor, args, new_target)
}

/// Allocates a flat String word from `s`.
Str(env: mut runtime.Env, s: str): word.Value {
    idx := env.s.NewFlat(s.AsBytes()) else {
        return word.Undefined
    }
    return word.EncodeStringUnchecked(idx)
}

/// Allocates a flat String word from raw WTF-8 bytes `b`.
BytesStr(env: mut runtime.Env, b: []u8): word.Value {
    idx := env.s.NewFlat(b) else {
        return word.Undefined
    }
    return word.EncodeStringUnchecked(idx)
}

/// True when `w` is a String whose bytes equal `want`.
StrIs(env: mut runtime.Env, w: word.Value, want: str): bool {
    return BytesStrIs(env, w, want.AsBytes())
}

/// True when `w` is a String whose WTF-8 bytes equal `want`.
BytesStrIs(env: mut runtime.Env, w: word.Value, want: []u8): bool {
    if !word.IsString(w) {
        return false
    }
    r := env.s.Flattened(word.RefIndex(w)) else {
        return false
    }
    cl := env.s.Cells()
    span := cl.SpanIn(r) else {
        return false
    }
    b := cl.SpanBytes(span) else {
        return false
    }
    if b.Len() != want.Len() {
        return false
    }
    for i in 0..b.Len() {
        if b[i] != want[i] {
            return false
        }
    }
    return true
}

/// Reads named property `name` from object `obj`.
GetProp(env: mut runtime.Env, obj: word.Value, name: str): word.Value {
    atom := env.s.InternBytes(env.atoms, name.AsBytes()) else {
        return word.Exc
    }
    return runtime.GenericGetNamed(env, obj, atom)
}

/// Sets named property `name` on object `obj` via `[[Set]]`.
SetProp(env: mut runtime.Env, obj: word.Value, name: str, v: word.Value): bool {
    atom := env.s.InternBytes(env.atoms, name.AsBytes()) else {
        return false
    }
    return !word.IsSentinel(runtime.GenericSetNamed(env, obj, atom, v, true))
}

/// Defines named data property `name` on object `obj`.
DefineProp(env: mut runtime.Env, obj: word.Value, name: str, v: word.Value): bool {
    atom := env.s.InternBytes(env.atoms, name.AsBytes()) else {
        return false
    }
    return !word.IsSentinel(runtime.GenericDefineNamed(env, obj, atom, v))
}

/// Reads integer element `i` from object `arr`.
GetElem(env: mut runtime.Env, arr: word.Value, i: u32): word.Value {
    return runtime.GenericGetKeyed(env, arr, word.BoxInt32(Cast[i32](i)))
}

/// Creates a plain ordinary object.
NewPlainObj(env: mut runtime.Env): word.Value {
    return runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
}

/// Clones `source` cell into the attached nursery so real moving evacuation moves it.
YoungClone(env: mut runtime.Env, source: word.Value): ?word.Value {
    s := mut *env.s
    src := word.RefIndex(source)
    sid := s.bt.CellLoadShapeId(s.c, src, cage.ObjectHeaderBytes)
    rec := env.ss.GetShape(sid)
    bytes := cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))
    kind := s.bt.CellLoadAux8(s.c, src, bytes)
    idx := s.nursery.AllocCell(s.c, s.tbl, s.pool, mut *s.bt, mut *s.chunks, mut *s.agent_cx, bytes, sid, kind, 0, none) else {
        return none
    }
    body := s.bt.CellBytes(s.c, src, bytes, 8, bytes -% 8) else {
        return none
    }
    if !s.bt.CellWriteBytes(s.c, idx, bytes, 8, body) {
        return none
    }
    return some(word.EncodeObjectUnchecked(idx))
}

/// True when the heap and remembered set walk cleanly (heap verification).
HeapClean(env: &runtime.Env, a: &Arena): bool {
    v := walk.HeapView(c: env.s.c, bt: &*env.s.bt, shapes: env.ss.Table(), types: env.types, open_top: env.s.nursery.OpenTop(&*env.s.agent_cx), open_block: env.s.nursery.OpenBlock())
    hooks := cx.NoVerifyHooks
    heap := walk.Walk(a, &v, &hooks) else { return false }
    rem := verify.CheckRemembered(a, env.s.c, &*env.s.bt, halo.Layouts(shapes: env.ss.Table(), types: env.types), &*env.s.bctx) else { return false }
    return heap.Ok() && rem.Ok()
}

/// True when `w == word.Exc` and pending error's prototype matches `proto_id`.
ThrewOf(env: mut runtime.Env, w: word.Value, proto_id: realm.IntrinsicId): bool {
    if w != word.Exc {
        return false
    }
    pending := env.s.agent_cx.pending
    env.s.agent_cx.pending = word.Undefined
    if !word.IsObject(pending) {
        return false
    }
    p := runtime.GetPrototypeOf(env, word.RefIndex(pending))
    return p == env.realm.GetIntrinsic(proto_id)
}

/// True when `w` is an integral Number equal to `want`.
NumIs(w: word.Value, want: i32): bool {
    return word.IsNumber(w) && value.NumberValue(w) == f64(want)
}

const NoArgs: [0]word.Value = []
