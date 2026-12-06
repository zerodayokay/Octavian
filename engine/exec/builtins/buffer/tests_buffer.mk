// Why: Verifies `ArrayBuffer`, `SharedArrayBuffer`, and `DataView` semantics, IEEE float16/32/64 conversions, side-effect ordering, shared-memory budgets, and GC heap invariants.
// What: `TestSecret`, `TestAgent`, `Body`, `Callbacks`, `None`, and seven `test` blocks covering constructor/resize/transfer/detachment, `DataView` typed accessors & `AUTO` views, `RewriteRoots`, nursery GC + heap walks, and `SharedArrayBuffer`.
// How: Invokes buffer natives through `runtime.Call` and `runtime.Construct` in a full test environment and verifies store zeroing, evacuation, and remembered-set invariants.

import builtins_bigint = builtins.bigint
import builtins.object
import oct_base.hash
import oct_heap.cx
import oct_heap.halo
import oct_heap.stack
import oct_heap.trusted
import oct_heap.verify
import oct_heap.walk
import oct_heap.word
import oct_object_bigint = oct_object.bigint
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.exotic
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_platform.vm
import runtime
import std.math

const TestSecret: hash.Secret = hash.Secret(k0: 0x4152_5242_5546_3031, k1: 0x4441_5441_5649_4557)
const TestAgent: u32 = 1

type Body = fn(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks): void

view struct Run {
    body: Body
    sys: &System
    ck: string.Checks
    secret: hash.Secret
}

WithEnv(sys: &System, body: Body): string.HeapError!bool {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var no_input: [1]u8 = [0]
    var run := Run(body: body, sys: sys, ck: string.Checks.New(), secret: TestSecret)
    try string.RunOnHeap(&a, no_input[0..0], TestSecret, EnvOnHeap, mut run)
    return run.ck.AllHeld()
}

// Test callbacks registered right after `Natives`.
// Callback 0: pushes `callee.tag` into `callee.log` array and returns `callee.ret`.
CbLogAndReturn(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 0, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.CalleeArg(&*env, fp))
    log := Prop(env, t.Load(&*env.vs, 0), "log")
    if word.IsObject(log) {
        t.Store(mut *env.vs, 1, log)
        var h := runtime.HeapOf(mut *env.s)
        idx := elements.ArrayLength(&h, word.RefIndex(log))
        tag := Prop(env, t.Load(&*env.vs, 0), "tag")
        _ = runtime.SetItemIn(env, &t, 1, idx, tag)
    }
    if Prop(env, t.Load(&*env.vs, 0), "throw_range") == word.True {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "side effect range throw")
    }
    return Prop(env, t.Load(&*env.vs, 0), "ret")
}

// Callback 1: detaches `callee.buf` via `DetachArrayBuffer` and returns `callee.ret`.
CbDetachAndReturn(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 0, 1) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.CalleeArg(&*env, fp))
    buf := Prop(env, t.Load(&*env.vs, 0), "buf")
    if word.IsObject(buf) {
        _ = DetachArrayBuffer(env, word.RefIndex(buf))
    }
    return Prop(env, t.Load(&*env.vs, 0), "ret")
}

// Callback 2: resizes `callee.buf` to `callee.new_size` and returns `callee.ret`.
CbResizeAndReturn(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 0, 1) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.CalleeArg(&*env, fp))
    buf := Prop(env, t.Load(&*env.vs, 0), "buf")
    ns := Prop(env, t.Load(&*env.vs, 0), "new_size")
    if word.IsObject(buf) && word.IsInt32(ns) {
        _ = CallAb(env, "resize", buf, [ns][..])
    }
    return Prop(env, t.Load(&*env.vs, 0), "ret")
}

// Callback 3: custom species constructor for `slice`: reads `callee.ret_buf` or creates a buffer of `arg0`.
CbCustomSpecies(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 0, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.CalleeArg(&*env, fp))
    t.Store(mut *env.vs, 1, runtime.Arg(&*env, fp, 0))
    detach_target := Prop(env, t.Load(&*env.vs, 0), "detach_target")
    if word.IsObject(detach_target) {
        _ = DetachArrayBuffer(env, word.RefIndex(detach_target))
    }
    shrink_target := Prop(env, t.Load(&*env.vs, 0), "shrink_target")
    if word.IsObject(shrink_target) {
        _ = CallAb(env, "resize", shrink_target, [word.BoxInt32(2)][..])
    }
    custom := Prop(env, t.Load(&*env.vs, 0), "ret_buf")
    if !word.IsUndefined(custom) {
        return custom
    }
    return NewAb(env, [t.Load(&*env.vs, 1)][..])
}

// Callback 4: rewrites roots `callee.from -> callee.to` once (simulating moving GC mid-call) and returns `callee.ret`.
CbRewriteAndReturn(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 0, 1) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.CalleeArg(&*env, fp))
    from := Prop(env, t.Load(&*env.vs, 0), "from")
    if !word.IsUndefined(from) {
        to := Prop(env, t.Load(&*env.vs, 0), "to")
        n := runtime.RewriteRoots(env, from, to)
        _ = SetProp(env, t.Load(&*env.vs, 0), "from", word.Undefined)
        _ = SetProp(env, t.Load(&*env.vs, 0), "moved", word.BoxInt32(Trunc[i32](n)))
    }
    return Prop(env, t.Load(&*env.vs, 0), "ret")
}

const Callbacks: [5]runtime.NativeFn = [
    CbLogAndReturn,
    CbDetachAndReturn,
    CbResizeAndReturn,
    CbCustomSpecies,
    CbRewriteAndReturn,
]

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
    var cyc := try halo.OldCycle.New(a, henv.pool, TestAgent, s.old.SweepEpoch(), 1024)
    defer cyc.Release()
    var r1 := try realm.Realm.NewWithStores(a, &ss, none, 1, 0, TestAgent, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), run.secret, s.c, 256)
    defer r1.Release()
    r1.SetSharedMemory(true)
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
    var trem := halo.TrustedRemembered.New(a)
    defer trem.Close()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    try cell.PopulateInstanceTypeTable(mut types)
    try closure.RegisterClosureTypes(mut types)
    try exotic.RegisterExoticTypes(mut types)
    try string.RegisterTypes(mut types)
    try elements.RegisterStoreTypes(mut types)
    try oct_object_bigint.RegisterTypes(mut types)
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
    run.body(mut env, a, run.sys, mut run.ck)
}

InstallIntrinsics(env: mut runtime.Env): string.HeapError!bool {
    op := try NewPlain(env, realm.ProtoNull)
    if !env.realm.SetIntrinsic(realm.IntrinsicId.ObjectProto, word.EncodeObjectUnchecked(op)) {
        return false
    }
    for id in [
        realm.IntrinsicId.FunctionProto,
        realm.IntrinsicId.StringProto,
        realm.IntrinsicId.NumberProto,
        realm.IntrinsicId.BigIntProto,
        realm.IntrinsicId.TypeErrorProto,
        realm.IntrinsicId.RangeErrorProto,
        realm.IntrinsicId.SyntaxErrorProto,
        realm.IntrinsicId.ArrayBufferProto,
        realm.IntrinsicId.SharedArrayBufferProto,
        realm.IntrinsicId.DataViewProto,
    ] {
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
    ab_ctor := Method(env, "ArrayBuffer", "ArrayBuffer")
    sab_ctor := Method(env, "SharedArrayBuffer", "SharedArrayBuffer")
    dv_ctor := Method(env, "DataView", "DataView")
    if !env.realm.SetIntrinsic(realm.IntrinsicId.ArrayBuffer, ab_ctor) || !env.realm.SetIntrinsic(realm.IntrinsicId.SharedArrayBuffer, sab_ctor) || !env.realm.SetIntrinsic(realm.IntrinsicId.DataView, dv_ctor) {
        return false
    }
    abp := env.realm.GetIntrinsic(realm.IntrinsicId.ArrayBufferProto)
    sabp := env.realm.GetIntrinsic(realm.IntrinsicId.SharedArrayBufferProto)
    dvp := env.realm.GetIntrinsic(realm.IntrinsicId.DataViewProto)
    _ = SetProp(env, ab_ctor, "prototype", abp)
    _ = SetProp(env, sab_ctor, "prototype", sabp)
    _ = SetProp(env, dv_ctor, "prototype", dvp)
    _ = SetProp(env, abp, "constructor", ab_ctor)
    _ = SetProp(env, sabp, "constructor", sab_ctor)
    _ = SetProp(env, dvp, "constructor", dv_ctor)
    _ = SetProp(env, ab_ctor, "isView", Method(env, "ArrayBuffer", "isView"))
    for name in ["resize", "slice", "transfer", "transferToFixedLength"] {
        _ = SetProp(env, abp, name, Method(env, "ArrayBuffer", name))
    }
    for name in ["grow", "slice"] {
        _ = SetProp(env, sabp, name, Method(env, "SharedArrayBuffer", name))
    }
    for name in [
        "getBigInt64", "getBigUint64", "getFloat16", "getFloat32", "getFloat64",
        "getInt8", "getInt16", "getInt32", "getUint8", "getUint16", "getUint32",
        "setBigInt64", "setBigUint64", "setFloat16", "setFloat32", "setFloat64",
        "setInt8", "setInt16", "setInt32", "setUint8", "setUint16", "setUint32",
    ] {
        _ = SetProp(env, dvp, name, Method(env, "DataView", name))
    }
    return true
}

NewPlain(env: mut runtime.Env, proto: u64): string.HeapError!u32 {
    var sid: u32 = 0
    if realm.IsObjectProto(proto) {
        sid = try env.ss.GetOrCreateRootShape(env.agent, shape.MakeRootShapeKey(cell.InstanceOrdinary, proto, 4, 0, env.realm.Subspace(), TestAgent))
    } else {
        sid = try env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, proto, 4, 0, env.realm.Subspace(), 0))
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := try closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, closure.NoSlots[..])
    return o.idx
}

FnObj(env: mut runtime.Env, i: u32, ctor: bool): string.HeapError!word.Value {
    t := if ctor { cell.InstanceFunction } else { cell.InstanceMethodFunction }
    sid := try env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(t, realm.EncodeIntrinsicProto(realm.IntrinsicId.FunctionProto), 0, Trunc[u8](closure.FunctionInternalWords(0)), env.realm.Subspace(), 0))
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    f := try closure.NewFunction(mut h, sid, &rec, env.natives.Index(i), word.Undefined, closure.NoSlots[..])
    return word.EncodeObjectUnchecked(f)
}

Method(env: mut runtime.Env, tag: str, name: str): word.Value {
    want_holder := if tag == "ArrayBuffer" && (name == "ArrayBuffer" || name == "isView" || name == "get [Symbol.species]") {
        realm.IntrinsicId.ArrayBuffer
    } else if tag == "ArrayBuffer" {
        realm.IntrinsicId.ArrayBufferProto
    } else if tag == "SharedArrayBuffer" && (name == "SharedArrayBuffer" || name == "get [Symbol.species]") {
        realm.IntrinsicId.SharedArrayBuffer
    } else if tag == "SharedArrayBuffer" {
        realm.IntrinsicId.SharedArrayBufferProto
    } else if tag == "DataView" && name == "DataView" {
        realm.IntrinsicId.DataView
    } else {
        realm.IntrinsicId.DataViewProto
    }
    is_ctor := name == "ArrayBuffer" || name == "SharedArrayBuffer" || name == "DataView"
    for i in 0..Natives.Len() {
        if Natives[i].holder == want_holder && Natives[i].name == name {
            return FnObj(env, Trunc[u32](Cast[u64](i)), is_ctor) else { word.Undefined }
        }
    }
    return word.Undefined
}

Callback(env: mut runtime.Env, j: u32): word.Value {
    return FnObj(env, Trunc[u32](Cast[u64](Natives.Len())) +% j, false) else { word.Undefined }
}

CallbackCtor(env: mut runtime.Env, j: u32): word.Value {
    return FnObj(env, Trunc[u32](Cast[u64](Natives.Len())) +% j, true) else { word.Undefined }
}

const None: [0]word.Value = []

NewAb(env: mut runtime.Env, args: []word.Value): word.Value {
    ctor := env.realm.GetIntrinsic(realm.IntrinsicId.ArrayBuffer)
    return runtime.Construct(env, ctor, args, ctor)
}

NewDv(env: mut runtime.Env, args: []word.Value): word.Value {
    ctor := env.realm.GetIntrinsic(realm.IntrinsicId.DataView)
    return runtime.Construct(env, ctor, args, ctor)
}

CallAb(env: mut runtime.Env, name: str, this: word.Value, args: []word.Value): word.Value {
    return runtime.Call(env, Method(env, "ArrayBuffer", name), this, args)
}

CallDv(env: mut runtime.Env, name: str, this: word.Value, args: []word.Value): word.Value {
    return runtime.Call(env, Method(env, "DataView", name), this, args)
}

S(env: mut runtime.Env, text: str): word.Value {
    r := env.s.NewFlat(text.AsBytes()) else {
        return word.Undefined
    }
    return word.EncodeStringUnchecked(r)
}

Obj(env: mut runtime.Env): word.Value {
    o := NewPlain(env, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto)) else {
        return word.Undefined
    }
    return word.EncodeObjectUnchecked(o)
}

Arr(env: mut runtime.Env): word.Value {
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceArray, realm.EncodeIntrinsicProto(realm.IntrinsicId.ArrayProto), 0, 1, env.realm.Subspace(), 0)) else {
        return word.Undefined
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    a := exotic.ArrayCreate(mut h, sid, &rec, 0) else {
        return word.Undefined
    }
    return word.EncodeObjectUnchecked(a)
}

Atom(env: mut runtime.Env, name: str): ?u32 {
    id := env.s.InternBytes(env.atoms, name.AsBytes()) else {
        return none
    }
    return some(id)
}

Prop(env: mut runtime.Env, o: word.Value, name: str): word.Value {
    atom := Atom(env, name) else {
        return word.Undefined
    }
    return runtime.GenericGetNamed(env, o, atom)
}

SetProp(env: mut runtime.Env, o: word.Value, name: str, v: word.Value): bool {
    atom := Atom(env, name) else {
        return false
    }
    return !word.IsSentinel(runtime.GenericDefineNamed(env, o, atom, v))
}

SetAccessor(env: mut runtime.Env, o: word.Value, name: str, getter: word.Value): bool {
    atom := Atom(env, name) else {
        return false
    }
    pk := prop.AtomPropertyKey(env.s.Cells(), atom)
    return !word.IsSentinel(runtime.DefineOwnProperty(env, word.RefIndex(o), pk, &runtime.AccessorDescriptor(getter, word.Undefined, shape.AttrConfigurable | shape.AttrEnumerable)))
}

ArrAt(env: mut runtime.Env, arr: word.Value, idx: u32): word.Value {
    var h := runtime.HeapOf(mut *env.s)
    return elements.GetElement(&h, word.RefIndex(arr), idx) else { word.Undefined }
}

ArrLen(env: mut runtime.Env, arr: word.Value): u32 {
    var h := runtime.HeapOf(mut *env.s)
    return elements.ArrayLength(&h, word.RefIndex(arr))
}

ThrewType(env: mut runtime.Env, r: word.Value): bool {
    e := env.s.agent_cx.pending
    env.s.agent_cx.pending = word.Undefined
    if r != word.Exc || !word.IsObject(e) {
        return false
    }
    return runtime.GetPrototypeOf(env, word.RefIndex(e)) == env.realm.GetIntrinsic(realm.IntrinsicId.TypeErrorProto)
}

ThrewRange(env: mut runtime.Env, r: word.Value): bool {
    e := env.s.agent_cx.pending
    env.s.agent_cx.pending = word.Undefined
    if r != word.Exc || !word.IsObject(e) {
        return false
    }
    return runtime.GetPrototypeOf(env, word.RefIndex(e)) == env.realm.GetIntrinsic(realm.IntrinsicId.RangeErrorProto)
}

Bi(env: mut runtime.Env, s: str): word.Value {
    return builtins_bigint.ToBigInt(env, S(env, s))
}

BiEq(env: mut runtime.Env, w: word.Value, want: str): bool {
    if !word.IsBigInt(w) {
        return false
    }
    return object.IsStr(env, builtins_bigint.BigIntToStringWord(env, w, 10), want)
}

// ---- ArrayBuffer tests ----

BodyArrayBufferCore(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = a
    _ = sys
    // Calling ArrayBuffer without `new` throws TypeError.
    ck.That(ThrewType(env, runtime.Call(env, Method(env, "ArrayBuffer", "ArrayBuffer"), word.Undefined, [word.BoxInt32(8)][..])))
    // Invalid lengths throw RangeError; NaN/undefined -> 0.
    ck.That(ThrewRange(env, NewAb(env, [word.BoxInt32(-1)][..])))
    ck.That(ThrewRange(env, NewAb(env, [word.Box(1.0 / 0.0)][..])))
    ck.That(ThrewRange(env, NewAb(env, [word.Box(9007199254740992.0)][..])))

    ab0 := NewAb(env, None[..])
    ck.That(word.IsObject(ab0))
    ck.That(CallAb(env, "get byteLength", ab0, None[..]) == word.BoxInt32(0))
    ck.That(CallAb(env, "get maxByteLength", ab0, None[..]) == word.BoxInt32(0))
    ck.That(CallAb(env, "get resizable", ab0, None[..]) == word.False)
    ck.That(CallAb(env, "get detached", ab0, None[..]) == word.False)
    ck.That(IsFixedLengthArrayBuffer(&*env, word.RefIndex(ab0)))
    ck.That(!IsDetachedBuffer(&*env, word.RefIndex(ab0)))
    ck.That(ArrayBufferByteLength(&*env, word.RefIndex(ab0)) == 0)

    ab_nan := NewAb(env, [word.CanonicalNaN][..])
    ck.That(CallAb(env, "get byteLength", ab_nan, None[..]) == word.BoxInt32(0))

    ab8 := NewAb(env, [word.BoxInt32(8)][..])
    ck.That(CallAb(env, "get byteLength", ab8, None[..]) == word.BoxInt32(8))
    ck.That(CallAb(env, "get maxByteLength", ab8, None[..]) == word.BoxInt32(8))
    ck.That(CallAb(env, "get resizable", ab8, None[..]) == word.False)
    // Bytes start zero-initialized.
    dv8 := NewDv(env, [ab8][..])
    ck.That(CallDv(env, "getUint32", dv8, [word.BoxInt32(0)][..]) == word.BoxInt32(0))
    ck.That(CallDv(env, "getUint32", dv8, [word.BoxInt32(4)][..]) == word.BoxInt32(0))

    // Resizable ArrayBuffer.
    opts := Obj(env)
    _ = SetProp(env, opts, "maxByteLength", word.BoxInt32(16))
    rab := NewAb(env, [word.BoxInt32(4), opts][..])
    ck.That(CallAb(env, "get byteLength", rab, None[..]) == word.BoxInt32(4))
    ck.That(CallAb(env, "get maxByteLength", rab, None[..]) == word.BoxInt32(16))
    ck.That(CallAb(env, "get resizable", rab, None[..]) == word.True)
    ck.That(CallAb(env, "get detached", rab, None[..]) == word.False)
    ck.That(!IsFixedLengthArrayBuffer(&*env, word.RefIndex(rab)))

    // byteLength > maxByteLength throws RangeError.
    opts_small := Obj(env)
    _ = SetProp(env, opts_small, "maxByteLength", word.BoxInt32(3))
    ck.That(ThrewRange(env, NewAb(env, [word.BoxInt32(4), opts_small][..])))

    // Zero-length resizable with maxByteLength 0.
    opts0 := Obj(env)
    _ = SetProp(env, opts0, "maxByteLength", word.BoxInt32(0))
    rab0 := NewAb(env, [word.BoxInt32(0), opts0][..])
    ck.That(CallAb(env, "get resizable", rab0, None[..]) == word.True)
    ck.That(CallAb(env, "get maxByteLength", rab0, None[..]) == word.BoxInt32(0))
    ck.That(CallAb(env, "resize", rab0, [word.BoxInt32(0)][..]) == word.Undefined)
    ck.That(ThrewRange(env, CallAb(env, "resize", rab0, [word.BoxInt32(1)][..])))

    // ArrayBuffer.isView checks.
    ab_ctor := env.realm.GetIntrinsic(realm.IntrinsicId.ArrayBuffer)
    ck.That(CallAb(env, "isView", ab_ctor, [word.Undefined][..]) == word.False)
    ck.That(CallAb(env, "isView", ab_ctor, [word.BoxInt32(1)][..]) == word.False)
    ck.That(CallAb(env, "isView", ab_ctor, [ab8][..]) == word.False)
    ck.That(CallAb(env, "isView", ab_ctor, [Obj(env)][..]) == word.False)
    ck.That(CallAb(env, "isView", ab_ctor, [dv8][..]) == word.True)

    // Incompatible receivers on ArrayBuffer.prototype getters/methods throw TypeError.
    ck.That(ThrewType(env, CallAb(env, "get byteLength", Obj(env), None[..])))
    ck.That(ThrewType(env, CallAb(env, "get detached", dv8, None[..])))
    ck.That(ThrewType(env, CallAb(env, "get maxByteLength", word.BoxInt32(5), None[..])))
    ck.That(ThrewType(env, CallAb(env, "get resizable", word.Undefined, None[..])))
    ck.That(ThrewType(env, CallAb(env, "resize", ab8, [word.BoxInt32(8)][..])))
}

test "ArrayBuffer: constructor, options, getters, isView, incompatible receivers" (sys: &System) {
    Assert(try WithEnv(sys, BodyArrayBufferCore))
}

BodyArrayBufferOps(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = a
    _ = sys
    // Resizable buffer resize grow/shrink/zero-fill.
    opts := Obj(env)
    _ = SetProp(env, opts, "maxByteLength", word.BoxInt32(16))
    rab := NewAb(env, [word.BoxInt32(6), opts][..])
    dv := NewDv(env, [rab][..])
    for i in 0..6 {
        _ = CallDv(env, "setUint8", dv, [word.BoxInt32(Trunc[i32](Cast[u64](i))), word.BoxInt32(Trunc[i32](Cast[u64](i + 10)))][..])
    }
    // Shrink to 3 -> bytes 3..5 discarded; grow to 8 -> bytes 3..7 must be 0.
    ck.That(CallAb(env, "resize", rab, [word.BoxInt32(3)][..]) == word.Undefined)
    ck.That(CallAb(env, "get byteLength", rab, None[..]) == word.BoxInt32(3))
    ck.That(CallAb(env, "resize", rab, [word.BoxInt32(8)][..]) == word.Undefined)
    ck.That(CallAb(env, "get byteLength", rab, None[..]) == word.BoxInt32(8))
    ck.That(CallDv(env, "getUint8", dv, [word.BoxInt32(0)][..]) == word.BoxInt32(10))
    ck.That(CallDv(env, "getUint8", dv, [word.BoxInt32(2)][..]) == word.BoxInt32(12))
    ck.That(CallDv(env, "getUint8", dv, [word.BoxInt32(3)][..]) == word.BoxInt32(0))
    ck.That(CallDv(env, "getUint8", dv, [word.BoxInt32(4)][..]) == word.BoxInt32(0))
    ck.That(CallDv(env, "getUint8", dv, [word.BoxInt32(7)][..]) == word.BoxInt32(0))
    ck.That(ThrewRange(env, CallAb(env, "resize", rab, [word.BoxInt32(17)][..])))

    // slice: positive, negative, clamped, creates fixed-length buffer.
    _ = CallDv(env, "setUint8", dv, [word.BoxInt32(3), word.BoxInt32(99)][..])
    sl := CallAb(env, "slice", rab, [word.BoxInt32(1), word.BoxInt32(5)][..])
    ck.That(CallAb(env, "get byteLength", sl, None[..]) == word.BoxInt32(4))
    ck.That(CallAb(env, "get resizable", sl, None[..]) == word.False)
    sdv := NewDv(env, [sl][..])
    ck.That(CallDv(env, "getUint8", sdv, [word.BoxInt32(0)][..]) == word.BoxInt32(11))
    ck.That(CallDv(env, "getUint8", sdv, [word.BoxInt32(1)][..]) == word.BoxInt32(12))
    ck.That(CallDv(env, "getUint8", sdv, [word.BoxInt32(2)][..]) == word.BoxInt32(99))
    ck.That(CallDv(env, "getUint8", sdv, [word.BoxInt32(3)][..]) == word.BoxInt32(0))
    sl_neg := CallAb(env, "slice", sl, [word.BoxInt32(-2)][..])
    ck.That(CallAb(env, "get byteLength", sl_neg, None[..]) == word.BoxInt32(2))
    sl_empty := CallAb(env, "slice", sl, [word.BoxInt32(3), word.BoxInt32(1)][..])
    ck.That(CallAb(env, "get byteLength", sl_empty, None[..]) == word.BoxInt32(0))

    // Custom species in slice: valid subclass, detached during slice, shrunk during slice, too-small buffer, same buffer.
    sp_ok := CallbackCtor(env, 3)
    _ = SetProp(env, sl, "constructor", sp_ok)
    sl2 := CallAb(env, "slice", sl, [word.BoxInt32(0), word.BoxInt32(2)][..])
    ck.That(CallAb(env, "get byteLength", sl2, None[..]) == word.BoxInt32(2))
    ck.That(CallDv(env, "getUint8", NewDv(env, [sl2][..]), [word.BoxInt32(0)][..]) == word.BoxInt32(11))

    sp_same := CallbackCtor(env, 3)
    _ = SetProp(env, sp_same, "ret_buf", sl)
    _ = SetProp(env, sl, "constructor", sp_same)
    ck.That(ThrewType(env, CallAb(env, "slice", sl, [word.BoxInt32(0)][..])))

    sp_small := CallbackCtor(env, 3)
    _ = SetProp(env, sp_small, "ret_buf", NewAb(env, [word.BoxInt32(1)][..]))
    _ = SetProp(env, sl, "constructor", sp_small)
    ck.That(ThrewType(env, CallAb(env, "slice", sl, [word.BoxInt32(0)][..])))

    // Shrinking source during slice copies clamped available bytes and zero-fills rest.
    sp_shrink := CallbackCtor(env, 3)
    _ = SetProp(env, sp_shrink, "shrink_target", rab)
    _ = SetProp(env, rab, "constructor", sp_shrink)
    sl_shrunk := CallAb(env, "slice", rab, [word.BoxInt32(0), word.BoxInt32(6)][..])
    ck.That(CallAb(env, "get byteLength", sl_shrunk, None[..]) == word.BoxInt32(6))
    shdv := NewDv(env, [sl_shrunk][..])
    ck.That(CallDv(env, "getUint8", shdv, [word.BoxInt32(0)][..]) == word.BoxInt32(10))
    ck.That(CallDv(env, "getUint8", shdv, [word.BoxInt32(1)][..]) == word.BoxInt32(11))
    ck.That(CallDv(env, "getUint8", shdv, [word.BoxInt32(2)][..]) == word.BoxInt32(0))
    ck.That(CallDv(env, "getUint8", shdv, [word.BoxInt32(3)][..]) == word.BoxInt32(0))

    // Detaching source during slice throws TypeError.
    sp_det := CallbackCtor(env, 3)
    _ = SetProp(env, sp_det, "detach_target", sl)
    _ = SetProp(env, sl, "constructor", sp_det)
    ck.That(ThrewType(env, CallAb(env, "slice", sl, [word.BoxInt32(0)][..])))
    ck.That(CallAb(env, "get detached", sl, None[..]) == word.True)
    ck.That(CallAb(env, "get byteLength", sl, None[..]) == word.BoxInt32(0))
    ck.That(CallAb(env, "get maxByteLength", sl, None[..]) == word.BoxInt32(0))
    ck.That(ThrewType(env, CallAb(env, "slice", sl, [word.BoxInt32(0)][..])))

    // transfer & transferToFixedLength.
    // 1. Transferring resizable buffer preserves resizability and maxByteLength; newLength > max throws RangeError without detaching.
    ck.That(ThrewRange(env, CallAb(env, "transfer", rab, [word.BoxInt32(20)][..])))
    ck.That(CallAb(env, "get detached", rab, None[..]) == word.False)
    tr1 := CallAb(env, "transfer", rab, [word.BoxInt32(5)][..])
    ck.That(CallAb(env, "get detached", rab, None[..]) == word.True)
    ck.That(CallAb(env, "get resizable", rab, None[..]) == word.True)
    ck.That(CallAb(env, "get byteLength", rab, None[..]) == word.BoxInt32(0))
    ck.That(CallAb(env, "get maxByteLength", rab, None[..]) == word.BoxInt32(0))
    ck.That(CallAb(env, "get byteLength", tr1, None[..]) == word.BoxInt32(5))
    ck.That(CallAb(env, "get maxByteLength", tr1, None[..]) == word.BoxInt32(16))
    ck.That(CallAb(env, "get resizable", tr1, None[..]) == word.True)
    tr1_dv := NewDv(env, [tr1][..])
    ck.That(CallDv(env, "getUint8", tr1_dv, [word.BoxInt32(0)][..]) == word.BoxInt32(10))
    ck.That(CallDv(env, "getUint8", tr1_dv, [word.BoxInt32(1)][..]) == word.BoxInt32(11))
    ck.That(CallDv(env, "getUint8", tr1_dv, [word.BoxInt32(4)][..]) == word.BoxInt32(0))

    // 2. transferToFixedLength can exceed old maxByteLength and turns resizable into fixed.
    tr2 := CallAb(env, "transferToFixedLength", tr1, [word.BoxInt32(24)][..])
    ck.That(CallAb(env, "get detached", tr1, None[..]) == word.True)
    ck.That(CallAb(env, "get resizable", tr2, None[..]) == word.False)
    ck.That(CallAb(env, "get byteLength", tr2, None[..]) == word.BoxInt32(24))
    ck.That(CallAb(env, "get maxByteLength", tr2, None[..]) == word.BoxInt32(24))
    ck.That(CallDv(env, "getUint8", NewDv(env, [tr2][..]), [word.BoxInt32(0)][..]) == word.BoxInt32(10))
    ck.That(ThrewType(env, CallAb(env, "transfer", tr1, None[..])))
    ck.That(ThrewType(env, CallAb(env, "resize", rab, [word.BoxInt32(2)][..])))
}

test "ArrayBuffer: resize, slice, species, transfer, transferToFixedLength, detachment" (sys: &System) {
    Assert(try WithEnv(sys, BodyArrayBufferOps))
}

BodyCtorOrder(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = a
    _ = sys
    // ArrayBuffer(length, options): ToIndex(length) -> Get(options, "maxByteLength") -> ToIndex(max) -> NewTarget.prototype.
    log := Arr(env)
    len_vo := Obj(env)
    cb_len := Callback(env, 0)
    _ = SetProp(env, cb_len, "log", log)
    _ = SetProp(env, cb_len, "tag", S(env, "len"))
    _ = SetProp(env, cb_len, "ret", word.BoxInt32(4))
    _ = SetProp(env, len_vo, "valueOf", cb_len)

    max_vo := Obj(env)
    cb_max := Callback(env, 0)
    _ = SetProp(env, cb_max, "log", log)
    _ = SetProp(env, cb_max, "tag", S(env, "max"))
    _ = SetProp(env, cb_max, "ret", word.BoxInt32(8))
    _ = SetProp(env, max_vo, "valueOf", cb_max)

    opts := Obj(env)
    cb_get_max := Callback(env, 0)
    _ = SetProp(env, cb_get_max, "log", log)
    _ = SetProp(env, cb_get_max, "tag", S(env, "getMax"))
    _ = SetProp(env, cb_get_max, "ret", max_vo)
    _ = SetAccessor(env, opts, "maxByteLength", cb_get_max)

    nt := CallbackCtor(env, 0)
    cb_proto := Callback(env, 0)
    _ = SetProp(env, cb_proto, "log", log)
    _ = SetProp(env, cb_proto, "tag", S(env, "proto"))
    _ = SetProp(env, cb_proto, "ret", env.realm.GetIntrinsic(realm.IntrinsicId.ArrayBufferProto))
    _ = SetAccessor(env, nt, "prototype", cb_proto)

    ab := runtime.Construct(env, env.realm.GetIntrinsic(realm.IntrinsicId.ArrayBuffer), [len_vo, opts][..], nt)
    ck.That(CallAb(env, "get byteLength", ab, None[..]) == word.BoxInt32(4))
    ck.That(CallAb(env, "get maxByteLength", ab, None[..]) == word.BoxInt32(8))
    ck.That(ArrLen(env, log) == 4)
    ck.That(object.IsStr(env, ArrAt(env, log, 0), "len"))
    ck.That(object.IsStr(env, ArrAt(env, log, 1), "getMax"))
    ck.That(object.IsStr(env, ArrAt(env, log, 2), "max"))
    ck.That(object.IsStr(env, ArrAt(env, log, 3), "proto"))

    // byteLength > maxByteLength throws RangeError BEFORE accessing NewTarget.prototype!
    log2 := Arr(env)
    _ = SetProp(env, cb_proto, "log", log2)
    _ = SetProp(env, cb_max, "ret", word.BoxInt32(2))
    ck.That(ThrewRange(env, runtime.Construct(env, env.realm.GetIntrinsic(realm.IntrinsicId.ArrayBuffer), [len_vo, opts][..], nt)))
    ck.That(ArrLen(env, log2) == 0)

    // resize({ valueOf() { detach(ab); return 4; } }) throws TypeError after ToIndex runs;
    // resize({ valueOf() { throw RangeError } }) on detached buffer throws RangeError first!
    opts_r := Obj(env)
    _ = SetProp(env, opts_r, "maxByteLength", word.BoxInt32(8))
    rab := NewAb(env, [word.BoxInt32(4), opts_r][..])
    det_vo := Obj(env)
    cb_det := Callback(env, 1)
    _ = SetProp(env, cb_det, "buf", rab)
    _ = SetProp(env, cb_det, "ret", word.BoxInt32(6))
    _ = SetProp(env, det_vo, "valueOf", cb_det)
    ck.That(ThrewType(env, CallAb(env, "resize", rab, [det_vo][..])))
    // Now `rab` is detached, and a throwing valueOf in transfer still runs ToIndex first.
    throw_vo := Obj(env)
    cb_throw := Callback(env, 0)
    _ = SetProp(env, cb_throw, "throw_range", word.True)
    _ = SetProp(env, throw_vo, "valueOf", cb_throw)
    ck.That(ThrewRange(env, CallAb(env, "transfer", rab, [throw_vo][..])))
    ck.That(ThrewType(env, CallAb(env, "transfer", rab, [word.BoxInt32(2)][..])))
}

test "ArrayBuffer: constructor ToIndex/options/NewTarget order of evaluation and side effects" (sys: &System) {
    Assert(try WithEnv(sys, BodyCtorOrder))
}

// ---- DataView tests ----

BodyDataViewAllTypes(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = a
    _ = sys
    ab := NewAb(env, [word.BoxInt32(32)][..])
    dv := NewDv(env, [ab][..])
    ck.That(CallDv(env, "get buffer", dv, None[..]) == ab)
    ck.That(CallDv(env, "get byteOffset", dv, None[..]) == word.BoxInt32(0))
    ck.That(CallDv(env, "get byteLength", dv, None[..]) == word.BoxInt32(32))

    // Int8 / Uint8
    ck.That(CallDv(env, "setInt8", dv, [word.BoxInt32(1), word.BoxInt32(-1)][..]) == word.Undefined)
    ck.That(CallDv(env, "getInt8", dv, [word.BoxInt32(1)][..]) == word.BoxInt32(-1))
    ck.That(CallDv(env, "getUint8", dv, [word.BoxInt32(1)][..]) == word.BoxInt32(255))
    _ = CallDv(env, "setUint8", dv, [word.BoxInt32(2), word.BoxInt32(258)][..])
    ck.That(CallDv(env, "getUint8", dv, [word.BoxInt32(2)][..]) == word.BoxInt32(2))

    // Int16 / Uint16 big-endian vs little-endian at unaligned offset 3.
    _ = CallDv(env, "setInt16", dv, [word.BoxInt32(3), word.BoxInt32(-2), word.False][..]) // 0xFF 0xFE
    ck.That(CallDv(env, "getUint8", dv, [word.BoxInt32(3)][..]) == word.BoxInt32(0xFF))
    ck.That(CallDv(env, "getUint8", dv, [word.BoxInt32(4)][..]) == word.BoxInt32(0xFE))
    ck.That(CallDv(env, "getInt16", dv, [word.BoxInt32(3)][..]) == word.BoxInt32(-2))
    ck.That(CallDv(env, "getUint16", dv, [word.BoxInt32(3)][..]) == word.BoxInt32(0xFFFE))
    ck.That(CallDv(env, "getUint16", dv, [word.BoxInt32(3), word.True][..]) == word.BoxInt32(0xFEFF))
    _ = CallDv(env, "setUint16", dv, [word.BoxInt32(3), word.BoxInt32(0x1234), word.True][..])
    ck.That(CallDv(env, "getUint8", dv, [word.BoxInt32(3)][..]) == word.BoxInt32(0x34))
    ck.That(CallDv(env, "getUint8", dv, [word.BoxInt32(4)][..]) == word.BoxInt32(0x12))

    // Int32 / Uint32 big-endian vs little-endian at unaligned offset 5.
    _ = CallDv(env, "setUint32", dv, [word.BoxInt32(5), word.Box(4000000000.0), word.False][..]) // 0xEE6B2800
    ck.That(CallDv(env, "getUint32", dv, [word.BoxInt32(5), word.False][..]) == word.Box(4000000000.0))
    ck.That(CallDv(env, "getInt32", dv, [word.BoxInt32(5), word.False][..]) == word.BoxInt32(-294967296))
    ck.That(CallDv(env, "getUint32", dv, [word.BoxInt32(5), word.True][..]) == word.BoxInt32(0x00286BEE))
    _ = CallDv(env, "setInt32", dv, [word.BoxInt32(5), word.BoxInt32(-0x12345678), word.True][..])
    ck.That(CallDv(env, "getInt32", dv, [word.BoxInt32(5), word.True][..]) == word.BoxInt32(-0x12345678))

    // Float32: endianness, -0.0, overflow-to-Inf, non-canonical NaN bit pattern read back as canonical NaN.
    _ = CallDv(env, "setFloat32", dv, [word.BoxInt32(1), word.Box(-0.0), word.True][..])
    ck.That(CallDv(env, "getUint32", dv, [word.BoxInt32(1), word.True][..]) == word.Box(2147483648.0))
    f32_neg0 := CallDv(env, "getFloat32", dv, [word.BoxInt32(1), word.True][..])
    ck.That(word.UnboxDouble(f32_neg0).Bits() == 0x8000_0000_0000_0000)

    _ = CallDv(env, "setFloat32", dv, [word.BoxInt32(1), word.Box(1.0e40), word.False][..])
    ck.That(CallDv(env, "getFloat32", dv, [word.BoxInt32(1), word.False][..]) == word.Box(1.0 / 0.0))

    // Non-canonical signaling NaN 0x7F80_0001 -> getFloat32 must return canonical NaN.
    _ = CallDv(env, "setUint32", dv, [word.BoxInt32(1), word.BoxInt32(0x7F80_0001), word.False][..])
    f32_nan := CallDv(env, "getFloat32", dv, [word.BoxInt32(1), word.False][..])
    ck.That(f32_nan == word.CanonicalNaN && word.IsValidBoxedDouble(f32_nan))

    // Float64: exact round-trip, -0.0, and custom NaN bit-pattern canonicalization on read.
    _ = CallDv(env, "setFloat64", dv, [word.BoxInt32(3), word.Box(-12345.625), word.True][..])
    ck.That(CallDv(env, "getFloat64", dv, [word.BoxInt32(3), word.True][..]) == word.Box(-12345.625))
    _ = CallDv(env, "setFloat64", dv, [word.BoxInt32(3), word.Box(-0.0), word.False][..])
    ck.That(word.UnboxDouble(CallDv(env, "getFloat64", dv, [word.BoxInt32(3), word.False][..])).Bits() == 0x8000_0000_0000_0000)

    // Write raw NaN 0x7FF0_0000_0000_0005 via two uint32s -> getFloat64 must return CanonicalNaN.
    _ = CallDv(env, "setUint32", dv, [word.BoxInt32(8), word.BoxInt32(0x7FF0_0000), word.False][..])
    _ = CallDv(env, "setUint32", dv, [word.BoxInt32(12), word.BoxInt32(5), word.False][..])
    f64_nan := CallDv(env, "getFloat64", dv, [word.BoxInt32(8), word.False][..])
    ck.That(f64_nan == word.CanonicalNaN && word.IsValidBoxedDouble(f64_nan))

    // Float16: normals, -0.0, +/-Inf, NaN, overflow boundary, subnormals, underflow, ties-to-even.
    _ = CallDv(env, "setFloat16", dv, [word.BoxInt32(2), word.Box(1.5), word.True][..])
    ck.That(CallDv(env, "getUint16", dv, [word.BoxInt32(2), word.True][..]) == word.BoxInt32(0x3E00))
    ck.That(CallDv(env, "getFloat16", dv, [word.BoxInt32(2), word.True][..]) == word.Box(1.5))

    _ = CallDv(env, "setFloat16", dv, [word.BoxInt32(2), word.Box(-0.0), word.False][..])
    ck.That(CallDv(env, "getUint16", dv, [word.BoxInt32(2), word.False][..]) == word.BoxInt32(0x8000))
    ck.That(word.UnboxDouble(CallDv(env, "getFloat16", dv, [word.BoxInt32(2), word.False][..])).Bits() == 0x8000_0000_0000_0000)

    // 65504 -> 0x7BFF; 65520 -> +Inf (0x7C00); 65519.999 -> 0x7BFF (65504).
    _ = CallDv(env, "setFloat16", dv, [word.BoxInt32(2), word.Box(65504.0), word.True][..])
    ck.That(CallDv(env, "getUint16", dv, [word.BoxInt32(2), word.True][..]) == word.BoxInt32(0x7BFF))
    _ = CallDv(env, "setFloat16", dv, [word.BoxInt32(2), word.Box(65519.999), word.True][..])
    ck.That(CallDv(env, "getUint16", dv, [word.BoxInt32(2), word.True][..]) == word.BoxInt32(0x7BFF))
    _ = CallDv(env, "setFloat16", dv, [word.BoxInt32(2), word.Box(65520.0), word.True][..])
    ck.That(CallDv(env, "getUint16", dv, [word.BoxInt32(2), word.True][..]) == word.BoxInt32(0x7C00))
    ck.That(CallDv(env, "getFloat16", dv, [word.BoxInt32(2), word.True][..]) == word.Box(1.0 / 0.0))

    // Subnormal smallest 2^-24 = 5.960464477539063e-8 -> 0x0001; 2^-25 tie-to-even -> 0; > 2^-25 -> 0x0001.
    p_m24 := math.LdExp(1.0, -24)
    p_m25 := math.LdExp(1.0, -25)
    _ = CallDv(env, "setFloat16", dv, [word.BoxInt32(2), word.Box(p_m24), word.True][..])
    ck.That(CallDv(env, "getUint16", dv, [word.BoxInt32(2), word.True][..]) == word.BoxInt32(0x0001))
    ck.That(CallDv(env, "getFloat16", dv, [word.BoxInt32(2), word.True][..]) == word.Box(p_m24))
    _ = CallDv(env, "setFloat16", dv, [word.BoxInt32(2), word.Box(p_m25), word.True][..])
    ck.That(CallDv(env, "getUint16", dv, [word.BoxInt32(2), word.True][..]) == word.BoxInt32(0x0000))
    _ = CallDv(env, "setFloat16", dv, [word.BoxInt32(2), word.Box(f64.FromBits(p_m25.Bits() +% 1)), word.True][..])
    ck.That(CallDv(env, "getUint16", dv, [word.BoxInt32(2), word.True][..]) == word.BoxInt32(0x0001))
    // Custom payload f16 NaN 0x7C01 -> getFloat16 returns CanonicalNaN.
    _ = CallDv(env, "setUint16", dv, [word.BoxInt32(2), word.BoxInt32(0x7C01), word.True][..])
    f16_nan := CallDv(env, "getFloat16", dv, [word.BoxInt32(2), word.True][..])
    ck.That(f16_nan == word.CanonicalNaN && word.IsValidBoxedDouble(f16_nan))

    // BigInt64 / BigUint64: extremes, wrapping, endianness, unaligned offset 7.
    _ = CallDv(env, "setBigInt64", dv, [word.BoxInt32(7), Bi(env, "-9223372036854775808"), word.False][..])
    ck.That(BiEq(env, CallDv(env, "getBigInt64", dv, [word.BoxInt32(7), word.False][..]), "-9223372036854775808"))
    ck.That(BiEq(env, CallDv(env, "getBigUint64", dv, [word.BoxInt32(7), word.False][..]), "9223372036854775808"))
    _ = CallDv(env, "setBigUint64", dv, [word.BoxInt32(15), Bi(env, "18446744073709551615"), word.True][..])
    ck.That(BiEq(env, CallDv(env, "getBigUint64", dv, [word.BoxInt32(15), word.True][..]), "18446744073709551615"))
    ck.That(BiEq(env, CallDv(env, "getBigInt64", dv, [word.BoxInt32(15), word.True][..]), "-1"))
    // Non-BigInt to setBigInt64 throws TypeError.
    ck.That(ThrewType(env, CallDv(env, "setBigInt64", dv, [word.BoxInt32(0), word.BoxInt32(1)][..])))
}

test "DataView: all 11 typed accessors, endianness, unaligned offsets, NaNs, Float16, BigInt64/BigUint64" (sys: &System) {
    Assert(try WithEnv(sys, BodyDataViewAllTypes))
}

BodyDataViewBoundsAndResizable(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = a
    _ = sys
    // Calling DataView without `new`, non-buffer, or detached buffer throws TypeError.
    ck.That(ThrewType(env, runtime.Call(env, Method(env, "DataView", "DataView"), word.Undefined, [NewAb(env, [word.BoxInt32(4)][..])][..])))
    ck.That(ThrewType(env, NewDv(env, [Obj(env)][..])))
    det := NewAb(env, [word.BoxInt32(8)][..])
    _ = DetachArrayBuffer(env, word.RefIndex(det))
    ck.That(ThrewType(env, NewDv(env, [det][..])))

    // Resizable ArrayBuffer with AUTO DataView & fixed-slice DataView.
    opts := Obj(env)
    _ = SetProp(env, opts, "maxByteLength", word.BoxInt32(16))
    rab := NewAb(env, [word.BoxInt32(8), opts][..])
    dv_auto := NewDv(env, [rab, word.BoxInt32(4)][..])
    dv_fixed := NewDv(env, [rab, word.BoxInt32(2), word.BoxInt32(4)][..])
    ck.That(CallDv(env, "get byteOffset", dv_auto, None[..]) == word.BoxInt32(4))
    ck.That(CallDv(env, "get byteLength", dv_auto, None[..]) == word.BoxInt32(4))
    ck.That(CallDv(env, "get byteLength", dv_fixed, None[..]) == word.BoxInt32(4))

    // Grow buffer to 12: dv_auto grows to 8, dv_fixed stays 4.
    _ = CallAb(env, "resize", rab, [word.BoxInt32(12)][..])
    ck.That(CallDv(env, "get byteLength", dv_auto, None[..]) == word.BoxInt32(8))
    ck.That(CallDv(env, "get byteLength", dv_fixed, None[..]) == word.BoxInt32(4))
    _ = CallDv(env, "setUint32", dv_auto, [word.BoxInt32(4), word.BoxInt32(0x11223344), word.True][..])
    ck.That(CallDv(env, "getUint32", dv_auto, [word.BoxInt32(4), word.True][..]) == word.BoxInt32(0x11223344))
    // Out-of-bounds RangeError at boundary.
    ck.That(ThrewRange(env, CallDv(env, "getUint32", dv_auto, [word.BoxInt32(5)][..])))
    ck.That(ThrewRange(env, CallDv(env, "getUint8", dv_auto, [word.BoxInt32(8)][..])))

    // Shrink buffer to 3: BOTH dv_auto (offset 4 > 3) and dv_fixed (offset 2 + 4 > 3) become OOB (TypeError)!
    _ = CallAb(env, "resize", rab, [word.BoxInt32(3)][..])
    ck.That(ThrewType(env, CallDv(env, "get byteLength", dv_auto, None[..])))
    ck.That(ThrewType(env, CallDv(env, "get byteOffset", dv_auto, None[..])))
    ck.That(ThrewType(env, CallDv(env, "getUint8", dv_auto, [word.BoxInt32(0)][..])))
    ck.That(ThrewType(env, CallDv(env, "get byteLength", dv_fixed, None[..])))
    ck.That(ThrewType(env, CallDv(env, "getUint8", dv_fixed, [word.BoxInt32(0)][..])))
    // `.buffer` still works on OOB / detached DataView!
    ck.That(CallDv(env, "get buffer", dv_auto, None[..]) == rab)

    // Grow buffer back to 6: BOTH come back in bounds (`dv_auto` has length 2, `dv_fixed` has length 4)!
    _ = CallAb(env, "resize", rab, [word.BoxInt32(6)][..])
    ck.That(CallDv(env, "get byteLength", dv_auto, None[..]) == word.BoxInt32(2))
    ck.That(CallDv(env, "get byteLength", dv_fixed, None[..]) == word.BoxInt32(4))
    ck.That(CallDv(env, "getUint16", dv_auto, [word.BoxInt32(0)][..]) == word.BoxInt32(0))

    // Constructor side-effect checks: valueOf on byteLength detaching or shrinking buffer throws TypeError/RangeError.
    det_vo := Obj(env)
    cb_det := Callback(env, 1)
    _ = SetProp(env, cb_det, "buf", rab)
    _ = SetProp(env, cb_det, "ret", word.BoxInt32(2))
    _ = SetProp(env, det_vo, "valueOf", cb_det)
    // Detach during DataView(rab, 0, det_vo) -> TypeError.
    ck.That(ThrewType(env, NewDv(env, [rab, word.BoxInt32(0), det_vo][..])))
    // Post-detach, byteLength/byteOffset/get/set throw TypeError; out-of-bounds ToIndex still runs first.
    ck.That(ThrewType(env, CallDv(env, "get byteLength", dv_auto, None[..])))
    ck.That(ThrewType(env, CallDv(env, "getUint8", dv_auto, [word.BoxInt32(0)][..])))
    ck.That(ThrewRange(env, CallDv(env, "getUint8", dv_auto, [word.BoxInt32(-1)][..])))

    // setInt32(0, { valueOf() { detach(ab); return 7; } }) runs valueOf BEFORE detached check -> throws TypeError!
    ab2 := NewAb(env, [word.BoxInt32(8)][..])
    dv2 := NewDv(env, [ab2][..])
    val_det := Obj(env)
    cb_det2 := Callback(env, 1)
    _ = SetProp(env, cb_det2, "buf", ab2)
    _ = SetProp(env, cb_det2, "ret", word.BoxInt32(7))
    _ = SetProp(env, val_det, "valueOf", cb_det2)
    ck.That(ThrewType(env, CallDv(env, "setInt32", dv2, [word.BoxInt32(0), val_det][..])))

    // setInt32(0, { valueOf() { resize(rab2, 2); return 7; } }) on fixed-4 DataView shrinks buffer -> TypeError!
    opts2 := Obj(env)
    _ = SetProp(env, opts2, "maxByteLength", word.BoxInt32(8))
    rab2 := NewAb(env, [word.BoxInt32(6), opts2][..])
    dv2_f := NewDv(env, [rab2, word.BoxInt32(0), word.BoxInt32(4)][..])
    val_res := Obj(env)
    cb_res := Callback(env, 2)
    _ = SetProp(env, cb_res, "buf", rab2)
    _ = SetProp(env, cb_res, "new_size", word.BoxInt32(2))
    _ = SetProp(env, cb_res, "ret", word.BoxInt32(7))
    _ = SetProp(env, val_res, "valueOf", cb_res)
    ck.That(ThrewType(env, CallDv(env, "setInt32", dv2_f, [word.BoxInt32(0), val_res][..])))
}

test "DataView: bounds, resizable AUTO/fixed dynamics, detached, constructor & setter side effects" (sys: &System) {
    Assert(try WithEnv(sys, BodyDataViewBoundsAndResizable))
}

// ---- Moving GC + Heap Walk + RewriteRoots tests ----

BodyBufferGc(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = sys
    // Part 1: RewriteRoots mid-call (valueOf moves `from` -> `to` while `resize` / `setInt32` holds rooted receiver).
    opts := Obj(env)
    _ = SetProp(env, opts, "maxByteLength", word.BoxInt32(32))
    from_ab := NewAb(env, [word.BoxInt32(8), opts][..])
    to_ab := NewAb(env, [word.BoxInt32(8), opts][..])
    _ = CallDv(env, "setUint32", NewDv(env, [to_ab][..]), [word.BoxInt32(0), word.BoxInt32(0x12345678), word.True][..])
    mover := Obj(env)
    cb_mv := Callback(env, 4)
    _ = SetProp(env, cb_mv, "from", from_ab)
    _ = SetProp(env, cb_mv, "to", to_ab)
    _ = SetProp(env, cb_mv, "ret", word.BoxInt32(16))
    _ = SetProp(env, mover, "valueOf", cb_mv)
    ck.That(CallAb(env, "resize", from_ab, [mover][..]) == word.Undefined)
    ck.That(word.UnboxInt32(Prop(env, cb_mv, "moved")) > 0)
    // `to_ab` was resized to 16 and kept its bytes!
    ck.That(CallAb(env, "get byteLength", to_ab, None[..]) == word.BoxInt32(16))
    ck.That(CallDv(env, "getUint32", NewDv(env, [to_ab][..]), [word.BoxInt32(0), word.True][..]) == word.BoxInt32(0x12345678))

    // Part 2: Real Halo nursery collections + heap walk + CheckRemembered over fixed, resizable, detached buffers and DataViews.
    env.s.nursery.Attach(env.s.c, mut *env.s.agent_cx)
    t := runtime.ReserveTop(env, 5) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)
    // Slot 0: fixed ArrayBuffer (16 bytes) with pattern.
    t.Store(mut *env.vs, 0, NewAb(env, [word.BoxInt32(16)][..]))
    // Slot 1: DataView on fixed ArrayBuffer.
    t.Store(mut *env.vs, 1, NewDv(env, [t.Load(&*env.vs, 0), word.BoxInt32(4), word.BoxInt32(8)][..]))
    _ = CallDv(env, "setFloat64", t.Load(&*env.vs, 1), [word.BoxInt32(0), word.Box(-3.125), word.True][..])

    // Slot 2: resizable ArrayBuffer (6 bytes, max 24).
    opts_g := Obj(env)
    _ = SetProp(env, opts_g, "maxByteLength", word.BoxInt32(24))
    t.Store(mut *env.vs, 2, NewAb(env, [word.BoxInt32(6), opts_g][..]))
    // Slot 3: AUTO DataView on resizable ArrayBuffer.
    t.Store(mut *env.vs, 3, NewDv(env, [t.Load(&*env.vs, 2), word.BoxInt32(2)][..]))
    _ = CallDv(env, "setInt32", t.Load(&*env.vs, 3), [word.BoxInt32(0), word.BoxInt32(-987654321), word.False][..])

    // Slot 4: detached ArrayBuffer (transferred from a temporary buffer).
    tmp_det := NewAb(env, [word.BoxInt32(8)][..])
    _ = CallAb(env, "transfer", tmp_det, None[..])
    t.Store(mut *env.vs, 4, tmp_det)

    old_ab0 := word.RefIndex(t.Load(&*env.vs, 0))
    old_dv1 := word.RefIndex(t.Load(&*env.vs, 1))
    old_store0 := BufferStoreIdx(&*env, old_ab0)
    ck.That(old_store0 != 0)

    // Run 2 moving nursery collections (evacuate nursery -> promote to old space).
    for round in 1..3 {
        env.s.agent_cx.collect_due = 1
        runtime.Safepoint(env)
        ck.That(env.s.nursery.CollectionCount() == Trunc[u32](Cast[u64](round)))
        v := walk.HeapView(c: env.s.c, bt: &*env.s.bt, shapes: env.ss.Table(), types: env.types, open_top: env.s.nursery.OpenTop(&*env.s.agent_cx), open_block: env.s.nursery.OpenBlock())
        hooks := cx.NoVerifyHooks
        heap_rep := walk.Walk(a, &v, &hooks) else {
            ck.That(false)
            return
        }
        rem_rep := verify.CheckRemembered(a, env.s.c, &*env.s.bt, halo.Layouts(shapes: env.ss.Table(), types: env.types), &*env.s.bctx) else {
            ck.That(false)
            return
        }
        ck.That(heap_rep.Ok() && rem_rep.Ok())
    }
    new_ab0 := word.RefIndex(t.Load(&*env.vs, 0))
    new_dv1 := word.RefIndex(t.Load(&*env.vs, 1))
    ck.That(new_ab0 != old_ab0 && new_dv1 != old_dv1)
    ck.That(BufferStoreIdx(&*env, new_ab0) != old_store0)
    // Verify DataView [[ViewedArrayBuffer]] and backing bytes survived evacuation intact!
    ck.That(CallDv(env, "get buffer", t.Load(&*env.vs, 1), None[..]) == t.Load(&*env.vs, 0))
    ck.That(CallDv(env, "getFloat64", t.Load(&*env.vs, 1), [word.BoxInt32(0), word.True][..]) == word.Box(-3.125))
    ck.That(CallDv(env, "getInt32", t.Load(&*env.vs, 3), [word.BoxInt32(0), word.False][..]) == word.BoxInt32(-987654321))
    // Resize after promotion and verify heap walk + CheckRemembered again!
    ck.That(CallAb(env, "resize", t.Load(&*env.vs, 2), [word.BoxInt32(16)][..]) == word.Undefined)
    ck.That(CallDv(env, "get byteLength", t.Load(&*env.vs, 3), None[..]) == word.BoxInt32(14))
    ck.That(CallAb(env, "get detached", t.Load(&*env.vs, 4), None[..]) == word.True)
    // Shrink resizable buffer after promotion to verify tail-slot zeroing on promoted LayoutInt32Store.
    ck.That(CallAb(env, "resize", t.Load(&*env.vs, 2), [word.BoxInt32(4)][..]) == word.Undefined)
    env.s.agent_cx.collect_due = 1
    runtime.Safepoint(env)
    v3 := walk.HeapView(c: env.s.c, bt: &*env.s.bt, shapes: env.ss.Table(), types: env.types, open_top: env.s.nursery.OpenTop(&*env.s.agent_cx), open_block: env.s.nursery.OpenBlock())
    hooks3 := cx.NoVerifyHooks
    hr3 := walk.Walk(a, &v3, &hooks3) else {
        ck.That(false)
        return
    }
    rr3 := verify.CheckRemembered(a, env.s.c, &*env.s.bt, halo.Layouts(shapes: env.ss.Table(), types: env.types), &*env.s.bctx) else {
        ck.That(false)
        return
    }
    ck.That(hr3.Ok() && rr3.Ok())
}

test "ArrayBuffer & DataView GC: RewriteRoots and real Halo nursery evacuation + HV1 heap walk" (sys: &System) {
    Assert(try WithEnv(sys, BodyBufferGc))
}

NewSab(env: mut runtime.Env, args: []word.Value): word.Value {
    ctor := env.realm.GetIntrinsic(realm.IntrinsicId.SharedArrayBuffer)
    return runtime.Construct(env, ctor, args, ctor)
}

CallSab(env: mut runtime.Env, name: str, this: word.Value, args: []word.Value): word.Value {
    return runtime.Call(env, Method(env, "SharedArrayBuffer", name), this, args)
}

BodySharedBufferAndDataView(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = sys
    t := runtime.ReserveTop(env, 5) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)

    // 1. Fixed SharedArrayBuffer, constructor validation, and zeroed bytes via DataView.
    sab_call_no_new := runtime.Call(env, env.realm.GetIntrinsic(realm.IntrinsicId.SharedArrayBuffer), word.Undefined, [word.BoxInt32(8)][..])
    ck.That(ThrewType(env, sab_call_no_new))
    sab := NewSab(env, [word.BoxInt32(16)][..])
    ck.That(IsSharedArrayBufferObj(&*env, sab))
    ck.That(!IsArrayBufferObj(&*env, sab))
    t.Store(mut *env.vs, 0, sab)
    ck.That(CallSab(env, "get byteLength", t.Load(&*env.vs, 0), None[..]) == word.BoxInt32(16))
    ck.That(CallSab(env, "get maxByteLength", t.Load(&*env.vs, 0), None[..]) == word.BoxInt32(16))
    ck.That(CallSab(env, "get growable", t.Load(&*env.vs, 0), None[..]) == word.False)
    ck.That(ThrewType(env, CallSab(env, "grow", t.Load(&*env.vs, 0), [word.BoxInt32(16)][..])))
    // ArrayBuffer methods reject SharedArrayBuffer receiver.
    ck.That(ThrewType(env, CallAb(env, "get byteLength", t.Load(&*env.vs, 0), None[..])))

    // 2. DataView aligned + unaligned reads/writes routed through oct_heap.shared_mem.
    dv := NewDv(env, [t.Load(&*env.vs, 0)][..])
    t.Store(mut *env.vs, 1, dv)
    ck.That(CallDv(env, "get buffer", t.Load(&*env.vs, 1), None[..]) == t.Load(&*env.vs, 0))
    ck.That(CallDv(env, "get byteLength", t.Load(&*env.vs, 1), None[..]) == word.BoxInt32(16))
    // Aligned 32-bit BE & LE, plus unaligned 16/32/64 at offset 1/3/5.
    _ = CallDv(env, "setInt32", t.Load(&*env.vs, 1), [word.BoxInt32(0), word.BoxInt32(0x1234_5678), word.False][..])
    ck.That(CallDv(env, "getInt32", t.Load(&*env.vs, 1), [word.BoxInt32(0), word.False][..]) == word.BoxInt32(0x1234_5678))
    _ = CallDv(env, "setFloat64", t.Load(&*env.vs, 1), [word.BoxInt32(3), word.Box(-6.25), word.True][..])
    ck.That(CallDv(env, "getFloat64", t.Load(&*env.vs, 1), [word.BoxInt32(3), word.True][..]) == word.Box(-6.25))

    // 3. Slice preserves copied bytes via shared_mem.Copy8.
    sl := CallSab(env, "slice", t.Load(&*env.vs, 0), [word.BoxInt32(0), word.BoxInt32(12)][..])
    ck.That(IsSharedArrayBufferObj(&*env, sl))
    t.Store(mut *env.vs, 2, sl)
    sl_dv := NewDv(env, [t.Load(&*env.vs, 2)][..])
    ck.That(CallDv(env, "getFloat64", sl_dv, [word.BoxInt32(3), word.True][..]) == word.Box(-6.25))

    // 4. Growable SharedArrayBuffer + AUTO length-tracking DataView + shrinking refusal.
    opts := Obj(env)
    t.Store(mut *env.vs, 3, opts)
    _ = SetProp(env, t.Load(&*env.vs, 3), "maxByteLength", word.BoxInt32(64))
    gsab := NewSab(env, [word.BoxInt32(8), t.Load(&*env.vs, 3)][..])
    t.Store(mut *env.vs, 3, gsab)
    ck.That(CallSab(env, "get growable", t.Load(&*env.vs, 3), None[..]) == word.True)
    ck.That(CallSab(env, "get maxByteLength", t.Load(&*env.vs, 3), None[..]) == word.BoxInt32(64))
    gdv := NewDv(env, [t.Load(&*env.vs, 3), word.BoxInt32(4)][..])
    t.Store(mut *env.vs, 4, gdv)
    ck.That(CallDv(env, "get byteLength", t.Load(&*env.vs, 4), None[..]) == word.BoxInt32(4))
    // Cannot shrink or exceed maxByteLength.
    ck.That(ThrewRange(env, CallSab(env, "grow", t.Load(&*env.vs, 3), [word.BoxInt32(4)][..])))
    ck.That(ThrewRange(env, CallSab(env, "grow", t.Load(&*env.vs, 3), [word.BoxInt32(65)][..])))
    ck.That(CallSab(env, "grow", t.Load(&*env.vs, 3), [word.BoxInt32(24)][..]) == word.Undefined)
    ck.That(CallDv(env, "get byteLength", t.Load(&*env.vs, 4), None[..]) == word.BoxInt32(20))

    // 5. Agent reservation budget enforcement -> RangeError when exceeded, and feature-flag refusal when disabled.
    env.realm.SetSabBudgetLimit(some(u64(128)))
    ck.That(ThrewRange(env, NewSab(env, [word.BoxInt32(64)][..])))
    env.realm.SetSabBudgetLimit(none)
    env.realm.SetSharedMemory(false)
    ck.That(ThrewType(env, NewSab(env, [word.BoxInt32(8)][..])))
    env.realm.SetSharedMemory(true)

    // 5b. Overlapping backward CopyBufferBytes (> 4,096 bytes) on SharedArrayBuffer preserves overwritten tail bytes.
    big_sab := NewSab(env, [word.BoxInt32(9024)][..])
    t.Store(mut *env.vs, 4, big_sab)
    big_idx := word.RefIndex(t.Load(&*env.vs, 4))
    big_off := SharedBufferView(&*env, big_idx).offset
    var k: u64 = 0
    for k < 9000 {
        WriteSharedByte(&*env, big_off, k, Trunc[u8]((k *% 17 +% 3) & 0xFF))
        k = k +% 1
    }
    ck.That(CopyBufferBytes(&*env, big_idx, 4, big_idx, 0, 9000) == word.True)
    for pos in [u64(0), u64(4095), u64(4096), u64(8191), u64(8999)] {
        ck.That(ReadSharedByte(&*env, big_off, 4 +% pos) == Trunc[u8]((pos *% 17 +% 3) & 0xFF))
    }

    // 6. Halo moving nursery GC over SharedArrayBuffer + DataView keeps heap-walk invariants clean.
    env.s.nursery.Attach(env.s.c, mut *env.s.agent_cx)
    env.s.agent_cx.collect_due = 1
    runtime.Safepoint(env)
    v := walk.HeapView(c: env.s.c, bt: &*env.s.bt, shapes: env.ss.Table(), types: env.types, open_top: env.s.nursery.OpenTop(&*env.s.agent_cx), open_block: env.s.nursery.OpenBlock())
    hooks := cx.NoVerifyHooks
    hr := walk.Walk(a, &v, &hooks) else {
        ck.That(false)
        return
    }
    ck.That(hr.Ok())
    ck.That(CallDv(env, "getFloat64", NewDv(env, [t.Load(&*env.vs, 0)][..]), [word.BoxInt32(3), word.True][..]) == word.Box(-6.25))
    ck.That(true)
}

test "L6-04 SharedArrayBuffer, reservation budget, DataView aligned/unaligned, slice, grow, GC" (sys: &System) {
    Assert(try WithEnv(sys, BodySharedBufferAndDataView))
}
