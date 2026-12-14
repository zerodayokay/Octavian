// Why: structured serialization and deserialization must satisfy HTML cloning semantics, cycle/depth limits, untrusted-wire safety, and moving-GC invariants.
// What: test harness (WithEnv, EnvOnHeap) and 23 unit, transfer, SharedArrayBuffer, TagPublicRef, fuzz, and moving-GC tests for oct_exec.serialize.
// How: runs serialize/deserialize roundtrips across primitives, built-ins, typed views, deep chains, malformed streams, and Halo nursery evacuations.

import builtins.array
import builtins.bigint
import builtins.buffer
import builtins.collections
import builtins.date
import builtins.errors
import builtins.object
import builtins.proxy
import builtins.regexp
import builtins.typedarray
import oct_base.hash
import oct_heap.barrier
import oct_heap.cage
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
import oct_object.symbol
import oct_object.value
import oct_platform.vm
import runtime
import std.build
import std.fs
import std.math
import std.testing
import tuning

const TestSecret: hash.Secret = hash.Secret(k0: 0x5345_5249_414C_3031, k1: 0x434C_4F4E_455F_5432)
const TestAgent: u32 = 1

type Body = fn(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks): void

view struct Run {
    body: Body
    sys: &System
    ck: string.Checks
}

WithEnv(sys: &System, body: Body): string.HeapError!bool {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var no_input: [1]u8 = [0]
    var run := Run(body: body, sys: sys, ck: string.Checks.New())
    try string.RunOnHeap(&a, no_input[0..0], TestSecret, EnvOnHeap, mut run)
    return run.ck.AllHeld()
}

// Callback indices in `Natives`.
const CbErrStackGet: u32 = 0
const CbErrStackSet: u32 = 1
const CbLogAndReturn: u32 = 2
const CbThrowRange: u32 = 3
const CbDetachBuf: u32 = 4
const CbRewriteAndReturn: u32 = 5
const CbSafepointGcAndReturn: u32 = 6
const CbNoop: u32 = 7

/// Callback 2: logs `callee.tag` into `callee.log` array and returns `callee.ret`.
TestLogAndReturn(env: mut runtime.Env, fp: u64): word.Value {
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
    return Prop(env, t.Load(&*env.vs, 0), "ret")
}

/// Callback 3: throws RangeError.
TestThrowRange(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "getter range error")
}

/// Callback 4: detaches `callee.buf` and returns `callee.ret`.
TestDetachBuf(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 0, 1) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.CalleeArg(&*env, fp))
    buf := Prop(env, t.Load(&*env.vs, 0), "buf")
    if word.IsObject(buf) {
        _ = buffer.DetachArrayBuffer(env, word.RefIndex(buf))
    }
    return Prop(env, t.Load(&*env.vs, 0), "ret")
}

/// Callback 5: calls `runtime.RewriteRoots(callee.from -> callee.to)` once and returns `callee.ret`.
TestRewriteAndReturn(env: mut runtime.Env, fp: u64): word.Value {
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
        _ = SetProp(env, t.Load(&*env.vs, 0), "moved", word.BoxInt32(Trunc[i32](Cast[u64](n))))
    }
    return Prop(env, t.Load(&*env.vs, 0), "ret")
}

/// Callback 6: forces a real Halo nursery evacuation mid-serialization and returns `callee.ret`.
TestSafepointGcAndReturn(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 0, 1) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.CalleeArg(&*env, fp))
    env.s.agent_cx.collect_due = 1
    runtime.Safepoint(env)
    return Prop(env, t.Load(&*env.vs, 0), "ret")
}

/// Callback 7: simple function returning undefined.
TestNoop(env: mut runtime.Env, fp: u64): word.Value {
    _ = env
    _ = fp
    return word.Undefined
}

const Natives: [8]runtime.NativeFn = [
    errors.ErrorStackGetterNative,
    errors.ErrorStackSetterNative,
    TestLogAndReturn,
    TestThrowRange,
    TestDetachBuf,
    TestRewriteAndReturn,
    TestSafepointGcAndReturn,
    TestNoop,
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
    var r1 := try realm.Realm.NewWithStores(a, &ss, none, 1, 0, TestAgent, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), TestSecret, s.c, 256)
    defer {
        _ = r1.ReleaseWithData(s.c, s.tbl)
    }
    r1.SetSharedMemory(true)
    names := try runtime.InternNames(mut *s, henv.atoms)
    var vs := try stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes)
    defer vs.Release()
    var ct := try trusted.CodeTable.New(1024, 1024)
    defer ct.Release()
    if !runtime.StartAgentLimits(mut *s.agent_cx, henv.pk, &vs) {
        fail vm.Unsupported
    }
    ns := Natives
    natives := try runtime.RegisterNatives(mut ct, &ns)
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
        realm.IntrinsicId.BooleanProto,
        realm.IntrinsicId.BigIntProto,
        realm.IntrinsicId.SymbolProto,
        realm.IntrinsicId.DateProto,
        realm.IntrinsicId.RegExpProto,
        realm.IntrinsicId.MapProto,
        realm.IntrinsicId.SetProto,
        realm.IntrinsicId.ArrayBufferProto,
        realm.IntrinsicId.SharedArrayBufferProto,
        realm.IntrinsicId.SharedArrayBuffer,
        realm.IntrinsicId.DataViewProto,
        realm.IntrinsicId.ArrayBuffer,
        realm.IntrinsicId.ErrorProto,
        realm.IntrinsicId.Int8ArrayProto,
        realm.IntrinsicId.Uint8ArrayProto,
        realm.IntrinsicId.Uint8ClampedArrayProto,
        realm.IntrinsicId.Int16ArrayProto,
        realm.IntrinsicId.Uint16ArrayProto,
        realm.IntrinsicId.Int32ArrayProto,
        realm.IntrinsicId.Uint32ArrayProto,
        realm.IntrinsicId.Float16ArrayProto,
        realm.IntrinsicId.Float32ArrayProto,
        realm.IntrinsicId.Float64ArrayProto,
        realm.IntrinsicId.BigInt64ArrayProto,
        realm.IntrinsicId.BigUint64ArrayProto,
    ] {
        o := try NewPlain(env, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto))
        if !env.realm.SetIntrinsic(id, word.EncodeObjectUnchecked(o)) {
            return false
        }
    }
    // Array.prototype.
    sid := try env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceArray, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), 0, 1, env.realm.Subspace(), 0))
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    ap := try exotic.ArrayCreate(mut h, sid, &rec, 0)
    if !env.realm.SetIntrinsic(realm.IntrinsicId.ArrayProto, word.EncodeObjectUnchecked(ap)) {
        return false
    }
    // Error.prototype and NativeError prototypes.
    ep := env.realm.GetIntrinsic(realm.IntrinsicId.ErrorProto)
    _ = SetProp(env, ep, "name", Str(env, "Error"))
    _ = SetProp(env, ep, "message", Str(env, ""))
    stack_atom := try env.s.InternBytes(env.atoms, "stack".AsBytes())
    sget := FnObj(env, CbErrStackGet, false)
    sset := FnObj(env, CbErrStackSet, false)
    _ = runtime.DefineOwnProperty(env, word.RefIndex(ep), prop.AtomPropertyKey(env.s.Cells(), stack_atom), &runtime.AccessorDescriptor(sget, sset, shape.AttrConfigurable))
    sub_errs: [6](id: realm.IntrinsicId, name: str) = [
        (id: realm.IntrinsicId.EvalErrorProto, name: "EvalError"),
        (id: realm.IntrinsicId.RangeErrorProto, name: "RangeError"),
        (id: realm.IntrinsicId.ReferenceErrorProto, name: "ReferenceError"),
        (id: realm.IntrinsicId.SyntaxErrorProto, name: "SyntaxError"),
        (id: realm.IntrinsicId.TypeErrorProto, name: "TypeError"),
        (id: realm.IntrinsicId.UriErrorProto, name: "URIError"),
    ]
    for e in sub_errs {
        o := try NewPlain(env, realm.EncodeIntrinsicProto(realm.IntrinsicId.ErrorProto))
        ov := word.EncodeObjectUnchecked(o)
        if !env.realm.SetIntrinsic(e.id, ov) {
            return false
        }
        _ = SetProp(env, ov, "name", Str(env, e.name))
        _ = SetProp(env, ov, "message", Str(env, ""))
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
    o := try closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, &closure.NoSlots)
    return o.idx
}

FnObj(env: mut runtime.Env, i: u32, ctor: bool): word.Value {
    t := if ctor { cell.InstanceFunction } else { cell.InstanceMethodFunction }
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(t, realm.EncodeIntrinsicProto(realm.IntrinsicId.FunctionProto), 0, Trunc[u8](closure.FunctionInternalWords(0)), env.realm.Subspace(), 0)) else {
        return word.Undefined
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    f := closure.NewFunction(mut h, sid, &rec, env.natives.Index(i), word.Undefined, &closure.NoSlots) else {
        return word.Undefined
    }
    return word.EncodeObjectUnchecked(f)
}

Str(env: mut runtime.Env, s: str): word.Value {
    idx := env.s.NewFlat(s.AsBytes()) else {
        return word.Undefined
    }
    return word.EncodeStringUnchecked(idx)
}

StrEq(env: mut runtime.Env, v: word.Value, want: str): bool {
    if !word.IsString(v) {
        return false
    }
    flat := env.s.Flatten(word.RefIndex(v)) else {
        return false
    }
    cl := env.s.Cells()
    span := cl.SpanOf(flat) else {
        return false
    }
    bs := cl.SpanBytes(span) else {
        return false
    }
    want_bs := want.AsBytes()
    if bs.Len() != want_bs.Len() {
        return false
    }
    for i in 0..bs.Len() {
        if bs[i] != want_bs[i] {
            return false
        }
    }
    return true
}

StrBytesEq(env: mut runtime.Env, v: word.Value, want: []u8): bool {
    if !word.IsString(v) {
        return false
    }
    flat := env.s.Flatten(word.RefIndex(v)) else {
        return false
    }
    cl := env.s.Cells()
    span := cl.SpanOf(flat) else {
        return false
    }
    bs := cl.SpanBytes(span) else {
        return false
    }
    if bs.Len() != want.Len() {
        return false
    }
    for i in 0..bs.Len() {
        if bs[i] != want[i] {
            return false
        }
    }
    return true
}

Obj(env: mut runtime.Env): word.Value {
    return runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
}

Arr(env: mut runtime.Env, len: u64): word.Value {
    return NewArrayWithLen(env, len)
}

SetProp(env: mut runtime.Env, obj: word.Value, name: str, v: word.Value): bool {
    atom := env.s.InternBytes(env.atoms, name.AsBytes()) else {
        return false
    }
    return !word.IsSentinel(runtime.GenericDefineNamed(env, obj, atom, v))
}

SetIdx(env: mut runtime.Env, obj: word.Value, idx: u32, v: word.Value): bool {
    return !word.IsSentinel(runtime.DefineOwnProperty(env, word.RefIndex(obj), prop.PropertyKey.Index(i: idx), &runtime.DataDescriptor(v, shape.AttrDefaultData)))
}

Prop(env: mut runtime.Env, obj: word.Value, name: str): word.Value {
    atom := env.s.InternBytes(env.atoms, name.AsBytes()) else {
        return word.Exc
    }
    return runtime.GenericGetNamed(env, obj, atom)
}

HasOwn(env: mut runtime.Env, obj: word.Value, name: str): bool {
    atom := env.s.InternBytes(env.atoms, name.AsBytes()) else {
        return false
    }
    d := runtime.GetOwnProperty(env, word.RefIndex(obj), prop.AtomPropertyKey(env.s.Cells(), atom)) else {
        return false
    }
    return d.IsSome()
}

HasOwnIdx(env: mut runtime.Env, obj: word.Value, idx: u32): bool {
    d := runtime.GetOwnProperty(env, word.RefIndex(obj), prop.PropertyKey.Index(i: idx)) else {
        return false
    }
    return d.IsSome()
}

RoundTrip(env: mut runtime.Env, a: &Arena, v: word.Value): word.Value {
    rec := StructuredSerializeInternal(env, a, v, false) else {
        return if runtime.TermPending(&*env) { word.Term } else { word.Exc }
    }
    return StructuredDeserialize(env, &rec)
}

AssertDataCloneError(env: mut runtime.Env, ck: mut string.Checks, v: word.Value) {
    ck.That(v == word.Exc)
    pending := env.s.agent_cx.pending
    ck.That(word.IsObject(pending))
    if word.IsObject(pending) {
        ck.That(object.InstanceTypeOf(env, word.RefIndex(pending)) == cell.InstanceError)
        ck.That(runtime.GetPrototypeOf(env, word.RefIndex(pending)) == env.realm.GetIntrinsic(realm.IntrinsicId.TypeErrorProto))
        ck.That(StrEq(env, Prop(env, pending, "name"), "DataCloneError"))
    }
    env.s.agent_cx.pending = word.Undefined
}

NewAbVal(env: mut runtime.Env, byte_len: u64, resizable: bool, max_len: u64): word.Value {
    t := runtime.ReserveTop(env, 3) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, env.realm.GetIntrinsic(realm.IntrinsicId.ArrayBuffer))
    return buffer.AllocateArrayBuffer(env, &t, 0, 1, 2, byte_len, resizable, max_len)
}

NewDvVal(env: mut runtime.Env, ab: word.Value, offset: u64, byte_len_opt: ?u64): word.Value {
    t := runtime.ReserveTop(env, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, ab)
    t.Store(mut *env.vs, 1, word.Undefined)
    if !buffer.AllocWithProto(env, &t, 1, 1, cell.InstanceDataView, 3, realm.IntrinsicId.DataViewProto) {
        return word.Exc
    }
    dv_idx := word.RefIndex(t.Load(&*env.vs, 1))
    ab_idx := word.RefIndex(t.Load(&*env.vs, 0))
    ab_len := buffer.AnyBufferByteLength(&*env, ab_idx)
    bl := byte_len_opt else {
        if buffer.IsFixedLengthAnyBuffer(&*env, ab_idx) { ab_len -% offset } else { buffer.AutoByteLength }
    }
    _ = env.s.bt.CellStoreValue(env.s.c, dv_idx, buffer.DataViewCellBytes, buffer.OffDataViewByteOffset, offset)
    _ = env.s.bt.CellStoreValue(env.s.c, dv_idx, buffer.DataViewCellBytes, buffer.OffDataViewByteLength, bl)
    var h := runtime.HeapOf(mut *env.s)
    _ = h.InitValue(dv_idx, buffer.DataViewCellBytes, buffer.OffDataViewBuffer, t.Load(&*env.vs, 0))
    return t.Load(&*env.vs, 1)
}

NewTaVal(env: mut runtime.Env, kind: typedarray.TypedArrayKind, ab: word.Value, offset: u64, arr_len_opt: ?u64): word.Value {
    t := runtime.ReserveTop(env, 3) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, ab)
    t.Store(mut *env.vs, 2, word.Undefined)
    if !typedarray.AllocTypedArrayCell(env, &t, 1, 2, kind) {
        return word.Exc
    }
    spec := typedarray.SpecOf(kind)
    ta_idx := word.RefIndex(t.Load(&*env.vs, 1))
    ab_idx := word.RefIndex(t.Load(&*env.vs, 0))
    ab_len := buffer.AnyBufferByteLength(&*env, ab_idx)
    var bl := typedarray.AutoLength
    var al := typedarray.AutoLength
    if explicit_len := arr_len_opt {
        al = explicit_len
        bl = explicit_len << spec.elem_shift
    } else if buffer.IsFixedLengthAnyBuffer(&*env, ab_idx) {
        bl = ab_len -% offset
        al = bl >> spec.elem_shift
    }
    _ = env.s.bt.CellStoreValue(env.s.c, ta_idx, typedarray.TypedArrayCellBytes, typedarray.OffTaByteOffset, offset)
    _ = env.s.bt.CellStoreValue(env.s.c, ta_idx, typedarray.TypedArrayCellBytes, typedarray.OffTaByteLength, bl)
    _ = env.s.bt.CellStoreValue(env.s.c, ta_idx, typedarray.TypedArrayCellBytes, typedarray.OffTaArrayLength, al)
    var h := runtime.HeapOf(mut *env.s)
    _ = h.StoreValue(ta_idx, typedarray.TypedArrayCellBytes, typedarray.OffTaBuffer, t.Load(&*env.vs, 0))
    return t.Load(&*env.vs, 1)
}

NewMapVal(env: mut runtime.Env): word.Value {
    t := runtime.ReserveTop(env, 1) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    if !AllocCollectionCell(env, &t, 0, cell.InstanceMap, realm.IntrinsicId.MapProto) {
        return word.Exc
    }
    return t.Load(&*env.vs, 0)
}

NewSetVal(env: mut runtime.Env): word.Value {
    t := runtime.ReserveTop(env, 1) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    if !AllocCollectionCell(env, &t, 0, cell.InstanceSet, realm.IntrinsicId.SetProto) {
        return word.Exc
    }
    return t.Load(&*env.vs, 0)
}

MapPutVal(env: mut runtime.Env, m: word.Value, k: word.Value, v: word.Value) {
    t := runtime.ReserveTopWith(env, &[m, k, v]) else {
        return
    }
    defer runtime.Release(env, t)
    _ = CollectionPut(env, &t, 0, 1, 2, StrideMap)
}

SetAddVal(env: mut runtime.Env, s: word.Value, v: word.Value) {
    t := runtime.ReserveTopWith(env, &[s, v, word.Undefined]) else {
        return
    }
    defer runtime.Release(env, t)
    _ = CollectionPut(env, &t, 0, 1, 2, StrideSet)
}

NewDateVal(env: mut runtime.Env, tv: f64): word.Value {
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceDate, realm.EncodeIntrinsicProto(realm.IntrinsicId.DateProto), 4, 1, env.realm.Subspace(), 0)) else {
        return word.Exc
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, &closure.NoSlots) else {
        return word.Exc
    }
    _ = h.InitValue(o.idx, o.size, cage.ObjectHeaderBytes, value.FromNumber(tv))
    return word.EncodeObjectUnchecked(o.idx)
}

NewErrorVal(env: mut runtime.Env, proto: realm.IntrinsicId, msg_opt: ?str): word.Value {
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceError, realm.EncodeIntrinsicProto(proto), 3, 2, env.realm.Subspace(), 0)) else {
        return word.Exc
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedAny, &closure.NoSlots) else {
        return word.Exc
    }
    _ = h.StoreRaw64(o.idx, o.size, runtime.OffErrorData, runtime.ErrorStateUncaptured)
    _ = h.InitValue(o.idx, o.size, runtime.OffErrorValue, word.Undefined)
    ev := word.EncodeObjectUnchecked(o.idx)
    if m := msg_opt {
        t := runtime.ReserveTopWith(env, &[ev]) else {
            return word.Exc
        }
        defer runtime.Release(env, t)
        ms := Str(env, m)
        _ = runtime.DefineOwnProperty(env, word.RefIndex(t.Load(&*env.vs, 0)), prop.AtomPropertyKey(env.s.Cells(), env.names.message), &runtime.DataDescriptor(ms, errors.HiddenAttrs))
        return t.Load(&*env.vs, 0)
    }
    return ev
}

// ---- Test 1: Primitives ----

BodyPrimitives(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = sys
    ck.That(RoundTrip(env, a, word.Undefined) == word.Undefined)
    ck.That(RoundTrip(env, a, word.Null) == word.Null)
    ck.That(RoundTrip(env, a, word.True) == word.True)
    ck.That(RoundTrip(env, a, word.False) == word.False)

    // Int32 boundaries & normal ints.
    for n in [i32(0), 1, -1, 42, -2147483648, 2147483647] {
        w := RoundTrip(env, a, word.BoxInt32(n))
        ck.That(word.IsInt32(w) && word.UnboxInt32(w) == n)
    }
    // Doubles: -0.0, +0.0, NaN, Inf, -Inf, fractional.
    nz := RoundTrip(env, a, word.Box(-0.0))
    ck.That(value.IsNegZero(nz))
    pz := RoundTrip(env, a, word.Box(0.0))
    ck.That(!value.IsNegZero(pz) && value.NumberValue(pz) == 0.0)
    nan_w := RoundTrip(env, a, word.Box(math.Nan))
    ck.That(word.IsNumber(nan_w) && math.IsNan(value.NumberValue(nan_w)))
    inf_w := RoundTrip(env, a, word.Box(1.0 / 0.0))
    ck.That(value.NumberValue(inf_w) == (1.0 / 0.0))
    ninf_w := RoundTrip(env, a, word.Box(-1.0 / 0.0))
    ck.That(value.NumberValue(ninf_w) == (-1.0 / 0.0))
    pi_w := RoundTrip(env, a, word.Box(3.141592653589793))
    ck.That(value.NumberValue(pi_w) == 3.141592653589793)

    // Strings: empty, ASCII, UTF-8 multi-byte, lone surrogate WTF-8, rope, slice.
    for text in ["", "hello world", "café 🚀 日本語"] {
        sw := RoundTrip(env, a, Str(env, text))
        ck.That(StrEq(env, sw, text))
    }
    // Lone surrogate WTF-8: "a" + U+D800 (ED A0 80) + "b"
    lone_bytes: [5]u8 = [0x61, 0xED, 0xA0, 0x80, 0x62]
    lone_idx := env.s.NewFlat(&lone_bytes) else {
        ck.That(false)
        return
    }
    lone_rt := RoundTrip(env, a, word.EncodeStringUnchecked(lone_idx))
    ck.That(StrBytesEq(env, lone_rt, &lone_bytes))
    // Rope string (> 32 bytes concat).
    p1 := env.s.NewFlat("abcdefghijklmnopqrstuvwxyz0123456789".AsBytes()) else {
        ck.That(false)
        return
    }
    p2 := env.s.NewFlat("_ABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789".AsBytes()) else {
        ck.That(false)
        return
    }
    rope_idx := env.s.Concat(p1, p2) else {
        ck.That(false)
        return
    }
    rope_rt := RoundTrip(env, a, word.EncodeStringUnchecked(rope_idx))
    ck.That(StrEq(env, rope_rt, "abcdefghijklmnopqrstuvwxyz0123456789_ABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789"))

    // BigInts: 0n, 1n, -1n, multi-limb positive & negative.
    z_bi := RoundTrip(env, a, bigint.ZeroBigInt(env))
    ck.That(word.IsBigInt(z_bi) && collections.SameValueZero(&*env, z_bi, bigint.ZeroBigInt(env)))
    neg_limbs: [3]u64 = [0xDEAD_BEEF_CAFE_BABE, 0x1234_5678_9ABC_DEF0, 0x7FFF_FFFF_FFFF_FFFF]
    big_src := bigint.NewBigIntWord(env, true, &neg_limbs)
    big_rt := RoundTrip(env, a, big_src)
    ck.That(word.IsBigInt(big_rt) && collections.SameValueZero(&*env, big_rt, big_src))
}

test "Serialize primitives: undefined, null, booleans, int32, doubles, -0, NaN, strings, BigInts" (sys: &System) {
    Assert(try WithEnv(sys, BodyPrimitives))
}

// ---- Test 2: Boxed wrappers ----

BodyWrappers(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = sys
    bw := runtime.ToObject(env, word.True)
    bw_rt := RoundTrip(env, a, bw)
    ck.That(bw_rt != bw && object.InstanceTypeOf(env, word.RefIndex(bw_rt)) == cell.InstanceBooleanWrapper)
    ck.That((object.PrimitiveData(env, word.RefIndex(bw_rt), cell.InstanceBooleanWrapper) else { word.Undefined }) == word.True)

    nw := runtime.ToObject(env, word.Box(-0.0))
    nw_rt := RoundTrip(env, a, nw)
    ck.That(nw_rt != nw && object.InstanceTypeOf(env, word.RefIndex(nw_rt)) == cell.InstanceNumberWrapper)
    nw_inner := object.PrimitiveData(env, word.RefIndex(nw_rt), cell.InstanceNumberWrapper) else { word.Undefined }
    ck.That(value.IsNegZero(nw_inner))

    sw := runtime.ToObject(env, Str(env, "boxed-str"))
    sw_rt := RoundTrip(env, a, sw)
    ck.That(sw_rt != sw && object.InstanceTypeOf(env, word.RefIndex(sw_rt)) == cell.InstanceStringWrapper)
    sw_inner := object.PrimitiveData(env, word.RefIndex(sw_rt), cell.InstanceStringWrapper) else { word.Undefined }
    ck.That(StrEq(env, sw_inner, "boxed-str"))
    ck.That(Prop(env, sw_rt, "length") == word.BoxInt32(9))

    limbs: [2]u64 = [0x1111_2222_3333_4444, 0x5555_6666_7777_8888]
    bi := bigint.NewBigIntWord(env, false, &limbs)
    t := runtime.ReserveTopWith(env, &[bi]) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceBigIntWrapper, realm.EncodeIntrinsicProto(realm.IntrinsicId.BigIntProto), 0, 1, env.realm.Subspace(), 0)) else {
        ck.That(false)
        return
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    bo := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, &closure.NoSlots) else {
        ck.That(false)
        return
    }
    _ = h.InitValue(bo.idx, bo.size, object.OffPrimitiveData, t.Load(&*env.vs, 0))
    biw := word.EncodeObjectUnchecked(bo.idx)
    biw_rt := RoundTrip(env, a, biw)
    ck.That(biw_rt != biw && object.InstanceTypeOf(env, word.RefIndex(biw_rt)) == cell.InstanceBigIntWrapper)
    biw_inner := object.PrimitiveData(env, word.RefIndex(biw_rt), cell.InstanceBigIntWrapper) else { word.Undefined }
    ck.That(collections.SameValueZero(&*env, biw_inner, t.Load(&*env.vs, 0)))
}

test "Serialize boxed wrappers: Boolean, Number, String, BigInt" (sys: &System) {
    Assert(try WithEnv(sys, BodyWrappers))
}

// ---- Test 3: Date & RegExp ----

BodyDateRegExp(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = sys
    for tv in [0.0, 1700000000000.0, -8640000000000000.0, 8640000000000000.0] {
        d := NewDateVal(env, tv)
        d_rt := RoundTrip(env, a, d)
        ck.That(d_rt != d)
        dr := date.ThisDate(env, d_rt) else {
            ck.That(false)
            return
        }
        ck.That(date.DateValue(env, dr) == tv)
    }
    inv := NewDateVal(env, math.Nan)
    inv_rt := RoundTrip(env, a, inv)
    inv_r := date.ThisDate(env, inv_rt) else {
        ck.That(false)
        return
    }
    ck.That(math.IsNan(date.DateValue(env, inv_r)))

    re := regexp.RegExpCreate(env, Str(env, "^(foo)+[0-9]$"), Str(env, "igmy"))
    ck.That(word.IsObject(re))
    // Mutate lastIndex to 7; deserialized RegExp must reset lastIndex to 0.
    _ = SetProp(env, re, "lastIndex", word.BoxInt32(7))
    re_rt := RoundTrip(env, a, re)
    ck.That(re_rt != re && object.InstanceTypeOf(env, word.RefIndex(re_rt)) == cell.InstanceRegExp)
    ref := regexp.ThisRegExp(env, re_rt) else {
        ck.That(false)
        return
    }
    ck.That(StrEq(env, regexp.OriginalSource(env, ref), "^(foo)+[0-9]$"))
    flags_str := regexp.FormatCanonicalFlags(env, regexp.FlagsMask(env, ref))
    ck.That(StrEq(env, flags_str, "gimy"))
    ck.That(Prop(env, re_rt, "lastIndex") == word.BoxInt32(0))
}

test "Serialize Date and RegExp" (sys: &System) {
    Assert(try WithEnv(sys, BodyDateRegExp))
}

// ---- Test 4: Plain Object, getters (SZ7), and Array ----

BodyObjectArray(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = sys
    o := Obj(env)
    _ = SetProp(env, o, "b", word.BoxInt32(2))
    _ = SetIdx(env, o, 3, Str(env, "three"))
    _ = SetProp(env, o, "a", word.True)
    // Non-enumerable property must NOT be cloned.
    hidden_atom := env.s.InternBytes(env.atoms, "hidden".AsBytes()) else {
        ck.That(false)
        return
    }
    _ = runtime.DefineOwnProperty(env, word.RefIndex(o), prop.AtomPropertyKey(env.s.Cells(), hidden_atom), &runtime.DataDescriptor(word.BoxInt32(99), shape.AttrWritable))
    // Symbol-keyed property must NOT be cloned.
    var pinned := halo.PinnedSymbolAllocator.New(a, 1, 3)
    defer pinned.Close()
    hasher := cell.AgentHashGen.New(env.s.state, 1, env.s.secret)
    sym := symbol.NewSymbol(mut *env.s, mut pinned, &hasher, Str(env, "s")) else {
        ck.That(false)
        return
    }
    _ = runtime.DefineOwnProperty(env, word.RefIndex(o), prop.PropertyKey.Named(k: prop.SymbolPropertyKey(env.s.Cells(), sym)), &runtime.DataDescriptor(word.BoxInt32(88), shape.AttrDefaultData))

    o_rt := RoundTrip(env, a, o)
    ck.That(o_rt != o)
    ck.That(Prop(env, o_rt, "b") == word.BoxInt32(2))
    ck.That(Prop(env, o_rt, "a") == word.True)
    ck.That(StrEq(env, runtime.GenericGetKeyed(env, o_rt, word.BoxInt32(3)), "three"))
    ck.That(!HasOwn(env, o_rt, "hidden"))

    // SZ7: getters run in [[OwnPropertyKeys]] order and getter throw propagates.
    log := Arr(env, 0)
    gobj := Obj(env)
    _ = SetProp(env, gobj, "first", word.BoxInt32(10))
    cb1 := FnObj(env, CbLogAndReturn, false)
    _ = SetProp(env, cb1, "log", log)
    _ = SetProp(env, cb1, "tag", Str(env, "g1"))
    _ = SetProp(env, cb1, "ret", Str(env, "v1"))
    k1 := env.s.InternBytes(env.atoms, "g1".AsBytes()) else {
        ck.That(false)
        return
    }
    _ = runtime.DefineOwnProperty(env, word.RefIndex(gobj), prop.AtomPropertyKey(env.s.Cells(), k1), &runtime.AccessorDescriptor(cb1, word.Undefined, shape.AttrEnumerable | shape.AttrConfigurable))
    cb2 := FnObj(env, CbLogAndReturn, false)
    _ = SetProp(env, cb2, "log", log)
    _ = SetProp(env, cb2, "tag", Str(env, "g2"))
    _ = SetProp(env, cb2, "ret", Str(env, "v2"))
    k2 := env.s.InternBytes(env.atoms, "g2".AsBytes()) else {
        ck.That(false)
        return
    }
    _ = runtime.DefineOwnProperty(env, word.RefIndex(gobj), prop.AtomPropertyKey(env.s.Cells(), k2), &runtime.AccessorDescriptor(cb2, word.Undefined, shape.AttrEnumerable | shape.AttrConfigurable))
    g_rt := RoundTrip(env, a, gobj)
    ck.That(Prop(env, g_rt, "first") == word.BoxInt32(10))
    ck.That(StrEq(env, Prop(env, g_rt, "g1"), "v1"))
    ck.That(StrEq(env, Prop(env, g_rt, "g2"), "v2"))
    ck.That(array.ArrayLen(env, word.RefIndex(log)) == 2)
    ck.That(StrEq(env, runtime.GenericGetKeyed(env, log, word.BoxInt32(0)), "g1"))
    ck.That(StrEq(env, runtime.GenericGetKeyed(env, log, word.BoxInt32(1)), "g2"))

    // Getter throw propagates (RangeError, NOT DataCloneError).
    tobj := Obj(env)
    cb_throw := FnObj(env, CbThrowRange, false)
    _ = runtime.DefineOwnProperty(env, word.RefIndex(tobj), prop.AtomPropertyKey(env.s.Cells(), k1), &runtime.AccessorDescriptor(cb_throw, word.Undefined, shape.AttrEnumerable | shape.AttrConfigurable))
    ck.That(object.ThrewOf(env, RoundTrip(env, a, tobj), realm.IntrinsicId.RangeErrorProto))

    // Arrays: dense with explicit undefined vs sparse holes + expando.
    arr := Arr(env, 4)
    _ = SetIdx(env, arr, 0, word.BoxInt32(10))
    _ = SetIdx(env, arr, 1, word.Undefined)
    // index 2 is a hole!
    _ = SetIdx(env, arr, 3, Str(env, "end"))
    _ = SetProp(env, arr, "extra", word.True)
    arr_rt := RoundTrip(env, a, arr)
    ck.That(arr_rt != arr && array.ArrayLen(env, word.RefIndex(arr_rt)) == 4)
    ck.That(HasOwnIdx(env, arr_rt, 0) && runtime.GenericGetKeyed(env, arr_rt, word.BoxInt32(0)) == word.BoxInt32(10))
    ck.That(HasOwnIdx(env, arr_rt, 1) && runtime.GenericGetKeyed(env, arr_rt, word.BoxInt32(1)) == word.Undefined)
    ck.That(!HasOwnIdx(env, arr_rt, 2))
    ck.That(HasOwnIdx(env, arr_rt, 3) && StrEq(env, runtime.GenericGetKeyed(env, arr_rt, word.BoxInt32(3)), "end"))
    ck.That(Prop(env, arr_rt, "extra") == word.True)

    // Large sparse array.
    sparse := Arr(env, 100000)
    _ = SetIdx(env, sparse, 99999, word.BoxInt32(777))
    sparse_rt := RoundTrip(env, a, sparse)
    ck.That(array.ArrayLen(env, word.RefIndex(sparse_rt)) == 100000)
    ck.That(!HasOwnIdx(env, sparse_rt, 0) && !HasOwnIdx(env, sparse_rt, 50000))
    ck.That(runtime.GenericGetKeyed(env, sparse_rt, word.BoxInt32(99999)) == word.BoxInt32(777))
}

test "Serialize plain Object, getters (SZ7), and Array (dense, sparse, expando)" (sys: &System) {
    Assert(try WithEnv(sys, BodyObjectArray))
}

// ---- Test 5: Map & Set ----

BodyMapSet(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = sys
    m := NewMapVal(env)
    kobj := Obj(env)
    _ = SetProp(env, kobj, "id", word.BoxInt32(1))
    MapPutVal(env, m, Str(env, "alpha"), word.BoxInt32(11))
    MapPutVal(env, m, kobj, Str(env, "obj-val"))
    // Self-referential Map: m.set(m, m)
    MapPutVal(env, m, m, m)

    m_rt := RoundTrip(env, a, m)
    ck.That(m_rt != m && object.InstanceTypeOf(env, word.RefIndex(m_rt)) == cell.InstanceMap)
    ck.That(CollectionLiveCount(&*env, word.RefIndex(m_rt), StrideMap) == 3)
    no_args: [0]word.Value = []
    ck.That(runtime.Call(env, FnObj(env, CbNoop, false), m_rt, &no_args) == word.Undefined)
    // Verify insertion order [0]="alpha", [1]=cloned_kobj, [2]=m_rt.
    tbl := SerViewTable(&*env, SerTableRefOf(&*env, word.RefIndex(m_rt)), StrideMap)
    ck.That(StrEq(env, SerEntryKey(&*env, &tbl, 0), "alpha") && SerEntryVal(&*env, &tbl, 0) == word.BoxInt32(11))
    kobj_rt := SerEntryKey(&*env, &tbl, 1)
    ck.That(kobj_rt != kobj && Prop(env, kobj_rt, "id") == word.BoxInt32(1) && StrEq(env, SerEntryVal(&*env, &tbl, 1), "obj-val"))
    ck.That(SerEntryKey(&*env, &tbl, 2) == m_rt && SerEntryVal(&*env, &tbl, 2) == m_rt)

    // Set with self-reference.
    s := NewSetVal(env)
    SetAddVal(env, s, word.BoxInt32(5))
    SetAddVal(env, s, Str(env, "item"))
    SetAddVal(env, s, s)
    s_rt := RoundTrip(env, a, s)
    ck.That(s_rt != s && object.InstanceTypeOf(env, word.RefIndex(s_rt)) == cell.InstanceSet)
    ck.That(CollectionLiveCount(&*env, word.RefIndex(s_rt), StrideSet) == 3)
    stbl := SerViewTable(&*env, SerTableRefOf(&*env, word.RefIndex(s_rt)), StrideSet)
    ck.That(SerEntryKey(&*env, &stbl, 0) == word.BoxInt32(5))
    ck.That(StrEq(env, SerEntryKey(&*env, &stbl, 1), "item"))
    ck.That(SerEntryKey(&*env, &stbl, 2) == s_rt)
}

test "Serialize Map and Set" (sys: &System) {
    Assert(try WithEnv(sys, BodyMapSet))
}

// ---- Test 6: ArrayBuffer, ResizableArrayBuffer, DataView, and all 12 TypedArrays ----

BodyBuffersAndViews(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = sys
    // Fixed ArrayBuffer with bytes 0x10..0x17.
    ab := NewAbVal(env, 8, false, 8)
    store := buffer.BufferStoreIdx(&*env, word.RefIndex(ab))
    ssize := buffer.BufferStoreSize(&*env, store)
    for bi in 0..8 {
        _ = buffer.WriteByte(&*env, store, ssize, Cast[u64](bi), Trunc[u8](0x10 + bi))
    }
    ab_rt := RoundTrip(env, a, ab)
    ck.That(ab_rt != ab && !buffer.IsDetachedBuffer(&*env, word.RefIndex(ab_rt)))
    ck.That(buffer.ArrayBufferByteLength(&*env, word.RefIndex(ab_rt)) == 8)
    ck.That(buffer.IsFixedLengthArrayBuffer(&*env, word.RefIndex(ab_rt)))
    r_store := buffer.BufferStoreIdx(&*env, word.RefIndex(ab_rt))
    r_ssize := buffer.BufferStoreSize(&*env, r_store)
    for bi in 0..8 {
        ck.That(buffer.ReadByte(&*env, r_store, r_ssize, Cast[u64](bi)) == Trunc[u8](0x10 + bi))
    }

    // All 12 TypedArrays + DataView sharing one ResizableArrayBuffer inside an Array!
    rab := NewAbVal(env, 16, true, 64)
    r_st := buffer.BufferStoreIdx(&*env, word.RefIndex(rab))
    r_sz := buffer.BufferStoreSize(&*env, r_st)
    for bi in 0..16 {
        _ = buffer.WriteByte(&*env, r_st, r_sz, Cast[u64](bi), Trunc[u8](0xA0 + bi))
    }
    bundle := Arr(env, 14)
    _ = SetIdx(env, bundle, 0, NewDvVal(env, rab, 4, some(8)))
    _ = SetIdx(env, bundle, 1, NewDvVal(env, rab, 8, none)) // AUTO length-tracking DataView
    all_kinds: [12]typedarray.TypedArrayKind = [
        typedarray.TypedArrayKind.Int8,
        typedarray.TypedArrayKind.Uint8,
        typedarray.TypedArrayKind.Uint8Clamped,
        typedarray.TypedArrayKind.Int16,
        typedarray.TypedArrayKind.Uint16,
        typedarray.TypedArrayKind.Int32,
        typedarray.TypedArrayKind.Uint32,
        typedarray.TypedArrayKind.Float16,
        typedarray.TypedArrayKind.Float32,
        typedarray.TypedArrayKind.Float64,
        typedarray.TypedArrayKind.BigInt64,
        typedarray.TypedArrayKind.BigUint64,
    ]
    for ki in 0..12 {
        k := all_kinds[ki]
        // Use AUTO length-tracking for ki == 11, fixed sub-view for 0..10.
        ta := if ki == 11 {
            NewTaVal(env, k, rab, 8, none)
        } else {
            NewTaVal(env, k, rab, 8, some(1))
        }
        _ = SetIdx(env, bundle, Trunc[u32](Cast[u64](2 + ki)), ta)
    }

    b_rt := RoundTrip(env, a, bundle)
    ck.That(array.ArrayLen(env, word.RefIndex(b_rt)) == 14)
    dv0 := runtime.GenericGetKeyed(env, b_rt, word.BoxInt32(0))
    dv1 := runtime.GenericGetKeyed(env, b_rt, word.BoxInt32(1))
    dv0_w := buffer.MakeDataViewWithBufferWitnessRecord(&*env, word.RefIndex(dv0))
    dv1_w := buffer.MakeDataViewWithBufferWitnessRecord(&*env, word.RefIndex(dv1))
    ck.That(dv0_w.view_offset == 4 && dv0_w.view_byte_len == 8)
    ck.That(dv1_w.view_offset == 8 && dv1_w.view_byte_len == buffer.AutoByteLength)
    // Shared underlying ArrayBuffer identity preserved across DataViews and all 12 TypedArrays!
    cloned_buf_idx := dv0_w.buf_idx
    ck.That(cloned_buf_idx != word.RefIndex(rab))
    ck.That(dv1_w.buf_idx == cloned_buf_idx)
    meta := buffer.ReadBufferMeta(&*env, cloned_buf_idx)
    ck.That(buffer.MetaResizable(meta) && buffer.MetaByteLen(meta) == 16 && buffer.MetaMaxByteLen(meta) == 64)
    for ki in 0..12 {
        ta_v := runtime.GenericGetKeyed(env, b_rt, word.BoxInt32(Trunc[i32](2 + ki)))
        k := all_kinds[ki]
        ck.That(object.InstanceTypeOf(env, word.RefIndex(ta_v)) == typedarray.SpecOf(k).instance_type)
        w := typedarray.MakeTypedArrayWithBufferWitnessRecord(&*env, word.RefIndex(ta_v), k)
        ck.That(w.buf_idx == cloned_buf_idx && w.byte_offset == 8)
        if ki == 11 {
            ck.That(w.raw_array_len == typedarray.AutoLength && typedarray.TypedArrayLength(&w) == 1)
        } else {
            ck.That(w.raw_array_len == 1)
        }
    }
    // Check copied bytes inside cloned_buf_idx.
    cb_st := buffer.BufferStoreIdx(&*env, cloned_buf_idx)
    cb_sz := buffer.BufferStoreSize(&*env, cb_st)
    for bi in 0..16 {
        ck.That(buffer.ReadByte(&*env, cb_st, cb_sz, Cast[u64](bi)) == Trunc[u8](0xA0 + bi))
    }
}

test "Serialize ArrayBuffer, ResizableArrayBuffer, DataView, and all 12 TypedArrays" (sys: &System) {
    Assert(try WithEnv(sys, BodyBuffersAndViews))
}

// ---- Test 7: Transfer list & SZ4 rollback ----

BodyTransfer(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = sys
    ab := NewAbVal(env, 12, true, 32)
    st := buffer.BufferStoreIdx(&*env, word.RefIndex(ab))
    sz := buffer.BufferStoreSize(&*env, st)
    _ = buffer.WriteByte(&*env, st, sz, 0, 0xCA)
    _ = buffer.WriteByte(&*env, st, sz, 11, 0xFE)

    ta := NewTaVal(env, typedarray.TypedArrayKind.Uint8, ab, 0, none)
    root := Obj(env)
    _ = SetProp(env, root, "buf", ab)
    _ = SetProp(env, root, "view", ta)
    xfer_arr := Arr(env, 1)
    _ = SetIdx(env, xfer_arr, 0, ab)

    // SZ4: if value contains an uncloneable object AFTER a buffer in transfer_list, sender buffer stays attached!
    bad_root := Arr(env, 2)
    _ = SetIdx(env, bad_root, 0, ab)
    _ = SetIdx(env, bad_root, 1, FnObj(env, CbNoop, false))
    bad_rec := StructuredSerializeWithTransfer(env, a, bad_root, xfer_arr)
    ck.That(bad_rec.IsNone())
    ck.That(env.s.agent_cx.pending != word.Undefined)
    env.s.agent_cx.pending = word.Undefined
    ck.That(!buffer.IsDetachedBuffer(&*env, word.RefIndex(ab)))

    // Successful transfer detaches sender buffer and delivers bytes + resizable metadata to receiver.
    rec := StructuredSerializeWithTransfer(env, a, root, xfer_arr) else {
        ck.That(false)
        return
    }
    ck.That(buffer.IsDetachedBuffer(&*env, word.RefIndex(ab)))
    res := StructuredDeserializeWithTransfer(env, &rec)
    ck.That(!word.IsSentinel(res.value) && word.IsObject(res.transfers))
    ck.That(array.ArrayLen(env, word.RefIndex(res.transfers)) == 1)
    rx_ab := runtime.GenericGetKeyed(env, res.transfers, word.BoxInt32(0))
    ck.That(Prop(env, res.value, "buf") == rx_ab)
    rx_view := Prop(env, res.value, "view")
    rx_w := typedarray.MakeTypedArrayWithBufferWitnessRecord(&*env, word.RefIndex(rx_view), typedarray.TypedArrayKind.Uint8)
    ck.That(rx_w.buf_idx == word.RefIndex(rx_ab) && typedarray.TypedArrayLength(&rx_w) == 12)
    rx_meta := buffer.ReadBufferMeta(&*env, word.RefIndex(rx_ab))
    ck.That(buffer.MetaResizable(rx_meta) && buffer.MetaByteLen(rx_meta) == 12 && buffer.MetaMaxByteLen(rx_meta) == 32)
    rx_st := buffer.BufferStoreIdx(&*env, word.RefIndex(rx_ab))
    rx_sz := buffer.BufferStoreSize(&*env, rx_st)
    ck.That(buffer.ReadByte(&*env, rx_st, rx_sz, 0) == 0xCA && buffer.ReadByte(&*env, rx_st, rx_sz, 11) == 0xFE)
}

test "SerializeWithTransfer and DeserializeWithTransfer (SZ4)" (sys: &System) {
    Assert(try WithEnv(sys, BodyTransfer))
}

// ---- Test 8: Error kinds, message, stack ----

BodyErrors(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = sys
    protos: [7](id: realm.IntrinsicId, name: str, stack_want: str) = [
        (id: realm.IntrinsicId.ErrorProto, name: "Error", stack_want: "Error: bad things"),
        (id: realm.IntrinsicId.EvalErrorProto, name: "EvalError", stack_want: "EvalError: bad things"),
        (id: realm.IntrinsicId.RangeErrorProto, name: "RangeError", stack_want: "RangeError: bad things"),
        (id: realm.IntrinsicId.ReferenceErrorProto, name: "ReferenceError", stack_want: "ReferenceError: bad things"),
        (id: realm.IntrinsicId.SyntaxErrorProto, name: "SyntaxError", stack_want: "SyntaxError: bad things"),
        (id: realm.IntrinsicId.TypeErrorProto, name: "TypeError", stack_want: "TypeError: bad things"),
        (id: realm.IntrinsicId.UriErrorProto, name: "URIError", stack_want: "URIError: bad things"),
    ]
    for p in protos {
        e := NewErrorVal(env, p.id, some("bad things"))
        e_rt := RoundTrip(env, a, e)
        ck.That(e_rt != e && object.InstanceTypeOf(env, word.RefIndex(e_rt)) == cell.InstanceError)
        ck.That(runtime.GetPrototypeOf(env, word.RefIndex(e_rt)) == env.realm.GetIntrinsic(p.id))
        ck.That(StrEq(env, Prop(env, e_rt, "name"), p.name))
        ck.That(StrEq(env, Prop(env, e_rt, "message"), "bad things"))
        ck.That(HasOwn(env, e_rt, "stack") && StrEq(env, Prop(env, e_rt, "stack"), p.stack_want))
    }
    // Custom error.name falls back to ErrorProto; absent own message stays absent.
    ce := NewErrorVal(env, realm.IntrinsicId.TypeErrorProto, none)
    _ = SetProp(env, ce, "name", Str(env, "CustomError"))
    ce_rt := RoundTrip(env, a, ce)
    ck.That(runtime.GetPrototypeOf(env, word.RefIndex(ce_rt)) == env.realm.GetIntrinsic(realm.IntrinsicId.ErrorProto))
    ck.That(!HasOwn(env, ce_rt, "message"))
    ck.That(HasOwn(env, ce_rt, "stack"))
}

test "Serialize Error kinds, message, and stack" (sys: &System) {
    Assert(try WithEnv(sys, BodyErrors))
}

// ---- Test 9: Circular graphs, shared DAGs, and 10,000-deep nesting (SZ2, SZ3) ----

BodyCyclesAndDepth(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = sys
    // Self-referential object + mutual cycle + diamond DAG.
    shared := Obj(env)
    _ = SetProp(env, shared, "tag", word.BoxInt32(42))
    a_obj := Obj(env)
    b_obj := Obj(env)
    _ = SetProp(env, a_obj, "b", b_obj)
    _ = SetProp(env, b_obj, "a", a_obj)
    _ = SetProp(env, a_obj, "self", a_obj)
    _ = SetProp(env, a_obj, "left", shared)
    _ = SetProp(env, a_obj, "right", shared)
    c_arr := Arr(env, 1)
    _ = SetIdx(env, c_arr, 0, c_arr)
    _ = SetProp(env, a_obj, "arr", c_arr)

    rt := RoundTrip(env, a, a_obj)
    ck.That(rt != a_obj)
    ck.That(Prop(env, rt, "self") == rt)
    rt_b := Prop(env, rt, "b")
    ck.That(rt_b != b_obj && Prop(env, rt_b, "a") == rt)
    ck.That(Prop(env, rt, "left") == Prop(env, rt, "right"))
    ck.That(Prop(env, rt, "left") != shared && Prop(env, Prop(env, rt, "left"), "tag") == word.BoxInt32(42))
    rt_arr := Prop(env, rt, "arr")
    ck.That(runtime.GenericGetKeyed(env, rt_arr, word.BoxInt32(0)) == rt_arr)

    // SZ2: 10,000-deep nested array (far beyond native call stack).
    t := runtime.ReserveTop(env, 2) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, Arr(env, 1))
    _ = SetIdx(env, t.Load(&*env.vs, 0), 0, word.BoxInt32(12345))
    var depth: int = 0
    for depth < 10000 {
        outer := Arr(env, 1)
        _ = SetIdx(env, outer, 0, t.Load(&*env.vs, 0))
        t.Store(mut *env.vs, 0, outer)
        depth += 1
    }
    deep_rt := RoundTrip(env, a, t.Load(&*env.vs, 0))
    ck.That(word.IsObject(deep_rt))
    var cur := deep_rt
    var walked: int = 0
    for walked < 10000 {
        ck.That(word.IsObject(cur) && object.InstanceTypeOf(env, word.RefIndex(cur)) == cell.InstanceArray)
        cur = runtime.GenericGetKeyed(env, cur, word.BoxInt32(0))
        walked += 1
    }
    ck.That(runtime.GenericGetKeyed(env, cur, word.BoxInt32(0)) == word.BoxInt32(12345))
}

test "Serialize circular graphs, shared DAGs, and 10,000-deep nesting (SZ2, SZ3)" (sys: &System) {
    Assert(try WithEnv(sys, BodyCyclesAndDepth))
}

// ---- Test 10: Non-cloneable rejections ----

BodyRejections(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = sys
    // Symbol primitive.
    var pinned := halo.PinnedSymbolAllocator.New(a, 1, 3)
    defer pinned.Close()
    hasher := cell.AgentHashGen.New(env.s.state, 1, env.s.secret)
    sym := symbol.NewSymbol(mut *env.s, mut pinned, &hasher, Str(env, "sym")) else {
        ck.That(false)
        return
    }
    sym_w := word.EncodeSymbolUnchecked(sym)
    AssertDataCloneError(env, ck, RoundTrip(env, a, sym_w))

    // Symbol wrapper.
    AssertDataCloneError(env, ck, RoundTrip(env, a, runtime.ToObject(env, sym_w)))

    // Function.
    AssertDataCloneError(env, ck, RoundTrip(env, a, FnObj(env, CbNoop, false)))

    // Proxy.
    px := proxy.ProxyCreate(env, Obj(env), Obj(env))
    ck.That(word.IsObject(px))
    AssertDataCloneError(env, ck, RoundTrip(env, a, px))

    // WeakMap, WeakSet, WeakRef, FinalizationRegistry.
    for pair in [
        (inst: cell.InstanceWeakMap, words: u8(1)),
        (inst: cell.InstanceWeakSet, words: u8(1)),
        (inst: cell.InstanceWeakRef, words: u8(1)),
        (inst: cell.InstanceFinalizationRegistry, words: u8(2)),
    ] {
        sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(pair.inst, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), 0, pair.words, env.realm.Subspace(), 0)) else {
            ck.That(false)
            return
        }
        rec := env.ss.GetShape(sid)
        var h := runtime.HeapOf(mut *env.s)
        o := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, &closure.NoSlots) else {
            ck.That(false)
            return
        }
        if pair.inst == cell.InstanceWeakRef || pair.inst == cell.InstanceFinalizationRegistry {
            _ = h.InitValue(o.idx, o.size, cage.ObjectHeaderBytes, word.Undefined)
        } else {
            _ = h.StoreRaw64(o.idx, o.size, cage.ObjectHeaderBytes, 0)
        }
        if pair.words == 2 {
            _ = h.StoreRaw64(o.idx, o.size, cage.ObjectHeaderBytes +% 8, 0)
        }
        AssertDataCloneError(env, ck, RoundTrip(env, a, word.EncodeObjectUnchecked(o.idx)))
    }

    // Detached ArrayBuffer, detached TypedArray, detached DataView.
    det_ab := NewAbVal(env, 8, false, 8)
    ta_det := NewTaVal(env, typedarray.TypedArrayKind.Int32, det_ab, 0, none)
    dv_det := NewDvVal(env, det_ab, 0, none)
    _ = buffer.DetachArrayBuffer(env, word.RefIndex(det_ab))
    AssertDataCloneError(env, ck, RoundTrip(env, a, det_ab))
    AssertDataCloneError(env, ck, RoundTrip(env, a, ta_det))
    AssertDataCloneError(env, ck, RoundTrip(env, a, dv_det))

    // Invalid transfer list items: non-object, non-ArrayBuffer, detached, duplicate.
    ab := NewAbVal(env, 4, false, 4)
    bad_prim := Arr(env, 1)
    _ = SetIdx(env, bad_prim, 0, word.BoxInt32(1))
    ck.That(StructuredSerializeWithTransfer(env, a, word.Null, bad_prim).IsNone())
    AssertDataCloneError(env, ck, word.Exc)

    bad_obj := Arr(env, 1)
    _ = SetIdx(env, bad_obj, 0, Obj(env))
    ck.That(StructuredSerializeWithTransfer(env, a, word.Null, bad_obj).IsNone())
    AssertDataCloneError(env, ck, word.Exc)

    bad_det := Arr(env, 1)
    _ = SetIdx(env, bad_det, 0, det_ab)
    ck.That(StructuredSerializeWithTransfer(env, a, word.Null, bad_det).IsNone())
    AssertDataCloneError(env, ck, word.Exc)

    bad_dup := Arr(env, 2)
    _ = SetIdx(env, bad_dup, 0, ab)
    _ = SetIdx(env, bad_dup, 1, ab)
    ck.That(StructuredSerializeWithTransfer(env, a, ab, bad_dup).IsNone())
    AssertDataCloneError(env, ck, word.Exc)
}

test "Serialize rejects non-cloneable values with DataCloneError" (sys: &System) {
    Assert(try WithEnv(sys, BodyRejections))
}

// ---- Test 11: Untrusted / malformed wire byte validation (SZ1, SZ6, G1) ----

BodyUntrustedWire(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = sys
    // Empty, bad magic, unsupported version, unknown flags, truncated header.
    empty_b: [0]u8 = []
    AssertDataCloneError(env, ck, StructuredDeserializeBytes(env, &empty_b, false))
    bad_magic: [10]u8 = [0x42, 0x41, 0x44, 0x21, 1, 0, 0, 0, 1, 0]
    AssertDataCloneError(env, ck, StructuredDeserializeBytes(env, &bad_magic, false))
    bad_ver: [10]u8 = [0x4F, 0x43, 0x54, 0x53, 99, 0, 0, 0, 1, 0]
    AssertDataCloneError(env, ck, StructuredDeserializeBytes(env, &bad_ver, false))
    ver_zero: [10]u8 = [0x4F, 0x43, 0x54, 0x53, 0, 0, 0, 0, 1, 0]
    AssertDataCloneError(env, ck, StructuredDeserializeBytes(env, &ver_zero, false))
    bad_flags: [10]u8 = [0x4F, 0x43, 0x54, 0x53, 1, 0, 0x80, 0, 1, 0]
    AssertDataCloneError(env, ck, StructuredDeserializeBytes(env, &bad_flags, false))
    storage_xfer: [11]u8 = [0x4F, 0x43, 0x54, 0x53, 1, 0, 0x02, 0, 1, 0x00, 0x00]
    AssertDataCloneError(env, ck, StructuredDeserializeBytes(env, &storage_xfer, true))

    // Valid header prefix helper: OCTS v1 flags=0 records=1: [4F 43 54 53 01 00 00 00 01 ...]
    // 1. Out-of-range back-reference.
    bad_ref: [12]u8 = [0x4F, 0x43, 0x54, 0x53, 1, 0, 0, 0, 1, TagBackRef, 0x00, 0x00]
    AssertDataCloneError(env, ck, StructuredDeserializeBytes(env, &bad_ref, false))
    // 2. Non-canonical BigInt (negative zero; trailing zero limb).
    bad_bi_neg0: [13]u8 = [0x4F, 0x43, 0x54, 0x53, 1, 0, 0, 0, 1, TagBigInt, 1, 0, 0]
    AssertDataCloneError(env, ck, StructuredDeserializeBytes(env, &bad_bi_neg0, false))
    bad_bi_zero_limb: [21]u8 = [0x4F, 0x43, 0x54, 0x53, 1, 0, 0, 0, 1, TagBigInt, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    AssertDataCloneError(env, ck, StructuredDeserializeBytes(env, &bad_bi_zero_limb, false))
    // 3. String with ascii bit set containing 0x80; invalid WTF-8 (0xFF).
    bad_str_ascii: [13]u8 = [0x4F, 0x43, 0x54, 0x53, 1, 0, 0, 0, 1, TagString, 3, 0x80, 0]
    AssertDataCloneError(env, ck, StructuredDeserializeBytes(env, &bad_str_ascii, false))
    bad_str_wtf8: [13]u8 = [0x4F, 0x43, 0x54, 0x53, 1, 0, 0, 0, 1, TagString, 2, 0xFF, 0]
    AssertDataCloneError(env, ck, StructuredDeserializeBytes(env, &bad_str_wtf8, false))
    // 4. Invalid Date (1.5 ms, non-integer).
    bits_1_5 := (1.5).Bits()
    var bad_date: [19]u8 = [0x4F, 0x43, 0x54, 0x53, 1, 0, 0, 0, 1, TagDate, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    for k in 0..8 {
        bad_date[10 + k] = Trunc[u8]((bits_1_5 >> (k * 8)) & 0xFF)
    }
    AssertDataCloneError(env, ck, StructuredDeserializeBytes(env, &bad_date, false))
    // 5. Invalid RegExp flags ("uv") and invalid RegExp pattern ("(").
    bad_re_flags: [16]u8 = [0x4F, 0x43, 0x54, 0x53, 1, 0, 0, 0, 1, TagRegExp, 3, 0x61, 5, 0x75, 0x76, 0]
    AssertDataCloneError(env, ck, StructuredDeserializeBytes(env, &bad_re_flags, false))
    bad_re_pat: [14]u8 = [0x4F, 0x43, 0x54, 0x53, 1, 0, 0, 0, 1, TagRegExp, 3, 0x28, 1, 0]
    AssertDataCloneError(env, ck, StructuredDeserializeBytes(env, &bad_re_pat, false))
    // 6. SX26: Map claiming 1_000_000 entries in a 15-byte buffer -> immediate DataCloneError without allocating!
    huge_map: [15]u8 = [0x4F, 0x43, 0x54, 0x53, 1, 0, 0, 0, 1, TagMap, 0xC0, 0x84, 0x3D, 0, 0]
    AssertDataCloneError(env, ck, StructuredDeserializeBytes(env, &huge_map, false))
    // 7. Trailing bytes after valid record.
    trailing: [12]u8 = [0x4F, 0x43, 0x54, 0x53, 1, 0, 0, 0, 1, TagUndefined, 0, 0xAA]
    AssertDataCloneError(env, ck, StructuredDeserializeBytes(env, &trailing, false))
    // 8. Truncated ArrayBuffer length.
    trunc_ab: [12]u8 = [0x4F, 0x43, 0x54, 0x53, 1, 0, 0, 0, 1, TagArrayBuffer, 10, 1]
    AssertDataCloneError(env, ck, StructuredDeserializeBytes(env, &trunc_ab, false))
    // 9. Mutate every single byte of a complex serialized record and ensure Deserialize never panics!
    complex := Obj(env)
    _ = SetProp(env, complex, "num", word.Box(2.5))
    _ = SetProp(env, complex, "arr", Arr(env, 2))
    valid_rec := StructuredSerializeInternal(env, a, complex, false) else {
        ck.That(false)
        return
    }
    orig := valid_rec.bytes.Items()
    var mut_buf := List[u8].New(a)
    for b in orig {
        _ = mut_buf.Push(b) else {
            ck.That(false)
            return
        }
    }
    for pos in 0..orig.Len() {
        saved := orig[pos]
        mut_slice := mut_buf.ItemsMut()
        mut_slice[pos] = saved ^ 0xFF
        res := StructuredDeserializeBytes(env, mut_buf.Items(), false)
        if word.IsSentinel(res) {
            ck.That(res == word.Exc)
            env.s.agent_cx.pending = word.Undefined
        }
        mut_slice2 := mut_buf.ItemsMut()
        mut_slice2[pos] = saved
    }
}

test "Serialize & Deserialize untrusted wire bytes without panic (SZ1, SZ6, G1)" (sys: &System) {
    Assert(try WithEnv(sys, BodyUntrustedWire))
}

// ---- Test 12: Moving GC (RewriteRoots + Halo nursery evacuation + HV1 Walk) ----

BodyGcAndHv1(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = sys
    env.s.nursery.Attach(env.s.c, mut *env.s.agent_cx)

    // Part 1: RewriteRoots mid-getter during StructuredSerializeInternal.
    from_obj := Obj(env)
    _ = SetProp(env, from_obj, "x", word.BoxInt32(10))
    to_obj := Obj(env)
    _ = SetProp(env, to_obj, "x", word.BoxInt32(99))
    cb_rw := FnObj(env, CbRewriteAndReturn, false)
    _ = SetProp(env, cb_rw, "from", from_obj)
    _ = SetProp(env, cb_rw, "to", to_obj)
    _ = SetProp(env, cb_rw, "ret", word.BoxInt32(77))
    g_atom := env.s.InternBytes(env.atoms, "trigger".AsBytes()) else {
        ck.That(false)
        return
    }
    _ = runtime.DefineOwnProperty(env, word.RefIndex(from_obj), prop.AtomPropertyKey(env.s.Cells(), g_atom), &runtime.AccessorDescriptor(cb_rw, word.Undefined, shape.AttrEnumerable | shape.AttrConfigurable))
    // Also put same getter on `to_obj`? No, `to_obj` has no trigger, and `from_obj` is moved to `to_obj` mid-serialize!
    rw_rt := RoundTrip(env, a, from_obj)
    ck.That(word.UnboxInt32(Prop(env, cb_rw, "moved")) > 0)
    ck.That(Prop(env, rw_rt, "x") == word.BoxInt32(10))
    ck.That(Prop(env, rw_rt, "trigger") == word.BoxInt32(77))

    // Part 2: Real Halo nursery evacuation mid-serialization via getter + post-deserialization HV1 heap walk.
    t := runtime.ReserveTop(env, 3) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)
    root := Obj(env)
    t.Store(mut *env.vs, 0, root)
    cb_gc := FnObj(env, CbSafepointGcAndReturn, false)
    _ = SetProp(env, cb_gc, "ret", Str(env, "after-gc"))
    gc_atom := env.s.InternBytes(env.atoms, "gc".AsBytes()) else {
        ck.That(false)
        return
    }
    _ = runtime.DefineOwnProperty(env, word.RefIndex(t.Load(&*env.vs, 0)), prop.AtomPropertyKey(env.s.Cells(), gc_atom), &runtime.AccessorDescriptor(cb_gc, word.Undefined, shape.AttrEnumerable | shape.AttrConfigurable))
    m := NewMapVal(env)
    MapPutVal(env, m, Str(env, "k"), t.Load(&*env.vs, 0))
    _ = SetProp(env, t.Load(&*env.vs, 0), "map", m)
    _ = SetProp(env, t.Load(&*env.vs, 0), "ta", NewTaVal(env, typedarray.TypedArrayKind.Int32, NewAbVal(env, 16, false, 16), 0, none))
    _ = SetProp(env, t.Load(&*env.vs, 0), "re", regexp.RegExpCreate(env, Str(env, "abc"), Str(env, "i")))
    _ = SetProp(env, t.Load(&*env.vs, 0), "err", NewErrorVal(env, realm.IntrinsicId.TypeErrorProto, some("boom")))

    old_root := word.RefIndex(t.Load(&*env.vs, 0))
    cloned := RoundTrip(env, a, t.Load(&*env.vs, 0))
    t.Store(mut *env.vs, 1, cloned)
    ck.That(word.RefIndex(t.Load(&*env.vs, 0)) != old_root)
    ck.That(StrEq(env, Prop(env, t.Load(&*env.vs, 1), "gc"), "after-gc"))
    cm := Prop(env, t.Load(&*env.vs, 1), "map")
    ck.That(object.InstanceTypeOf(env, word.RefIndex(cm)) == cell.InstanceMap)
    ctbl := SerViewTable(&*env, SerTableRefOf(&*env, word.RefIndex(cm)), StrideMap)
    ck.That(SerEntryVal(&*env, &ctbl, 0) == t.Load(&*env.vs, 1))

    // Force one more full nursery evacuation + HV1 heap walk & CheckRemembered.
    env.s.agent_cx.collect_due = 1
    runtime.Safepoint(env)
    v := walk.HeapView(c: env.s.c, bt: &*env.s.bt, shapes: env.ss.Table(), types: env.types, open_top: env.s.nursery.OpenTop(&*env.s.agent_cx), open_block: env.s.nursery.OpenBlock())
    hooks := cx.NoVerifyHooks
    hr := walk.Walk(a, &v, &hooks) else {
        ck.That(false)
        return
    }
    rr := verify.CheckRemembered(a, env.s.c, &*env.s.bt, halo.Layouts(shapes: env.ss.Table(), types: env.types), &*env.s.bctx) else {
        ck.That(false)
        return
    }
    ck.That(hr.Ok() && rr.Ok())
}

test "Serialize/Deserialize GC safety: RewriteRoots mid-getter, Halo nursery evacuation, and HV1 walk" (sys: &System) {
    Assert(try WithEnv(sys, BodyGcAndHv1))
}

// ---- Test 13: Public entry points & edge cases ----

BodyEntryPoints(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = sys
    // StructuredSerialize / StructuredDeserialize
    obj := Obj(env)
    _ = SetProp(env, obj, "k", Str(env, "v"))
    rec := StructuredSerialize(env, a, obj) else {
        ck.That(false)
        return
    }
    res := StructuredDeserialize(env, &rec)
    ck.That(res != obj && StrEq(env, Prop(env, res, "k"), "v"))

    // StructuredSerializeForStorage
    srec := StructuredSerializeForStorage(env, a, obj) else {
        ck.That(false)
        return
    }
    ck.That(srec.for_storage)
    sres := StructuredDeserialize(env, &srec)
    ck.That(sres != obj && StrEq(env, Prop(env, sres, "k"), "v"))

    // StructuredClone with & without transfer list
    ab := NewAbVal(env, 4, false, 4)
    st := buffer.BufferStoreIdx(&*env, word.RefIndex(ab))
    sz := buffer.BufferStoreSize(&*env, st)
    _ = buffer.WriteByte(&*env, st, sz, 0, 0x77)
    xlist := Arr(env, 1)
    _ = SetIdx(env, xlist, 0, ab)
    cloned_ab := StructuredClone(env, ab, xlist)
    ck.That(cloned_ab != ab && buffer.IsDetachedBuffer(&*env, word.RefIndex(ab)))
    ck.That(!buffer.IsDetachedBuffer(&*env, word.RefIndex(cloned_ab)))
    rst := buffer.BufferStoreIdx(&*env, word.RefIndex(cloned_ab))
    rsz := buffer.BufferStoreSize(&*env, rst)
    ck.That(buffer.ReadByte(&*env, rst, rsz, 0) == 0x77)

    cloned_prim := StructuredClone(env, word.BoxInt32(99), word.Undefined)
    ck.That(cloned_prim == word.BoxInt32(99))

    // MapIterator / SetIterator rejected with DataCloneError.
    for pair in [(inst: cell.InstanceMapIterator), (inst: cell.InstanceSetIterator)] {
        sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(pair.inst, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), 0, cell.CollectionIteratorWords, env.realm.Subspace(), 0)) else {
            ck.That(false)
            return
        }
        srec2 := env.ss.GetShape(sid)
        var h := runtime.HeapOf(mut *env.s)
        it := closure.NewObjectCell(mut h, sid, &srec2, elements.KindPackedInt32, &closure.NoSlots) else {
            ck.That(false)
            return
        }
        _ = h.InitValue(it.idx, it.size, cage.ObjectHeaderBytes, word.Undefined)
        _ = h.StoreRaw64(it.idx, it.size, cage.ObjectHeaderBytes + 8, 0)
        _ = h.StoreRaw64(it.idx, it.size, cage.ObjectHeaderBytes + 16, 0)
        _ = h.StoreRaw64(it.idx, it.size, cage.ObjectHeaderBytes + 24, 0)
        AssertDataCloneError(env, ck, RoundTrip(env, a, word.EncodeObjectUnchecked(it.idx)))
    }

    // Getter detaching a buffer in transfer_list mid-serialization throws DataCloneError in CommitTransfers.
    ab2 := NewAbVal(env, 4, false, 4)
    g_obj := Obj(env)
    cb_det := FnObj(env, CbDetachBuf, false)
    _ = SetProp(env, cb_det, "buf", ab2)
    _ = SetProp(env, cb_det, "ret", word.BoxInt32(1))
    d_atom := env.s.InternBytes(env.atoms, "det".AsBytes()) else {
        ck.That(false)
        return
    }
    _ = runtime.DefineOwnProperty(env, word.RefIndex(g_obj), prop.AtomPropertyKey(env.s.Cells(), d_atom), &runtime.AccessorDescriptor(cb_det, word.Undefined, shape.AttrEnumerable | shape.AttrConfigurable))
    xlist2 := Arr(env, 1)
    _ = SetIdx(env, xlist2, 0, ab2)
    AssertDataCloneError(env, ck, StructuredClone(env, g_obj, xlist2))
}

test "Serialize entry points: StructuredSerialize, StructuredSerializeForStorage, StructuredClone, and iterators" (sys: &System) {
    Assert(try WithEnv(sys, BodyEntryPoints))
}

// ---- Fuzz target, SharedArrayBuffer, TagPublicRef, wire corpus, and 10^6 depth ----

test "deserialize" {
    testing.Fuzz(FuzzDeserialize)
}

NewSabVal(env: mut runtime.Env, byte_len: u64, has_max: bool, max_len: u64): word.Value {
    t := runtime.ReserveTop(env, 3) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, env.realm.GetIntrinsic(realm.IntrinsicId.SharedArrayBuffer))
    return buffer.AllocateSharedArrayBuffer(env, &t, 0, 1, 2, byte_len, has_max, max_len)
}

BodySz5Unit(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = sys
    env.realm.SetHtmlClusterKey(0x1122_3344)

    // 1. Fixed SharedArrayBuffer + Growable SharedArrayBuffer + DataView + TypedArray roundtrip.
    sab := NewSabVal(env, 8, false, 8)
    gsab := NewSabVal(env, 8, true, 32)
    if !word.IsObject(sab) || !word.IsObject(gsab) {
        ck.That(false)
        return
    }
    sab_st := buffer.SharedBufferStoreIdx(&*env, word.RefIndex(sab))
    gsab_st := buffer.SharedBufferStoreIdx(&*env, word.RefIndex(gsab))
    ck.That(env.realm.IsValidLiveSharedStore(sab_st, env.realm.SharedStoreGeneration(sab_st)))
    ck.That(env.realm.IsValidLiveSharedStore(gsab_st, env.realm.SharedStoreGeneration(gsab_st)))

    // Write bytes into growable SAB data-cage storage and verify views over SAB deserialize (`DesFinishView`).
    gsab_view := buffer.SharedBufferView(&*env, word.RefIndex(gsab))
    env.s.c.DataStore8(gsab_view.offset, 0x41)
    env.s.c.DataStore8(gsab_view.offset +% 4, 0x42)
    _ = env.realm.ResizeSharedStore(env.s.c, env.s.tbl, gsab_st, 16) else {
        ck.That(false)
        return
    }
    arr := Arr(env, 4)
    _ = SetIdx(env, arr, 0, sab)
    _ = SetIdx(env, arr, 1, gsab)
    _ = SetIdx(env, arr, 2, NewDvVal(env, gsab, 4, none))
    _ = SetIdx(env, arr, 3, NewTaVal(env, typedarray.TypedArrayKind.Int32, gsab, 4, none))

    ctx_ok := DefaultSerializeContext()
    var rec := StructuredSerializeForCluster(env, a, arr, word.Undefined, false, &ctx_ok) else {
        ck.That(false)
        return
    }
    ck.That(rec.shared_buffers.Len() == 2)
    ck.That(!rec.shared_buffers.Items()[0].growable && rec.shared_buffers.Items()[1].growable)
    ck.That(rec.shared_buffers.Items()[1].max_byte_len == 32 && rec.shared_buffers.Items()[1].byte_len == 16)

    out := StructuredDeserialize(env, &rec)
    ck.That(word.IsObject(out))
    rt_sab := runtime.GenericGetKeyed(env, out, word.BoxInt32(0))
    rt_gsab := runtime.GenericGetKeyed(env, out, word.BoxInt32(1))
    rt_dv := runtime.GenericGetKeyed(env, out, word.BoxInt32(2))
    rt_ta := runtime.GenericGetKeyed(env, out, word.BoxInt32(3))
    ck.That(rt_sab != sab && rt_gsab != gsab)
    ck.That(buffer.SharedBufferStoreIdx(&*env, word.RefIndex(rt_sab)).raw == sab_st.raw)
    ck.That(buffer.SharedBufferStoreIdx(&*env, word.RefIndex(rt_gsab)).raw == gsab_st.raw)
    ck.That(buffer.IsGrowableSharedArrayBuffer(&*env, word.RefIndex(rt_gsab)))
    ck.That(buffer.SharedBufferMaxByteLength(&*env, word.RefIndex(rt_gsab)) == 32)
    ck.That(buffer.SharedBufferByteLength(&*env, word.RefIndex(rt_gsab)) == 16)
    dv_w := buffer.MakeDataViewWithBufferWitnessRecord(&*env, word.RefIndex(rt_dv))
    ta_w := typedarray.MakeTypedArrayWithBufferWitnessRecord(&*env, word.RefIndex(rt_ta), typedarray.TypedArrayKind.Int32)
    ck.That(dv_w.buf_idx == word.RefIndex(rt_gsab) && dv_w.view_byte_len == buffer.AutoByteLength)
    ck.That(ta_w.buf_idx == word.RefIndex(rt_gsab) && ta_w.raw_array_len == typedarray.AutoLength)
    rec.ReleaseSharedRefs(env)

    // StructuredClone releases temporary SerializedRecord refs cleanly too.
    cloned_gsab := StructuredClone(env, gsab, word.Undefined)
    ck.That(cloned_gsab != gsab && buffer.SharedBufferStoreIdx(&*env, word.RefIndex(cloned_gsab)).raw == gsab_st.raw)

    // 2. SharedArrayBuffer in transfer list throws DataCloneError (`06 10`).
    xlist := Arr(env, 1)
    _ = SetIdx(env, xlist, 0, sab)
    ck.That(StructuredSerializeWithTransfer(env, a, sab, xlist).IsNone())
    AssertDataCloneError(env, ck, word.Exc)

    // 3. for_storage = true rejects SharedArrayBuffer with DataCloneError (`SZ1`, `SZ5`).
    ck.That(StructuredSerializeForStorage(env, a, sab).IsNone())
    AssertDataCloneError(env, ck, word.Exc)

    // 4. Mismatched HTML agent cluster key rejects SharedArrayBuffer with DataCloneError (`SZ5`).
    var ctx_diff_html := DefaultSerializeContext()
    ctx_diff_html.target_html_cluster_key = some(u64(0x9999))
    ck.That(StructuredSerializeForCluster(env, a, sab, word.Undefined, false, &ctx_diff_html).IsNone())
    AssertDataCloneError(env, ck, word.Exc)

    // 5. Cross-origin-isolated == false rejects SharedArrayBuffer with DataCloneError even within same HTML cluster (`SZ5`).
    env.realm.SetCrossOriginIsolated(false)
    ck.That(StructuredSerialize(env, a, sab).IsNone())
    AssertDataCloneError(env, ck, word.Exc)
    env.realm.SetCrossOriginIsolated(true)
}

test "L6-14 SZ5: SharedArrayBuffer, GrowableSharedArrayBuffer, views, HTML cluster, isolation, and transfer rejection" (sys: &System) {
    Assert(try WithEnv(sys, BodySz5Unit))
}

MockRejectPublish(env: mut runtime.Env, x: word.Value): ?u32 {
    _ = env
    _ = x
    return none
}

BodySz8Unit(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = sys
    // Build a >4 KiB string (`5000` bytes).
    var buf := a.Slice[u8](5000) else {
        ck.That(false)
        return
    }
    for i in 0..5000 {
        buf[i] = 0x5A
    }
    big_s := env.s.NewFlat(buf[..]) else {
        ck.That(false)
        return
    }
    big_sv := word.EncodeStringUnchecked(big_s)

    // Without an active publish hook (or when hook returns none), serializer falls back cleanly to inline `TagString`.
    var ctx_none := DefaultSerializeContext()
    ctx_none.publish_fn = some(MockRejectPublish)
    rec_fb := StructuredSerializeForCluster(env, a, big_sv, word.Undefined, false, &ctx_none) else {
        ck.That(false)
        return
    }
    ck.That(rec_fb.public_refs.Len() == 0 && rec_fb.bytes.Len() > 5000)
    out_fb := StructuredDeserialize(env, &rec_fb)
    ck.That(StrEq(env, out_fb, str.From(buf[..]) else { "" }))

    // Forged `TagPublicRef` in raw byte stream is rejected safely with DataCloneError without panic.
    forged: [12]u8 = [FormatMagic0, FormatMagic1, FormatMagic2, FormatMagic3, 1, 0, 0, 0, 1, TagPublicRef, 0x80, 0x01]
    AssertDataCloneError(env, ck, StructuredDeserializeBytes(env, &forged, false))
}

test "L6-14 SZ8: long string fallback and forged TagPublicRef rejection" (sys: &System) {
    Assert(try WithEnv(sys, BodySz8Unit))
}

NextPow2(x: u64): u64 {
    var p: u64 = 1
    for p < x {
        p = p << 1
    }
    return p
}

CorpusDir(io: Io): str {
    var d := fs.Dir.Open(io, "testdata/fuzz/deserialize") else {
        return "engine/exec/testdata/fuzz/deserialize"
    }
    d.Close()
    return "testdata/fuzz/deserialize"
}

BodySz1AndSx26(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    cdir := CorpusDir(sys.io)
    var d := fs.Dir.Open(sys.io, cdir) else {
        ck.That(false)
        return
    }
    defer d.Close()

    var files_seen := 0
    var max_ratio_ceil: u64 = 0
    for {
        ent_opt := d.Next(a, sys.io) else {
            ck.That(false)
            return
        }
        ent := ent_opt else { break }
        if ent.is_dir {
            continue
        }
        name := ent.name.Str() else { continue }
        if name.Len() == 0 || name.AsBytes()[0] == 46 {
            continue
        }
        full := a.Fmt("{d}/{n}", (d: cdir, n: name)) else {
            ck.That(false)
            return
        }
        bs := fs.ReadBytes(a, sys.io, full) else {
            ck.That(false)
            return
        }
        files_seen += 1

        before := env.s.old.AllocatedBytes()
        res := StructuredDeserializeBytes(env, bs, false)
        after := env.s.old.AllocatedBytes()
        delta := after -% before

        is_bad := name.Len() >= 4 && name.AsBytes()[0] == 0x62 && name.AsBytes()[1] == 0x61 && name.AsBytes()[2] == 0x64 && name.AsBytes()[3] == 0x5F
        if is_bad {
            AssertDataCloneError(env, ck, res)
        } else {
            ck.That(!word.IsSentinel(res))
        }

        // Measure heap bytes allocated per non-empty input byte (SX26).
        if bs.Len() > 0 {
            nbytes := Cast[u64](bs.Len())
            ratio_ceil := (delta +% nbytes -% 1) / nbytes
            if ratio_ceil > max_ratio_ceil {
                max_ratio_ceil = ratio_ceil
            }
            limit := nbytes *% tuning.DeserializeMaxAllocPerByte
            ck.That(delta <= limit)
        }
    }
    ck.That(files_seen >= 12)
    ck.That(max_ratio_ceil >= 17 && max_ratio_ceil <= 32)
    ck.That(NextPow2(max_ratio_ceil *% 2) == tuning.DeserializeMaxAllocPerByte)
}

test "L6-14 SZ1 corpus replay and SX26 allocation-per-byte bound" (sys: &System) {
    Assert(try WithEnv(sys, BodySz1AndSx26))
}

BodySz2MillionDepth(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = sys
    target_depth := if build.Profile == build.ProfileKind.Release { 1_000_000 } else { 100_000 }
    t := runtime.ReserveTop(env, 2) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, Arr(env, 1))
    _ = SetIdx(env, t.Load(&*env.vs, 0), 0, word.BoxInt32(0x1357))
    var depth: int = 0
    for depth < target_depth {
        outer := Arr(env, 1)
        if !word.IsObject(outer) || !SetIdx(env, outer, 0, t.Load(&*env.vs, 0)) {
            ck.That(false)
            return
        }
        t.Store(mut *env.vs, 0, outer)
        depth += 1
    }
    rec := StructuredSerialize(env, a, t.Load(&*env.vs, 0)) else {
        ck.That(false)
        return
    }
    deep_rt := StructuredDeserialize(env, &rec)
    if !word.IsObject(deep_rt) {
        ck.That(false)
        return
    }
    var cur := deep_rt
    var walked: int = 0
    for walked < target_depth {
        cur = runtime.GenericGetKeyed(env, cur, word.BoxInt32(0))
        walked += 1
    }
    ck.That(runtime.GenericGetKeyed(env, cur, word.BoxInt32(0)) == word.BoxInt32(0x1357))
}

WithLargeEnv(sys: &System, body: Body): string.HeapError!bool {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(&a, mut tbl, 1, 67_108_864)
    ts_base := ts.Base()
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(65_536, 256)
    defer bt.Release(&pool)
    var chunks := halo.ChunkPool.New(&a, &c)
    defer chunks.Close()
    var old := halo.OldAllocator.New(&a, 1, 1)
    defer old.Close()
    var large := halo.LargeAllocator.New(&a, 1, 3)
    defer large.Close()
    var public := halo.PublicBlockAllocator.New(&a, 3)
    defer public.Close()
    var blk := try trusted.AgentBlock.NewUnpublished()
    defer {
        _ = blk.Free()
    }
    var views := blk.Split()
    pk := views.AgentPoke()
    agent_cx := views.CxMut()
    agent_cx.cage_base = c.ObjBase()
    var nursery := halo.Nursery.New(&a, 1)
    defer {
        _ = nursery.Release(&c, &tbl, mut bt, mut chunks, mut *agent_cx, none)
    }
    var talloc := trusted.AgentTrustedAlloc.New(&pool, 1_048_576)
    defer {
        _ = talloc.Release()
    }
    var state := try halo.AgentObjectState.New(&talloc, ts_base, 1, 0, mut *agent_cx)
    defer state.Release(mut *agent_cx)
    var bctx := try barrier.BarrierContext.New(&a, &pool, mut *agent_cx)
    defer bctx.Release()
    var atoms := try string.AtomTable.New(&pool)
    defer atoms.Release(&pool)
    var s := string.StrHeap(
        c: &c,
        tbl: &tbl,
        pool: &pool,
        bt: mut bt,
        chunks: mut chunks,
        agent_cx: mut *agent_cx,
        nursery: mut nursery,
        old: mut old,
        large: mut large,
        public: mut public,
        bctx: mut bctx,
        state: &state,
        secret: TestSecret,
    )
    var no_input: [1]u8 = [0]
    hasher := cell.AgentHashGen.New(&state, 1, TestSecret)
    henv := string.HeapEnv(atoms: &atoms, pool: &pool, hasher: &hasher, pk: pk)
    var run := Run(body: body, sys: sys, ck: string.Checks.New())
    try EnvOnHeap(no_input[0..0], &a, mut s, &henv, mut run)
    return run.ck.AllHeld()
}

test "L6-14 SZ2: 10^6-deep nested array explicit-worklist roundtrip" (sys: &System) {
    Assert(try WithLargeEnv(sys, BodySz2MillionDepth))
}

BodyReviewA48Rollback(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = sys
    env.realm.SetHtmlClusterKey(0x2233_4455)

    // A48: aborted DeserializeEntry containing SharedArrayBuffer must roll back RetainSharedStore refcounts.
    sab := NewSabVal(env, 16, false, 16)
    if !word.IsObject(sab) {
        ck.That(false)
        return
    }
    sab_st := buffer.SharedBufferStoreIdx(&*env, word.RefIndex(sab))
    sab_gen := env.realm.SharedStoreGeneration(sab_st)
    ck.That(env.realm.IsValidLiveSharedStore(sab_st, sab_gen))
    arr := Arr(env, 2)
    _ = SetIdx(env, arr, 0, sab)
    _ = SetIdx(env, arr, 1, Str(env, "tail"))
    ctx_ok := DefaultSerializeContext()
    var rec := StructuredSerializeForCluster(env, a, arr, word.Undefined, false, &ctx_ok) else {
        ck.That(false)
        return
    }
    var bad_bytes := List[u8].New(a)
    for b in rec.bytes.Items() {
        _ = bad_bytes.Push(b) else {
            rec.ReleaseSharedRefs(env)
            ck.That(false)
            return
        }
    }
    orig_len := bad_bytes.Len()
    ck.That(orig_len >= 12)
    if orig_len >= 12 {
        mut_bs := bad_bytes.ItemsMut()
        mut_bs[orig_len - 1] = mut_bs[orig_len - 1] ^ 0xFF
    }
    var bad_sbs := List[SharedBufferEntry].New(a)
    for sb in rec.shared_buffers.Items() {
        _ = bad_sbs.Push(sb) else {
            rec.ReleaseSharedRefs(env)
            ck.That(false)
            return
        }
    }
    var bad_rec := SerializedRecord(
        bytes: bad_bytes,
        transfers: List[TransferEntry].New(a),
        transfer_bytes: List[u8].New(a),
        shared_buffers: bad_sbs,
        public_refs: List[u32].New(a),
        source_oct_cluster_id: rec.source_oct_cluster_id,
        for_storage: false,
        shared_refs_released: false,
    )
    AssertDataCloneError(env, ck, StructuredDeserializeForCluster(env, &bad_rec, &ctx_ok))
    rec.ReleaseSharedRefs(env)
    ck.That(env.realm.IsValidLiveSharedStore(sab_st, sab_gen))
    ck.That(env.realm.ReleaseSharedStore(env.s.c, env.s.tbl, sab_st))
    ck.That(!env.realm.IsValidLiveSharedStore(sab_st, sab_gen))
    ck.That(!env.realm.ReleaseSharedStore(env.s.c, env.s.tbl, sab_st))
    _ = buffer.WriteSharedBufferStoreIdx(&*env, word.RefIndex(sab), trusted.NoStore)
}

test "L6-14 review A48: aborted SAB deserialize rolls back RetainSharedStore refcounts" (sys: &System) {
    Assert(try WithEnv(sys, BodyReviewA48Rollback))
}

BodyReviewRegExpSx26(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = sys
    pat := "(a{999}){999}".AsBytes()
    var re_wire := List[u8].New(a)
    for b in [FormatMagic0, FormatMagic1, FormatMagic2, FormatMagic3, 1, 0, 0, 0, 1, TagRegExp] {
        _ = re_wire.Push(b) else {
            ck.That(false)
            return
        }
    }
    _ = re_wire.Push(Trunc[u8]((Cast[u64](pat.Len()) << 1) | 1)) else {
        ck.That(false)
        return
    }
    for b in pat {
        _ = re_wire.Push(b) else {
            ck.That(false)
            return
        }
    }
    for b in [u8(3), u8(0x69), u8(0)] {
        _ = re_wire.Push(b) else {
            ck.That(false)
            return
        }
    }
    re_out := StructuredDeserializeBytes(env, re_wire.Items(), false)
    ck.That(word.IsObject(re_out) && object.InstanceTypeOf(env, word.RefIndex(re_out)) == cell.InstanceRegExp)
    FuzzDeserialize(re_wire.Items())
}

test "L6-14 review RegExp SX26: counted quantifiers with ignoreCase deserialize cleanly" (sys: &System) {
    Assert(try WithEnv(sys, BodyReviewRegExpSx26))
}

BodyReviewDeepAndTruncFuzz(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = sys
    levels: int = 2500
    rec_cnt: u64 = Cast[u64](levels) *% 2 +% 1
    var deep_wire := List[u8].New(a)
    for b in [FormatMagic0, FormatMagic1, FormatMagic2, FormatMagic3, 1, 0, 0, 0] {
        _ = deep_wire.Push(b) else {
            ck.That(false)
            return
        }
    }
    _ = deep_wire.Push(Trunc[u8]((rec_cnt & 0x7F) | 0x80)) else {
        ck.That(false)
        return
    }
    _ = deep_wire.Push(Trunc[u8](rec_cnt >> 7)) else {
        ck.That(false)
        return
    }
    for _ in 0..levels {
        for b in [TagArray, u8(1), TagInt32, u8(0)] {
            _ = deep_wire.Push(b) else {
                ck.That(false)
                return
            }
        }
    }
    _ = deep_wire.Push(TagUndefined) else {
        ck.That(false)
        return
    }
    for _ in 0..levels {
        _ = deep_wire.Push(TagPropEnd) else {
            ck.That(false)
            return
        }
    }
    _ = deep_wire.Push(u8(0)) else {
        ck.That(false)
        return
    }
    deep_ok := StructuredDeserializeBytes(env, deep_wire.Items(), false)
    ck.That(word.IsObject(deep_ok))
    FuzzDeserialize(deep_wire.Items())

    var trunc_wire := List[u8].New(a)
    for b in [FormatMagic0, FormatMagic1, FormatMagic2, FormatMagic3, 1, 0, 0, 0, u8(0x80), u8(0x40)] {
        _ = trunc_wire.Push(b) else {
            ck.That(false)
            return
        }
    }
    for _ in 0..8187 {
        for b in [TagArray, u8(0)] {
            _ = trunc_wire.Push(b) else {
                ck.That(false)
                return
            }
        }
    }
    AssertDataCloneError(env, ck, StructuredDeserializeBytes(env, trunc_wire.Items(), false))
    FuzzDeserialize(trunc_wire.Items())
}

test "L6-14 review G1: max-length deep-nest valid and truncated streams pass FuzzDeserialize" (sys: &System) {
    Assert(try WithEnv(sys, BodyReviewDeepAndTruncFuzz))
}

BodyReviewHeaderAndViewBounds(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = a
    _ = sys
    bad_hdr_cnt: [15]u8 = [FormatMagic0, FormatMagic1, FormatMagic2, FormatMagic3, 1, 0, 0, 0, 1, TagArray, 0, TagInt32, 0, TagUndefined, TagPropEnd]
    AssertDataCloneError(env, ck, StructuredDeserializeBytes(env, &bad_hdr_cnt, false))

    big_view: [20]u8 = [
        FormatMagic0, FormatMagic1, FormatMagic2, FormatMagic3, 1, 0, 0, 0, 2,
        TagArrayBufferView, 0, 0,
        0x80, 0x80, 0x80, 0x80, 0x08, // 2 GiB offset
        0, 0,                         // byte_len = 0, arr_len = 0
        TagUndefined,
    ]
    AssertDataCloneError(env, ck, StructuredDeserializeBytes(env, &big_view, false))
}

test "L6-14 review SZ6: forged header record count and large view bounds reject cleanly" (sys: &System) {
    Assert(try WithEnv(sys, BodyReviewHeaderAndViewBounds))
}

TestHostSerHook(
    env: mut runtime.Env,
    v: word.Value,
    ctx: u64,
    out_name: mut List[u8],
    out_payload: mut List[u8],
): HostEncodeResult {
    _ = ctx
    if !word.IsObject(v) {
        return HostEncodeResult(matched: false, ok: false, version: 0)
    }
    t := runtime.ReserveTopWith(env, &[v]) else {
        return HostEncodeResult(matched: false, ok: false, version: 0)
    }
    defer runtime.Release(env, t)
    tag_atom := env.s.InternBytes(env.atoms, "__hostKind".AsBytes()) else {
        return HostEncodeResult(matched: false, ok: false, version: 0)
    }
    val_atom := env.s.InternBytes(env.atoms, "__hostPayload".AsBytes()) else {
        return HostEncodeResult(matched: false, ok: false, version: 0)
    }
    k := runtime.GenericGetNamed(env, t.Load(&*env.vs, 0), tag_atom)
    if !word.IsInt32(k) || word.UnboxInt32(k) != 77 {
        return HostEncodeResult(matched: false, ok: false, version: 0)
    }
    pv := runtime.GenericGetNamed(env, t.Load(&*env.vs, 0), val_atom)
    if !word.IsInt32(pv) {
        return HostEncodeResult(matched: true, ok: false, version: 0)
    }
    for b in "HostPoint".AsBytes() {
        _ = out_name.Push(b) else { return HostEncodeResult(matched: true, ok: false, version: 0) }
    }
    n := Cast[u32](word.UnboxInt32(pv))
    _ = out_payload.Push(Trunc[u8](n & 0xFF)) else { return HostEncodeResult(matched: true, ok: false, version: 0) }
    _ = out_payload.Push(Trunc[u8]((n >> 8) & 0xFF)) else { return HostEncodeResult(matched: true, ok: false, version: 0) }
    return HostEncodeResult(matched: true, ok: true, version: 2)
}

TestHostDesHook(env: mut runtime.Env, ctx: u64, name: str, ver: u32, payload: []u8): word.Value {
    _ = ctx
    if name != "HostPoint" || ver != 2 || payload.Len() != 2 {
        return ThrowDataCloneError(env, "Unknown host class or version")
    }
    n := Cast[i32](u32(payload[0]) | (u32(payload[1]) << 8))
    obj := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    if word.IsSentinel(obj) {
        return obj
    }
    t := runtime.ReserveTopWith(env, &[obj]) else { return word.Exc }
    defer runtime.Release(env, t)
    tag_atom := env.s.InternBytes(env.atoms, "__hostKind".AsBytes()) else { return runtime.InternalIn(env) }
    val_atom := env.s.InternBytes(env.atoms, "__hostPayload".AsBytes()) else { return runtime.InternalIn(env) }
    _ = runtime.GenericDefineNamed(env, t.Load(&*env.vs, 0), tag_atom, word.BoxInt32(77))
    _ = runtime.GenericDefineNamed(env, t.Load(&*env.vs, 0), val_atom, word.BoxInt32(n))
    return t.Load(&*env.vs, 0)
}

TestHostCanTransfer(env: mut runtime.Env, v: word.Value, ctx: u64, out_name: mut List[u8]): bool {
    _ = ctx
    if !word.IsObject(v) {
        return false
    }
    t := runtime.ReserveTopWith(env, &[v]) else { return false }
    defer runtime.Release(env, t)
    tag_atom := env.s.InternBytes(env.atoms, "__hostPort".AsBytes()) else { return false }
    k := runtime.GenericGetNamed(env, t.Load(&*env.vs, 0), tag_atom)
    if !word.IsInt32(k) || word.UnboxInt32(k) <= 0 {
        return false
    }
    for b in "HostPort".AsBytes() {
        _ = out_name.Push(b) else { return false }
    }
    return true
}

TestHostTransfer(
    env: mut runtime.Env,
    v: word.Value,
    ctx: u64,
    out_name: mut List[u8],
    out_payload: mut List[u8],
): HostEncodeResult {
    _ = ctx
    t := runtime.ReserveTopWith(env, &[v]) else {
        return HostEncodeResult(matched: false, ok: false, version: 0)
    }
    defer runtime.Release(env, t)
    tag_atom := env.s.InternBytes(env.atoms, "__hostPort".AsBytes()) else {
        return HostEncodeResult(matched: false, ok: false, version: 0)
    }
    k := runtime.GenericGetNamed(env, t.Load(&*env.vs, 0), tag_atom)
    if !word.IsInt32(k) || word.UnboxInt32(k) <= 0 {
        return HostEncodeResult(matched: true, ok: false, version: 0)
    }
    port_id := Cast[u32](word.UnboxInt32(k))
    // Detach sender port (`__hostPort = 0`).
    _ = runtime.GenericDefineNamed(env, t.Load(&*env.vs, 0), tag_atom, word.BoxInt32(0))
    for b in "HostPort".AsBytes() {
        _ = out_name.Push(b) else { return HostEncodeResult(matched: true, ok: false, version: 0) }
    }
    _ = out_payload.Push(Trunc[u8](port_id & 0xFF)) else { return HostEncodeResult(matched: true, ok: false, version: 0) }
    return HostEncodeResult(matched: true, ok: true, version: 1)
}

TestHostReceiveTransfer(env: mut runtime.Env, ctx: u64, name: str, ver: u32, payload: []u8): word.Value {
    _ = ctx
    if name != "HostPort" || ver != 1 || payload.Len() != 1 {
        return ThrowDataCloneError(env, "Invalid transferred host port")
    }
    obj := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    if word.IsSentinel(obj) {
        return obj
    }
    t := runtime.ReserveTopWith(env, &[obj]) else { return word.Exc }
    defer runtime.Release(env, t)
    tag_atom := env.s.InternBytes(env.atoms, "__hostPort".AsBytes()) else { return runtime.InternalIn(env) }
    _ = runtime.GenericDefineNamed(env, t.Load(&*env.vs, 0), tag_atom, word.BoxInt32(i32(payload[0])))
    return t.Load(&*env.vs, 0)
}

BodyHostRecordsAndTransfers(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = sys
    hooks := HostSerializeHooks(
        ctx: 0,
        serialize: some(TestHostSerHook),
        deserialize: some(TestHostDesHook),
        can_transfer: some(TestHostCanTransfer),
        transfer: some(TestHostTransfer),
        receive_transfer: some(TestHostReceiveTransfer),
    )
    ctx := DefaultSerializeContext()

    // 1. TagHostRecord (0x40) round-trip + FlagHasHost + rejection without hooks.
    ho := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    t := runtime.ReserveTopWith(env, &[ho, word.Undefined, word.Undefined, word.Undefined]) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)
    ka := env.s.InternBytes(env.atoms, "__hostKind".AsBytes()) else {
        ck.That(false)
        return
    }
    pa := env.s.InternBytes(env.atoms, "__hostPayload".AsBytes()) else {
        ck.That(false)
        return
    }
    _ = runtime.GenericDefineNamed(env, t.Load(&*env.vs, 0), ka, word.BoxInt32(77))
    _ = runtime.GenericDefineNamed(env, t.Load(&*env.vs, 0), pa, word.BoxInt32(1234))

    rec := StructuredSerializeForClusterWithHost(env, a, t.Load(&*env.vs, 0), word.Undefined, false, &ctx, &hooks) else {
        ck.That(false)
        return
    }
    // Header flags byte 6 has FlagHasHost (0x08).
    ck.That(rec.bytes.Len() >= 8 && (rec.bytes.Items()[6] & Trunc[u8](FlagHasHost)) != 0)
    // Deserializing without hooks throws DataCloneError (G1/06-sec-10).
    AssertDataCloneError(env, ck, StructuredDeserialize(env, &rec))
    // Deserializing with hooks reconstructs HostPoint with payload 1234.
    got := StructuredDeserializeWithHost(env, &rec, &ctx, false, &hooks).value
    ck.That(word.IsObject(got))
    t.Store(mut *env.vs, 1, got)
    ck.That(runtime.GenericGetNamed(env, t.Load(&*env.vs, 1), pa) == word.BoxInt32(1234))

    // 2. TagHostTransferred (0x41) round-trip + sender detach (SZ4) + G1 truncated rejection.
    port := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    t.Store(mut *env.vs, 2, port)
    pta := env.s.InternBytes(env.atoms, "__hostPort".AsBytes()) else {
        ck.That(false)
        return
    }
    _ = runtime.GenericDefineNamed(env, t.Load(&*env.vs, 2), pta, word.BoxInt32(91))
    xfer_arr := NewArrayWithLen(env, 1)
    t.Store(mut *env.vs, 3, xfer_arr)
    _ = runtime.SetItemIn(env, &t, 3, 0, t.Load(&*env.vs, 2))
    trec := StructuredSerializeForClusterWithHost(env, a, t.Load(&*env.vs, 2), t.Load(&*env.vs, 3), false, &ctx, &hooks) else {
        ck.That(false)
        return
    }
    // Sender port detached to 0 after serialize committed.
    ck.That(runtime.GenericGetNamed(env, t.Load(&*env.vs, 2), pta) == word.BoxInt32(0))
    ck.That(trec.transfers.Len() == 1 && trec.transfers.Items()[0].kind == TransferKindHost)
    got_t := StructuredDeserializeWithHost(env, &trec, &ctx, true, &hooks)
    ck.That(word.IsObject(got_t.value))
    t.Store(mut *env.vs, 1, got_t.value)
    ck.That(runtime.GenericGetNamed(env, t.Load(&*env.vs, 1), pta) == word.BoxInt32(91))

    // 3. Truncated 0x40 host record wire stream rejects cleanly with DataCloneError (G1).
    bad_host: [14]u8 = [
        FormatMagic0, FormatMagic1, FormatMagic2, FormatMagic3,
        1, 0, Trunc[u8](FlagHasHost), 0, 1,
        TagHostRecord, 0x05, 0x41, 0x42, 0x01,
    ]
    AssertDataCloneError(env, ck, StructuredDeserializeBytes(env, &bad_host, false))
}

test "O08 serialize TagHostRecord (0x40) and TagHostTransferred (0x41) round-trip and G1 validation" (sys: &System) {
    Assert(try WithEnv(sys, BodyHostRecordsAndTransfers))
}
