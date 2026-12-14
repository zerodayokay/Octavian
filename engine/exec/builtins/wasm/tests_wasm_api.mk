// Comprehensive end-to-end tests for the WebAssembly JavaScript API (`oct_exec.builtins/wasm`, W1E):
// `WebAssembly.validate`, `compile`, `instantiate`, `compileStreaming`, `instantiateStreaming`,
// `WebAssembly.{Module,Instance,Memory,Table,Global}`, JS<->Wasm calls, imports, re-entrancy, traps,
// i64 BigInt, multi-value, funcref/externref, v128 boundary rejection, DataStore detach-on-grow,
// and real Halo moving nursery GC + HV1 `walk.Walk` verification.

import builtins_bigint = builtins.bigint
import builtins.buffer
import builtins.errors
import builtins.object
import builtins.promise
import front_wasm = oct_front.wasm
import oct_base.hash
import oct_heap.cage
import oct_heap.cx
import oct_heap.halo
import oct_heap.stack
import oct_heap.trusted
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

const ApiTestSecret: hash.Secret = hash.Secret(k0: 0x5741_534D_4150_4931, k1: 0x4F43_5441_5649_414E)
const ApiTestAgent: u32 = 1

type ApiBody = fn(env: mut runtime.Env, a: &Arena, ck: mut string.Checks): void

view struct ApiRun {
    body: ApiBody
    ck: string.Checks
}

// Host JS test callbacks registered at the end of `ApiNatives`.
// Callback 0 (`jsAdd`): returns arg0 + arg1 + 1000 (if arg0 == 999, throws RangeError!).
JsCbAdd(env: mut runtime.Env, fp: u64): word.Value {
    a := runtime.Arg(&*env, fp, 0)
    b := runtime.Arg(&*env, fp, 1)
    if !word.IsInt32(a) || !word.IsInt32(b) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "expected int32")
    }
    x := word.UnboxInt32(a)
    y := word.UnboxInt32(b)
    if x == 999 {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "js host boom")
    }
    return word.BoxInt32(x +% y +% 1000)
}

// Callback 1 (`responseArrayBuffer`): returns `this.buf` for streaming tests.
JsCbResponseArrayBuffer(env: mut runtime.Env, fp: u64): word.Value {
    th := runtime.ThisArg(&*env, fp)
    if !word.IsObject(th) {
        return word.Undefined
    }
    t := runtime.ReserveTopWith(env, &[th]) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return GetNamedProp(env, &t, 0, "buf")
}

// Callback 2 (`headersGet`): the exact `application/wasm` Content-Type of a streaming test Response.
JsCbHeadersGet(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    ct := env.s.InternBytes(env.atoms, "application/wasm".AsBytes()) else { return runtime.InternalIn(env) }
    return word.EncodeStringUnchecked(ct)
}

const ApiNatives: [28]runtime.NativeFn = [
    WebAssemblyValidate,                // 0
    WebAssemblyCompile,                 // 1
    WebAssemblyInstantiate,             // 2
    WebAssemblyCompileStreaming,        // 3
    WebAssemblyInstantiateStreaming,    // 4
    WebAssemblyModuleConstructor,       // 5
    WebAssemblyModuleExports,           // 6
    WebAssemblyModuleImports,           // 7
    WebAssemblyModuleCustomSections,    // 8
    WebAssemblyInstanceConstructor,     // 9
    WebAssemblyInstanceExportsGetter,   // 10
    WebAssemblyMemoryConstructor,       // 11
    WebAssemblyMemoryBufferGetter,      // 12
    WebAssemblyMemoryGrow,              // 13
    WebAssemblyTableConstructor,        // 14
    WebAssemblyTableLengthGetter,       // 15
    WebAssemblyTableGet,                // 16
    WebAssemblyTableSet,                // 17
    WebAssemblyTableGrow,               // 18
    WebAssemblyGlobalConstructor,       // 19
    WebAssemblyGlobalValueGetter,       // 20
    WebAssemblyGlobalValueSetter,       // 21
    WebAssemblyGlobalValueOf,           // 22
    WebAssemblyCompileErrorConstructor, // 23
    WebAssemblyLinkErrorConstructor,    // 24
    WebAssemblyRuntimeErrorConstructor, // 25
    JsCbAdd,                            // 26
    JsCbResponseArrayBuffer,            // 27
]

const NValidate: u32 = 0
const NCompile: u32 = 1
const NInstantiate: u32 = 2
const NCompileStream: u32 = 3
const NInstantiateStream: u32 = 4
const NModCtor: u32 = 5
const NModExports: u32 = 6
const NModImports: u32 = 7
const NModCustom: u32 = 8
const NInstCtor: u32 = 9
const NInstExports: u32 = 10
const NMemCtor: u32 = 11
const NMemBuf: u32 = 12
const NMemGrow: u32 = 13
const NTblCtor: u32 = 14
const NTblLen: u32 = 15
const NTblGet: u32 = 16
const NTblSet: u32 = 17
const NTblGrow: u32 = 18
const NGlobCtor: u32 = 19
const NGlobGet: u32 = 20
const NGlobSet: u32 = 21
const NGlobValOf: u32 = 22
const NJsAdd: u32 = 26
const NJsRespAb: u32 = 27

const ExtraNatives: [12]runtime.NativeFn = [
    buffer.ArrayBufferConstructor,     // 28
    buffer.ArrayBufferProtoByteLength, // 29
    buffer.ArrayBufferProtoDetached,   // 30
    buffer.ArrayBufferProtoTransfer,   // 31
    buffer.DataViewConstructor,        // 32
    buffer.DataViewProtoGetInt32,      // 33
    buffer.DataViewProtoSetInt32,      // 34
    promise.PromiseConstructor,        // 35
    builtins_bigint.BigIntNative,      // 36
    errors.TypeErrorNative,            // 37
    runtime.PromiseInternalNative,     // 38
    JsCbHeadersGet,                    // 39
]

const NAbCtor: u32 = 28
const NAbByteLen: u32 = 29
const NAbDetached: u32 = 30
const NAbTransfer: u32 = 31
const NDvCtor: u32 = 32
const NDvGetI32: u32 = 33
const NDvSetI32: u32 = 34
const NPromiseCtor: u32 = 35
const NBigIntCtor: u32 = 36
const NPromiseInternal: u32 = 38
const NJsHdrGet: u32 = 39

WithApiEnv(sys: &System, body: ApiBody): string.HeapError!bool {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var no_input: [1]u8 = [0]
    var run := ApiRun(body: body, ck: string.Checks.New())
    try string.RunOnHeap(&a, no_input[0..0], ApiTestSecret, ApiEnvOnHeap, mut run)
    return run.ck.AllHeld()
}

ApiEnvOnHeap(input: []u8, a: &Arena, s: mut string.StrHeap, henv: &string.HeapEnv, run: mut ApiRun): string.HeapError!void {
    _ = input
    var ss_store := trusted.ClusterTrustedAlloc.New(henv.pool, trusted.UnlimitedTrustedBytes)
    defer { _ = ss_store.Release() }
    var ss := try shape.ShapeSpace.New(henv.pool, &ss_store, 4096, 64, cx.NoChecksHooks)
    defer { _ = ss.Release() }
    var talloc := trusted.AgentTrustedAlloc.New(henv.pool, 262_144)
    defer { _ = talloc.Release() }
    s.agent_cx.agent_id = ApiTestAgent
    state := s.state
    var agent := try shape.AgentShapes.New(&talloc, state, ApiTestAgent)
    defer agent.Release()
    var cyc := try halo.OldCycle.New(a, henv.pool, ApiTestAgent, s.old.SweepEpoch(), 1024)
    defer cyc.Release()
    var r1 := try realm.Realm.NewWithStores(a, &ss, none, 1, 0, ApiTestAgent, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), ApiTestSecret, s.c, 256)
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
    var all_fns: [40]runtime.NativeFn = [WebAssemblyValidate; 40]
    for i in 0..28 {
        all_fns[i] = ApiNatives[i]
    }
    for i in 0..12 {
        all_fns[28 + i] = ExtraNatives[i]
    }
    natives := try runtime.RegisterNatives(mut ct, &all_fns)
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
    // Wire %Object.prototype% with null [[Prototype]] so prototype chains terminate!
    op_sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, realm.ProtoNull, 4, 0, env.realm.Subspace(), 0)) else {
        run.ck.That(false)
        return
    }
    op_rec := env.ss.GetShape(op_sid)
    var h_op := runtime.HeapOf(mut *env.s)
    op_cell := closure.NewObjectCell(mut h_op, op_sid, &op_rec, elements.KindPackedInt32, &closure.NoSlots) else {
        run.ck.That(false)
        return
    }
    run.ck.That(env.realm.SetIntrinsic(realm.IntrinsicId.ObjectProto, word.EncodeObjectUnchecked(op_cell.idx)))
    // Wire remaining core + WebAssembly prototype intrinsics cleanly.
    for pid in [
        realm.IntrinsicId.FunctionProto,
        realm.IntrinsicId.ArrayProto,
        realm.IntrinsicId.ErrorProto,
        realm.IntrinsicId.TypeErrorProto,
        realm.IntrinsicId.RangeErrorProto,
        realm.IntrinsicId.ArrayBufferProto,
        realm.IntrinsicId.SharedArrayBufferProto,
        realm.IntrinsicId.DataViewProto,
        realm.IntrinsicId.PromiseProto,
        realm.IntrinsicId.WebAssemblyModuleProto,
        realm.IntrinsicId.WebAssemblyInstanceProto,
        realm.IntrinsicId.WebAssemblyMemoryProto,
        realm.IntrinsicId.WebAssemblyTableProto,
        realm.IntrinsicId.WebAssemblyGlobalProto,
        realm.IntrinsicId.WebAssemblyCompileErrorProto,
        realm.IntrinsicId.WebAssemblyLinkErrorProto,
        realm.IntrinsicId.WebAssemblyRuntimeErrorProto,
    ] {
        p := object.NewObj(mut env) else {
            run.ck.That(false)
            return
        }
        run.ck.That(env.realm.SetIntrinsic(pid, p))
    }
    // Wire constructors + `.prototype` links for Promise, ArrayBuffer, DataView, and WebAssembly.*.
    for pair in [
        (id: realm.IntrinsicId.ArrayBuffer, proto: realm.IntrinsicId.ArrayBufferProto, fn_i: NAbCtor),
        (id: realm.IntrinsicId.DataView, proto: realm.IntrinsicId.DataViewProto, fn_i: NDvCtor),
        (id: realm.IntrinsicId.Promise, proto: realm.IntrinsicId.PromiseProto, fn_i: NPromiseCtor),
        (id: realm.IntrinsicId.WebAssemblyModule, proto: realm.IntrinsicId.WebAssemblyModuleProto, fn_i: NModCtor),
        (id: realm.IntrinsicId.WebAssemblyInstance, proto: realm.IntrinsicId.WebAssemblyInstanceProto, fn_i: NInstCtor),
        (id: realm.IntrinsicId.WebAssemblyMemory, proto: realm.IntrinsicId.WebAssemblyMemoryProto, fn_i: NMemCtor),
        (id: realm.IntrinsicId.WebAssemblyTable, proto: realm.IntrinsicId.WebAssemblyTableProto, fn_i: NTblCtor),
        (id: realm.IntrinsicId.WebAssemblyGlobal, proto: realm.IntrinsicId.WebAssemblyGlobalProto, fn_i: NGlobCtor),
    ] {
        fn_obj := object.NativeFunction(mut env, pair.fn_i, true) else {
            run.ck.That(false)
            return
        }
        run.ck.That(env.realm.SetIntrinsic(pair.id, fn_obj))
        pt := runtime.ReserveTopWith(mut env, [fn_obj, env.realm.GetIntrinsic(pair.proto)][..]) else {
            run.ck.That(false)
            return
        }
        _ = DefineDataProp(mut env, &pt, 0, "prototype", 1, shape.AttrWritable)
        runtime.Release(mut env, pt)
    }

    pi_fn := object.NativeFunction(mut env, NPromiseInternal, false) else {
        run.ck.That(false)
        return
    }
    run.ck.That(env.realm.SetIntrinsic(realm.IntrinsicId.PromiseInternal, pi_fn))

    run.body(mut env, a, mut run.ck)
}

// Helper: creates an ArrayBuffer populated with `bytes`.
MakeBufFromBytes(env: mut runtime.Env, bytes: []u8): ?word.Value {
    t := runtime.ReserveTop(env, 3) else { return none }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, env.realm.GetIntrinsic(realm.IntrinsicId.ArrayBuffer))
    ab := buffer.AllocateArrayBuffer(env, &t, 0, 1, 2, Cast[u64](bytes.Len()), false, 0)
    if word.IsSentinel(ab) {
        return none
    }
    ab_idx := word.RefIndex(t.Load(&*env.vs, 1))
    st := buffer.BufferStoreIdx(&*env, ab_idx)
    if st != 0 && bytes.Len() > 0 {
        st_sz := buffer.BufferStoreSize(&*env, st)
        _ = env.s.bt.CellWriteBytes(env.s.c, st, st_sz, elements.StoreHeaderBytes, bytes)
    }
    return some(t.Load(&*env.vs, 1))
}

// Helper: constructs via native index `fn_i` (as `new Ctor(...args)`).
NewNative(env: mut runtime.Env, fn_i: u32, args: []word.Value): word.Value {
    t := runtime.ReserveTop(env, Cast[u64](args.Len()) +% 1) else { return word.Exc }
    defer runtime.Release(env, t)
    for i in 0..args.Len() {
        t.Store(mut *env.vs, Cast[u64](i) +% 1, args[i])
    }
    ctor := object.NativeFunction(env, fn_i, true) else { return word.Exc }
    t.Store(mut *env.vs, 0, ctor)
    var sc := env.scratch.Sub() else { return word.Exc }
    defer sc.Free()
    argv := sc.Slice[word.Value](args.Len()) else { return word.Exc }
    for i in 0..args.Len() {
        argv[i] = t.Load(&*env.vs, Cast[u64](i) +% 1)
    }
    return runtime.Construct(env, t.Load(&*env.vs, 0), argv[..], t.Load(&*env.vs, 0))
}

SetObjProp(env: mut runtime.Env, o_slot: u64, t: &runtime.Temps, key: str, val: word.Value, tmp_slot: u64): bool {
    t.Store(mut *env.vs, tmp_slot, val)
    return DefineDataProp(env, t, o_slot, key, tmp_slot, shape.AttrDefaultData)
}

// Checks pending exception prototype equals `proto_id` and clears it.
TakeExcHasProto(env: mut runtime.Env, proto_id: realm.IntrinsicId): bool {
    ex := runtime.TakePending(env)
    if !word.IsObject(ex) {
        return false
    }
    return runtime.GetPrototypeOf(env, word.RefIndex(ex)) == env.realm.GetIntrinsic(proto_id)
}

PromiseStateOf(env: &runtime.Env, p: word.Value): u32 {
    if !word.IsObject(p) {
        return 99
    }
    return Trunc[u32](env.s.bt.CellLoadValue(env.s.c, word.RefIndex(p), 40, cage.ObjectHeaderBytes) & 3)
}

PromiseResultOf(env: &runtime.Env, p: word.Value): word.Value {
    if !word.IsObject(p) {
        return word.Undefined
    }
    return env.s.bt.CellLoadValue(env.s.c, word.RefIndex(p), 40, cage.ObjectHeaderBytes +% 8)
}

// Minimal valid Wasm module bytes: magic + version 1.
const MinimalWasm: [8]u8 = [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]

// Module with 1 import ("env"."f" func->()), 1 export ("g" func->i32 = 42), and 1 custom section ("note" = "hi").
const InspectWasm: [57]u8 = [
    0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00,
    // Type section (2 types:->(),->i32)
    0x01, 0x08, 0x02, 0x60, 0x00, 0x00, 0x60, 0x00, 0x01, 0x7F,
    // Import section: "env"."f" func type 0
    0x02, 0x09, 0x01, 0x03, 0x65, 0x6E, 0x76, 0x01, 0x66, 0x00, 0x00,
    // Function section: 1 func type 1
    0x03, 0x02, 0x01, 0x01,
    // Export section: "g" func 1
    0x07, 0x05, 0x01, 0x01, 0x67, 0x00, 0x01,
    // Code section: i32.const 42; end
    0x0A, 0x06, 0x01, 0x04, 0x00, 0x41, 0x2A, 0x0B,
    // Custom section: name="note", payload="hi"
    0x00, 0x07, 0x04, 0x6E, 0x6F, 0x74, 0x65, 0x68, 0x69,
]

// ---- Test 1: validate, Module, exports, imports, customSections, CompileError ----

BodyApiValidateAndModule(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    t := runtime.ReserveTop(env, 6) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)

    // validate(validBuf) == true, validate(badBuf) == false, validate(123) throws TypeError.
    vb := MakeBufFromBytes(env, &InspectWasm) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 0, vb)
    ck.That(object.CallNative(env, NValidate, word.Undefined, &[t.Load(&*env.vs, 0)]) == word.True)

    // DataView subview covering bytes 0..8 (MinimalWasm) is valid; bytes 1..8 is invalid.
    dv_ok := NewNative(env, NDvCtor, &[t.Load(&*env.vs, 0), word.BoxInt32(0), word.BoxInt32(8)])
    t.Store(mut *env.vs, 1, dv_ok)
    ck.That(object.CallNative(env, NValidate, word.Undefined, &[t.Load(&*env.vs, 1)]) == word.True)
    dv_bad := NewNative(env, NDvCtor, &[t.Load(&*env.vs, 0), word.BoxInt32(1), word.BoxInt32(7)])
    t.Store(mut *env.vs, 2, dv_bad)
    ck.That(object.CallNative(env, NValidate, word.Undefined, &[t.Load(&*env.vs, 2)]) == word.False)
    ck.That(object.CallNative(env, NValidate, word.Undefined, &[word.BoxInt32(7)]) == word.Exc)
    ck.That(TakeExcHasProto(env, realm.IntrinsicId.TypeErrorProto))

    // new WebAssembly.Module(invalid) throws WebAssembly.CompileError; calling without new throws TypeError.
    ck.That(NewNative(env, NModCtor, &[t.Load(&*env.vs, 2)]) == word.Exc)
    ck.That(TakeExcHasProto(env, realm.IntrinsicId.WebAssemblyCompileErrorProto))
    ck.That(object.CallNative(env, NModCtor, word.Undefined, &[t.Load(&*env.vs, 0)]) == word.Exc)
    ck.That(TakeExcHasProto(env, realm.IntrinsicId.TypeErrorProto))

    // Valid Module + exports + imports + customSections.
    mod_w := NewNative(env, NModCtor, &[t.Load(&*env.vs, 0)])
    ck.That(IsWasmModuleObj(&*env, mod_w))
    t.Store(mut *env.vs, 3, mod_w)

    ex_arr := object.CallNative(env, NModExports, word.Undefined, &[t.Load(&*env.vs, 3)])
    t.Store(mut *env.vs, 4, ex_arr)
    ex0 := runtime.GetProperty(env, word.RefIndex(t.Load(&*env.vs, 4)), prop.PropertyKey.Index(i: 0), t.Load(&*env.vs, 4))
    t.Store(mut *env.vs, 5, ex0)
    ck.That(object.IsStr(env, GetNamedProp(env, &t, 5, "name"), "g"))
    ck.That(object.IsStr(env, GetNamedProp(env, &t, 5, "kind"), "function"))

    im_arr := object.CallNative(env, NModImports, word.Undefined, &[t.Load(&*env.vs, 3)])
    t.Store(mut *env.vs, 4, im_arr)
    im0 := runtime.GetProperty(env, word.RefIndex(t.Load(&*env.vs, 4)), prop.PropertyKey.Index(i: 0), t.Load(&*env.vs, 4))
    t.Store(mut *env.vs, 5, im0)
    ck.That(object.IsStr(env, GetNamedProp(env, &t, 5, "module"), "env"))
    ck.That(object.IsStr(env, GetNamedProp(env, &t, 5, "name"), "f"))
    ck.That(object.IsStr(env, GetNamedProp(env, &t, 5, "kind"), "function"))

    note_s := object.Str(env, "note") else {
        ck.That(false)
        return
    }
    cs_arr := object.CallNative(env, NModCustom, word.Undefined, &[t.Load(&*env.vs, 3), note_s])
    t.Store(mut *env.vs, 4, cs_arr)
    cs0 := runtime.GetProperty(env, word.RefIndex(t.Load(&*env.vs, 4)), prop.PropertyKey.Index(i: 0), t.Load(&*env.vs, 4))
    ck.That(buffer.IsArrayBufferObj(&*env, cs0))
    ck.That(buffer.ArrayBufferByteLength(&*env, word.RefIndex(cs0)) == 2)
}

// ---- Test 2: WebAssembly.Memory, .buffer, DataView interop, .grow detach, transfer-reject, shared ----

BodyApiMemory(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    t := runtime.ReserveTop(env, 6) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)

    // { initial: 1, maximum: 3 }
    desc := object.NewObj(env) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 0, desc)
    ck.That(SetObjProp(env, 0, &t, "initial", word.BoxInt32(1), 5))
    ck.That(SetObjProp(env, 0, &t, "maximum", word.BoxInt32(3), 5))
    mem := NewNative(env, NMemCtor, &[t.Load(&*env.vs, 0)])
    ck.That(IsWasmMemoryObj(&*env, mem))
    t.Store(mut *env.vs, 1, mem)

    // .buffer identity cached, byteLength == 65536, transfer() throws TypeError.
    b1 := object.CallNative(env, NMemBuf, t.Load(&*env.vs, 1), &object.NoValues)
    t.Store(mut *env.vs, 2, b1)
    ck.That(buffer.IsArrayBufferObj(&*env, t.Load(&*env.vs, 2)))
    ck.That(object.CallNative(env, NMemBuf, t.Load(&*env.vs, 1), &object.NoValues) == t.Load(&*env.vs, 2))
    ck.That(object.CallNative(env, NAbByteLen, t.Load(&*env.vs, 2), &object.NoValues) == word.BoxInt32(65536))
    ck.That(object.CallNative(env, NAbTransfer, t.Load(&*env.vs, 2), &object.NoValues) == word.Exc)
    ck.That(TakeExcHasProto(env, realm.IntrinsicId.TypeErrorProto))

    // Write 0x13572468 via DataView at offset 16.
    dv := NewNative(env, NDvCtor, &[t.Load(&*env.vs, 2)])
    t.Store(mut *env.vs, 3, dv)
    ck.That(object.CallNative(env, NDvSetI32, t.Load(&*env.vs, 3), &[word.BoxInt32(16), word.BoxInt32(0x1357_2468), word.True]) == word.Undefined)

    // grow(1) returns 1, detaches old buffer, preserves written data in new 128 KiB buffer!
    old_p := object.CallNative(env, NMemGrow, t.Load(&*env.vs, 1), &[word.BoxInt32(1)])
    ck.That(old_p == word.BoxInt32(1))
    ck.That(object.CallNative(env, NAbDetached, t.Load(&*env.vs, 2), &object.NoValues) == word.True)
    b2 := object.CallNative(env, NMemBuf, t.Load(&*env.vs, 1), &object.NoValues)
    t.Store(mut *env.vs, 4, b2)
    ck.That(b2 != t.Load(&*env.vs, 2))
    ck.That(object.CallNative(env, NAbByteLen, t.Load(&*env.vs, 4), &object.NoValues) == word.BoxInt32(131072))
    dv2 := NewNative(env, NDvCtor, &[t.Load(&*env.vs, 4)])
    ck.That(object.CallNative(env, NDvGetI32, dv2, &[word.BoxInt32(16), word.True]) == word.BoxInt32(0x1357_2468))

    // grow(2) past max 3 throws RangeError, leaving b2 attached.
    ck.That(object.CallNative(env, NMemGrow, t.Load(&*env.vs, 1), &[word.BoxInt32(2)]) == word.Exc)
    ck.That(TakeExcHasProto(env, realm.IntrinsicId.RangeErrorProto))
    ck.That(object.CallNative(env, NAbDetached, t.Load(&*env.vs, 4), &object.NoValues) == word.False)

    // Shared memory requires maximum; with maximum creates SharedArrayBuffer and grows without detaching.
    sdesc := object.NewObj(env) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 0, sdesc)
    ck.That(SetObjProp(env, 0, &t, "initial", word.BoxInt32(1), 5))
    ck.That(SetObjProp(env, 0, &t, "shared", word.True, 5))
    ck.That(NewNative(env, NMemCtor, &[t.Load(&*env.vs, 0)]) == word.Exc)
    ck.That(TakeExcHasProto(env, realm.IntrinsicId.TypeErrorProto))
    ck.That(SetObjProp(env, 0, &t, "maximum", word.BoxInt32(2), 5))
    smem := NewNative(env, NMemCtor, &[t.Load(&*env.vs, 0)])
    ck.That(IsWasmMemoryObj(&*env, smem))
    t.Store(mut *env.vs, 1, smem)
    sb := object.CallNative(env, NMemBuf, t.Load(&*env.vs, 1), &object.NoValues)
    ck.That(buffer.IsSharedArrayBufferObj(&*env, sb))
    ck.That(object.CallNative(env, NMemGrow, t.Load(&*env.vs, 1), &[word.BoxInt32(1)]) == word.BoxInt32(1))
}

// ---- Test 3: WebAssembly.Table & WebAssembly.Global ----

BodyApiTableAndGlobal(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    t := runtime.ReserveTop(env, 6) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)

    // externref Table(initial: 2, maximum: 4, init: obj1)
    tdesc := object.NewObj(env) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 0, tdesc)
    ext_s := object.Str(env, "externref") else {
        ck.That(false)
        return
    }
    ck.That(SetObjProp(env, 0, &t, "element", ext_s, 5))
    ck.That(SetObjProp(env, 0, &t, "initial", word.BoxInt32(2), 5))
    ck.That(SetObjProp(env, 0, &t, "maximum", word.BoxInt32(4), 5))
    obj1 := object.NewObj(env) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 1, obj1)
    tbl := NewNative(env, NTblCtor, &[t.Load(&*env.vs, 0), t.Load(&*env.vs, 1)])
    ck.That(IsWasmTableObj(&*env, tbl))
    t.Store(mut *env.vs, 2, tbl)
    ck.That(object.CallNative(env, NTblLen, t.Load(&*env.vs, 2), &object.NoValues) == word.BoxInt32(2))
    ck.That(object.CallNative(env, NTblGet, t.Load(&*env.vs, 2), &[word.BoxInt32(0)]) == t.Load(&*env.vs, 1))
    ck.That(object.CallNative(env, NTblSet, t.Load(&*env.vs, 2), &[word.BoxInt32(1), word.BoxInt32(77)]) == word.Undefined)
    ck.That(object.CallNative(env, NTblGet, t.Load(&*env.vs, 2), &[word.BoxInt32(1)]) == word.BoxInt32(77))
    ck.That(object.CallNative(env, NTblGrow, t.Load(&*env.vs, 2), &[word.BoxInt32(2), word.BoxInt32(99)]) == word.BoxInt32(2))
    ck.That(object.CallNative(env, NTblLen, t.Load(&*env.vs, 2), &object.NoValues) == word.BoxInt32(4))
    ck.That(object.CallNative(env, NTblGet, t.Load(&*env.vs, 2), &[word.BoxInt32(3)]) == word.BoxInt32(99))
    ck.That(object.CallNative(env, NTblGrow, t.Load(&*env.vs, 2), &[word.BoxInt32(1)]) == word.Exc)
    ck.That(TakeExcHasProto(env, realm.IntrinsicId.RangeErrorProto))

    // anyfunc Table rejects plain JS function with TypeError.
    af_s := object.Str(env, "anyfunc") else {
        ck.That(false)
        return
    }
    ck.That(SetObjProp(env, 0, &t, "element", af_s, 5))
    ftbl := NewNative(env, NTblCtor, &[t.Load(&*env.vs, 0)])
    t.Store(mut *env.vs, 2, ftbl)
    ck.That(object.CallNative(env, NTblGet, t.Load(&*env.vs, 2), &[word.BoxInt32(0)]) == word.Null)
    js_fn := object.NativeFunction(env, NJsAdd, false) else {
        ck.That(false)
        return
    }
    ck.That(object.CallNative(env, NTblSet, t.Load(&*env.vs, 2), &[word.BoxInt32(0), js_fn]) == word.Exc)
    ck.That(TakeExcHasProto(env, realm.IntrinsicId.TypeErrorProto))

    // Mutable i64 Global (BigInt conversion, value getter/setter, valueOf, immutable TypeError).
    gdesc := object.NewObj(env) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 0, gdesc)
    i64_s := object.Str(env, "i64") else {
        ck.That(false)
        return
    }
    ck.That(SetObjProp(env, 0, &t, "value", i64_s, 5))
    ck.That(SetObjProp(env, 0, &t, "mutable", word.True, 5))
    bi123 := object.CallNative(env, NBigIntCtor, word.Undefined, &[word.BoxInt32(123)])
    t.Store(mut *env.vs, 3, bi123)
    glob := NewNative(env, NGlobCtor, &[t.Load(&*env.vs, 0), t.Load(&*env.vs, 3)])
    ck.That(IsWasmGlobalObj(&*env, glob))
    t.Store(mut *env.vs, 4, glob)
    gv := object.CallNative(env, NGlobGet, t.Load(&*env.vs, 4), &object.NoValues)
    ck.That(word.IsBigInt(gv) && (builtins_bigint.ToBigInt64(env, gv) else { i64(0) }) == 123)
    bi999 := object.CallNative(env, NBigIntCtor, word.Undefined, &[word.BoxInt32(999)])
    ck.That(object.CallNative(env, NGlobSet, t.Load(&*env.vs, 4), &[bi999]) == word.Undefined)
    gv2 := object.CallNative(env, NGlobValOf, t.Load(&*env.vs, 4), &object.NoValues)
    ck.That(word.IsBigInt(gv2) && (builtins_bigint.ToBigInt64(env, gv2) else { i64(0) }) == 999)

    // Immutable i32 global rejects .value = 5 with TypeError.
    i32_s := object.Str(env, "i32") else {
        ck.That(false)
        return
    }
    ck.That(SetObjProp(env, 0, &t, "value", i32_s, 5))
    ck.That(SetObjProp(env, 0, &t, "mutable", word.False, 5))
    iglob := NewNative(env, NGlobCtor, &[t.Load(&*env.vs, 0), word.BoxInt32(7)])
    t.Store(mut *env.vs, 4, iglob)
    ck.That(object.CallNative(env, NGlobGet, t.Load(&*env.vs, 4), &object.NoValues) == word.BoxInt32(7))
    ck.That(object.CallNative(env, NGlobSet, t.Load(&*env.vs, 4), &[word.BoxInt32(8)]) == word.Exc)
    ck.That(TakeExcHasProto(env, realm.IntrinsicId.TypeErrorProto))
}

// ---- Test 4: Instance, JS<->Wasm calls, imports, re-export, i64/multi-value/v128/traps, GC + HV1 ----

// Builds a rich integration module:
// Imports: ("env","jsAdd"): (i32,i32)->i32; ("env","mem"): mem min 1 max 3; ("env","g"): mut i32
// Exports:
//  - "reexp" (func 0: re-exported JS import!)
//  - "callJs" (func 1: (a,b)->i32 calling import 0)
//  - "add64" (func 2: (i64,i64)->i64)
//  - "swap" (func 3: (i32,i32)->(i32,i32))
//  - "growAndWrite" (func 4: (i32)->i32: stores at 0, grows memory by 1, bumps global +1, returns old pages)
//  - "divZero" (func 5:->i32: 1 / 0 -> RuntimeError)
//  - "simdId" (func 6: (v128)->v128 -> TypeError from JS)
BuildFullJsInteropModule(a: &Arena): []u8 from a {
    var out := List[u8].New(a)
    out.Extend(&front_wasm.WasmMagic) else {}
    out.Extend(&front_wasm.WasmVersion1) else {}

    // Section 1 (Type): 6 types (34 payload bytes + 2 header bytes = 36)
    types_sec: [36]u8 = [
        0x01, 34, 0x06,
        0x60, 2, 0x7F, 0x7F, 1, 0x7F,
        0x60, 2, 0x7E, 0x7E, 1, 0x7E,
        0x60, 2, 0x7F, 0x7F, 2, 0x7F, 0x7F,
        0x60, 1, 0x7F, 1, 0x7F,
        0x60, 0, 1, 0x7F,
        0x60, 1, 0x7B, 1, 0x7B,
    ]
    out.Extend(&types_sec) else {}

    // Section 2 (Import): 3 imports ("env"."jsAdd", "env"."mem", "env"."g") (34 payload bytes + 2 = 36)
    imp_sec: [36]u8 = [
        0x02, 34, 0x03,
        0x03, 0x65, 0x6E, 0x76, 0x05, 0x6A, 0x73, 0x41, 0x64, 0x64, 0x00, 0x00,
        0x03, 0x65, 0x6E, 0x76, 0x03, 0x6D, 0x65, 0x6D, 0x02, 0x01, 0x01, 0x03,
        0x03, 0x65, 0x6E, 0x76, 0x01, 0x67, 0x03, 0x7F, 0x01,
    ]
    out.Extend(&imp_sec) else {}

    // Section 3 (Function): 6 defined funcs (indices 1..6) -> types [0, 1, 2, 3, 4, 5]
    fn_sec: [9]u8 = [0x03, 7, 6, 0, 1, 2, 3, 4, 5]
    out.Extend(&fn_sec) else {}

    // Section 7 (Export): 7 exports (67 payload bytes + 2 = 69)
    ex_sec: [69]u8 = [
        0x07, 67, 7,
        5, 0x72, 0x65, 0x65, 0x78, 0x70, 0x00, 0,                                            // "reexp" -> func 0
        6, 0x63, 0x61, 0x6C, 0x6C, 0x4A, 0x73, 0x00, 1,                                      // "callJs" -> func 1
        5, 0x61, 0x64, 0x64, 0x36, 0x34, 0x00, 2,                                            // "add64" -> func 2
        4, 0x73, 0x77, 0x61, 0x70, 0x00, 3,                                                  // "swap" -> func 3
        12, 0x67, 0x72, 0x6F, 0x77, 0x41, 0x6E, 0x64, 0x57, 0x72, 0x69, 0x74, 0x65, 0x00, 4, // "growAndWrite" -> func 4
        7, 0x64, 0x69, 0x76, 0x5A, 0x65, 0x72, 0x6F, 0x00, 5,                                // "divZero" -> func 5
        6, 0x73, 0x69, 0x6D, 0x64, 0x49, 0x64, 0x00, 6,                                      // "simdId" -> func 6
    ]
    out.Extend(&ex_sec) else {}

    // Section 10 (Code): 6 bodies (59 payload bytes + 2 = 61)
    code_sec: [61]u8 = [
        0x0A, 59, 6,
        // func 1 (callJs): 8 bytes
        8, 0, 0x20, 0, 0x20, 1, 0x10, 0, 0x0B,
        // func 2 (add64): 7 bytes
        7, 0, 0x20, 0, 0x20, 1, 0x7C, 0x0B,
        // func 3 (swap): 6 bytes
        6, 0, 0x20, 1, 0x20, 0, 0x0B,
        // func 4 (growAndWrite): 20 bytes
        20, 0, 0x41, 0, 0x20, 0, 0x36, 0, 0, 0x23, 0, 0x41, 1, 0x6A, 0x24, 0, 0x41, 1, 0x40, 0, 0x0B,
        // func 5 (divZero): 7 bytes
        7, 0, 0x41, 1, 0x41, 0, 0x6D, 0x0B,
        // func 6 (simdId): 4 bytes
        4, 0, 0x20, 0, 0x0B,
    ]
    out.Extend(&code_sec) else {}
    return out.Done()[..]
}

BodyApiInstanceAndGc(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    // Temps: 0 mod, 1 mem, 2 glob, 3 imports_obj, 4 inst, 5 exports, 6 old_buf, 7 tmp0, 8 tmp1, 9 tmp2.
    t := runtime.ReserveTop(env, 10) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)

    mod_bytes := BuildFullJsInteropModule(a)
    mb := MakeBufFromBytes(env, mod_bytes) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 7, mb)
    mod_w := NewNative(env, NModCtor, &[t.Load(&*env.vs, 7)])
    ck.That(IsWasmModuleObj(&*env, mod_w))
    t.Store(mut *env.vs, 0, mod_w)

    // Missing importObject throws TypeError.
    ck.That(NewNative(env, NInstCtor, &[t.Load(&*env.vs, 0)]) == word.Exc)
    ck.That(TakeExcHasProto(env, realm.IntrinsicId.TypeErrorProto))

    // Allocate Memory(1, 3) and mutable i32 Global(10).
    md := object.NewObj(env) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 7, md)
    ck.That(SetObjProp(env, 7, &t, "initial", word.BoxInt32(1), 8))
    ck.That(SetObjProp(env, 7, &t, "maximum", word.BoxInt32(3), 8))
    mem := NewNative(env, NMemCtor, &[t.Load(&*env.vs, 7)])
    t.Store(mut *env.vs, 1, mem)
    ob := object.CallNative(env, NMemBuf, t.Load(&*env.vs, 1), &object.NoValues)
    t.Store(mut *env.vs, 6, ob)

    gd := object.NewObj(env) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 7, gd)
    i32_s := object.Str(env, "i32") else {
        ck.That(false)
        return
    }
    ck.That(SetObjProp(env, 7, &t, "value", i32_s, 8))
    ck.That(SetObjProp(env, 7, &t, "mutable", word.True, 8))
    glob := NewNative(env, NGlobCtor, &[t.Load(&*env.vs, 7), word.BoxInt32(10)])
    t.Store(mut *env.vs, 2, glob)

    // Build importObject = { env: { jsAdd, mem, g } }.
    imp_env := object.NewObj(env) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 7, imp_env)
    js_add := object.NativeFunction(env, NJsAdd, false) else {
        ck.That(false)
        return
    }
    ck.That(SetObjProp(env, 7, &t, "jsAdd", js_add, 8))
    ck.That(SetObjProp(env, 7, &t, "mem", t.Load(&*env.vs, 1), 8))
    ck.That(SetObjProp(env, 7, &t, "g", t.Load(&*env.vs, 2), 8))
    imp_obj := object.NewObj(env) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 3, imp_obj)
    ck.That(SetObjProp(env, 3, &t, "env", t.Load(&*env.vs, 7), 8))

    // Instantiate!
    inst := NewNative(env, NInstCtor, &[t.Load(&*env.vs, 0), t.Load(&*env.vs, 3)])
    ck.That(IsWasmInstanceObj(&*env, inst))
    t.Store(mut *env.vs, 4, inst)

    // .exports is a frozen null-prototype object.
    ex := object.CallNative(env, NInstExports, t.Load(&*env.vs, 4), &object.NoValues)
    ck.That(word.IsObject(ex))
    t.Store(mut *env.vs, 5, ex)
    ck.That(runtime.GetPrototypeOf(env, word.RefIndex(t.Load(&*env.vs, 5))) == word.Null)

    // 1. Re-exported JS import is an Exported Wasm Function AND callable!
    reexp := GetNamedProp(env, &t, 5, "reexp")
    ck.That(IsWasmExportedFunc(&*env, reexp))
    t.Store(mut *env.vs, 7, reexp)
    ck.That(runtime.Call(env, t.Load(&*env.vs, 7), word.Undefined, &[word.BoxInt32(3), word.BoxInt32(4)]) == word.BoxInt32(1007))

    // 2. Wasm -> JS import call + JS exception propagation intact (RangeError).
    call_js := GetNamedProp(env, &t, 5, "callJs")
    t.Store(mut *env.vs, 7, call_js)
    ck.That(runtime.Call(env, t.Load(&*env.vs, 7), word.Undefined, &[word.BoxInt32(5), word.BoxInt32(6)]) == word.BoxInt32(1011))
    ck.That(runtime.Call(env, t.Load(&*env.vs, 7), word.Undefined, &[word.BoxInt32(999), word.BoxInt32(0)]) == word.Exc)
    ck.That(TakeExcHasProto(env, realm.IntrinsicId.RangeErrorProto))
    // Exported Wasm function is NOT a constructor!
    ck.That(runtime.Construct(env, t.Load(&*env.vs, 7), &object.NoValues, t.Load(&*env.vs, 7)) == word.Exc)
    ck.That(TakeExcHasProto(env, realm.IntrinsicId.TypeErrorProto))

    // 3. i64 BigInt export call.
    add64 := GetNamedProp(env, &t, 5, "add64")
    t.Store(mut *env.vs, 7, add64)
    b1 := object.CallNative(env, NBigIntCtor, word.Undefined, &[word.BoxInt32(100)])
    t.Store(mut *env.vs, 8, b1)
    b2 := object.CallNative(env, NBigIntCtor, word.Undefined, &[word.BoxInt32(250)])
    t.Store(mut *env.vs, 9, b2)
    r64 := runtime.Call(env, t.Load(&*env.vs, 7), word.Undefined, &[t.Load(&*env.vs, 8), t.Load(&*env.vs, 9)])
    ck.That(word.IsBigInt(r64) && (builtins_bigint.ToBigInt64(env, r64) else { i64(0) }) == 350)

    // 4. Multi-value export returns JS Array [b, a].
    swap := GetNamedProp(env, &t, 5, "swap")
    t.Store(mut *env.vs, 7, swap)
    sw := runtime.Call(env, t.Load(&*env.vs, 7), word.Undefined, &[word.BoxInt32(11), word.BoxInt32(22)])
    ck.That(word.IsObject(sw))
    t.Store(mut *env.vs, 8, sw)
    ck.That(runtime.GetProperty(env, word.RefIndex(t.Load(&*env.vs, 8)), prop.PropertyKey.Index(i: 0), t.Load(&*env.vs, 8)) == word.BoxInt32(22))
    ck.That(runtime.GetProperty(env, word.RefIndex(t.Load(&*env.vs, 8)), prop.PropertyKey.Index(i: 1), t.Load(&*env.vs, 8)) == word.BoxInt32(11))

    // 5. Wasm memory.store + memory.grow detaches old JS .buffer + updates global visible to JS!
    gw := GetNamedProp(env, &t, 5, "growAndWrite")
    t.Store(mut *env.vs, 7, gw)
    ck.That(runtime.Call(env, t.Load(&*env.vs, 7), word.Undefined, &[word.BoxInt32(0x1122_3344)]) == word.BoxInt32(1))
    ck.That(object.CallNative(env, NAbDetached, t.Load(&*env.vs, 6), &object.NoValues) == word.True)
    nb := object.CallNative(env, NMemBuf, t.Load(&*env.vs, 1), &object.NoValues)
    t.Store(mut *env.vs, 8, nb)
    ck.That(object.CallNative(env, NAbByteLen, t.Load(&*env.vs, 8), &object.NoValues) == word.BoxInt32(131072))
    dv := NewNative(env, NDvCtor, &[t.Load(&*env.vs, 8)])
    ck.That(object.CallNative(env, NDvGetI32, dv, &[word.BoxInt32(0), word.True]) == word.BoxInt32(0x1122_3344))
    ck.That(object.CallNative(env, NGlobGet, t.Load(&*env.vs, 2), &object.NoValues) == word.BoxInt32(11))

    // 6. Trap throws WebAssembly.RuntimeError; v128 boundary throws TypeError.
    dz := GetNamedProp(env, &t, 5, "divZero")
    t.Store(mut *env.vs, 7, dz)
    ck.That(runtime.Call(env, t.Load(&*env.vs, 7), word.Undefined, &object.NoValues) == word.Exc)
    ck.That(TakeExcHasProto(env, realm.IntrinsicId.WebAssemblyRuntimeErrorProto))
    sid := GetNamedProp(env, &t, 5, "simdId")
    t.Store(mut *env.vs, 7, sid)
    ck.That(runtime.Call(env, t.Load(&*env.vs, 7), word.Undefined, &[word.BoxInt32(0)]) == word.Exc)
    ck.That(TakeExcHasProto(env, realm.IntrinsicId.TypeErrorProto))

    // 7. Real Halo moving nursery GC + HV1 heap walk across all live InstanceWasm* cells!
    env.s.nursery.Attach(env.s.c, mut *env.s.agent_cx)
    env.s.agent_cx.collect_due = 1
    runtime.Safepoint(env)
    v := walk.HeapView(c: env.s.c, bt: &*env.s.bt, shapes: env.ss.Table(), types: env.types, open_top: env.s.nursery.OpenTop(&*env.s.agent_cx), open_block: env.s.nursery.OpenBlock())
    vh := cx.NoVerifyHooks
    hr := walk.Walk(a, &v, &vh) else {
        ck.That(false)
        return
    }
    ck.That(hr.Ok())

    // Live instance & exports still work cleanly after moving GC!
    call_js2 := GetNamedProp(env, &t, 5, "callJs")
    t.Store(mut *env.vs, 7, call_js2)
    ck.That(runtime.Call(env, t.Load(&*env.vs, 7), word.Undefined, &[word.BoxInt32(20), word.BoxInt32(30)]) == word.BoxInt32(1050))
}

// ---- Test 5: Async WebAssembly.compile, instantiate, compileStreaming, instantiateStreaming ----

BodyApiPromises(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    t := runtime.ReserveTop(env, 6) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)

    // Simple 1-func module exporting "dbl"(x) -> x * 2 (no imports).
    dbl_bytes: [40]u8 = [
        0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00,
        0x01, 0x06, 0x01, 0x60, 0x01, 0x7F, 0x01, 0x7F,
        0x03, 0x02, 0x01, 0x00,
        0x07, 0x07, 0x01, 0x03, 0x64, 0x62, 0x6C, 0x00, 0x00,
        0x0A, 0x09, 0x01, 0x07, 0x00, 0x20, 0x00, 0x41, 0x02, 0x6C, 0x0B,
    ]
    vb := MakeBufFromBytes(env, &dbl_bytes) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 0, vb)

    // WebAssembly.compile(valid) -> fulfilled Promise<Module>.
    p1 := object.CallNative(env, NCompile, word.Undefined, &[t.Load(&*env.vs, 0)])
    ck.That(PromiseStateOf(&*env, p1) == runtime.PromiseFulfilled)
    m1 := PromiseResultOf(&*env, p1)
    ck.That(IsWasmModuleObj(&*env, m1))
    t.Store(mut *env.vs, 1, m1)

    // WebAssembly.compile(invalid) -> rejected Promise<CompileError> (never throws synchronously!).
    bad_b := MakeBufFromBytes(env, &[u8(0xDE), 0xAD]) else {
        ck.That(false)
        return
    }
    p2 := object.CallNative(env, NCompile, word.Undefined, &[bad_b])
    ck.That(PromiseStateOf(&*env, p2) == runtime.PromiseRejected)
    rej2 := PromiseResultOf(&*env, p2)
    ck.That(word.IsObject(rej2) && runtime.GetPrototypeOf(env, word.RefIndex(rej2)) == env.realm.GetIntrinsic(realm.IntrinsicId.WebAssemblyCompileErrorProto))

    // WebAssembly.instantiate(bytes) -> fulfilled Promise<{module, instance}>.
    p3 := object.CallNative(env, NInstantiate, word.Undefined, &[t.Load(&*env.vs, 0)])
    ck.That(PromiseStateOf(&*env, p3) == runtime.PromiseFulfilled)
    res3 := PromiseResultOf(&*env, p3)
    t.Store(mut *env.vs, 2, res3)
    ck.That(IsWasmModuleObj(&*env, GetNamedProp(env, &t, 2, "module")))
    inst3 := GetNamedProp(env, &t, 2, "instance")
    ck.That(IsWasmInstanceObj(&*env, inst3))
    ex3 := object.CallNative(env, NInstExports, inst3, &object.NoValues)
    t.Store(mut *env.vs, 3, ex3)
    dbl_fn := GetNamedProp(env, &t, 3, "dbl")
    ck.That(runtime.Call(env, dbl_fn, word.Undefined, &[word.BoxInt32(21)]) == word.BoxInt32(42))

    // WebAssembly.instantiate(Module) -> fulfilled Promise<Instance>.
    p4 := object.CallNative(env, NInstantiate, word.Undefined, &[t.Load(&*env.vs, 1)])
    ck.That(PromiseStateOf(&*env, p4) == runtime.PromiseFulfilled)
    ck.That(IsWasmInstanceObj(&*env, PromiseResultOf(&*env, p4)))

    // compileStreaming & instantiateStreaming with Response-like `{ buf, arrayBuffer() }`, plus invalid -> rejected TypeError.
    resp := object.NewObj(env) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 4, resp)
    ck.That(SetObjProp(env, 4, &t, "buf", t.Load(&*env.vs, 0), 5))
    ab_fn := object.NativeFunction(env, NJsRespAb, false) else {
        ck.That(false)
        return
    }
    ck.That(SetObjProp(env, 4, &t, "arrayBuffer", ab_fn, 5))
    hg_fn := object.NativeFunction(env, NJsHdrGet, false) else {
        ck.That(false)
        return
    }
    ck.That(SetObjProp(env, 4, &t, "get", hg_fn, 5) && SetObjProp(env, 4, &t, "headers", t.Load(&*env.vs, 4), 5))
    p5 := object.CallNative(env, NCompileStream, word.Undefined, &[t.Load(&*env.vs, 4)])
    t.Store(mut *env.vs, 5, p5)
    runtime.DrainJobs(env) else {
        ck.That(false)
        return
    }
    p5_now := t.Load(&*env.vs, 5)
    ck.That(PromiseStateOf(&*env, p5_now) == runtime.PromiseFulfilled && IsWasmModuleObj(&*env, PromiseResultOf(&*env, p5_now)))
    p6 := object.CallNative(env, NInstantiateStream, word.Undefined, &[t.Load(&*env.vs, 4)])
    t.Store(mut *env.vs, 5, p6)
    runtime.DrainJobs(env) else {
        ck.That(false)
        return
    }
    ck.That(PromiseStateOf(&*env, t.Load(&*env.vs, 5)) == runtime.PromiseFulfilled)
    // Without a `headers` object the Response fails closed with a rejection (WebAssembly Web API Content-Type check).
    ck.That(SetObjProp(env, 4, &t, "headers", word.Undefined, 5))
    p8 := object.CallNative(env, NCompileStream, word.Undefined, &[t.Load(&*env.vs, 4)])
    t.Store(mut *env.vs, 5, p8)
    runtime.DrainJobs(env) else {
        ck.That(false)
        return
    }
    ck.That(PromiseStateOf(&*env, t.Load(&*env.vs, 5)) == runtime.PromiseRejected)
    p7 := object.CallNative(env, NCompileStream, word.Undefined, &[word.BoxInt32(5)])
    t.Store(mut *env.vs, 5, p7)
    runtime.DrainJobs(env) else {
        ck.That(false)
        return
    }
    ck.That(PromiseStateOf(&*env, t.Load(&*env.vs, 5)) == runtime.PromiseRejected)
}

test "W1E JS API validate, Module, exports, imports, customSections, CompileError" (sys: &System) {
    Assert(try WithApiEnv(sys, BodyApiValidateAndModule))
}

test "W1E JS API Memory, buffer, DataView interop, grow detach, transfer-reject, shared" (sys: &System) {
    Assert(try WithApiEnv(sys, BodyApiMemory))
}

test "W1E JS API Table and Global (i32, i64 BigInt, funcref, externref)" (sys: &System) {
    Assert(try WithApiEnv(sys, BodyApiTableAndGlobal))
}

test "W1E JS API Instance, JS<->Wasm calls, imports, multi-value, traps, v128, and Halo GC + HV1 walk" (sys: &System) {
    Assert(try WithApiEnv(sys, BodyApiInstanceAndGc))
}

test "W1E JS API async compile, instantiate, compileStreaming, instantiateStreaming Promises" (sys: &System) {
    Assert(try WithApiEnv(sys, BodyApiPromises))
}
