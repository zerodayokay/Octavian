// Why: Verifies `Atomics` validation, all 8 integer TypedArray widths, detachment/resize edge cases, GC root safety, and `SharedArrayBuffer` hook dispatch.
// What: Seven `test` blocks covering validation, 32-bit/64-bit RMW/load/store, `isLockFree`/`pause`/`wait`/`waitAsync`/`notify`, detachment/resize edges, `RewriteRoots` + moving nursery GC, and `SharedArrayBuffer` hooks.
// How: Drives `Atomics` natives via `runtime.Call` in a test environment with `AtomicsHooks` instrumentation and heap walk checks.

import builtins.bigint
import builtins.buffer
import builtins.object
import builtins.typedarray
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
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_object.symbol
import oct_platform.vm
import runtime
import std.math

const TestSecret: hash.Secret = hash.Secret(k0: 0x4154_4F4D_4943_5331, k1: 0x4C33_5F42_4931_5F54)
const TestAgent: u32 = 1
const NoArgs: [0]word.Value = []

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

// Test callbacks registered after `Natives`, `typedarray.Natives`, and `buffer.Natives`.
// 0: Logs `callee.tag` into `callee.log` (optional), optionally detaches `callee.buf` or resizes `callee.buf` to
// `callee.resize_to`, optionally runs GC / RewriteRoots, and returns `callee.ret`.
CbValueOf(env: mut runtime.Env, fp: u64): word.Value {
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
        _ = runtime.SetItemIn(env, &t, 1, idx, Prop(env, t.Load(&*env.vs, 0), "tag"))
    }
    detach_buf := Prop(env, t.Load(&*env.vs, 0), "detach_buf")
    if word.IsObject(detach_buf) {
        _ = buffer.DetachArrayBuffer(env, word.RefIndex(detach_buf))
    }
    resize_buf := Prop(env, t.Load(&*env.vs, 0), "resize_buf")
    if word.IsObject(resize_buf) {
        ns := Prop(env, t.Load(&*env.vs, 0), "resize_to")
        _ = CallAb(env, "resize", resize_buf, [ns][..])
    }
    if Prop(env, t.Load(&*env.vs, 0), "do_gc") == word.True {
        env.s.agent_cx.collect_due = 1
        runtime.Safepoint(env)
    }
    from := Prop(env, t.Load(&*env.vs, 0), "from")
    if !word.IsUndefined(from) {
        to := Prop(env, t.Load(&*env.vs, 0), "to")
        n := runtime.RewriteRoots(env, from, to)
        _ = SetProp(env, t.Load(&*env.vs, 0), "from", word.Undefined)
        _ = SetProp(env, t.Load(&*env.vs, 0), "moved", word.BoxInt32(Trunc[i32](n)))
    }
    if Prop(env, t.Load(&*env.vs, 0), "throw_range") == word.True {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "valueOf range throw")
    }
    return Prop(env, t.Load(&*env.vs, 0), "ret")
}

const Callbacks: [1]runtime.NativeFn = [CbValueOf]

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
    for tn in typedarray.Natives {
        try fns.Push(tn.call)
    }
    for bn in buffer.Natives {
        try fns.Push(bn.call)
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

SetHiddenBinding(env: mut runtime.Env, name: str, val: word.Value) {
    atom := env.s.InternBytes(env.atoms, name.AsBytes()) else {
        return
    }
    if env.realm.DeclareScriptLexical(atom, true) else { false } {
        young := halo.NamesNursery(&*env.s.bt, val)
        if slot := env.realm.InitializeScriptLexical(atom, val, 0, 0) else { none } {
            if young {
                env.trusted_rem.Add(runtime.RangeScriptScope, slot)
            }
        }
    }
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
        realm.IntrinsicId.IteratorProto,
    ] {
        o := try NewPlain(env, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto))
        if !env.realm.SetIntrinsic(id, word.EncodeObjectUnchecked(o)) {
            return false
        }
    }
    tap_idx := try NewPlainCap(env, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), 8)
    if !env.realm.SetIntrinsic(realm.IntrinsicId.TypedArrayProto, word.EncodeObjectUnchecked(tap_idx)) {
        return false
    }
    aip := try NewPlain(env, realm.EncodeIntrinsicProto(realm.IntrinsicId.IteratorProto))
    if !env.realm.SetIntrinsic(realm.IntrinsicId.ArrayIteratorProto, word.EncodeObjectUnchecked(aip)) {
        return false
    }
    sid := try env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceArray, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), 0, 1, env.realm.Subspace(), 0))
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    ap := try exotic.ArrayCreate(mut h, sid, &rec, 0)
    if !env.realm.SetIntrinsic(realm.IntrinsicId.ArrayProto, word.EncodeObjectUnchecked(ap)) {
        return false
    }

    ab_ctor := BufMethod(env, "ArrayBuffer", "ArrayBuffer")
    sab_ctor := BufMethod(env, "SharedArrayBuffer", "SharedArrayBuffer")
    dv_ctor := BufMethod(env, "DataView", "DataView")
    if !env.realm.SetIntrinsic(realm.IntrinsicId.ArrayBuffer, ab_ctor) || !env.realm.SetIntrinsic(realm.IntrinsicId.SharedArrayBuffer, sab_ctor) || !env.realm.SetIntrinsic(realm.IntrinsicId.DataView, dv_ctor) {
        return false
    }
    abp := env.realm.GetIntrinsic(realm.IntrinsicId.ArrayBufferProto)
    _ = SetProp(env, ab_ctor, "prototype", abp)
    _ = SetProp(env, abp, "constructor", ab_ctor)
    _ = SetProp(env, ab_ctor, "isView", BufMethod(env, "ArrayBuffer", "isView"))
    for name in ["resize", "slice", "transfer", "transferToFixedLength"] {
        _ = SetProp(env, abp, name, BufMethod(env, "ArrayBuffer", name))
    }
    sabp := env.realm.GetIntrinsic(realm.IntrinsicId.SharedArrayBufferProto)
    _ = SetProp(env, sab_ctor, "prototype", sabp)
    _ = SetProp(env, sabp, "constructor", sab_ctor)
    for name in ["grow", "slice"] {
        _ = SetProp(env, sabp, name, BufMethod(env, "SharedArrayBuffer", name))
    }

    hasher := cell.AgentHashGen.New(env.s.state, TestAgent, TestSecret)
    wk := try symbol.NewWellKnownSymbols(mut *env.s, env.atoms, &hasher)
    SetHiddenBinding(env, "%Symbol.iterator%", word.EncodeSymbolUnchecked(wk.Get(symbol.WellKnownId.Iterator)))
    SetHiddenBinding(env, "%Symbol.species%", word.EncodeSymbolUnchecked(wk.Get(symbol.WellKnownId.Species)))
    SetHiddenBinding(env, "%Symbol.toStringTag%", word.EncodeSymbolUnchecked(wk.Get(symbol.WellKnownId.ToStringTag)))

    var ta_ctor := word.Undefined
    for i in 0..typedarray.Natives.Len() {
        if typedarray.Natives[i].holder == realm.IntrinsicId.TypedArray && typedarray.Natives[i].name == "TypedArray" {
            idx := Trunc[u32](Cast[u64](Natives.Len()) +% Cast[u64](i))
            ta_ctor = try FnObjCap(env, idx, true, realm.IntrinsicId.FunctionProto, 4)
        }
    }
    if !env.realm.SetIntrinsic(realm.IntrinsicId.TypedArray, ta_ctor) {
        return false
    }
    tap := env.realm.GetIntrinsic(realm.IntrinsicId.TypedArrayProto)
    _ = SetProp(env, ta_ctor, "prototype", tap)
    _ = SetProp(env, tap, "constructor", ta_ctor)
    for desc in typedarray.ConcreteTypedArrays {
        p_idx := try NewPlain(env, realm.EncodeIntrinsicProto(realm.IntrinsicId.TypedArrayProto))
        if !env.realm.SetIntrinsic(desc.proto_id, word.EncodeObjectUnchecked(p_idx)) {
            return false
        }
        c_val := TaCtorObj(env, desc.ctor_id, desc.name)
        if !env.realm.SetIntrinsic(desc.ctor_id, c_val) {
            return false
        }
        p_val := env.realm.GetIntrinsic(desc.proto_id)
        _ = SetProp(env, c_val, "prototype", p_val)
        _ = SetProp(env, c_val, "BYTES_PER_ELEMENT", word.BoxInt32(i32(desc.bytes_per_element)))
        _ = SetProp(env, p_val, "constructor", c_val)
        _ = SetProp(env, p_val, "BYTES_PER_ELEMENT", word.BoxInt32(i32(desc.bytes_per_element)))
    }
    return true
}

NewPlain(env: mut runtime.Env, proto: u64): string.HeapError!u32 {
    return try NewPlainCap(env, proto, 4)
}

NewPlainCap(env: mut runtime.Env, proto: u64, cap: u8): string.HeapError!u32 {
    var sid: u32 = 0
    if realm.IsObjectProto(proto) {
        sid = try env.ss.GetOrCreateRootShape(env.agent, shape.MakeRootShapeKey(cell.InstanceOrdinary, proto, cap, 0, env.realm.Subspace(), TestAgent))
    } else {
        sid = try env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, proto, cap, 0, env.realm.Subspace(), 0))
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := try closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, closure.NoSlots[..])
    return o.idx
}

FnObjCap(env: mut runtime.Env, i: u32, ctor: bool, proto_id: realm.IntrinsicId, cap: u8): string.HeapError!word.Value {
    t := if ctor { cell.InstanceFunction } else { cell.InstanceMethodFunction }
    sid := try env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(t, realm.EncodeIntrinsicProto(proto_id), cap, Trunc[u8](closure.FunctionInternalWords(0)), env.realm.Subspace(), 0))
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    f := try closure.NewFunction(mut h, sid, &rec, env.natives.Index(i), word.Undefined, closure.NoSlots[..])
    return word.EncodeObjectUnchecked(f)
}

FnObj(env: mut runtime.Env, i: u32, ctor: bool, proto_id: realm.IntrinsicId): string.HeapError!word.Value {
    return try FnObjCap(env, i, ctor, proto_id, 0)
}

AtomicsFn(env: mut runtime.Env, name: str): word.Value {
    for i in 0..Natives.Len() {
        if Natives[i].name == name {
            return FnObj(env, Trunc[u32](Cast[u64](i)), false, realm.IntrinsicId.FunctionProto) else { word.Undefined }
        }
    }
    return word.Undefined
}

CallAtomics(env: mut runtime.Env, name: str, args: []word.Value): word.Value {
    return runtime.Call(env, AtomicsFn(env, name), word.Undefined, args)
}

TaMethod(env: mut runtime.Env, holder: realm.IntrinsicId, name: str): word.Value {
    base := Cast[u64](Natives.Len())
    for i in 0..typedarray.Natives.Len() {
        if typedarray.Natives[i].holder == holder && typedarray.Natives[i].name == name {
            return FnObj(env, Trunc[u32](base +% Cast[u64](i)), name == "TypedArray", realm.IntrinsicId.FunctionProto) else { word.Undefined }
        }
    }
    return word.Undefined
}

TaCtorObj(env: mut runtime.Env, holder: realm.IntrinsicId, name: str): word.Value {
    base := Cast[u64](Natives.Len())
    for i in 0..typedarray.Natives.Len() {
        if typedarray.Natives[i].holder == holder && typedarray.Natives[i].name == name {
            return FnObj(env, Trunc[u32](base +% Cast[u64](i)), true, realm.IntrinsicId.TypedArray) else { word.Undefined }
        }
    }
    return word.Undefined
}

BufMethod(env: mut runtime.Env, tag: str, name: str): word.Value {
    base := Cast[u64](Natives.Len()) +% Cast[u64](typedarray.Natives.Len())
    for i in 0..buffer.Natives.Len() {
        row := buffer.Natives[i]
        is_ab := row.holder == realm.IntrinsicId.ArrayBuffer || row.holder == realm.IntrinsicId.ArrayBufferProto
        is_sab := row.holder == realm.IntrinsicId.SharedArrayBuffer || row.holder == realm.IntrinsicId.SharedArrayBufferProto
        is_dv := row.holder == realm.IntrinsicId.DataView || row.holder == realm.IntrinsicId.DataViewProto
        if ((tag == "ArrayBuffer" && is_ab) || (tag == "SharedArrayBuffer" && is_sab) || (tag == "DataView" && is_dv)) && row.name == name {
            return FnObj(env, Trunc[u32](base +% Cast[u64](i)), name == tag, realm.IntrinsicId.FunctionProto) else { word.Undefined }
        }
    }
    return word.Undefined
}

Callback(env: mut runtime.Env, j: u32): word.Value {
    base := Trunc[u32](Cast[u64](Natives.Len()) +% Cast[u64](typedarray.Natives.Len()) +% Cast[u64](buffer.Natives.Len()))
    return FnObj(env, base +% j, false, realm.IntrinsicId.FunctionProto) else { word.Undefined }
}

Obj(env: mut runtime.Env): word.Value {
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), 8, 0, env.realm.Subspace(), 0)) else {
        return word.Undefined
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, closure.NoSlots[..]) else {
        return word.Undefined
    }
    return word.EncodeObjectUnchecked(o.idx)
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

Prop(env: mut runtime.Env, o: word.Value, name: str): word.Value {
    atom := object.AtomString(env, name)
    if word.IsSentinel(atom) {
        return word.Undefined
    }
    return runtime.GenericGetNamed(env, o, word.RefIndex(atom))
}

SetProp(env: mut runtime.Env, o: word.Value, name: str, v: word.Value): bool {
    atom := env.s.InternBytes(env.atoms, name.AsBytes()) else {
        return false
    }
    return !word.IsSentinel(runtime.GenericDefineNamed(env, o, atom, v))
}

NewAb(env: mut runtime.Env, args: []word.Value): word.Value {
    c := env.realm.GetIntrinsic(realm.IntrinsicId.ArrayBuffer)
    return runtime.Construct(env, c, args, c)
}

NewTa(env: mut runtime.Env, id: realm.IntrinsicId, args: []word.Value): word.Value {
    c := env.realm.GetIntrinsic(id)
    return runtime.Construct(env, c, args, c)
}

CallAb(env: mut runtime.Env, name: str, recv: word.Value, args: []word.Value): word.Value {
    return runtime.Call(env, BufMethod(env, "ArrayBuffer", name), recv, args)
}

CallTa(env: mut runtime.Env, name: str, recv: word.Value, args: []word.Value): word.Value {
    return runtime.Call(env, TaMethod(env, realm.IntrinsicId.TypedArrayProto, name), recv, args)
}

Bi(env: mut runtime.Env, s: str): word.Value {
    return bigint.StringToBigInt(env, word.RefIndex(object.AtomString(env, s)))
}

BiEq(env: mut runtime.Env, v: word.Value, s: str): bool {
    if !word.IsBigInt(v) {
        return false
    }
    return object.IsStr(env, bigint.BigIntToStringWord(env, v, 10), s)
}

ThrewType(env: mut runtime.Env, res: word.Value): bool {
    err := runtime.TakePending(env)
    return res == word.Exc && word.IsObject(err) && runtime.GetPrototypeOf(env, word.RefIndex(err)) == env.realm.GetIntrinsic(realm.IntrinsicId.TypeErrorProto)
}

ThrewRange(env: mut runtime.Env, res: word.Value): bool {
    err := runtime.TakePending(env)
    return res == word.Exc && word.IsObject(err) && runtime.GetPrototypeOf(env, word.RefIndex(err)) == env.realm.GetIntrinsic(realm.IntrinsicId.RangeErrorProto)
}

// Creates `{ valueOf: CbValueOf(...) }` with optional tag/log/detach_buf/resize_buf/resize_to/do_gc/from/to/ret.
MakeValueOf(env: mut runtime.Env, ret: word.Value): (obj: word.Value, cb: word.Value) {
    t := runtime.ReserveTop(env, 2) else {
        return (obj: word.Undefined, cb: word.Undefined)
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, Obj(env))
    t.Store(mut *env.vs, 1, Callback(env, 0))
    _ = SetProp(env, t.Load(&*env.vs, 1), "ret", ret)
    _ = SetProp(env, t.Load(&*env.vs, 0), "valueOf", t.Load(&*env.vs, 1))
    return (obj: t.Load(&*env.vs, 0), cb: t.Load(&*env.vs, 1))
}

// ---- Test 1: Natives metadata & validation/refusal paths ----

BodyValidationAndRefusals(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = a
    _ = sys
    ck.That(Layer() > 0)
    ck.That(Natives.Len() == 14)
    for row in Natives {
        ck.That(row.holder == NativeHolder.Atomics && !row.polls)
    }

    // Non-TypedArray values -> TypeError on ValidateIntegerTypedArray and all Atomics.* ops.
    ab := NewAb(env, [word.BoxInt32(16)][..])
    dv := runtime.Construct(env, env.realm.GetIntrinsic(realm.IntrinsicId.DataView), [ab][..], env.realm.GetIntrinsic(realm.IntrinsicId.DataView))
    for bad in [word.Undefined, word.Null, word.BoxInt32(7), word.True, object.AtomString(env, "abc"), Obj(env), ab, dv] {
        ck.That(ThrewType(env, CallAtomics(env, "load", [bad, word.BoxInt32(0)][..])))
        ck.That(ThrewType(env, CallAtomics(env, "store", [bad, word.BoxInt32(0), word.BoxInt32(1)][..])))
        ck.That(ThrewType(env, CallAtomics(env, "add", [bad, word.BoxInt32(0), word.BoxInt32(1)][..])))
        ck.That(ThrewType(env, CallAtomics(env, "compareExchange", [bad, word.BoxInt32(0), word.BoxInt32(0), word.BoxInt32(1)][..])))
        ck.That(ThrewType(env, CallAtomics(env, "wait", [bad, word.BoxInt32(0), word.BoxInt32(0)][..])))
        ck.That(ThrewType(env, CallAtomics(env, "waitAsync", [bad, word.BoxInt32(0), word.BoxInt32(0)][..])))
        ck.That(ThrewType(env, CallAtomics(env, "notify", [bad, word.BoxInt32(0)][..])))
    }

    // Non-integer / clamped TypedArrays -> TypeError.
    for bad_ctor in [
        realm.IntrinsicId.Uint8ClampedArray,
        realm.IntrinsicId.Float16Array,
        realm.IntrinsicId.Float32Array,
        realm.IntrinsicId.Float64Array,
    ] {
        bad_ta := NewTa(env, bad_ctor, [word.BoxInt32(4)][..])
        ck.That(ThrewType(env, CallAtomics(env, "load", [bad_ta, word.BoxInt32(0)][..])))
        ck.That(ThrewType(env, CallAtomics(env, "store", [bad_ta, word.BoxInt32(0), word.BoxInt32(1)][..])))
        ck.That(ThrewType(env, CallAtomics(env, "add", [bad_ta, word.BoxInt32(0), word.BoxInt32(1)][..])))
        ck.That(ThrewType(env, CallAtomics(env, "exchange", [bad_ta, word.BoxInt32(0), word.BoxInt32(1)][..])))
        ck.That(ThrewType(env, CallAtomics(env, "compareExchange", [bad_ta, word.BoxInt32(0), word.BoxInt32(0), word.BoxInt32(1)][..])))
        ck.That(ThrewType(env, CallAtomics(env, "wait", [bad_ta, word.BoxInt32(0), word.BoxInt32(0)][..])))
        ck.That(ThrewType(env, CallAtomics(env, "notify", [bad_ta, word.BoxInt32(0)][..])))
    }

    // Waitable validation rejects Int8, Uint8, Int16, Uint16, Uint32, BigUint64.
    for nw_ctor in [
        realm.IntrinsicId.Int8Array,
        realm.IntrinsicId.Uint8Array,
        realm.IntrinsicId.Int16Array,
        realm.IntrinsicId.Uint16Array,
        realm.IntrinsicId.Uint32Array,
        realm.IntrinsicId.BigUint64Array,
    ] {
        nw_ta := NewTa(env, nw_ctor, [word.BoxInt32(4)][..])
        ck.That(ThrewType(env, CallAtomics(env, "wait", [nw_ta, word.BoxInt32(0), word.BoxInt32(0)][..])))
        ck.That(ThrewType(env, CallAtomics(env, "waitAsync", [nw_ta, word.BoxInt32(0), word.BoxInt32(0)][..])))
        ck.That(ThrewType(env, CallAtomics(env, "notify", [nw_ta, word.BoxInt32(0)][..])))
    }

    // Detached TypedArray -> TypeError before index coercion.
    ab_det := NewAb(env, [word.BoxInt32(16)][..])
    i32_det := NewTa(env, realm.IntrinsicId.Int32Array, [ab_det][..])
    _ = buffer.DetachArrayBuffer(env, word.RefIndex(ab_det))
    log_det := Arr(env)
    vo_det := MakeValueOf(env, word.BoxInt32(0))
    _ = SetProp(env, vo_det.cb, "log", log_det)
    _ = SetProp(env, vo_det.cb, "tag", word.BoxInt32(1))
    ck.That(ThrewType(env, CallAtomics(env, "load", [i32_det, vo_det.obj][..])))
    ck.That(ThrewType(env, CallAtomics(env, "store", [i32_det, vo_det.obj, word.BoxInt32(5)][..])))
    ck.That(ThrewType(env, CallAtomics(env, "add", [i32_det, vo_det.obj, word.BoxInt32(5)][..])))
    ck.That(ThrewType(env, CallAtomics(env, "compareExchange", [i32_det, vo_det.obj, word.BoxInt32(0), word.BoxInt32(1)][..])))
    ck.That(ThrewType(env, CallAtomics(env, "wait", [i32_det, vo_det.obj, word.BoxInt32(0)][..])))
    ck.That(ThrewType(env, CallAtomics(env, "notify", [i32_det, vo_det.obj][..])))
    // Detached validation rejected before ToIndex(index) was called.
    var h := runtime.HeapOf(mut *env.s)
    ck.That(elements.ArrayLength(&h, word.RefIndex(log_det)) == 0)

    // Index validation: RangeError for negative, >= length, Infinity, >= 2^53; TypeError for Symbol/BigInt.
    ta := NewTa(env, realm.IntrinsicId.Int32Array, [word.BoxInt32(3)][..])
    ck.That(ThrewRange(env, CallAtomics(env, "load", [ta, word.BoxInt32(-1)][..])))
    ck.That(ThrewRange(env, CallAtomics(env, "load", [ta, word.BoxInt32(3)][..])))
    ck.That(ThrewRange(env, CallAtomics(env, "load", [ta, word.Box(math.Inf)][..])))
    ck.That(ThrewRange(env, CallAtomics(env, "load", [ta, word.Box(9007199254740992.0)][..])))
    ck.That(ThrewType(env, CallAtomics(env, "load", [ta, Bi(env, "0")][..])))
    // `undefined` and `NaN` and `-0.5` coerce via ToIndex to `0`.
    _ = CallAtomics(env, "store", [ta, word.BoxInt32(0), word.BoxInt32(77)][..])
    ck.That(CallAtomics(env, "load", [ta, word.Undefined][..]) == word.BoxInt32(77))
    ck.That(CallAtomics(env, "load", [ta, word.CanonicalNaN][..]) == word.BoxInt32(77))
    ck.That(CallAtomics(env, "load", [ta, word.Box(-0.5)][..]) == word.BoxInt32(77))
}

test "Atomics: validation, refusals, and ValidateAtomicAccess edges" (sys: &System) {
    Assert(try WithEnv(sys, BodyValidationAndRefusals))
}

// ---- Test 2: Int8..Uint32 operations, wrapping arithmetic, compareExchange, store return, byteOffset ----

BodyIntegerOps(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = a
    _ = sys

    // Int8Array: wrapping, bitwise, exchange, compareExchange, store return value.
    i8a := NewTa(env, realm.IntrinsicId.Int8Array, [word.BoxInt32(4)][..])
    // store(300) stores 44 (300 mod 256) and returns coerced ToIntegerOrInfinity = 300!
    ck.That(CallAtomics(env, "store", [i8a, word.BoxInt32(1), word.BoxInt32(300)][..]) == word.BoxInt32(300))
    ck.That(CallAtomics(env, "load", [i8a, word.BoxInt32(1)][..]) == word.BoxInt32(44))
    // store(Infinity) stores 0, returns Infinity; store(NaN) stores 0, returns 0.
    ck.That(CallAtomics(env, "store", [i8a, word.BoxInt32(2), word.Box(math.Inf)][..]) == word.Box(math.Inf))
    ck.That(CallAtomics(env, "load", [i8a, word.BoxInt32(2)][..]) == word.BoxInt32(0))
    ck.That(CallAtomics(env, "store", [i8a, word.BoxInt32(2), word.CanonicalNaN][..]) == word.BoxInt32(0))
    // Wrapping add/sub across signed boundary: 127 + 1 = -128; -128 - 1 = 127.
    _ = CallAtomics(env, "store", [i8a, word.BoxInt32(1), word.BoxInt32(127)][..])
    ck.That(CallAtomics(env, "add", [i8a, word.BoxInt32(1), word.BoxInt32(1)][..]) == word.BoxInt32(127))
    ck.That(CallAtomics(env, "load", [i8a, word.BoxInt32(1)][..]) == word.BoxInt32(-128))
    ck.That(CallAtomics(env, "sub", [i8a, word.BoxInt32(1), word.BoxInt32(1)][..]) == word.BoxInt32(-128))
    ck.That(CallAtomics(env, "load", [i8a, word.BoxInt32(1)][..]) == word.BoxInt32(127))
    // Neighbours 0 and 2 untouched.
    ck.That(CallAtomics(env, "load", [i8a, word.BoxInt32(0)][..]) == word.BoxInt32(0))
    ck.That(CallAtomics(env, "load", [i8a, word.BoxInt32(2)][..]) == word.BoxInt32(0))
    // Bitwise and/or/xor & exchange.
    _ = CallAtomics(env, "store", [i8a, word.BoxInt32(1), word.BoxInt32(0x5A)][..])
    ck.That(CallAtomics(env, "and", [i8a, word.BoxInt32(1), word.BoxInt32(0x3F)][..]) == word.BoxInt32(0x5A))
    ck.That(CallAtomics(env, "load", [i8a, word.BoxInt32(1)][..]) == word.BoxInt32(0x1A))
    ck.That(CallAtomics(env, "or", [i8a, word.BoxInt32(1), word.BoxInt32(0x81)][..]) == word.BoxInt32(0x1A))
    ck.That(CallAtomics(env, "load", [i8a, word.BoxInt32(1)][..]) == word.BoxInt32(-101)) // 0x9B = -101
    ck.That(CallAtomics(env, "xor", [i8a, word.BoxInt32(1), word.BoxInt32(0xFF)][..]) == word.BoxInt32(-101))
    ck.That(CallAtomics(env, "load", [i8a, word.BoxInt32(1)][..]) == word.BoxInt32(0x64))
    ck.That(CallAtomics(env, "exchange", [i8a, word.BoxInt32(1), word.BoxInt32(-5)][..]) == word.BoxInt32(0x64))
    ck.That(CallAtomics(env, "load", [i8a, word.BoxInt32(1)][..]) == word.BoxInt32(-5))
    // compareExchange mismatch returns old without storing; match (with wrapped expected = 251) replaces and returns old.
    ck.That(CallAtomics(env, "compareExchange", [i8a, word.BoxInt32(1), word.BoxInt32(99), word.BoxInt32(12)][..]) == word.BoxInt32(-5))
    ck.That(CallAtomics(env, "load", [i8a, word.BoxInt32(1)][..]) == word.BoxInt32(-5))
    ck.That(CallAtomics(env, "compareExchange", [i8a, word.BoxInt32(1), word.BoxInt32(251), word.BoxInt32(-129)][..]) == word.BoxInt32(-5))
    ck.That(CallAtomics(env, "load", [i8a, word.BoxInt32(1)][..]) == word.BoxInt32(127))

    // Uint8Array: 255 + 2 = 1; 0 - 1 = 255.
    u8a := NewTa(env, realm.IntrinsicId.Uint8Array, [word.BoxInt32(3)][..])
    _ = CallAtomics(env, "store", [u8a, word.BoxInt32(0), word.BoxInt32(-1)][..])
    ck.That(CallAtomics(env, "add", [u8a, word.BoxInt32(0), word.BoxInt32(2)][..]) == word.BoxInt32(255))
    ck.That(CallAtomics(env, "load", [u8a, word.BoxInt32(0)][..]) == word.BoxInt32(1))
    ck.That(CallAtomics(env, "sub", [u8a, word.BoxInt32(0), word.BoxInt32(2)][..]) == word.BoxInt32(1))
    ck.That(CallAtomics(env, "load", [u8a, word.BoxInt32(0)][..]) == word.BoxInt32(255))

    // Int16Array & Uint16Array with non-zero byteOffset.
    ab16 := NewAb(env, [word.BoxInt32(12)][..])
    i16a := NewTa(env, realm.IntrinsicId.Int16Array, [ab16, word.BoxInt32(4), word.BoxInt32(3)][..])
    u16a := NewTa(env, realm.IntrinsicId.Uint16Array, [ab16, word.BoxInt32(4), word.BoxInt32(3)][..])
    _ = CallAtomics(env, "store", [i16a, word.BoxInt32(1), word.BoxInt32(32767)][..])
    ck.That(CallAtomics(env, "add", [i16a, word.BoxInt32(1), word.BoxInt32(1)][..]) == word.BoxInt32(32767))
    ck.That(CallAtomics(env, "load", [i16a, word.BoxInt32(1)][..]) == word.BoxInt32(-32768))
    ck.That(CallAtomics(env, "load", [u16a, word.BoxInt32(1)][..]) == word.BoxInt32(32768))
    ck.That(CallAtomics(env, "sub", [u16a, word.BoxInt32(1), word.BoxInt32(32769)][..]) == word.BoxInt32(32768))
    ck.That(CallAtomics(env, "load", [u16a, word.BoxInt32(1)][..]) == word.BoxInt32(65535))
    ck.That(CallAtomics(env, "load", [i16a, word.BoxInt32(0)][..]) == word.BoxInt32(0))
    ck.That(CallAtomics(env, "load", [i16a, word.BoxInt32(2)][..]) == word.BoxInt32(0))

    // Int32Array & Uint32Array: signed/unsigned 32-bit wrap and >2^31-1 Number returns.
    i32a := NewTa(env, realm.IntrinsicId.Int32Array, [word.BoxInt32(2)][..])
    u32a := NewTa(env, realm.IntrinsicId.Uint32Array, [CallTa(env, "get buffer", i32a, NoArgs[..])][..])
    _ = CallAtomics(env, "store", [i32a, word.BoxInt32(0), word.BoxInt32(2147483647)][..])
    ck.That(CallAtomics(env, "add", [i32a, word.BoxInt32(0), word.BoxInt32(1)][..]) == word.BoxInt32(2147483647))
    ck.That(CallAtomics(env, "load", [i32a, word.BoxInt32(0)][..]) == word.BoxInt32(-2147483648))
    ck.That(CallAtomics(env, "load", [u32a, word.BoxInt32(0)][..]) == word.Box(2147483648.0))
    ck.That(CallAtomics(env, "sub", [u32a, word.BoxInt32(0), word.Box(2147483649.0)][..]) == word.Box(2147483648.0))
    ck.That(CallAtomics(env, "load", [u32a, word.BoxInt32(0)][..]) == word.Box(4294967295.0))
    ck.That(CallAtomics(env, "compareExchange", [u32a, word.BoxInt32(0), word.Box(4294967295.0), word.Box(3000000000.0)][..]) == word.Box(4294967295.0))
    ck.That(CallAtomics(env, "load", [u32a, word.BoxInt32(0)][..]) == word.Box(3000000000.0))

    // BigInt value passed to non-BigInt integer TypedArray throws TypeError.
    ck.That(ThrewType(env, CallAtomics(env, "store", [i32a, word.BoxInt32(0), Bi(env, "1")][..])))
    ck.That(ThrewType(env, CallAtomics(env, "add", [i32a, word.BoxInt32(0), Bi(env, "1")][..])))
}

test "Atomics: Int8..Uint32 add/sub/and/or/xor/exchange/compareExchange/load/store" (sys: &System) {
    Assert(try WithEnv(sys, BodyIntegerOps))
}

// ---- Test 3: BigInt64Array and BigUint64Array ----

BodyBigIntOps(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = a
    _ = sys

    bi64 := NewTa(env, realm.IntrinsicId.BigInt64Array, [word.BoxInt32(3)][..])
    bu64 := NewTa(env, realm.IntrinsicId.BigUint64Array, [CallTa(env, "get buffer", bi64, NoArgs[..])][..])

    // Store >64-bit BigInt: stores wrapped low 64 bits, returns original BigInt!
    huge := Bi(env, "1267650600228229401496703205383") // (1n << 100n) + 7n
    ret_huge := CallAtomics(env, "store", [bi64, word.BoxInt32(1), huge][..])
    ck.That(BiEq(env, ret_huge, "1267650600228229401496703205383"))
    ck.That(BiEq(env, CallAtomics(env, "load", [bi64, word.BoxInt32(1)][..]), "7"))

    // 64-bit signed wrapping: (2^63 - 1) + 1n = -2^63; (-2^63) - 1n = 2^63 - 1.
    _ = CallAtomics(env, "store", [bi64, word.BoxInt32(0), Bi(env, "9223372036854775807")][..])
    ck.That(BiEq(env, CallAtomics(env, "add", [bi64, word.BoxInt32(0), Bi(env, "1")][..]), "9223372036854775807"))
    ck.That(BiEq(env, CallAtomics(env, "load", [bi64, word.BoxInt32(0)][..]), "-9223372036854775808"))
    ck.That(BiEq(env, CallAtomics(env, "load", [bu64, word.BoxInt32(0)][..]), "9223372036854775808"))
    ck.That(BiEq(env, CallAtomics(env, "sub", [bi64, word.BoxInt32(0), Bi(env, "1")][..]), "-9223372036854775808"))
    ck.That(BiEq(env, CallAtomics(env, "load", [bi64, word.BoxInt32(0)][..]), "9223372036854775807"))

    // Unsigned 64-bit wrapping: (2^64 - 1) + 2n = 1n; 0n - 1n = 2^64 - 1.
    _ = CallAtomics(env, "store", [bu64, word.BoxInt32(2), Bi(env, "-1")][..])
    ck.That(BiEq(env, CallAtomics(env, "load", [bu64, word.BoxInt32(2)][..]), "18446744073709551615"))
    ck.That(BiEq(env, CallAtomics(env, "add", [bu64, word.BoxInt32(2), Bi(env, "2")][..]), "18446744073709551615"))
    ck.That(BiEq(env, CallAtomics(env, "load", [bu64, word.BoxInt32(2)][..]), "1"))

    // Bitwise and/or/xor, exchange, compareExchange on 64-bit BigInt views.
    _ = CallAtomics(env, "store", [bu64, word.BoxInt32(1), object.AtomString(env, "255")][..])
    ck.That(BiEq(env, CallAtomics(env, "and", [bu64, word.BoxInt32(1), Bi(env, "15")][..]), "255"))
    ck.That(BiEq(env, CallAtomics(env, "or", [bu64, word.BoxInt32(1), Bi(env, "240")][..]), "15"))
    ck.That(BiEq(env, CallAtomics(env, "xor", [bu64, word.BoxInt32(1), Bi(env, "255")][..]), "255"))
    ck.That(BiEq(env, CallAtomics(env, "exchange", [bu64, word.BoxInt32(1), Bi(env, "1234567890123456789")][..]), "0"))
    ck.That(BiEq(env, CallAtomics(env, "compareExchange", [bu64, word.BoxInt32(1), Bi(env, "99"), Bi(env, "0")][..]), "1234567890123456789"))
    ck.That(BiEq(env, CallAtomics(env, "compareExchange", [bu64, word.BoxInt32(1), Bi(env, "1234567890123456789"), Bi(env, "42")][..]), "1234567890123456789"))
    ck.That(BiEq(env, CallAtomics(env, "load", [bu64, word.BoxInt32(1)][..]), "42"))

    // Number or undefined fails ToBigInt with TypeError on BigInt TypedArrays.
    ck.That(ThrewType(env, CallAtomics(env, "store", [bi64, word.BoxInt32(0), word.BoxInt32(1)][..])))
    ck.That(ThrewType(env, CallAtomics(env, "add", [bi64, word.BoxInt32(0), word.Undefined][..])))
    ck.That(ThrewType(env, CallAtomics(env, "compareExchange", [bu64, word.BoxInt32(0), word.BoxInt32(0), Bi(env, "1")][..])))
}

test "Atomics: BigInt64Array and BigUint64Array operations and wrapping" (sys: &System) {
    Assert(try WithEnv(sys, BodyBigIntOps))
}

// ---- Test 4: isLockFree, pause, wait, waitAsync, notify ----

BodyMiscAndWaitNotify(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = a
    _ = sys

    // isLockFree: true for 1, 2, 4, 8; false for everything else.
    for sz in [i32(1), i32(2), i32(4), i32(8)] {
        ck.That(CallAtomics(env, "isLockFree", [word.BoxInt32(sz)][..]) == word.True)
    }
    ck.That(CallAtomics(env, "isLockFree", [word.Box(1.9)][..]) == word.True)
    ck.That(CallAtomics(env, "isLockFree", [object.AtomString(env, "4")][..]) == word.True)
    vo8 := MakeValueOf(env, word.BoxInt32(8))
    ck.That(CallAtomics(env, "isLockFree", [vo8.obj][..]) == word.True)
    for bad_sz in [i32(0), i32(3), i32(5), i32(6), i32(7), i32(9), i32(16), i32(-1), i32(-4)] {
        ck.That(CallAtomics(env, "isLockFree", [word.BoxInt32(bad_sz)][..]) == word.False)
    }
    ck.That(CallAtomics(env, "isLockFree", [word.CanonicalNaN][..]) == word.False)
    ck.That(CallAtomics(env, "isLockFree", [word.Box(math.Inf)][..]) == word.False)
    ck.That(CallAtomics(env, "isLockFree", [word.Box(-math.Inf)][..]) == word.False)
    ck.That(CallAtomics(env, "isLockFree", [word.Undefined][..]) == word.False)
    ck.That(ThrewType(env, CallAtomics(env, "isLockFree", [Bi(env, "4")][..])))

    // pause(): returns undefined without throwing.
    ck.That(CallAtomics(env, "pause", NoArgs[..]) == word.Undefined)
    ck.That(CallAtomics(env, "pause", [word.BoxInt32(10)][..]) == word.Undefined)

    // wait and waitAsync on non-shared ArrayBuffer throw TypeError BEFORE evaluating index/value/timeout.
    i32a := NewTa(env, realm.IntrinsicId.Int32Array, [word.BoxInt32(4)][..])
    bi64 := NewTa(env, realm.IntrinsicId.BigInt64Array, [word.BoxInt32(4)][..])
    log := Arr(env)
    vo := MakeValueOf(env, word.BoxInt32(0))
    _ = SetProp(env, vo.cb, "log", log)
    _ = SetProp(env, vo.cb, "tag", word.BoxInt32(1))
    ck.That(ThrewType(env, CallAtomics(env, "wait", [i32a, vo.obj, vo.obj, vo.obj][..])))
    ck.That(ThrewType(env, CallAtomics(env, "waitAsync", [bi64, vo.obj, vo.obj, vo.obj][..])))
    var h := runtime.HeapOf(mut *env.s)
    ck.That(elements.ArrayLength(&h, word.RefIndex(log)) == 0)

    // notify on non-shared ArrayBuffer validates index/count and returns +0.
    ck.That(CallAtomics(env, "notify", [i32a, word.BoxInt32(0), word.BoxInt32(1)][..]) == word.BoxInt32(0))
    ck.That(CallAtomics(env, "notify", [bi64, word.BoxInt32(0)][..]) == word.BoxInt32(0))
    ck.That(ThrewRange(env, CallAtomics(env, "notify", [i32a, word.BoxInt32(4)][..])))
    // count.valueOf() runs and propagates throws on notify; detaching in count.valueOf() still returns 0 per 25.4.10.
    vo_throw := MakeValueOf(env, word.BoxInt32(1))
    _ = SetProp(env, vo_throw.cb, "throw_range", word.True)
    ck.That(ThrewRange(env, CallAtomics(env, "notify", [i32a, word.BoxInt32(0), vo_throw.obj][..])))
    ab_n := NewAb(env, [word.BoxInt32(16)][..])
    i32_n := NewTa(env, realm.IntrinsicId.Int32Array, [ab_n][..])
    vo_det_n := MakeValueOf(env, word.BoxInt32(1))
    _ = SetProp(env, vo_det_n.cb, "detach_buf", ab_n)
    ck.That(CallAtomics(env, "notify", [i32_n, word.BoxInt32(0), vo_det_n.obj][..]) == word.BoxInt32(0))
}

test "Atomics: isLockFree, pause, wait/waitAsync TypeError on non-shared, notify on non-shared" (sys: &System) {
    Assert(try WithEnv(sys, BodyMiscAndWaitNotify))
}

// ---- Test 5: Mid-op detachment & AUTO ResizableArrayBuffer resizing ----

BodyMidOpDetachAndResize(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = a
    _ = sys

    // 1. index.valueOf() detaching buffer -> TypeError in load, store, add, compareExchange.
    for op in ["load", "store", "add", "compareExchange"] {
        ab := NewAb(env, [word.BoxInt32(16)][..])
        ta := NewTa(env, realm.IntrinsicId.Int32Array, [ab][..])
        vo := MakeValueOf(env, word.BoxInt32(0))
        _ = SetProp(env, vo.cb, "detach_buf", ab)
        if op == "load" {
            ck.That(ThrewType(env, CallAtomics(env, op, [ta, vo.obj][..])))
        } else if op == "compareExchange" {
            ck.That(ThrewType(env, CallAtomics(env, op, [ta, vo.obj, word.BoxInt32(0), word.BoxInt32(1)][..])))
        } else {
            ck.That(ThrewType(env, CallAtomics(env, op, [ta, vo.obj, word.BoxInt32(1)][..])))
        }
    }

    // 2. value.valueOf() detaching buffer -> TypeError; expectedValue detaching in compareExchange still evaluates replacementValue!
    ab_cx := NewAb(env, [word.BoxInt32(16)][..])
    ta_cx := NewTa(env, realm.IntrinsicId.Int32Array, [ab_cx][..])
    log_cx := Arr(env)
    vo_exp := MakeValueOf(env, word.BoxInt32(0))
    _ = SetProp(env, vo_exp.cb, "detach_buf", ab_cx)
    _ = SetProp(env, vo_exp.cb, "log", log_cx)
    _ = SetProp(env, vo_exp.cb, "tag", word.BoxInt32(1))
    vo_rep := MakeValueOf(env, word.BoxInt32(5))
    _ = SetProp(env, vo_rep.cb, "log", log_cx)
    _ = SetProp(env, vo_rep.cb, "tag", word.BoxInt32(2))
    ck.That(ThrewType(env, CallAtomics(env, "compareExchange", [ta_cx, word.BoxInt32(0), vo_exp.obj, vo_rep.obj][..])))
    var h := runtime.HeapOf(mut *env.s)
    ck.That(elements.ArrayLength(&h, word.RefIndex(log_cx)) == 2)

    // 3. AUTO ResizableArrayBuffer shrinking mid-op past accessed element throws RangeError (25.4.3.4 step 6).
    opts := Obj(env)
    _ = SetProp(env, opts, "maxByteLength", word.BoxInt32(32))
    rab := NewAb(env, [word.BoxInt32(16), opts][..])
    auto_ta := NewTa(env, realm.IntrinsicId.Int32Array, [rab][..])
    _ = CallAtomics(env, "store", [auto_ta, word.BoxInt32(3), word.BoxInt32(99)][..])
    vo_shrink := MakeValueOf(env, word.BoxInt32(1))
    _ = SetProp(env, vo_shrink.cb, "resize_buf", rab)
    _ = SetProp(env, vo_shrink.cb, "resize_to", word.BoxInt32(15)) // 12..15 not whole 4-byte element -> RangeError!
    ck.That(ThrewRange(env, CallAtomics(env, "add", [auto_ta, word.BoxInt32(3), vo_shrink.obj][..])))

    // 4. AUTO shrink leaving byteIndex + elemSize <= newByteLen succeeds!
    _ = CallAb(env, "resize", rab, [word.BoxInt32(16)][..])
    vo_ok_shrink := MakeValueOf(env, word.BoxInt32(5))
    _ = SetProp(env, vo_ok_shrink.cb, "resize_buf", rab)
    _ = SetProp(env, vo_ok_shrink.cb, "resize_to", word.BoxInt32(8))
    ck.That(CallAtomics(env, "add", [auto_ta, word.BoxInt32(1), vo_ok_shrink.obj][..]) == word.BoxInt32(0))
    ck.That(CallAtomics(env, "load", [auto_ta, word.BoxInt32(1)][..]) == word.BoxInt32(5))

    // 5. AUTO view with byteOffset = 8 shrunk to 4 bytes -> IsTypedArrayOutOfBounds true -> TypeError (25.4.3.4 step 2).
    _ = CallAb(env, "resize", rab, [word.BoxInt32(16)][..])
    off_ta := NewTa(env, realm.IntrinsicId.Int32Array, [rab, word.BoxInt32(8)][..])
    vo_oob := MakeValueOf(env, word.BoxInt32(1))
    _ = SetProp(env, vo_oob.cb, "resize_buf", rab)
    _ = SetProp(env, vo_oob.cb, "resize_to", word.BoxInt32(4))
    ck.That(ThrewType(env, CallAtomics(env, "add", [off_ta, word.BoxInt32(0), vo_oob.obj][..])))

    // 6. Fixed-length slice on RAB shrunk below its [[ByteLength]] -> TypeError (25.4.3.4 step 2).
    _ = CallAb(env, "resize", rab, [word.BoxInt32(16)][..])
    fixed_ta := NewTa(env, realm.IntrinsicId.Int32Array, [rab, word.BoxInt32(0), word.BoxInt32(4)][..])
    vo_fix := MakeValueOf(env, word.BoxInt32(1))
    _ = SetProp(env, vo_fix.cb, "resize_buf", rab)
    _ = SetProp(env, vo_fix.cb, "resize_to", word.BoxInt32(8))
    ck.That(ThrewType(env, CallAtomics(env, "store", [fixed_ta, word.BoxInt32(0), vo_fix.obj][..])))
}

test "Atomics: mid-op detachment and AUTO ResizableArrayBuffer resize edges" (sys: &System) {
    Assert(try WithEnv(sys, BodyMidOpDetachAndResize))
}

// ---- Test 6: RewriteRoots + Halo moving nursery GC + heap walk.Walk + verify.CheckRemembered ----

BodyGcAndRewriteRoots(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = sys

    // Part 1: RewriteRoots mid-call on Int32Array and BigInt64Array.
    t_rw := runtime.ReserveTop(env, 4) else {
        ck.That(false)
        return
    }
    t_rw.Store(mut *env.vs, 0, NewTa(env, realm.IntrinsicId.Int32Array, [word.BoxInt32(2)][..]))
    t_rw.Store(mut *env.vs, 1, NewTa(env, realm.IntrinsicId.Int32Array, [word.BoxInt32(2)][..]))
    _ = CallAtomics(env, "store", [t_rw.Load(&*env.vs, 1), word.BoxInt32(0), word.BoxInt32(500)][..])
    vo_rw := MakeValueOf(env, word.BoxInt32(25))
    _ = SetProp(env, vo_rw.cb, "from", t_rw.Load(&*env.vs, 0))
    _ = SetProp(env, vo_rw.cb, "to", t_rw.Load(&*env.vs, 1))
    old_rw := CallAtomics(env, "add", [t_rw.Load(&*env.vs, 0), word.BoxInt32(0), vo_rw.obj][..])
    ck.That(word.UnboxInt32(Prop(env, vo_rw.cb, "moved")) > 0)
    ck.That(old_rw == word.BoxInt32(500))
    ck.That(CallAtomics(env, "load", [t_rw.Load(&*env.vs, 1), word.BoxInt32(0)][..]) == word.BoxInt32(525))
    runtime.Release(env, t_rw)

    // Part 2: Real Halo moving nursery GC mid-Atomics calls + walk.Walk + verify.CheckRemembered.
    env.s.nursery.Attach(env.s.c, mut *env.s.agent_cx)
    t := runtime.ReserveTop(env, 6) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)

    t.Store(mut *env.vs, 0, NewTa(env, realm.IntrinsicId.Int32Array, [word.BoxInt32(4)][..]))
    old_i32_idx := word.RefIndex(t.Load(&*env.vs, 0))
    _ = CallAtomics(env, "store", [t.Load(&*env.vs, 0), word.BoxInt32(1), word.BoxInt32(100)][..])

    opts := Obj(env)
    _ = SetProp(env, opts, "maxByteLength", word.BoxInt32(32))
    rab := NewAb(env, [word.BoxInt32(16), opts][..])
    t.Store(mut *env.vs, 1, rab)
    t.Store(mut *env.vs, 2, NewTa(env, realm.IntrinsicId.BigInt64Array, [t.Load(&*env.vs, 1)][..]))
    _ = CallAtomics(env, "store", [t.Load(&*env.vs, 2), word.BoxInt32(0), Bi(env, "1000")][..])

    // Nursery GC inside index.valueOf() on load, and inside value.valueOf() on add & BigInt64 store.
    vo_gc_idx := MakeValueOf(env, word.BoxInt32(1))
    _ = SetProp(env, vo_gc_idx.cb, "do_gc", word.True)
    t.Store(mut *env.vs, 3, vo_gc_idx.obj)
    ck.That(CallAtomics(env, "load", [t.Load(&*env.vs, 0), t.Load(&*env.vs, 3)][..]) == word.BoxInt32(100))

    vo_gc_add := MakeValueOf(env, word.BoxInt32(23))
    _ = SetProp(env, vo_gc_add.cb, "do_gc", word.True)
    t.Store(mut *env.vs, 4, vo_gc_add.obj)
    ck.That(CallAtomics(env, "add", [t.Load(&*env.vs, 0), word.BoxInt32(1), t.Load(&*env.vs, 4)][..]) == word.BoxInt32(100))
    ck.That(CallAtomics(env, "load", [t.Load(&*env.vs, 0), word.BoxInt32(1)][..]) == word.BoxInt32(123))

    // Store BigInt on AUTO BigInt64Array while value.valueOf() triggers nursery GC + returns nursery-allocated BigInt.
    vo_gc_bi := MakeValueOf(env, Bi(env, "99999999999999999999"))
    _ = SetProp(env, vo_gc_bi.cb, "do_gc", word.True)
    t.Store(mut *env.vs, 5, vo_gc_bi.obj)
    stored_ret := CallAtomics(env, "store", [t.Load(&*env.vs, 2), word.BoxInt32(1), t.Load(&*env.vs, 5)][..])
    ck.That(BiEq(env, stored_ret, "99999999999999999999"))
    ck.That(BiEq(env, CallAtomics(env, "load", [t.Load(&*env.vs, 2), word.BoxInt32(1)][..]), "7766279631452241919"))

    // Verify TypedArray was evacuated from nursery and heap walk + CheckRemembered invariants hold.
    ck.That(word.RefIndex(t.Load(&*env.vs, 0)) != old_i32_idx)
    for _ in 0..2 {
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
        ck.That(hr.Ok())
        ck.That(rr.Ok())
    }
    ck.That(CallAtomics(env, "load", [t.Load(&*env.vs, 0), word.BoxInt32(1)][..]) == word.BoxInt32(123))
    ck.That(BiEq(env, CallAtomics(env, "load", [t.Load(&*env.vs, 2), word.BoxInt32(0)][..]), "1000"))
}

test "Atomics GC: RewriteRoots, Halo moving nursery evacuation + HV1 walk + CheckRemembered" (sys: &System) {
    Assert(try WithEnv(sys, BodyGcAndRewriteRoots))
}

// ---- Test 7: SharedArrayBuffer Atomics + wait/notify/waitAsync/pause hooks ----

NewSab(env: mut runtime.Env, args: []word.Value): word.Value {
    ctor := env.realm.GetIntrinsic(realm.IntrinsicId.SharedArrayBuffer)
    return runtime.Construct(env, ctor, args, ctor)
}

CallSab(env: mut runtime.Env, name: str, this: word.Value, args: []word.Value): word.Value {
    return runtime.Call(env, BufMethod(env, "SharedArrayBuffer", name), this, args)
}

HookSabWaitOk(ctx: uint, store_idx: u32, byte_off: u64, is_i64: bool, expected: i64, has_timeout: bool, timeout_ns: f64): u32 {
    _ = ctx
    _ = store_idx
    _ = byte_off
    _ = is_i64
    _ = expected
    _ = has_timeout
    _ = timeout_ns
    return cx.AtomicsOk
}

HookSabNotifyTwo(ctx: uint, store_idx: u32, byte_off: u64, count: u64): cx.AtomicsNotifyResult {
    _ = ctx
    _ = store_idx
    _ = byte_off
    _ = count
    return cx.AtomicsNotifyResult(status: cx.AtomicsOk, woken: 2)
}

BodySabAtomics(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = a
    _ = sys
    t := runtime.ReserveTop(env, 5) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)

    // 1. Fixed SharedArrayBuffer across Int32Array & Uint8Array & BigInt64Array via shared_mem.
    sab := NewSab(env, [word.BoxInt32(16)][..])
    ck.That(!word.IsSentinel(sab))
    t.Store(mut *env.vs, 0, sab)

    i32v := NewTa(env, realm.IntrinsicId.Int32Array, [t.Load(&*env.vs, 0)][..])
    t.Store(mut *env.vs, 1, i32v)
    ck.That(CallAtomics(env, "store", [t.Load(&*env.vs, 1), word.BoxInt32(0), word.BoxInt32(42)][..]) == word.BoxInt32(42))
    ck.That(CallAtomics(env, "load", [t.Load(&*env.vs, 1), word.BoxInt32(0)][..]) == word.BoxInt32(42))
    ck.That(CallAtomics(env, "add", [t.Load(&*env.vs, 1), word.BoxInt32(0), word.BoxInt32(8)][..]) == word.BoxInt32(42))
    ck.That(CallAtomics(env, "sub", [t.Load(&*env.vs, 1), word.BoxInt32(0), word.BoxInt32(5)][..]) == word.BoxInt32(50))
    ck.That(CallAtomics(env, "and", [t.Load(&*env.vs, 1), word.BoxInt32(0), word.BoxInt32(0x27)][..]) == word.BoxInt32(45))
    ck.That(CallAtomics(env, "or", [t.Load(&*env.vs, 1), word.BoxInt32(0), word.BoxInt32(0x10)][..]) == word.BoxInt32(37))
    ck.That(CallAtomics(env, "xor", [t.Load(&*env.vs, 1), word.BoxInt32(0), word.BoxInt32(0x3F)][..]) == word.BoxInt32(53))
    ck.That(CallAtomics(env, "exchange", [t.Load(&*env.vs, 1), word.BoxInt32(0), word.BoxInt32(-7)][..]) == word.BoxInt32(10))
    ck.That(CallAtomics(env, "compareExchange", [t.Load(&*env.vs, 1), word.BoxInt32(0), word.BoxInt32(-7), word.BoxInt32(99)][..]) == word.BoxInt32(-7))
    ck.That(CallAtomics(env, "compareExchange", [t.Load(&*env.vs, 1), word.BoxInt32(0), word.BoxInt32(0), word.BoxInt32(1)][..]) == word.BoxInt32(99))
    ck.That(CallAtomics(env, "load", [t.Load(&*env.vs, 1), word.BoxInt32(0)][..]) == word.BoxInt32(99))

    // 2. Growable SharedArrayBuffer: length-tracking TypedArray grows with SAB.grow().
    opts := Obj(env)
    t.Store(mut *env.vs, 2, opts)
    _ = SetProp(env, t.Load(&*env.vs, 2), "maxByteLength", word.BoxInt32(32))
    gsab := NewSab(env, [word.BoxInt32(8), t.Load(&*env.vs, 2)][..])
    t.Store(mut *env.vs, 2, gsab)
    gi64 := NewTa(env, realm.IntrinsicId.BigInt64Array, [t.Load(&*env.vs, 2)][..])
    t.Store(mut *env.vs, 3, gi64)
    ck.That(ThrewRange(env, CallAtomics(env, "load", [t.Load(&*env.vs, 3), word.BoxInt32(1)][..])))
    ck.That(CallSab(env, "grow", t.Load(&*env.vs, 2), [word.BoxInt32(16)][..]) == word.Undefined)
    ck.That(CallSab(env, "get byteLength", t.Load(&*env.vs, 2), NoArgs[..]) == word.BoxInt32(16))
    t.Store(mut *env.vs, 4, Bi(env, "-1234567890123"))
    _ = CallAtomics(env, "store", [t.Load(&*env.vs, 3), word.BoxInt32(1), t.Load(&*env.vs, 4)][..])
    ck.That(BiEq(env, CallAtomics(env, "load", [t.Load(&*env.vs, 3), word.BoxInt32(1)][..]), "-1234567890123"))

    // 3. wait / waitAsync / notify default hooks throw TypeError on SharedArrayBuffer; non-shared notify returns 0; pause updates hook flag.
    ck.That(ThrewType(env, CallAtomics(env, "wait", [t.Load(&*env.vs, 1), word.BoxInt32(0), word.BoxInt32(99)][..])))
    ck.That(ThrewType(env, CallAtomics(env, "waitAsync", [t.Load(&*env.vs, 1), word.BoxInt32(0), word.BoxInt32(99)][..])))
    ck.That(ThrewType(env, CallAtomics(env, "notify", [t.Load(&*env.vs, 1), word.BoxInt32(0), word.BoxInt32(1)][..])))
    ck.That(ThrewRange(env, CallAtomics(env, "wait", [t.Load(&*env.vs, 1), word.BoxInt32(99), word.BoxInt32(0)][..])))
    ck.That(ThrewRange(env, CallAtomics(env, "notify", [t.Load(&*env.vs, 1), word.BoxInt32(99), word.BoxInt32(1)][..])))
    unshared_i32 := NewTa(env, realm.IntrinsicId.Int32Array, [word.BoxInt32(4)][..])
    t.Store(mut *env.vs, 4, unshared_i32)
    ck.That(CallAtomics(env, "notify", [t.Load(&*env.vs, 4), word.BoxInt32(0), word.BoxInt32(1)][..]) == word.BoxInt32(0))
    ck.That(ThrewType(env, CallAtomics(env, "wait", [t.Load(&*env.vs, 4), word.BoxInt32(0), word.BoxInt32(0)][..])))
    u32_shared := NewTa(env, realm.IntrinsicId.Uint32Array, [t.Load(&*env.vs, 0)][..])
    t.Store(mut *env.vs, 4, u32_shared)
    ck.That(ThrewType(env, CallAtomics(env, "wait", [t.Load(&*env.vs, 4), word.BoxInt32(0), word.BoxInt32(0)][..])))
    ck.That(!env.realm.AtomicsHooks().pause_flag)
    ck.That(CallAtomics(env, "pause", NoArgs[..]) == word.Undefined)
    ck.That(env.realm.AtomicsHooks().pause_flag)

    // 4. Custom AtomicsHooks dispatch for wait/notify.
    env.realm.SetAtomicsHooks(cx.AtomicsHooks(
        ctx: 0,
        wait: some(HookSabWaitOk),
        notify: some(HookSabNotifyTwo),
        wait_async: none,
        pause_flag: false,
        on_pause: none,
        mutex_lock: none,
        mutex_try_lock: none,
        mutex_unlock: none,
        cond_wait: none,
        cond_notify: none,
        mutex_policy: 0,
        held_mutex_inline: [0; 32],
        held_token_seq_inline: [0; 32],
        held_mutex_len: 0,
        held_overflow_count: 0,
        next_token_seq: 1,
        soft_exc_thrown: false,
        unlock_token_proto_pin: 0,
        park_ack_idx: 0,
        park_ack_pin: 0,
    ))
    wait_res := CallAtomics(env, "wait", [t.Load(&*env.vs, 1), word.BoxInt32(0), word.BoxInt32(99), word.BoxInt32(5)][..])
    t.Store(mut *env.vs, 4, wait_res)
    ok_str := object.AtomString(env, "ok")
    ck.That(word.IsString(t.Load(&*env.vs, 4)) && runtime.SameValueZero(env, t.Load(&*env.vs, 4), ok_str) == word.True)
    ck.That(CallAtomics(env, "notify", [t.Load(&*env.vs, 1), word.BoxInt32(0), word.BoxInt32(3)][..]) == word.BoxInt32(2))
}

test "L6-04 Atomics over SharedArrayBuffer: RMW, growable SAB, hooks, and pause flag" (sys: &System) {
    Assert(try WithEnv(sys, BodySabAtomics))
}
