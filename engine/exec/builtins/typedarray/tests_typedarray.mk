// Why: TypedArray constructors, resizable/shared buffers, detachment edges, iterators, and GC rooting must hold across all 12 kinds.
//
// What: Test suite covering all 12 TypedArray kinds, clamping, Float16, BigInt64/BigUint64, resizable AUTO views, mid-operation detachment, GC/RewriteRoots/Halo walk, and SharedArrayBuffer bulk ops.
//
// How: Runs native TypedArray calls against a single-agent heap fixture with Halo nursery collections, CheckRemembered, and termination polling.

import builtins_bigint = builtins.bigint
import builtins.buffer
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
import oct_object.symbol
import oct_platform.vm
import runtime
import std.math

const TestSecret: hash.Secret = hash.Secret(k0: 0x5459_5045_4441_5252, k1: 0x4159_5F4C_335F_4249)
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

// Test callbacks registered after `Natives` + `buffer.Natives`.
// 0: Number.prototype.toLocaleString helper (decimal ToString).
CbNumLocale(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.ToString(env, runtime.ThisArg(&*env, fp))
}

// 1: BigInt.prototype.toLocaleString helper.
CbBiLocale(env: mut runtime.Env, fp: u64): word.Value {
    return builtins_bigint.BigIntToStringWord(env, runtime.ThisArg(&*env, fp), 10)
}

// 2: Callback that reads `callee.log` (optional), pushes `arg0`, returns `callee.ret` (or `arg0 * 2` if `mul2`).
CbMapper(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 2, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.CalleeArg(&*env, fp))
    log := Prop(env, t.Load(&*env.vs, 0), "log")
    if word.IsObject(log) {
        t.Store(mut *env.vs, 1, log)
        var h := runtime.HeapOf(mut *env.s)
        idx := elements.ArrayLength(&h, word.RefIndex(log))
        _ = runtime.SetItemIn(env, &t, 1, idx, runtime.Arg(&*env, fp, 0))
    }
    if Prop(env, t.Load(&*env.vs, 0), "mul2") == word.True {
        v := runtime.Arg(&*env, fp, 0)
        if word.IsInt32(v) {
            return word.BoxInt32(word.UnboxInt32(v) *% 2)
        }
    }
    if Prop(env, t.Load(&*env.vs, 0), "even") == word.True {
        v := runtime.Arg(&*env, fp, 0)
        return word.BoxBool(word.IsInt32(v) && (word.UnboxInt32(v) & 1) == 0)
    }
    if Prop(env, t.Load(&*env.vs, 0), "gt10") == word.True {
        v := runtime.Arg(&*env, fp, 0)
        return word.BoxBool(word.IsInt32(v) && word.UnboxInt32(v) > 10)
    }
    ret := Prop(env, t.Load(&*env.vs, 0), "ret")
    return if word.IsUndefined(ret) { runtime.Arg(&*env, fp, 0) } else { ret }
}

// 3: Reducer callback: returns `acc + val` (Int32).
CbSum(env: mut runtime.Env, fp: u64): word.Value {
    a := runtime.Arg(&*env, fp, 0)
    b := runtime.Arg(&*env, fp, 1)
    if word.IsInt32(a) && word.IsInt32(b) {
        return word.BoxInt32(word.UnboxInt32(a) +% word.UnboxInt32(b))
    }
    return word.BoxInt32(0)
}

// 4: Comparator callback: `b - a` (descending) or `floor(a/10) - floor(b/10)` if `callee.tens == true`.
CbCmp(env: mut runtime.Env, fp: u64): word.Value {
    a := runtime.Arg(&*env, fp, 0)
    b := runtime.Arg(&*env, fp, 1)
    if !word.IsInt32(a) || !word.IsInt32(b) {
        return word.BoxInt32(0)
    }
    ia := word.UnboxInt32(a)
    ib := word.UnboxInt32(b)
    if Prop(env, runtime.CalleeArg(&*env, fp), "tens") == word.True {
        return word.BoxInt32(ia / 10 -% ib / 10)
    }
    return word.BoxInt32(ib -% ia)
}

// 5: Callback that detaches `callee.buf` (if on call count == `callee.at` or always when `at` undefined) and returns `callee.ret`.
CbDetach(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 0, 1) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.CalleeArg(&*env, fp))
    cnt := Prop(env, t.Load(&*env.vs, 0), "cnt")
    cur := if word.IsInt32(cnt) { word.UnboxInt32(cnt) } else { 0 }
    _ = SetProp(env, t.Load(&*env.vs, 0), "cnt", word.BoxInt32(cur +% 1))
    at := Prop(env, t.Load(&*env.vs, 0), "at")
    if word.IsUndefined(at) || (word.IsInt32(at) && word.UnboxInt32(at) == cur) {
        buf := Prop(env, t.Load(&*env.vs, 0), "buf")
        if word.IsObject(buf) {
            _ = buffer.DetachArrayBuffer(env, word.RefIndex(buf))
        }
    }
    ret := Prop(env, t.Load(&*env.vs, 0), "ret")
    return if word.IsUndefined(ret) { word.BoxInt32(0) } else { ret }
}

// 6: Callback that triggers real Halo nursery collection + RewriteRoots (`from -> to`) once, then returns `arg0` (or `0` for comparator).
CbGcAndMove(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 2, 1) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.CalleeArg(&*env, fp))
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
    if Prop(env, t.Load(&*env.vs, 0), "cmp") == word.True {
        x := runtime.Arg(&*env, fp, 0)
        y := runtime.Arg(&*env, fp, 1)
        if word.IsInt32(x) && word.IsInt32(y) {
            return word.BoxInt32(word.UnboxInt32(x) -% word.UnboxInt32(y))
        }
        return word.BoxInt32(0)
    }
    return runtime.Arg(&*env, fp, 0)
}

// 7: Custom species constructor: creates `new Int16Array(len)` (or `new BigInt64Array(len)` / returns `callee.ret_ta`).
CbSpeciesCtor(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 1, 1) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.CalleeArg(&*env, fp))
    custom := Prop(env, t.Load(&*env.vs, 0), "ret_ta")
    if !word.IsUndefined(custom) {
        return custom
    }
    if Prop(env, t.Load(&*env.vs, 0), "bigint") == word.True {
        return runtime.Construct(env, env.realm.GetIntrinsic(realm.IntrinsicId.BigInt64Array), [runtime.Arg(&*env, fp, 0)][..], env.realm.GetIntrinsic(realm.IntrinsicId.BigInt64Array))
    }
    return runtime.Construct(env, env.realm.GetIntrinsic(realm.IntrinsicId.Int16Array), [runtime.Arg(&*env, fp, 0)][..], env.realm.GetIntrinsic(realm.IntrinsicId.Int16Array))
}

// 8: Custom iterable factory `[Symbol.iterator]()` returning `{ next: CbCustomIterNext }`.
CbCustomIter(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 0, 1) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    it := Obj(env)
    t.Store(mut *env.vs, 0, it)
    _ = SetProp(env, t.Load(&*env.vs, 0), "_i", word.BoxInt32(0))
    _ = SetProp(env, t.Load(&*env.vs, 0), "next", Callback(env, 9))
    return t.Load(&*env.vs, 0)
}

// 9: Custom iterator `.next()` yielding 11, 22, 33.
CbCustomIterNext(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 0, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    i := word.UnboxInt32(Prop(env, t.Load(&*env.vs, 0), "_i"))
    _ = SetProp(env, t.Load(&*env.vs, 0), "_i", word.BoxInt32(i +% 1))
    res := Obj(env)
    t.Store(mut *env.vs, 1, res)
    if i < 3 {
        _ = SetProp(env, t.Load(&*env.vs, 1), "done", word.False)
        _ = SetProp(env, t.Load(&*env.vs, 1), "value", word.BoxInt32((i +% 1) *% 11))
    } else {
        _ = SetProp(env, t.Load(&*env.vs, 1), "done", word.True)
        _ = SetProp(env, t.Load(&*env.vs, 1), "value", word.Undefined)
    }
    return t.Load(&*env.vs, 1)
}

const Callbacks: [10]runtime.NativeFn = [
    CbNumLocale,
    CbBiLocale,
    CbMapper,
    CbSum,
    CbCmp,
    CbDetach,
    CbGcAndMove,
    CbSpeciesCtor,
    CbCustomIter,
    CbCustomIterNext,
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
    for b in buffer.Natives {
        try fns.Push(b.call)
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
    // ArrayIteratorProto inherits from IteratorProto.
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

    // Install ArrayBuffer, SharedArrayBuffer & DataView intrinsics.
    ab_ctor := BufMethod(env, "ArrayBuffer", "ArrayBuffer")
    sab_ctor := BufMethod(env, "SharedArrayBuffer", "SharedArrayBuffer")
    dv_ctor := BufMethod(env, "DataView", "DataView")
    if !env.realm.SetIntrinsic(realm.IntrinsicId.ArrayBuffer, ab_ctor) || !env.realm.SetIntrinsic(realm.IntrinsicId.SharedArrayBuffer, sab_ctor) || !env.realm.SetIntrinsic(realm.IntrinsicId.DataView, dv_ctor) {
        return false
    }
    abp := env.realm.GetIntrinsic(realm.IntrinsicId.ArrayBufferProto)
    sabp := env.realm.GetIntrinsic(realm.IntrinsicId.SharedArrayBufferProto)
    _ = SetProp(env, ab_ctor, "prototype", abp)
    _ = SetProp(env, abp, "constructor", ab_ctor)
    _ = SetProp(env, sab_ctor, "prototype", sabp)
    _ = SetProp(env, sabp, "constructor", sab_ctor)
    _ = SetProp(env, ab_ctor, "isView", BufMethod(env, "ArrayBuffer", "isView"))
    for name in ["resize", "slice", "transfer", "transferToFixedLength"] {
        _ = SetProp(env, abp, name, BufMethod(env, "ArrayBuffer", name))
    }
    for name in ["grow", "slice"] {
        _ = SetProp(env, sabp, name, BufMethod(env, "SharedArrayBuffer", name))
    }

    // Install well-known symbols (@@iterator, @@species, @@toStringTag) early so accessors sit in inline slots.
    hasher := cell.AgentHashGen.New(env.s.state, TestAgent, TestSecret)
    wk := try symbol.NewWellKnownSymbols(mut *env.s, env.atoms, &hasher)
    sym_iter := wk.Get(symbol.WellKnownId.Iterator)
    sym_spec := wk.Get(symbol.WellKnownId.Species)
    sym_tag := wk.Get(symbol.WellKnownId.ToStringTag)
    SetHiddenBinding(env, "%Symbol.iterator%", word.EncodeSymbolUnchecked(sym_iter))
    SetHiddenBinding(env, "%Symbol.species%", word.EncodeSymbolUnchecked(sym_spec))
    SetHiddenBinding(env, "%Symbol.toStringTag%", word.EncodeSymbolUnchecked(sym_tag))
    iter_key := prop.PropertyKey.Named(k: prop.SymbolPropertyKey(env.s.Cells(), sym_iter))
    spec_key := prop.PropertyKey.Named(k: prop.SymbolPropertyKey(env.s.Cells(), sym_spec))
    tag_key := prop.PropertyKey.Named(k: prop.SymbolPropertyKey(env.s.Cells(), sym_tag))

    // Install %TypedArray% (inline_cap = 4) and %TypedArray.prototype% accessors in inline slots 0..4.
    var ta_ctor := word.Undefined
    for i in 0..Natives.Len() {
        if Natives[i].holder == realm.IntrinsicId.TypedArray && Natives[i].name == "TypedArray" {
            ta_ctor = try FnObjCap(env, Trunc[u32](Cast[u64](i)), true, realm.IntrinsicId.FunctionProto, 4)
        }
    }
    if !env.realm.SetIntrinsic(realm.IntrinsicId.TypedArray, ta_ctor) {
        return false
    }
    tap := env.realm.GetIntrinsic(realm.IntrinsicId.TypedArrayProto)
    _ = SetAccessor(env, tap, "buffer", TaMethod(env, realm.IntrinsicId.TypedArrayProto, "get buffer"))
    _ = SetAccessor(env, tap, "byteLength", TaMethod(env, realm.IntrinsicId.TypedArrayProto, "get byteLength"))
    _ = SetAccessor(env, tap, "byteOffset", TaMethod(env, realm.IntrinsicId.TypedArrayProto, "get byteOffset"))
    _ = SetAccessor(env, tap, "length", TaMethod(env, realm.IntrinsicId.TypedArrayProto, "get length"))
    _ = runtime.DefineOwnProperty(env, word.RefIndex(tap), tag_key, &runtime.AccessorDescriptor(TaMethod(env, realm.IntrinsicId.TypedArrayProto, "get [Symbol.toStringTag]"), word.Undefined, shape.AttrConfigurable))
    _ = runtime.DefineOwnProperty(env, word.RefIndex(tap), iter_key, &runtime.DataDescriptor(TaMethod(env, realm.IntrinsicId.TypedArrayProto, "[Symbol.iterator]"), shape.AttrWritable | shape.AttrConfigurable))

    _ = SetProp(env, ta_ctor, "prototype", tap)
    _ = SetProp(env, ta_ctor, "from", TaMethod(env, realm.IntrinsicId.TypedArray, "from"))
    _ = SetProp(env, ta_ctor, "of", TaMethod(env, realm.IntrinsicId.TypedArray, "of"))
    _ = runtime.DefineOwnProperty(env, word.RefIndex(ta_ctor), spec_key, &runtime.AccessorDescriptor(TaMethod(env, realm.IntrinsicId.TypedArray, "get [Symbol.species]"), word.Undefined, shape.AttrConfigurable))
    _ = SetProp(env, tap, "constructor", ta_ctor)

    // Install all 12 concrete TypedArray prototypes ([[Prototype]] = %TypedArray.prototype%) and constructors ([[Prototype]] = %TypedArray%).
    for desc in ConcreteTypedArrays {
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

    // Install remaining %TypedArray.prototype% methods.
    for row in Natives {
        if row.holder == realm.IntrinsicId.TypedArrayProto &&
            row.name != "get buffer" && row.name != "get byteLength" &&
            row.name != "get byteOffset" && row.name != "get length" &&
            row.name != "get [Symbol.toStringTag]" && row.name != "[Symbol.iterator]" {
            _ = SetProp(env, tap, row.name, TaMethod(env, realm.IntrinsicId.TypedArrayProto, row.name))
        }
    }
    _ = SetProp(env, env.realm.GetIntrinsic(realm.IntrinsicId.ArrayIteratorProto), "next", TaMethod(env, realm.IntrinsicId.ArrayIteratorProto, "next"))

    // Install NumberProto.toLocaleString and BigIntProto.toLocaleString for toLocaleString tests.
    _ = SetProp(env, env.realm.GetIntrinsic(realm.IntrinsicId.NumberProto), "toLocaleString", Callback(env, 0))
    _ = SetProp(env, env.realm.GetIntrinsic(realm.IntrinsicId.BigIntProto), "toLocaleString", Callback(env, 1))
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

TaMethod(env: mut runtime.Env, holder: realm.IntrinsicId, name: str): word.Value {
    for i in 0..Natives.Len() {
        if Natives[i].holder == holder && Natives[i].name == name {
            return FnObj(env, Trunc[u32](Cast[u64](i)), name == "TypedArray", realm.IntrinsicId.FunctionProto) else { word.Undefined }
        }
    }
    return word.Undefined
}

TaCtorObj(env: mut runtime.Env, holder: realm.IntrinsicId, name: str): word.Value {
    for i in 0..Natives.Len() {
        if Natives[i].holder == holder && Natives[i].name == name {
            return FnObj(env, Trunc[u32](Cast[u64](i)), true, realm.IntrinsicId.TypedArray) else { word.Undefined }
        }
    }
    return word.Undefined
}

BufMethod(env: mut runtime.Env, tag: str, name: str): word.Value {
    base := Cast[u64](Natives.Len())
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
    base := Trunc[u32](Cast[u64](Natives.Len()) +% Cast[u64](buffer.Natives.Len()))
    return FnObj(env, base +% j, false, realm.IntrinsicId.FunctionProto) else { word.Undefined }
}

CallbackCtor(env: mut runtime.Env, j: u32): word.Value {
    base := Trunc[u32](Cast[u64](Natives.Len()) +% Cast[u64](buffer.Natives.Len()))
    return FnObj(env, base +% j, true, realm.IntrinsicId.FunctionProto) else { word.Undefined }
}

Obj(env: mut runtime.Env): word.Value {
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), 4, 0, env.realm.Subspace(), 0)) else {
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

ArrFrom(env: mut runtime.Env, items: []word.Value): word.Value {
    t := runtime.ReserveTop(env, 1) else {
        return word.Undefined
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, Arr(env))
    for i in 0..items.Len() {
        _ = runtime.SetItemIn(env, &t, 0, Trunc[u32](Cast[u64](i)), items[i])
    }
    return t.Load(&*env.vs, 0)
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

SetAccessor(env: mut runtime.Env, o: word.Value, name: str, get_fn: word.Value): bool {
    atom := Atom(env, name) else {
        return false
    }
    key := prop.AtomPropertyKey(env.s.Cells(), atom)
    desc := runtime.AccessorDescriptor(get_fn, word.Undefined, shape.AttrConfigurable)
    return runtime.DefineOwnProperty(env, word.RefIndex(o), key, &desc) == word.True
}

NewAb(env: mut runtime.Env, args: []word.Value): word.Value {
    c := env.realm.GetIntrinsic(realm.IntrinsicId.ArrayBuffer)
    return runtime.Construct(env, c, args, c)
}

NewTa(env: mut runtime.Env, id: realm.IntrinsicId, args: []word.Value): word.Value {
    c := env.realm.GetIntrinsic(id)
    return runtime.Construct(env, c, args, c)
}

CallTa(env: mut runtime.Env, name: str, recv: word.Value, args: []word.Value): word.Value {
    return runtime.Call(env, TaMethod(env, realm.IntrinsicId.TypedArrayProto, name), recv, args)
}

CallAb(env: mut runtime.Env, name: str, recv: word.Value, args: []word.Value): word.Value {
    return runtime.Call(env, BufMethod(env, "ArrayBuffer", name), recv, args)
}

GetAt(env: mut runtime.Env, ta: word.Value, idx: u64): word.Value {
    return CallTa(env, "at", ta, [LenWord(idx)][..])
}

Bi(env: mut runtime.Env, s: str): word.Value {
    return builtins_bigint.StringToBigInt(env, word.RefIndex(object.AtomString(env, s)))
}

BiEq(env: mut runtime.Env, v: word.Value, s: str): bool {
    if !word.IsBigInt(v) {
        return false
    }
    return object.IsStr(env, builtins_bigint.BigIntToStringWord(env, v, 10), s)
}

ThrewType(env: mut runtime.Env, res: word.Value): bool {
    err := runtime.TakePending(env)
    return res == word.Exc && word.IsObject(err) && runtime.GetPrototypeOf(env, word.RefIndex(err)) == env.realm.GetIntrinsic(realm.IntrinsicId.TypeErrorProto)
}

ThrewRange(env: mut runtime.Env, res: word.Value): bool {
    err := runtime.TakePending(env)
    return res == word.Exc && word.IsObject(err) && runtime.GetPrototypeOf(env, word.RefIndex(err)) == env.realm.GetIntrinsic(realm.IntrinsicId.RangeErrorProto)
}

// ---- Test 1: All 12 TypedArray kinds, clamping, Float16, BigInt64/BigUint64, %TypedArray% abstract ----

BodyAll12Kinds(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = a
    _ = sys
    // %TypedArray% cannot be called or constructed directly.
    ta_base := env.realm.GetIntrinsic(realm.IntrinsicId.TypedArray)
    ck.That(ThrewType(env, runtime.Call(env, ta_base, word.Undefined, NoArgs[..])))
    ck.That(ThrewType(env, runtime.Construct(env, ta_base, NoArgs[..], ta_base)))
    // Concrete constructor called without `new` throws TypeError.
    i8_ctor := env.realm.GetIntrinsic(realm.IntrinsicId.Int8Array)
    ck.That(ThrewType(env, runtime.Call(env, i8_ctor, word.Undefined, [word.BoxInt32(4)][..])))

    // Check BYTES_PER_ELEMENT, [Symbol.toStringTag], ArrayBuffer.isView on all 12 kinds.
    for desc in ConcreteTypedArrays {
        ta := NewTa(env, desc.ctor_id, [word.BoxInt32(2)][..])
        ck.That(IsTypedArrayObj(&*env, ta))
        ck.That(runtime.Call(env, BufMethod(env, "ArrayBuffer", "isView"), word.Undefined, [ta][..]) == word.True)
        ck.That(Prop(env, env.realm.GetIntrinsic(desc.ctor_id), "BYTES_PER_ELEMENT") == word.BoxInt32(i32(desc.bytes_per_element)))
        ck.That(Prop(env, env.realm.GetIntrinsic(desc.proto_id), "BYTES_PER_ELEMENT") == word.BoxInt32(i32(desc.bytes_per_element)))
        ck.That(CallTa(env, "get byteLength", ta, NoArgs[..]) == word.BoxInt32(2 *% i32(desc.bytes_per_element)))
        ck.That(CallTa(env, "get length", ta, NoArgs[..]) == word.BoxInt32(2))
        ck.That(object.IsStr(env, CallTa(env, "get [Symbol.toStringTag]", ta, NoArgs[..]), desc.name))
    }
    ck.That(word.IsUndefined(CallTa(env, "get [Symbol.toStringTag]", Obj(env), NoArgs[..])))

    // Int8 / Uint8 / Uint8Clamped conversions.
    i8_a := NewTa(env, realm.IntrinsicId.Int8Array, [ArrFrom(env, [word.BoxInt32(-129), word.BoxInt32(128)][..])][..])
    ck.That(GetAt(env, i8_a, 0) == word.BoxInt32(127) && GetAt(env, i8_a, 1) == word.BoxInt32(-128))
    u8_a := NewTa(env, realm.IntrinsicId.Uint8Array, [ArrFrom(env, [word.BoxInt32(-1), word.BoxInt32(258)][..])][..])
    ck.That(GetAt(env, u8_a, 0) == word.BoxInt32(255) && GetAt(env, u8_a, 1) == word.BoxInt32(2))
    u8c := NewTa(env, realm.IntrinsicId.Uint8ClampedArray, [ArrFrom(env, [word.BoxInt32(-5), word.BoxInt32(300), word.CanonicalNaN, word.Box(0.5), word.Box(1.5), word.Box(2.5), word.Box(254.5)][..])][..])
    ck.That(GetAt(env, u8c, 0) == word.BoxInt32(0) && GetAt(env, u8c, 1) == word.BoxInt32(255) && GetAt(env, u8c, 2) == word.BoxInt32(0))
    ck.That(GetAt(env, u8c, 3) == word.BoxInt32(0) && GetAt(env, u8c, 4) == word.BoxInt32(2) && GetAt(env, u8c, 5) == word.BoxInt32(2) && GetAt(env, u8c, 6) == word.BoxInt32(254))

    // Int16 / Uint16 / Int32 / Uint32.
    i16_a := NewTa(env, realm.IntrinsicId.Int16Array, [ArrFrom(env, [word.BoxInt32(32768), word.BoxInt32(-1)][..])][..])
    ck.That(GetAt(env, i16_a, 0) == word.BoxInt32(-32768) && GetAt(env, i16_a, 1) == word.BoxInt32(-1))
    u16_a := NewTa(env, realm.IntrinsicId.Uint16Array, [ArrFrom(env, [word.BoxInt32(-1), word.BoxInt32(65537)][..])][..])
    ck.That(GetAt(env, u16_a, 0) == word.BoxInt32(65535) && GetAt(env, u16_a, 1) == word.BoxInt32(1))
    i32a := NewTa(env, realm.IntrinsicId.Int32Array, [ArrFrom(env, [word.Box(2147483648.0)][..])][..])
    ck.That(GetAt(env, i32a, 0) == word.BoxInt32(-2147483648))
    u32_a := NewTa(env, realm.IntrinsicId.Uint32Array, [ArrFrom(env, [word.BoxInt32(-1)][..])][..])
    ck.That(GetAt(env, u32_a, 0) == word.Box(4294967295.0))

    // Float16 / Float32 / Float64.
    f16 := NewTa(env, realm.IntrinsicId.Float16Array, [ArrFrom(env, [word.Box(1.5), word.Box(-0.0), word.Box(65520.0), word.Box(math.LdExp(1.0, -25)), word.CanonicalNaN][..])][..])
    ck.That(GetAt(env, f16, 0) == word.Box(1.5))
    ck.That(word.UnboxDouble(GetAt(env, f16, 1)).Bits() == 0x8000_0000_0000_0000)
    ck.That(GetAt(env, f16, 2) == word.Box(1.0 / 0.0))
    ck.That(GetAt(env, f16, 3) == word.Box(0.0))
    ck.That(GetAt(env, f16, 4) == word.CanonicalNaN)

    f32_a := NewTa(env, realm.IntrinsicId.Float32Array, [ArrFrom(env, [word.Box(1.0e40), word.Box(-0.0)][..])][..])
    ck.That(GetAt(env, f32_a, 0) == word.Box(1.0 / 0.0))
    ck.That(word.UnboxDouble(GetAt(env, f32_a, 1)).Bits() == 0x8000_0000_0000_0000)

    f64_a := NewTa(env, realm.IntrinsicId.Float64Array, [ArrFrom(env, [word.Box(-123.625), word.CanonicalNaN][..])][..])
    ck.That(GetAt(env, f64_a, 0) == word.Box(-123.625) && GetAt(env, f64_a, 1) == word.CanonicalNaN)

    // BigInt64 / BigUint64 & cross-type rules.
    bi64 := NewTa(env, realm.IntrinsicId.BigInt64Array, [ArrFrom(env, [Bi(env, "-9223372036854775808"), Bi(env, "18446744073709551615")][..])][..])
    ck.That(BiEq(env, GetAt(env, bi64, 0), "-9223372036854775808"))
    ck.That(BiEq(env, GetAt(env, bi64, 1), "-1"))
    bu64 := NewTa(env, realm.IntrinsicId.BigUint64Array, [bi64][..])
    ck.That(BiEq(env, GetAt(env, bu64, 0), "9223372036854775808"))
    ck.That(BiEq(env, GetAt(env, bu64, 1), "18446744073709551615"))
    // Mixing BigInt and Number TypedArrays throws TypeError.
    ck.That(ThrewType(env, NewTa(env, realm.IntrinsicId.Int32Array, [bi64][..])))
    ck.That(ThrewType(env, NewTa(env, realm.IntrinsicId.BigInt64Array, [i32a][..])))
    ck.That(ThrewType(env, NewTa(env, realm.IntrinsicId.BigInt64Array, [ArrFrom(env, [word.BoxInt32(1)][..])][..])))

    // Copy constructor across different Number TypedArrays & iterable constructor & of/from.
    i16_from_u8 := NewTa(env, realm.IntrinsicId.Int16Array, [u8_a][..])
    ck.That(GetAt(env, i16_from_u8, 0) == word.BoxInt32(255) && GetAt(env, i16_from_u8, 1) == word.BoxInt32(2))

    iterable := Obj(env)
    atom_sym := env.s.InternBytes(env.atoms, "%Symbol.iterator%".AsBytes()) else { 0 }
    sym_val := env.realm.GetGlobalBinding(atom_sym).val
    ik := prop.PropertyKey.Named(k: prop.SymbolPropertyKey(env.s.Cells(), word.RefIndex(sym_val)))
    _ = runtime.DefineOwnProperty(env, word.RefIndex(iterable), ik, &runtime.DataDescriptor(Callback(env, 8), shape.AttrConfigurable))
    from_iter := NewTa(env, realm.IntrinsicId.Int32Array, [iterable][..])
    ck.That(CallTa(env, "get length", from_iter, NoArgs[..]) == word.BoxInt32(3))
    ck.That(GetAt(env, from_iter, 0) == word.BoxInt32(11) && GetAt(env, from_iter, 2) == word.BoxInt32(33))

    of_ta := runtime.Call(env, TaMethod(env, realm.IntrinsicId.TypedArray, "of"), env.realm.GetIntrinsic(realm.IntrinsicId.Uint16Array), [word.BoxInt32(10), word.BoxInt32(20)][..])
    ck.That(CallTa(env, "get length", of_ta, NoArgs[..]) == word.BoxInt32(2) && GetAt(env, of_ta, 1) == word.BoxInt32(20))

    cb_mul2 := Callback(env, 2)
    _ = SetProp(env, cb_mul2, "mul2", word.True)
    from_ta := runtime.Call(env, TaMethod(env, realm.IntrinsicId.TypedArray, "from"), env.realm.GetIntrinsic(realm.IntrinsicId.Int32Array), [iterable, cb_mul2][..])
    ck.That(GetAt(env, from_ta, 0) == word.BoxInt32(22) && GetAt(env, from_ta, 2) == word.BoxInt32(66))
}

test "TypedArray: all 12 kinds, clamping, Float16, BigInt64/BigUint64, from/of/iterable" (sys: &System) {
    Assert(try WithEnv(sys, BodyAll12Kinds))
}

// ---- Test 2: Resizable ArrayBuffer AUTO tracking, OOB, and detachment ----

BodyResizableAndDetached(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = a
    _ = sys
    opts := Obj(env)
    _ = SetProp(env, opts, "maxByteLength", word.BoxInt32(32))
    rab := NewAb(env, [word.BoxInt32(12), opts][..])
    // Alignment & bounds checks on constructor.
    ck.That(ThrewRange(env, NewTa(env, realm.IntrinsicId.Int32Array, [rab, word.BoxInt32(2)][..])))
    ck.That(ThrewRange(env, NewTa(env, realm.IntrinsicId.Int32Array, [rab, word.BoxInt32(16)][..])))

    ta_auto := NewTa(env, realm.IntrinsicId.Int32Array, [rab, word.BoxInt32(4)][..])
    ta_fixed := NewTa(env, realm.IntrinsicId.Int32Array, [rab, word.BoxInt32(4), word.BoxInt32(2)][..])
    ck.That(CallTa(env, "get buffer", ta_auto, NoArgs[..]) == rab)
    ck.That(CallTa(env, "get length", ta_auto, NoArgs[..]) == word.BoxInt32(2))
    ck.That(CallTa(env, "get byteLength", ta_auto, NoArgs[..]) == word.BoxInt32(8))
    ck.That(CallTa(env, "get byteOffset", ta_auto, NoArgs[..]) == word.BoxInt32(4))

    // Resize to 19: (19 - 4) = 15 bytes -> Int32 AUTO length = floor(15 / 4) = 3, byteLength = 12 (not 15!).
    _ = CallAb(env, "resize", rab, [word.BoxInt32(19)][..])
    ck.That(CallTa(env, "get length", ta_auto, NoArgs[..]) == word.BoxInt32(3))
    ck.That(CallTa(env, "get byteLength", ta_auto, NoArgs[..]) == word.BoxInt32(12))
    ck.That(CallTa(env, "get length", ta_fixed, NoArgs[..]) == word.BoxInt32(2))

    // Shrink to 7: ta_fixed (4 + 8 = 12 > 7) becomes OOB; ta_auto (4 <= 7) stays in bounds with length 0!
    _ = CallAb(env, "resize", rab, [word.BoxInt32(7)][..])
    ck.That(CallTa(env, "get length", ta_fixed, NoArgs[..]) == word.BoxInt32(0))
    ck.That(CallTa(env, "get byteLength", ta_fixed, NoArgs[..]) == word.BoxInt32(0))
    ck.That(CallTa(env, "get byteOffset", ta_fixed, NoArgs[..]) == word.BoxInt32(0))
    ck.That(ThrewType(env, CallTa(env, "at", ta_fixed, [word.BoxInt32(0)][..])))
    ck.That(CallTa(env, "get length", ta_auto, NoArgs[..]) == word.BoxInt32(0))
    ck.That(CallTa(env, "get byteOffset", ta_auto, NoArgs[..]) == word.BoxInt32(4))
    // ta_fixed has byteOffset 4 <= 7, so subarray() yields 0-length view.
    sub_fixed_oob := CallTa(env, "subarray", ta_fixed, NoArgs[..])
    ck.That(CallTa(env, "get length", sub_fixed_oob, NoArgs[..]) == word.BoxInt32(0))

    // Shrink to 2: ta_auto (offset 4 > 2) becomes OOB too; subarray on AUTO with offset > byteLength throws RangeError.
    _ = CallAb(env, "resize", rab, [word.BoxInt32(2)][..])
    ck.That(CallTa(env, "get byteOffset", ta_auto, NoArgs[..]) == word.BoxInt32(0))
    ck.That(ThrewType(env, CallTa(env, "fill", ta_auto, [word.BoxInt32(1)][..])))
    ck.That(ThrewRange(env, CallTa(env, "subarray", ta_auto, NoArgs[..])))

    // Grow back to 16: both views come back in bounds; subarray with undefined end tracks AUTO!
    _ = CallAb(env, "resize", rab, [word.BoxInt32(16)][..])
    ck.That(CallTa(env, "get length", ta_auto, NoArgs[..]) == word.BoxInt32(3))
    ck.That(CallTa(env, "get length", ta_fixed, NoArgs[..]) == word.BoxInt32(2))
    sub_auto := CallTa(env, "subarray", ta_auto, [word.BoxInt32(1)][..])
    _ = CallAb(env, "resize", rab, [word.BoxInt32(20)][..])
    ck.That(CallTa(env, "get length", sub_auto, NoArgs[..]) == word.BoxInt32(3))

    // Detach buffer: length/byteLength/byteOffset = 0, buffer returns rab, methods throw TypeError.
    _ = buffer.DetachArrayBuffer(env, word.RefIndex(rab))
    ck.That(CallTa(env, "get buffer", ta_auto, NoArgs[..]) == rab)
    ck.That(CallTa(env, "get length", ta_auto, NoArgs[..]) == word.BoxInt32(0))
    ck.That(CallTa(env, "get byteLength", ta_auto, NoArgs[..]) == word.BoxInt32(0))
    ck.That(ThrewType(env, CallTa(env, "slice", ta_auto, NoArgs[..])))
    ck.That(ThrewType(env, NewTa(env, realm.IntrinsicId.Int32Array, [rab][..])))
}

test "TypedArray: resizable ArrayBuffer AUTO tracking, OOB, subarray, and detachment" (sys: &System) {
    Assert(try WithEnv(sys, BodyResizableAndDetached))
}

// ---- Test 3: Prototype methods, sort, iterators, species, toLocaleString ----

BodyProtoMethodsAndIterators(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = a
    _ = sys
    ta := NewTa(env, realm.IntrinsicId.Int32Array, [ArrFrom(env, [word.BoxInt32(30), word.BoxInt32(10), word.BoxInt32(20), word.BoxInt32(10), word.BoxInt32(5)][..])][..])

    // at, indexOf, lastIndexOf, includes.
    ck.That(GetAt(env, ta, 0) == word.BoxInt32(30))
    ck.That(CallTa(env, "at", ta, [word.BoxInt32(-1)][..]) == word.BoxInt32(5))
    ck.That(word.IsUndefined(CallTa(env, "at", ta, [word.BoxInt32(99)][..])))
    ck.That(CallTa(env, "indexOf", ta, [word.BoxInt32(10)][..]) == word.BoxInt32(1))
    ck.That(CallTa(env, "lastIndexOf", ta, [word.BoxInt32(10)][..]) == word.BoxInt32(3))
    ck.That(CallTa(env, "includes", ta, [word.BoxInt32(20)][..]) == word.True)

    // Float64 includes(NaN) & -0 === +0, BigInt64Array BigInt equality.
    fa := NewTa(env, realm.IntrinsicId.Float64Array, [ArrFrom(env, [word.Box(-0.0), word.CanonicalNaN, word.Box(3.5)][..])][..])
    ck.That(CallTa(env, "includes", fa, [word.CanonicalNaN][..]) == word.True)
    ck.That(CallTa(env, "indexOf", fa, [word.CanonicalNaN][..]) == word.BoxInt32(-1))
    ck.That(CallTa(env, "indexOf", fa, [word.Box(0.0)][..]) == word.BoxInt32(0))
    bia := NewTa(env, realm.IntrinsicId.BigInt64Array, [ArrFrom(env, [Bi(env, "10"), Bi(env, "-5"), Bi(env, "10")][..])][..])
    ck.That(CallTa(env, "includes", bia, [Bi(env, "-5")][..]) == word.True)
    ck.That(CallTa(env, "lastIndexOf", bia, [Bi(env, "10")][..]) == word.BoxInt32(2))

    // sort default: -0 < +0 < NaN on Float64Array, signed vs unsigned on BigInt64/BigUint64.
    f_sort := NewTa(env, realm.IntrinsicId.Float64Array, [ArrFrom(env, [word.CanonicalNaN, word.Box(0.0), word.Box(-0.0), word.Box(-1.0)][..])][..])
    _ = CallTa(env, "sort", f_sort, NoArgs[..])
    ck.That(GetAt(env, f_sort, 0) == word.Box(-1.0))
    ck.That(word.UnboxDouble(GetAt(env, f_sort, 1)).Bits() == 0x8000_0000_0000_0000)
    ck.That(word.UnboxDouble(GetAt(env, f_sort, 2)).Bits() == 0)
    ck.That(GetAt(env, f_sort, 3) == word.CanonicalNaN)

    // Stability of custom sort & toSorted.
    st := NewTa(env, realm.IntrinsicId.Int32Array, [ArrFrom(env, [word.BoxInt32(25), word.BoxInt32(12), word.BoxInt32(21), word.BoxInt32(19)][..])][..])
    cb_tens := Callback(env, 4)
    _ = SetProp(env, cb_tens, "tens", word.True)
    ts := CallTa(env, "toSorted", st, [cb_tens][..])
    ck.That(GetAt(env, ts, 0) == word.BoxInt32(12) && GetAt(env, ts, 1) == word.BoxInt32(19) && GetAt(env, ts, 2) == word.BoxInt32(25) && GetAt(env, ts, 3) == word.BoxInt32(21))
    ck.That(GetAt(env, st, 0) == word.BoxInt32(25))

    // every, some, forEach, find, findIndex, findLast, findLastIndex, reduce, reduceRight, map, filter.
    cb_even := Callback(env, 2)
    _ = SetProp(env, cb_even, "even", word.True)
    cb_gt10 := Callback(env, 2)
    _ = SetProp(env, cb_gt10, "gt10", word.True)
    ck.That(CallTa(env, "every", ta, [cb_gt10][..]) == word.False)
    ck.That(CallTa(env, "some", ta, [cb_gt10][..]) == word.True)
    ck.That(CallTa(env, "find", ta, [cb_gt10][..]) == word.BoxInt32(30))
    ck.That(CallTa(env, "findIndex", ta, [cb_gt10][..]) == word.BoxInt32(0))
    ck.That(CallTa(env, "findLast", ta, [cb_gt10][..]) == word.BoxInt32(20))
    ck.That(CallTa(env, "findLastIndex", ta, [cb_gt10][..]) == word.BoxInt32(2))
    ck.That(CallTa(env, "reduce", ta, [Callback(env, 3)][..]) == word.BoxInt32(75))
    ck.That(CallTa(env, "reduceRight", ta, [Callback(env, 3), word.BoxInt32(5)][..]) == word.BoxInt32(80))
    ck.That(ThrewType(env, CallTa(env, "reduce", NewTa(env, realm.IntrinsicId.Int32Array, [word.BoxInt32(0)][..]), [Callback(env, 3)][..])))

    cb_mul2 := Callback(env, 2)
    _ = SetProp(env, cb_mul2, "mul2", word.True)
    mapped := CallTa(env, "map", ta, [cb_mul2][..])
    ck.That(GetAt(env, mapped, 0) == word.BoxInt32(60) && GetAt(env, mapped, 4) == word.BoxInt32(10))
    filtered := CallTa(env, "filter", ta, [cb_gt10][..])
    ck.That(CallTa(env, "get length", filtered, NoArgs[..]) == word.BoxInt32(2) && GetAt(env, filtered, 1) == word.BoxInt32(20))

    // join, toString, toLocaleString (both Number and BigInt).
    ck.That(object.IsStr(env, CallTa(env, "join", ta, [object.AtomString(env, "-")][..]), "30-10-20-10-5"))
    ck.That(object.IsStr(env, CallTa(env, "toString", ta, NoArgs[..]), "30,10,20,10,5"))
    ck.That(object.IsStr(env, CallTa(env, "toLocaleString", bia, NoArgs[..]), "10,-5,10"))

    // reverse, toReversed, with, copyWithin, set (same-buffer overlap & cross-type same-buffer overlap).
    w_ta := CallTa(env, "with", ta, [word.BoxInt32(-1), word.BoxInt32(99)][..])
    ck.That(GetAt(env, w_ta, 4) == word.BoxInt32(99) && GetAt(env, ta, 4) == word.BoxInt32(5))
    tr := CallTa(env, "toReversed", ta, NoArgs[..])
    ck.That(GetAt(env, tr, 0) == word.BoxInt32(5) && GetAt(env, tr, 4) == word.BoxInt32(30))
    _ = CallTa(env, "copyWithin", tr, [word.BoxInt32(1), word.BoxInt32(0), word.BoxInt32(3)][..])
    ck.That(GetAt(env, tr, 1) == word.BoxInt32(5) && GetAt(env, tr, 2) == word.BoxInt32(10) && GetAt(env, tr, 3) == word.BoxInt32(20))

    // Overlapping set on shared buffer across two different TypedArray types.
    sh_ab := NewAb(env, [word.BoxInt32(16)][..])
    sh_u8 := NewTa(env, realm.IntrinsicId.Uint8Array, [sh_ab, word.BoxInt32(0), word.BoxInt32(4)][..])
    sh_u16 := NewTa(env, realm.IntrinsicId.Uint16Array, [sh_ab, word.BoxInt32(0), word.BoxInt32(4)][..])
    _ = CallTa(env, "set", sh_u8, [ArrFrom(env, [word.BoxInt32(1), word.BoxInt32(2), word.BoxInt32(3), word.BoxInt32(4)][..])][..])
    _ = CallTa(env, "set", sh_u16, [sh_u8, word.BoxInt32(0)][..])
    ck.That(GetAt(env, sh_u16, 0) == word.BoxInt32(1) && GetAt(env, sh_u16, 3) == word.BoxInt32(4))

    // Custom @@species in slice & ContentType mismatch TypeError.
    sub_ctor := CallbackCtor(env, 7)
    atom_sp := env.s.InternBytes(env.atoms, "%Symbol.species%".AsBytes()) else { 0 }
    sym_sp := env.realm.GetGlobalBinding(atom_sp).val
    sp_key := prop.PropertyKey.Named(k: prop.SymbolPropertyKey(env.s.Cells(), word.RefIndex(sym_sp)))
    _ = runtime.DefineOwnProperty(env, word.RefIndex(sub_ctor), sp_key, &runtime.DataDescriptor(sub_ctor, shape.AttrConfigurable))
    spec_ta := NewTa(env, realm.IntrinsicId.Int32Array, [word.BoxInt32(3)][..])
    _ = CallTa(env, "fill", spec_ta, [word.BoxInt32(42)][..])
    _ = SetProp(env, spec_ta, "constructor", sub_ctor)
    sl_res := CallTa(env, "slice", spec_ta, NoArgs[..])
    ck.That(TypedArrayKindOf(&*env, sl_res).IsSome())
    ck.That(object.IsStr(env, CallTa(env, "get [Symbol.toStringTag]", sl_res, NoArgs[..]), "Int16Array"))
    _ = SetProp(env, sub_ctor, "bigint", word.True)
    ck.That(ThrewType(env, CallTa(env, "slice", spec_ta, NoArgs[..])))

    // Iterators: keys(), values(), entries(), exhaustion stickiness, and detached mid-iteration TypeError.
    it_v := CallTa(env, "values", bia, NoArgs[..])
    n0 := CallMethodNext(env, it_v)
    ck.That(BiEq(env, Prop(env, n0, "value"), "10") && Prop(env, n0, "done") == word.False)
    it_e := CallTa(env, "entries", bia, NoArgs[..])
    e0 := CallMethodNext(env, it_e)
    pair0 := Prop(env, e0, "value")
    ck.That(runtime.GenericGetKeyed(env, pair0, word.BoxInt32(0)) == word.BoxInt32(0) && BiEq(env, runtime.GenericGetKeyed(env, pair0, word.BoxInt32(1)), "10"))
    it_k := CallTa(env, "keys", NewTa(env, realm.IntrinsicId.Uint8Array, [word.BoxInt32(1)][..]), NoArgs[..])
    ck.That(Prop(env, CallMethodNext(env, it_k), "value") == word.BoxInt32(0))
    ck.That(Prop(env, CallMethodNext(env, it_k), "done") == word.True)
    ck.That(Prop(env, CallMethodNext(env, it_k), "done") == word.True)
    // Detach mid-iteration throws TypeError on next().
    _ = buffer.DetachArrayBuffer(env, word.RefIndex(CallTa(env, "get buffer", bia, NoArgs[..])))
    ck.That(ThrewType(env, CallMethodNext(env, it_v)))
}

CallMethodNext(env: mut runtime.Env, it: word.Value): word.Value {
    return runtime.Call0(env, TaMethod(env, realm.IntrinsicId.ArrayIteratorProto, "next"), it)
}

test "TypedArray: prototype methods, sort, iterators, species, toLocaleString" (sys: &System) {
    Assert(try WithEnv(sys, BodyProtoMethodsAndIterators))
}

// ---- Test 4: Detachment mid-operation (sort, set, from, map, fill, indexOf/includes) ----

BodyMidOpDetachment(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = a
    _ = sys
    // 1. sort comparator detaches buffer -> completes without crash and buffer becomes detached.
    ab_s := NewAb(env, [word.BoxInt32(12)][..])
    ta_s := NewTa(env, realm.IntrinsicId.Int32Array, [ab_s][..])
    _ = CallTa(env, "set", ta_s, [ArrFrom(env, [word.BoxInt32(3), word.BoxInt32(1), word.BoxInt32(2)][..])][..])
    cb_det_s := Callback(env, 5)
    _ = SetProp(env, cb_det_s, "buf", ab_s)
    _ = SetProp(env, cb_det_s, "at", word.BoxInt32(0))
    _ = SetProp(env, cb_det_s, "ret", word.BoxInt32(-1))
    res_s := CallTa(env, "sort", ta_s, [cb_det_s][..])
    ck.That(res_s == ta_s && CallTa(env, "get length", ta_s, NoArgs[..]) == word.BoxInt32(0))

    // 2. set(arrayLike) where getter detaches target -> throws TypeError!
    ab_set := NewAb(env, [word.BoxInt32(8)][..])
    ta_set := NewTa(env, realm.IntrinsicId.Int32Array, [ab_set][..])
    src_obj := Obj(env)
    _ = SetProp(env, src_obj, "length", word.BoxInt32(2))
    _ = SetProp(env, src_obj, "0", word.BoxInt32(7))
    cb_det_set := Callback(env, 5)
    _ = SetProp(env, cb_det_set, "buf", ab_set)
    _ = SetProp(env, cb_det_set, "ret", word.BoxInt32(9))
    _ = SetAccessor(env, src_obj, "1", cb_det_set)
    ck.That(ThrewType(env, CallTa(env, "set", ta_set, [src_obj][..])))

    // 3. map callback detaches source -> remaining elements read as undefined (passed to mapper, written as 0 when mapper returns arg0).
    ab_m := NewAb(env, [word.BoxInt32(12)][..])
    ta_m := NewTa(env, realm.IntrinsicId.Int32Array, [ab_m][..])
    _ = CallTa(env, "set", ta_m, [ArrFrom(env, [word.BoxInt32(5), word.BoxInt32(6), word.BoxInt32(7)][..])][..])
    log_m := Arr(env)
    cb_det_m := Callback(env, 5)
    _ = SetProp(env, cb_det_m, "buf", ab_m)
    _ = SetProp(env, cb_det_m, "at", word.BoxInt32(0))
    _ = SetProp(env, cb_det_m, "ret", word.BoxInt32(99))
    _ = SetProp(env, cb_det_m, "log", log_m)
    m_res := CallTa(env, "map", ta_m, [cb_det_m][..])
    ck.That(GetAt(env, m_res, 0) == word.BoxInt32(99) && GetAt(env, m_res, 1) == word.BoxInt32(99))
    ck.That(CallTa(env, "get length", ta_m, NoArgs[..]) == word.BoxInt32(0))

    // 4. TypedArray.from where mapper detaches target -> completes safely.
    ab_f := NewAb(env, [word.BoxInt32(8)][..])
    ta_f := NewTa(env, realm.IntrinsicId.Int32Array, [ab_f][..])
    sp_f := CallbackCtor(env, 7)
    _ = SetProp(env, sp_f, "ret_ta", ta_f)
    cb_det_f := Callback(env, 5)
    _ = SetProp(env, cb_det_f, "buf", ab_f)
    _ = SetProp(env, cb_det_f, "at", word.BoxInt32(0))
    _ = SetProp(env, cb_det_f, "ret", word.BoxInt32(55))
    f_res := runtime.Call(env, TaMethod(env, realm.IntrinsicId.TypedArray, "from"), sp_f, [ArrFrom(env, [word.BoxInt32(1), word.BoxInt32(2)][..]), cb_det_f][..])
    ck.That(f_res == ta_f && CallTa(env, "get length", f_res, NoArgs[..]) == word.BoxInt32(0))

    // 5. fill valueOf detaching buffer -> throws TypeError.
    ab_fill := NewAb(env, [word.BoxInt32(8)][..])
    ta_fill := NewTa(env, realm.IntrinsicId.Int32Array, [ab_fill][..])
    vo_det := Obj(env)
    cb_det_fill := Callback(env, 5)
    _ = SetProp(env, cb_det_fill, "buf", ab_fill)
    _ = SetProp(env, cb_det_fill, "ret", word.BoxInt32(4))
    _ = SetProp(env, vo_det, "valueOf", cb_det_fill)
    ck.That(ThrewType(env, CallTa(env, "fill", ta_fill, [vo_det][..])))

    // 6. includes(undefined, fromIndex detaching) -> true, indexOf(undefined, fromIndex detaching) -> -1.
    ab_inc := NewAb(env, [word.BoxInt32(8)][..])
    ta_inc := NewTa(env, realm.IntrinsicId.Int32Array, [ab_inc][..])
    vo_inc := Obj(env)
    cb_det_inc := Callback(env, 5)
    _ = SetProp(env, cb_det_inc, "buf", ab_inc)
    _ = SetProp(env, cb_det_inc, "ret", word.BoxInt32(0))
    _ = SetProp(env, vo_inc, "valueOf", cb_det_inc)
    ck.That(CallTa(env, "includes", ta_inc, [word.Undefined, vo_inc][..]) == word.True)

    ab_idx := NewAb(env, [word.BoxInt32(8)][..])
    ta_idx := NewTa(env, realm.IntrinsicId.Int32Array, [ab_idx][..])
    vo_idx := Obj(env)
    cb_det_idx := Callback(env, 5)
    _ = SetProp(env, cb_det_idx, "buf", ab_idx)
    _ = SetProp(env, cb_det_idx, "ret", word.BoxInt32(0))
    _ = SetProp(env, vo_idx, "valueOf", cb_det_idx)
    ck.That(CallTa(env, "indexOf", ta_idx, [word.Undefined, vo_idx][..]) == word.BoxInt32(-1))
}

test "TypedArray: detachment mid-operation in sort, set, map, from, fill, includes, indexOf" (sys: &System) {
    Assert(try WithEnv(sys, BodyMidOpDetachment))
}

// ---- Test 5: GC (RewriteRoots + Halo nursery evacuation + walk + CheckRemembered) + TERM poll ----

BodyGcAndTerm(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = sys

    // Part 1: RewriteRoots mid-call in `map` and `sort`.
    t_rw := runtime.ReserveTop(env, 3) else {
        ck.That(false)
        return
    }
    t_rw.Store(mut *env.vs, 0, NewTa(env, realm.IntrinsicId.Int32Array, [ArrFrom(env, [word.BoxInt32(1), word.BoxInt32(2), word.BoxInt32(3)][..])][..]))
    t_rw.Store(mut *env.vs, 1, NewTa(env, realm.IntrinsicId.Int32Array, [ArrFrom(env, [word.BoxInt32(10), word.BoxInt32(20), word.BoxInt32(30)][..])][..]))
    cb_mv := Callback(env, 6)
    _ = SetProp(env, cb_mv, "from", t_rw.Load(&*env.vs, 0))
    _ = SetProp(env, cb_mv, "to", t_rw.Load(&*env.vs, 1))
    map_mv := CallTa(env, "map", t_rw.Load(&*env.vs, 0), [cb_mv][..])
    ck.That(word.UnboxInt32(Prop(env, cb_mv, "moved")) > 0)
    ck.That(GetAt(env, map_mv, 0) == word.BoxInt32(1) && GetAt(env, map_mv, 1) == word.BoxInt32(20) && GetAt(env, map_mv, 2) == word.BoxInt32(30))
    runtime.Release(env, t_rw)

    // Part 2: Real Halo nursery collections + walk.Walk + verify.CheckRemembered over fixed, AUTO, detached TypedArrays & active ArrayIterator.
    env.s.nursery.Attach(env.s.c, mut *env.s.agent_cx)
    t := runtime.ReserveTop(env, 5) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, NewTa(env, realm.IntrinsicId.Float64Array, [ArrFrom(env, [word.Box(-2.5), word.Box(7.25)][..])][..]))
    old_ta0 := word.RefIndex(t.Load(&*env.vs, 0))
    opts := Obj(env)
    _ = SetProp(env, opts, "maxByteLength", word.BoxInt32(32))
    rab := NewAb(env, [word.BoxInt32(8), opts][..])
    t.Store(mut *env.vs, 1, rab)
    t.Store(mut *env.vs, 2, NewTa(env, realm.IntrinsicId.Int32Array, [t.Load(&*env.vs, 1)][..]))
    _ = CallTa(env, "set", t.Load(&*env.vs, 2), [ArrFrom(env, [word.BoxInt32(111), word.BoxInt32(222)][..])][..])
    t.Store(mut *env.vs, 3, CallTa(env, "values", t.Load(&*env.vs, 2), NoArgs[..]))
    // Advance iterator once before GC.
    ck.That(Prop(env, CallMethodNext(env, t.Load(&*env.vs, 3)), "value") == word.BoxInt32(111))

    // Callback-driven nursery collection mid `map` + explicit rounds with heap walk.
    cb_gc := Callback(env, 6)
    _ = SetProp(env, cb_gc, "do_gc", word.True)
    t.Store(mut *env.vs, 4, CallTa(env, "map", t.Load(&*env.vs, 2), [cb_gc][..]))
    ck.That(GetAt(env, t.Load(&*env.vs, 4), 1) == word.BoxInt32(222))

    for _ in 0..2 {
        env.s.agent_cx.collect_due = 1
        runtime.Safepoint(env)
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
        ck.That(heap_rep.Ok())
        ck.That(rem_rep.Ok())
    }
    ck.That(word.RefIndex(t.Load(&*env.vs, 0)) != old_ta0)
    ck.That(GetAt(env, t.Load(&*env.vs, 0), 0) == word.Box(-2.5) && GetAt(env, t.Load(&*env.vs, 0), 1) == word.Box(7.25))
    // Active ArrayIterator survived GC and yields 222 then done!
    ck.That(Prop(env, CallMethodNext(env, t.Load(&*env.vs, 3)), "value") == word.BoxInt32(222))
    ck.That(Prop(env, CallMethodNext(env, t.Load(&*env.vs, 3)), "done") == word.True)
    // Resize promoted rab and verify heap walk + CheckRemembered again.
    _ = CallAb(env, "resize", t.Load(&*env.vs, 1), [word.BoxInt32(16)][..])
    ck.That(CallTa(env, "get length", t.Load(&*env.vs, 2), NoArgs[..]) == word.BoxInt32(4))
    env.s.agent_cx.collect_due = 1
    runtime.Safepoint(env)
    v2 := walk.HeapView(c: env.s.c, bt: &*env.s.bt, shapes: env.ss.Table(), types: env.types, open_top: env.s.nursery.OpenTop(&*env.s.agent_cx), open_block: env.s.nursery.OpenBlock())
    hooks2 := cx.NoVerifyHooks
    hr2 := walk.Walk(a, &v2, &hooks2) else {
        ck.That(false)
        return
    }
    rr2 := verify.CheckRemembered(a, env.s.c, &*env.s.bt, halo.Layouts(shapes: env.ss.Table(), types: env.types), &*env.s.bctx) else {
        ck.That(false)
        return
    }
    ck.That(hr2.Ok())
    ck.That(rr2.Ok())

    // Part 3: TERM polling on 10,000-element TypedArray operations.
    big := NewTa(env, realm.IntrinsicId.Int32Array, [word.BoxInt32(10000)][..])
    big2 := NewTa(env, realm.IntrinsicId.Int32Array, [word.BoxInt32(10000)][..])
    runtime.RaiseTermForTest(&*env)
    ck.That(CallTa(env, "fill", big, [word.BoxInt32(7)][..]) == word.Term)
    runtime.RaiseTermForTest(&*env)
    ck.That(CallTa(env, "reverse", big, NoArgs[..]) == word.Term)
    runtime.RaiseTermForTest(&*env)
    ck.That(CallTa(env, "copyWithin", big, [word.BoxInt32(1), word.BoxInt32(0), word.BoxInt32(9000)][..]) == word.Term)
    runtime.RaiseTermForTest(&*env)
    ck.That(CallTa(env, "set", big2, [big][..]) == word.Term)
    runtime.RaiseTermForTest(&*env)
    ck.That(CallTa(env, "slice", big, NoArgs[..]) == word.Term)
    runtime.RaiseTermForTest(&*env)
    ck.That(CallTa(env, "indexOf", big, [word.BoxInt32(99)][..]) == word.Term)
    runtime.RaiseTermForTest(&*env)
    ck.That(CallTa(env, "includes", big, [word.BoxInt32(99)][..]) == word.Term)
    runtime.RaiseTermForTest(&*env)
    ck.That(CallTa(env, "sort", big, NoArgs[..]) == word.Term)
    runtime.RaiseTermForTest(&*env)
    ck.That(CallTa(env, "join", big, NoArgs[..]) == word.Term)
}

test "TypedArray GC & BI3: RewriteRoots, Halo nursery evacuation + HV1 walk + CheckRemembered, and TERM poll" (sys: &System) {
    Assert(try WithEnv(sys, BodyGcAndTerm))
}

NewSab(env: mut runtime.Env, args: []word.Value): word.Value {
    ctor := env.realm.GetIntrinsic(realm.IntrinsicId.SharedArrayBuffer)
    return runtime.Construct(env, ctor, args, ctor)
}

CallSab(env: mut runtime.Env, name: str, this: word.Value, args: []word.Value): word.Value {
    return runtime.Call(env, BufMethod(env, "SharedArrayBuffer", name), this, args)
}

BodySharedTypedArray(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = a
    _ = sys
    t := runtime.ReserveTop(env, 5) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)

    // 1. Construct Int32Array & Uint8Array over SharedArrayBuffer, verify shared_mem fill/copyWithin/reverse/slice/set/sort/toReversed/with.
    sab := NewSab(env, [word.BoxInt32(32)][..])
    t.Store(mut *env.vs, 0, sab)
    ta := NewTa(env, realm.IntrinsicId.Int32Array, [t.Load(&*env.vs, 0)][..])
    t.Store(mut *env.vs, 1, ta)
    ck.That(CallTa(env, "get buffer", t.Load(&*env.vs, 1), NoArgs[..]) == t.Load(&*env.vs, 0))
    ck.That(CallTa(env, "get length", t.Load(&*env.vs, 1), NoArgs[..]) == word.BoxInt32(8))

    _ = CallTa(env, "fill", t.Load(&*env.vs, 1), [word.BoxInt32(11), word.BoxInt32(0), word.BoxInt32(4)][..])
    _ = CallTa(env, "fill", t.Load(&*env.vs, 1), [word.BoxInt32(22), word.BoxInt32(4), word.BoxInt32(8)][..])
    // Copy overlapping range [0..4) -> [2..6).
    _ = CallTa(env, "copyWithin", t.Load(&*env.vs, 1), [word.BoxInt32(2), word.BoxInt32(0), word.BoxInt32(4)][..])
    ck.That(GetAt(env, t.Load(&*env.vs, 1), 2) == word.BoxInt32(11) && GetAt(env, t.Load(&*env.vs, 1), 5) == word.BoxInt32(11) && GetAt(env, t.Load(&*env.vs, 1), 6) == word.BoxInt32(22))
    _ = CallTa(env, "reverse", t.Load(&*env.vs, 1), NoArgs[..])
    ck.That(GetAt(env, t.Load(&*env.vs, 1), 0) == word.BoxInt32(22) && GetAt(env, t.Load(&*env.vs, 1), 7) == word.BoxInt32(11))

    // Same-type CopyTypedElements (shared -> unshared via constructor, slice, with, set) and cross-type conversion.
    clone_ta := NewTa(env, realm.IntrinsicId.Int32Array, [t.Load(&*env.vs, 1)][..])
    t.Store(mut *env.vs, 2, clone_ta)
    ck.That(GetAt(env, t.Load(&*env.vs, 2), 0) == word.BoxInt32(22) && GetAt(env, t.Load(&*env.vs, 2), 7) == word.BoxInt32(11))
    with_ta := CallTa(env, "with", t.Load(&*env.vs, 1), [word.BoxInt32(1), word.BoxInt32(99)][..])
    t.Store(mut *env.vs, 2, with_ta)
    ck.That(GetAt(env, t.Load(&*env.vs, 2), 1) == word.BoxInt32(99) && GetAt(env, t.Load(&*env.vs, 2), 0) == word.BoxInt32(22))
    f64a := NewTa(env, realm.IntrinsicId.Float64Array, [word.BoxInt32(3)][..])
    t.Store(mut *env.vs, 2, f64a)
    _ = CallTa(env, "set", t.Load(&*env.vs, 2), [CallTa(env, "slice", t.Load(&*env.vs, 1), [word.BoxInt32(0), word.BoxInt32(3)][..])][..])
    ck.That(GetAt(env, t.Load(&*env.vs, 2), 0) == word.Box(22.0))

    // 2. Growable SharedArrayBuffer with AUTO length-tracking Int32Array view.
    opts := Obj(env)
    t.Store(mut *env.vs, 3, opts)
    _ = SetProp(env, t.Load(&*env.vs, 3), "maxByteLength", word.BoxInt32(64))
    gsab := NewSab(env, [word.BoxInt32(8), t.Load(&*env.vs, 3)][..])
    t.Store(mut *env.vs, 3, gsab)
    gta := NewTa(env, realm.IntrinsicId.Int32Array, [t.Load(&*env.vs, 3)][..])
    t.Store(mut *env.vs, 4, gta)
    ck.That(CallTa(env, "get length", t.Load(&*env.vs, 4), NoArgs[..]) == word.BoxInt32(2))
    ck.That(CallSab(env, "grow", t.Load(&*env.vs, 3), [word.BoxInt32(24)][..]) == word.Undefined)
    ck.That(CallTa(env, "get length", t.Load(&*env.vs, 4), NoArgs[..]) == word.BoxInt32(6))
    ck.That(CallTa(env, "get byteLength", t.Load(&*env.vs, 4), NoArgs[..]) == word.BoxInt32(24))

    // 3. Large (> 4,096 elements) overlapping shared copyWithin + TERM polling.
    big_sab := NewSab(env, [word.BoxInt32(40000)][..])
    t.Store(mut *env.vs, 0, big_sab)
    big_ta := NewTa(env, realm.IntrinsicId.Int32Array, [t.Load(&*env.vs, 0)][..])
    t.Store(mut *env.vs, 1, big_ta)
    big_w := MakeTypedArrayWithBufferWitnessRecord(&*env, word.RefIndex(t.Load(&*env.vs, 1)), TypedArrayKind.Int32)
    big_sr := OpenStoreRef(&*env, big_w.buf_idx) else {
        ck.That(false)
        return
    }
    var idx: u64 = 0
    for idx < 9000 {
        ck.That(StoreWriteU32(&*env, &big_sr, idx << 2, Trunc[u32](idx +% 100)))
        idx = idx +% 1
    }
    ck.That(CallTa(env, "copyWithin", t.Load(&*env.vs, 1), [word.BoxInt32(2), word.BoxInt32(0), word.BoxInt32(9000)][..]) == t.Load(&*env.vs, 1))
    for k in [u64(0), u64(4095), u64(4096), u64(8191), u64(8999)] {
        ck.That(GetAt(env, t.Load(&*env.vs, 1), k +% 2) == word.BoxInt32(Trunc[i32](k +% 100)))
    }
    runtime.RaiseTermForTest(&*env)
    ck.That(CallTa(env, "fill", t.Load(&*env.vs, 1), [word.BoxInt32(7)][..]) == word.Term)
    runtime.RaiseTermForTest(&*env)
    ck.That(CallTa(env, "copyWithin", t.Load(&*env.vs, 1), [word.BoxInt32(1), word.BoxInt32(0), word.BoxInt32(9000)][..]) == word.Term)
    ck.That(true)
}

test "L6-04 TypedArray over SharedArrayBuffer: shared_mem bulk ops, growable AUTO view, and BI3 poll" (sys: &System) {
    Assert(try WithEnv(sys, BodySharedTypedArray))
}
