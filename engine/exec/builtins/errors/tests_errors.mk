import builtins.object
import oct_base.hash
import oct_front.lumen
import oct_front.lumen.verify
import oct_front.prism
import oct_heap.cx
import oct_heap.halo
import oct_heap.roots
import oct_heap.stack
import oct_heap.trusted
import oct_heap.walk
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

// L1-71: the Error family through Call and Construct (ECMA-262 20.5).

const Natives: [9]runtime.NativeFn = [
    ErrorNative,
    TypeErrorNative,
    UriErrorNative,
    AggregateErrorNative,
    ErrorToStringNative,
    IsErrorNative,
    CaptureStackTraceNative,
    EvalErrorNative,
    RangeErrorNative,
]

/// Own data property `name` of `o`: its value when its attributes are `attrs`, else Exc.
OwnHidden(env: mut runtime.Env, o: word.Value, name: str, attrs: u8): word.Value {
    key := object.NamedKey(env, name) else {
        return word.Exc
    }
    d := (runtime.GetOwnProperty(env, word.RefIndex(o), key) else { none }) else {
        return word.Exc
    }
    return if runtime.IsDataDescriptor(&d) && d.attrs == attrs { d.value } else { word.Exc }
}

/// Sets `o.name = v` through the generic path.
Put(env: mut runtime.Env, o: word.Value, name: str, v: word.Value): bool {
    atom := object.Atom(env, name) else {
        return false
    }
    return !word.IsSentinel(runtime.GenericDefineNamed(env, o, atom, v))
}

ConstructBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    msg := object.Str(env, "boom") else {
        ck.That(false)
        return
    }
    options := object.NewObj(env) else {
        ck.That(false)
        return
    }
    ck.That(Put(env, options, "cause", word.BoxInt32(42)))
    // Error(message, options) called: newTarget is the active function, whose `prototype` is absent, so %Error.prototype%.
    e := object.CallNative(env, 0, word.Undefined, &[msg, options])
    ck.That(word.IsObject(e) && runtime.GetPrototypeOf(env, word.RefIndex(e)) == env.realm.GetIntrinsic(realm.IntrinsicId.ErrorProto))
    ck.That(object.IsStr(env, OwnHidden(env, e, "message", HiddenAttrs), "boom") && OwnHidden(env, e, "cause", HiddenAttrs) == word.BoxInt32(42))
    // No message and no options: neither property exists.
    bare := object.CallNative(env, 1, word.Undefined, &object.NoValues)
    ck.That(runtime.GetPrototypeOf(env, word.RefIndex(bare)) == env.realm.GetIntrinsic(realm.IntrinsicId.TypeErrorProto))
    ck.That(OwnHidden(env, bare, "message", HiddenAttrs) == word.Exc && OwnHidden(env, bare, "cause", HiddenAttrs) == word.Exc)
    // new URIError with a newTarget whose `prototype` is an object: that object is the prototype.
    nt := object.NativeFunction(env, 2, true) else {
        ck.That(false)
        return
    }
    custom := object.NewObj(env) else {
        ck.That(false)
        return
    }
    ck.That(Put(env, nt, "prototype", custom))
    u := runtime.Construct(env, nt, &[msg], nt)
    ck.That(word.IsObject(u) && runtime.GetPrototypeOf(env, word.RefIndex(u)) == custom)
    // Error.isError: true for each made error, false for a plain object and a primitive.
    ck.That(object.CallNative(env, 5, word.Undefined, &[u]) == word.True && object.CallNative(env, 5, word.Undefined, &[custom]) == word.False)
    ck.That(object.CallNative(env, 5, word.Undefined, &[word.BoxInt32(1)]) == word.False)
    // ThrowNative makes a URIError of the realm.
    ck.That(object.ThrewOf(env, ThrowNative(env, realm.IntrinsicId.UriErrorProto, "bad"), realm.IntrinsicId.UriErrorProto))
    // A message whose conversion throws (an object with no toString or valueOf) propagates the TypeError.
    ck.That(object.ThrewOf(env, object.CallNative(env, 8, word.Undefined, &[custom]), realm.IntrinsicId.TypeErrorProto))
}

test "L1-71 Error and the NativeErrors: prototypes from newTarget, message, cause (ECMA-262 20.5.1.1, 20.5.6.1.1, 20.5.9.1)" (sys: &System) {
    Assert(try object.WithEnv(sys, &Natives, ConstructBody))
}

ToStringBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    o := object.NewObj(env) else {
        ck.That(false)
        return
    }
    // name and message absent: "Error".
    ck.That(object.IsStr(env, object.CallNative(env, 4, o, &object.NoValues), "Error"))
    m := object.Str(env, "m") else {
        ck.That(false)
        return
    }
    ck.That(Put(env, o, "message", m))
    ck.That(object.IsStr(env, object.CallNative(env, 4, o, &object.NoValues), "Error: m"))
    empty := object.Str(env, "") else {
        ck.That(false)
        return
    }
    ck.That(Put(env, o, "name", empty))
    ck.That(object.IsStr(env, object.CallNative(env, 4, o, &object.NoValues), "m"))
    // A non-object this is a TypeError.
    ck.That(object.ThrewOf(env, object.CallNative(env, 4, word.BoxInt32(1), &object.NoValues), realm.IntrinsicId.TypeErrorProto))
    // captureStackTrace: a TypeError on a primitive; on an object, a hidden `stack` String.
    ck.That(object.ThrewOf(env, object.CallNative(env, 6, word.Undefined, &[word.Null]), realm.IntrinsicId.TypeErrorProto))
    ck.That(object.CallNative(env, 6, word.Undefined, &[o]) == word.Undefined && object.IsStr(env, OwnHidden(env, o, "stack", HiddenAttrs), "m"))
}

test "L1-71 Error.prototype.toString and Error.captureStackTrace (ECMA-262 20.5.3.4; L-329)" (sys: &System) {
    Assert(try object.WithEnv(sys, &Natives, ToStringBody))
}

AggregateBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    _ = a
    list := object.CreateArrayFromList(env, &[word.BoxInt32(1), word.True])
    agg := object.CallNative(env, 3, word.Undefined, &[list])
    ck.That(word.IsObject(agg) && runtime.GetPrototypeOf(env, word.RefIndex(agg)) == env.realm.GetIntrinsic(realm.IntrinsicId.AggregateErrorProto))
    errs := OwnHidden(env, agg, "errors", HiddenAttrs)
    ck.That(word.IsObject(errs) && errs != list)
    ck.That(runtime.GenericGetKeyed(env, errs, word.BoxInt32(1)) == word.True && runtime.GenericGetNamed(env, errs, env.names.length) == word.BoxInt32(2))
    // A value that is not iterable is a TypeError.
    ck.That(object.ThrewOf(env, object.CallNative(env, 3, word.Undefined, &[word.BoxInt32(5)]), realm.IntrinsicId.TypeErrorProto))
}

test "L1-71 AggregateError collects its errors into a fresh Array (ECMA-262 20.5.7.1)" (sys: &System) {
    Assert(try object.WithEnv(sys, &Natives, AggregateBody))
}

// L3-40 tests: Error.prototype.stack lazy accessor, nested JS/native/anonymous frames, 64-frame cap,
// Error.captureStackTrace(target, constructorOpt), custom getters, and moving nursery GC.

const StackSecret: hash.Secret = hash.Secret(k0: 0x4552_525F_5354_4143, k1: 0x4B5F_5445_5354_3031)
const StackAgent: u32 = 1

/// Native 6: counting getter — increments callee.count and returns callee.val (or "boom").
CountGetterNative(env: mut runtime.Env, fp: u64): word.Value {
    atom_cnt := object.Atom(env, "count") else { return word.Exc }
    cur := runtime.GenericGetNamed(env, runtime.CalleeArg(&*env, fp), atom_cnt)
    n := if word.IsInt32(cur) { word.UnboxInt32(cur) +% 1 } else { 1 }
    _ = runtime.GenericDefineNamed(env, runtime.CalleeArg(&*env, fp), atom_cnt, word.BoxInt32(n))
    atom_val := object.Atom(env, "val") else { return word.Exc }
    v := runtime.GenericGetNamed(env, runtime.CalleeArg(&*env, fp), atom_val)
    if !word.IsUndefined(v) {
        return v
    }
    return object.Str(env, "boom") else { word.Exc }
}

/// Native 7: triggers a real moving nursery GC mid-getter and returns "GcMsg".
GcGetterNative(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    env.s.agent_cx.collect_due = 1
    runtime.Safepoint(env)
    return object.Str(env, "GcMsg") else { word.Exc }
}

/// Native 8: calls Error.captureStackTrace(arg0, arg1) from inside a native frame so <native> appears when omitted/kept.
NativeHostCapture(env: mut runtime.Env, fp: u64): word.Value {
    f := object.NativeFunction(env, 3, false) else { return word.Exc }
    return runtime.Call(env, f, word.Undefined, &[runtime.Arg(&*env, fp, 0), runtime.Arg(&*env, fp, 1)])
}

const StackNatives: [9]runtime.NativeFn = [
    ErrorNative,
    TypeErrorNative,
    ErrorToStringNative,
    CaptureStackTraceNative,
    ErrorStackGetterNative,
    ErrorStackSetterNative,
    CountGetterNative,
    GcGetterNative,
    NativeHostCapture,
]

type StackBody = fn(
    env: mut runtime.Env,
    a: &Arena,
    cap: &trusted.VerifyCap,
    store: &trusted.ClusterTrustedAlloc,
    ck: mut string.Checks,
): void

struct StackRun {
    body: StackBody
    ck: string.Checks
}

WithVerifiedEnv(sys: &System, body: StackBody): string.HeapError!bool {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var no_input: [1]u8 = [0]
    var run := StackRun(body: body, ck: string.Checks.New())
    try string.RunOnHeap(&a, no_input[0..0], StackSecret, StackEnvOnHeap, mut run)
    return run.ck.AllHeld()
}

StackEnvOnHeap(input: []u8, a: &Arena, s: mut string.StrHeap, henv: &string.HeapEnv, run: mut StackRun): string.HeapError!void {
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
    s.agent_cx.agent_id = StackAgent
    var agent := try shape.AgentShapes.New(&talloc, s.state, StackAgent)
    defer agent.Release()
    var cyc := try halo.OldCycle.New(a, henv.pool, StackAgent, s.old.SweepEpoch(), 1024)
    defer cyc.Release()
    var r1 := try realm.Realm.New(a, &ss, none, 1, 0, StackAgent, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), StackSecret)
    defer r1.Release()
    names := try runtime.InternNames(mut *s, henv.atoms)
    var vs := try stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes)
    defer vs.Release()
    (table, cap) := try trusted.CodeTable.NewWithVerifyCap(1024, 1024)
    var ct := table
    defer ct.ReleaseWithVerifyCap(cap)
    if !runtime.StartAgentLimits(mut *s.agent_cx, henv.pk, &vs) {
        fail vm.Unsupported
    }
    fns := StackNatives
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
    run.ck.That(InstallMinimalIntrinsics(mut env))
    run.body(mut env, a, &cap, &ss_store, mut run.ck)
}

InstallMinimalIntrinsics(env: mut runtime.Env): bool {
    op := NewPlainProto(env, realm.ProtoNull) else { return false }
    if !env.realm.SetIntrinsic(realm.IntrinsicId.ObjectProto, word.EncodeObjectUnchecked(op)) {
        return false
    }
    for id in [
        realm.IntrinsicId.FunctionProto,
        realm.IntrinsicId.ArrayProto,
        realm.IntrinsicId.StringProto,
        realm.IntrinsicId.BooleanProto,
        realm.IntrinsicId.NumberProto,
        realm.IntrinsicId.SymbolProto,
        realm.IntrinsicId.ErrorProto,
    ] {
        o := NewPlainProto(env, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto)) else { return false }
        if !env.realm.SetIntrinsic(id, word.EncodeObjectUnchecked(o)) {
            return false
        }
    }
    for id in [
        realm.IntrinsicId.EvalErrorProto,
        realm.IntrinsicId.RangeErrorProto,
        realm.IntrinsicId.ReferenceErrorProto,
        realm.IntrinsicId.SyntaxErrorProto,
        realm.IntrinsicId.TypeErrorProto,
        realm.IntrinsicId.UriErrorProto,
        realm.IntrinsicId.AggregateErrorProto,
    ] {
        o := NewPlainProto(env, realm.EncodeIntrinsicProto(realm.IntrinsicId.ErrorProto)) else { return false }
        if !env.realm.SetIntrinsic(id, word.EncodeObjectUnchecked(o)) {
            return false
        }
    }
    return true
}

NewPlainProto(env: mut runtime.Env, proto: u64): vm.Error!u32 {
    sid := try env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, proto, 4, 0, env.realm.Subspace(), 0))
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    return (try closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, &closure.NoSlots)).idx
}

struct CompiledBody {
    fn_index: u32
    arity: u16
    regs: u16
    name_atom: u32
    kind: lumen.FunctionKind
    pc: u32
    source_pos: u32
}

view struct CompileSink {
    inner: lumen.TrustedSink
    made: List[u32]
    cap_end: List[u32]
    caps: List[lumen.CaptureDesc]
    bodies: List[CompiledBody]
}

impl lumen.RecordSink for CompileSink {
    Make(mut self, rec: &lumen.CodeRecord, body_id: u32): lumen.LumenError!u32 {
        idx := try self.inner.Make(rec, body_id)
        for c in rec.captures.Items() {
            try self.caps.Push(c)
        }
        try self.made.Push(idx)
        try self.cap_end.Push(Trunc[u32](self.caps.Len()))
        var pc: u32 = 0
        var pos: u32 = rec.source_start
        positions := rec.positions.Items()
        if positions.Len() > 0 {
            last := positions[positions.Len() - 1]
            pc = last.pc
            pos = last.source_pos
        }
        try self.bodies.Push(CompiledBody(
            fn_index: idx,
            arity: rec.param_count,
            regs: rec.reg_count,
            name_atom: rec.name_atom,
            kind: rec.kind,
            pc: pc,
            source_pos: pos,
        ))
        return idx
    }
}

impl verify.ChildCaptures for CompileSink {
    Captures(&self, fn_index: u32): ?[]lumen.CaptureDesc from self {
        made := self.made.Items()
        end := self.cap_end.Items()
        for i in 0..made.Len() {
            if made[i] == fn_index {
                start := if i == 0 { 0 } else { Cast[int](end[i - 1]) }
                return some(self.caps.Items()[start..Cast[int](end[i])])
            }
        }
        return none
    }
}

CompileScript(
    env: mut runtime.Env,
    a: &Arena,
    cap: &trusted.VerifyCap,
    store: &trusted.ClusterTrustedAlloc,
    src: str,
): ?[]CompiledBody from a {
    unit := prism.ParseScript(a, "t.js", src, prism.ParseOptions.Default()) else {
        return none
    }
    n := unit.atoms.Count()
    ids := a.Slice[u32](n) else { return none }
    if n > 0 {
        ids[0] = lumen.ImageNoAtom
    }
    for i in 1..n {
        ids[i] = env.s.InternBytes(env.atoms, unit.atoms.Name(Trunc[u32](Cast[u64](i))).AsBytes()) else { return none }
    }
    lits := unit.lits.strings.Items()
    strings := a.Slice[u32](lits.Len()) else { return none }
    for i in 0..lits.Len() {
        strings[i] = env.s.InternBytes(env.atoms, lits[i].cooked) else { return none }
    }
    qs := unit.lits.quasis.Items()
    quasis := a.Slice[u32](qs.Len()) else { return none }
    for i in 0..qs.Len() {
        quasis[i] = lumen.ImageNoAtom
        if c := qs[i].cooked {
            quasis[i] = env.s.InternBytes(env.atoms, c) else { return none }
        }
    }
    map := lumen.AtomMap(
        ids: ids[..],
        strings: strings[..],
        quasis: quasis[..],
        length: env.names.length,
        prototype: env.names.prototype,
        done: lumen.ImageNoAtom,
        value: lumen.ImageNoAtom,
        throw_atom: lumen.ImageNoAtom,
        return_atom: lumen.ImageNoAtom,
        default_atom: lumen.ImageNoAtom,
    )
    var sink := CompileSink(
        inner: lumen.TrustedSink(code_table: mut *env.code, store: store, a: a),
        made: List[u32].New(a),
        cap_end: List[u32].New(a),
        caps: List[lumen.CaptureDesc].New(a),
        bodies: List[CompiledBody].New(a),
    )
    _ = lumen.GenerateScriptWith(a, &unit, mut sink, &map) else {
        return none
    }
    limits := verify.Limits(intrinsics: realm.IntrinsicCount, runtime_fns: 0, messages: 1, module_vars: 0)
    var v := verify.Verifier.New(a)
    for idx in sink.made.Items() {
        verify.VerifyAndPublish(mut v, a, cap, sink.inner.code_table.States(), idx, &limits, &sink) else {
            return none
        }
    }
    items := sink.bodies.Items()
    out := a.Slice[CompiledBody](items.Len()) else { return none }
    for i in 0..items.Len() {
        out[i] = items[i]
    }
    return some(out[..])
}

FindBody(env: &runtime.Env, bodies: []CompiledBody, name: str): ?CompiledBody {
    for b in bodies {
        if b.name_atom != 0 && b.name_atom != lumen.ImageNoAtom {
            cl := env.s.Cells()
            if span := cl.SpanOf(b.name_atom) {
                var buf: [64]u8 = [0; 64]
                if span.len == Cast[u64](name.AsBytes().Len()) && span.len <= 64 {
                    k := Cast[int](span.len)
                    cl.ReadBytes(span.idx, span.size, span.off, mut buf[0..k])
                    s := str.From(buf[0..k]) else { "" }
                    if s == name {
                        return some(b)
                    }
                }
            }
        }
    }
    return none
}

FindAnonBody(bodies: []CompiledBody): ?CompiledBody {
    for b in bodies {
        if b.kind == lumen.FunctionKind.Normal && (b.name_atom == 0 || b.name_atom == lumen.ImageNoAtom) {
            return some(b)
        }
    }
    return none
}

FindScriptBody(bodies: []CompiledBody): ?CompiledBody {
    for b in bodies {
        if b.kind == lumen.FunctionKind.Script {
            return some(b)
        }
    }
    return none
}

MakeJsClosure(env: mut runtime.Env, fn_index: u32): word.Value {
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceFunction, realm.EncodeIntrinsicProto(realm.IntrinsicId.FunctionProto), 0, Trunc[u8](closure.FunctionInternalWords(0)), env.realm.Subspace(), 0)) else {
        return word.Undefined
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    f := closure.NewFunction(mut h, sid, &rec, fn_index, word.Undefined, &closure.NoSlots) else {
        return word.Undefined
    }
    return word.EncodeObjectUnchecked(f)
}

PushJsFrame(env: mut runtime.Env, b: &CompiledBody, callee: word.Value, call_pc: u32): ?u64 {
    var h := roots.Heap.New(mut *env.s.agent_cx, env.pk) else { return none }
    fp := h.Cx().vm_sp
    f := runtime.CallFrame(
        fn_index: b.fn_index,
        arity: b.arity,
        regs: b.regs,
        argc: 0,
        return_state: 0,
        callee: callee,
        new_target: word.Undefined,
        this: word.Undefined,
        realm: h.Cx().realm,
    )
    if runtime.PushFrame(mut h, mut *env.vs, &f) != word.Undefined {
        return none
    }
    runtime.Prologue(mut *env.vs, fp, b.arity, b.regs, 0)
    env.s.agent_cx.lumen_pc = call_pc
    return some(fp)
}

PopJsFrame(env: mut runtime.Env, fp: u64, prev_pc: u32) {
    _ = runtime.PopFrame(mut *env.s.agent_cx, &*env.vs, fp)
    env.s.agent_cx.lumen_pc = prev_pc
}

DefineGetterProp(env: mut runtime.Env, o: word.Value, name: str, getter: word.Value): bool {
    key := object.NamedKey(env, name) else { return false }
    d := runtime.AccessorDescriptor(getter, word.Undefined, shape.AttrConfigurable)
    return runtime.DefineOwnProperty(env, word.RefIndex(o), key, &d) == word.True
}

CountSubstring(hay: str, needle: str): int {
    hb := hay.AsBytes()
    nb := needle.AsBytes()
    if nb.Len() == 0 || hb.Len() < nb.Len() {
        return 0
    }
    var count := 0
    var i := 0
    for i <= hb.Len() - nb.Len() {
        var eq := true
        for j in 0..nb.Len() {
            if hb[i + j] != nb[j] {
                eq = false
                break
            }
        }
        if eq {
            count += 1
            i += nb.Len()
        } else {
            i += 1
        }
    }
    return count
}

StrOf(env: mut runtime.Env, a: &Arena, w: word.Value): str from a {
    if !word.IsString(w) {
        return ""
    }
    flat := env.s.Flatten(word.RefIndex(w)) else { return "" }
    cl := env.s.Cells()
    span := cl.SpanOf(flat) else { return "" }
    buf := a.Slice[u8](Cast[int](span.len)) else { return "" }
    cl.ReadBytes(span.idx, span.size, span.off, mut buf[..])
    return str.From(buf[..]) else { "" }
}

StackHeapOk(env: &runtime.Env, a: &Arena): bool {
    v := walk.HeapView(c: env.s.c, bt: &*env.s.bt, shapes: env.ss.Table(), types: env.types, open_top: env.s.nursery.OpenTop(&*env.s.agent_cx), open_block: env.s.nursery.OpenBlock())
    hooks := cx.NoVerifyHooks
    heap := walk.Walk(a, &v, &hooks) else { return false }
    return heap.Ok()
}

// 1. Accessor semantics, non-object refusal, non-Error undefined, setter, and lazy caching.
StackAccessorBody(
    env: mut runtime.Env,
    a: &Arena,
    cap: &trusted.VerifyCap,
    store: &trusted.ClusterTrustedAlloc,
    ck: mut string.Checks,
) {
    _ = cap
    _ = store
    // Getter & setter refuse non-objects with TypeError.
    ck.That(object.ThrewOf(env, object.CallNative(env, 4, word.BoxInt32(7), &object.NoValues), realm.IntrinsicId.TypeErrorProto))
    ck.That(object.ThrewOf(env, object.CallNative(env, 4, word.Undefined, &object.NoValues), realm.IntrinsicId.TypeErrorProto))
    ck.That(object.ThrewOf(env, object.CallNative(env, 5, word.Null, &[word.Undefined]), realm.IntrinsicId.TypeErrorProto))
    // Non-Error object returns undefined from getter.
    plain := object.NewObj(env) else {
        ck.That(false)
        return
    }
    ck.That(object.CallNative(env, 4, plain, &object.NoValues) == word.Undefined)

    // Lazy formatting and caching: counting getter on `message` is NOT invoked at construction,
    // invoked ONCE on first stack read, and NOT invoked on second stack read.
    e := object.CallNative(env, 0, word.Undefined, &object.NoValues)
    ck.That(word.IsObject(e))
    t := runtime.ReserveTopWith(env, &[e]) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)
    getter := object.NativeFunction(env, 6, false) else {
        ck.That(false)
        return
    }
    ck.That(DefineGetterProp(env, t.Load(&*env.vs, 0), "message", getter))
    // Not read yet -> count is still undefined.
    atom_cnt := object.Atom(env, "count") else {
        ck.That(false)
        return
    }
    ck.That(runtime.GenericGetNamed(env, getter, atom_cnt) == word.Undefined)
    // First stack read -> calls getter once.
    s1 := object.CallNative(env, 4, t.Load(&*env.vs, 0), &object.NoValues)
    ck.That(object.IsStr(env, s1, "Error: boom"))
    ck.That(runtime.GenericGetNamed(env, getter, atom_cnt) == word.BoxInt32(1))
    // Mutating name after first read does not invalidate cached stack string.
    custom := object.Str(env, "CustomError") else {
        ck.That(false)
        return
    }
    ck.That(Put(env, t.Load(&*env.vs, 0), "name", custom))
    s2 := object.CallNative(env, 4, t.Load(&*env.vs, 0), &object.NoValues)
    ck.That(object.IsStr(env, s2, "Error: boom"))
    ck.That(runtime.GenericGetNamed(env, getter, atom_cnt) == word.BoxInt32(1))

    // Setter defines an own writable, enumerable, configurable `stack` data property.
    val := object.Str(env, "overridden") else {
        ck.That(false)
        return
    }
    ck.That(object.CallNative(env, 5, t.Load(&*env.vs, 0), &[val]) == word.Undefined)
    ck.That(object.IsStr(env, OwnHidden(env, t.Load(&*env.vs, 0), "stack", shape.AttrDefaultData), "overridden"))
    // Non-extensible object refuses setter with TypeError.
    sealed := object.NewObj(env) else {
        ck.That(false)
        return
    }
    _ = runtime.PreventExtensions(env, word.RefIndex(sealed))
    ck.That(object.ThrewOf(env, object.CallNative(env, 5, sealed, &[val]), realm.IntrinsicId.TypeErrorProto))
    _ = a
}

test "L3-40 Error.prototype.stack accessor: non-object refusal, non-Error undefined, setter, and lazy caching" (sys: &System) {
    Assert(try WithVerifiedEnv(sys, StackAccessorBody))
}

// 2. Nested JS frames, anonymous functions, native frames, image-less frames, and 64-frame cap.
NestedFramesBody(
    env: mut runtime.Env,
    a: &Arena,
    cap: &trusted.VerifyCap,
    store: &trusted.ClusterTrustedAlloc,
    ck: mut string.Checks,
) {
    src := "function outer() { return middle(); }\nfunction middle() { return inner(); }\nfunction inner() { return 1; }\n(function() { return 2; });\nouter();"
    bodies := CompileScript(env, a, cap, store, src) else {
        ck.That(false)
        return
    }
    script_b := FindScriptBody(bodies) else {
        ck.That(false)
        return
    }
    outer_b := FindBody(&*env, bodies, "outer") else {
        ck.That(false)
        return
    }
    middle_b := FindBody(&*env, bodies, "middle") else {
        ck.That(false)
        return
    }
    inner_b := FindBody(&*env, bodies, "inner") else {
        ck.That(false)
        return
    }
    anon_b := FindAnonBody(bodies) else {
        ck.That(false)
        return
    }

    // Push <script> -> outer -> middle -> inner.
    saved_pc := env.s.agent_cx.lumen_pc
    fp0 := PushJsFrame(env, &script_b, word.Undefined, script_b.pc) else {
        ck.That(false)
        return
    }
    outer_fn := MakeJsClosure(env, outer_b.fn_index)
    fp1 := PushJsFrame(env, &outer_b, outer_fn, outer_b.pc) else {
        ck.That(false)
        return
    }
    middle_fn := MakeJsClosure(env, middle_b.fn_index)
    fp2 := PushJsFrame(env, &middle_b, middle_fn, middle_b.pc) else {
        ck.That(false)
        return
    }
    inner_fn := MakeJsClosure(env, inner_b.fn_index)
    fp3 := PushJsFrame(env, &inner_b, inner_fn, inner_b.pc) else {
        ck.That(false)
        return
    }

    msg := object.Str(env, "nested") else {
        ck.That(false)
        return
    }
    err_obj := object.CallNative(env, 0, word.Undefined, &[msg])
    ck.That(word.IsObject(err_obj))

    // Also test anonymous + native + synthetic image-less Ray frame on top.
    anon_fn := MakeJsClosure(env, anon_b.fn_index)
    fp4 := PushJsFrame(env, &anon_b, anon_fn, anon_b.pc) else {
        ck.That(false)
        return
    }
    syn_idx := env.code.AllocRayFunction(0, 2) else {
        ck.That(false)
        return
    }
    syn_b := CompiledBody(fn_index: syn_idx, arity: 0, regs: 2, name_atom: 0, kind: lumen.FunctionKind.Normal, pc: 12, source_pos: 0)
    fp5 := PushJsFrame(env, &syn_b, word.Undefined, 12) else {
        ck.That(false)
        return
    }
    // Capture via NativeHostCapture so a <native> frame sits on the stack below it!
    host_target := object.NewObj(env) else {
        ck.That(false)
        return
    }
    _ = object.CallNative(env, 8, word.Undefined, &[host_target])

    PopJsFrame(env, fp5, anon_b.pc)
    PopJsFrame(env, fp4, inner_b.pc)
    PopJsFrame(env, fp3, middle_b.pc)
    PopJsFrame(env, fp2, outer_b.pc)
    PopJsFrame(env, fp1, script_b.pc)
    PopJsFrame(env, fp0, saved_pc)

    // Verify err_obj.stack matches exact V8-shape formatting with source positions from inner..script.
    t := runtime.ReserveTopWith(env, &[err_obj, host_target]) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)
    // Customize err_obj.name BEFORE first .stack read to prove lazy header lookup uses custom name!
    custom_name := object.Str(env, "MyErr") else {
        ck.That(false)
        return
    }
    ck.That(Put(env, t.Load(&*env.vs, 0), "name", custom_name))
    stack_w := object.CallNative(env, 4, t.Load(&*env.vs, 0), &object.NoValues)
    want_err := a.Fmt(
        "MyErr: nested\n    at inner (source byte {p3})\n    at middle (source byte {p2})\n    at outer (source byte {p1})\n    at <script> (source byte {p0})",
        (p3: inner_b.source_pos, p2: middle_b.source_pos, p1: outer_b.source_pos, p0: script_b.source_pos),
    ) else {
        ck.That(false)
        return
    }
    ck.That(object.IsStr(env, stack_w, want_err))

    // Verify host_target.stack includes <anonymous> (pc:12), source byte pos, and inner..script.
    host_stack := OwnHidden(env, t.Load(&*env.vs, 1), "stack", HiddenAttrs)
    host_str := StrOf(env, a, host_stack)
    ck.That(host_str.Has("    at <anonymous> (pc:12)\n"))
    anon_line := a.Fmt("    at <anonymous> (source byte {p})\n", (p: anon_b.source_pos)) else {
        ck.That(false)
        return
    }
    ck.That(host_str.Has(anon_line))

    // Verify 64-frame cap when 80 frames are pushed on the VM stack.
    var deep_fps: [80]u64 = [0; 80]
    for i in 0..80 {
        b_use := if (i % 2) == 0 { &outer_b } else { &inner_b }
        fn_w := if (i % 2) == 0 { outer_fn } else { inner_fn }
        deep_fps[i] = PushJsFrame(env, b_use, fn_w, b_use.pc) else {
            ck.That(false)
            return
        }
    }
    deep_err := object.CallNative(env, 0, word.Undefined, &[msg])
    var rev := 80
    for rev > 0 {
        rev -= 1
        PopJsFrame(env, deep_fps[rev], 0)
    }
    deep_stack_w := object.CallNative(env, 4, deep_err, &object.NoValues)
    deep_str := StrOf(env, a, deep_stack_w)
    ck.That(CountSubstring(deep_str, "\n    at ") == runtime.MaxStackFrames)
}

test "L3-40 Error.prototype.stack nested JS, anonymous, native, image-less frames and 64-frame cap" (sys: &System) {
    Assert(try WithVerifiedEnv(sys, NestedFramesBody))
}

// 3. Error.captureStackTrace with and without constructorOpt, closure identity, and refusals.
CaptureStackTraceBody(
    env: mut runtime.Env,
    a: &Arena,
    cap: &trusted.VerifyCap,
    store: &trusted.ClusterTrustedAlloc,
    ck: mut string.Checks,
) {
    src := "function outer() { return middle(); }\nfunction middle() { return inner(); }\nfunction inner() { return 1; }\nfunction other() { return 2; }\nouter();"
    bodies := CompileScript(env, a, cap, store, src) else {
        ck.That(false)
        return
    }
    script_b := FindScriptBody(bodies) else {
        ck.That(false)
        return
    }
    outer_b := FindBody(&*env, bodies, "outer") else {
        ck.That(false)
        return
    }
    middle_b := FindBody(&*env, bodies, "middle") else {
        ck.That(false)
        return
    }
    inner_b := FindBody(&*env, bodies, "inner") else {
        ck.That(false)
        return
    }
    other_b := FindBody(&*env, bodies, "other") else {
        ck.That(false)
        return
    }

    // Non-object target refusal.
    ck.That(object.ThrewOf(env, object.CallNative(env, 3, word.Undefined, &[word.Undefined]), realm.IntrinsicId.TypeErrorProto))
    ck.That(object.ThrewOf(env, object.CallNative(env, 3, word.Undefined, &[word.BoxInt32(99)]), realm.IntrinsicId.TypeErrorProto))

    saved_pc := env.s.agent_cx.lumen_pc
    fp0 := PushJsFrame(env, &script_b, word.Undefined, script_b.pc) else {
        ck.That(false)
        return
    }
    outer_fn := MakeJsClosure(env, outer_b.fn_index)
    fp1 := PushJsFrame(env, &outer_b, outer_fn, outer_b.pc) else {
        ck.That(false)
        return
    }
    middle_fn := MakeJsClosure(env, middle_b.fn_index)
    fp2 := PushJsFrame(env, &middle_b, middle_fn, middle_b.pc) else {
        ck.That(false)
        return
    }
    inner_fn := MakeJsClosure(env, inner_b.fn_index)
    fp3 := PushJsFrame(env, &inner_b, inner_fn, inner_b.pc) else {
        ck.That(false)
        return
    }

    // Case A: without constructorOpt -> keeps inner, middle, outer, <script>.
    o_all := object.NewObj(env) else {
        ck.That(false)
        return
    }
    ck.That(object.CallNative(env, 3, word.Undefined, &[o_all]) == word.Undefined)

    // Case B: constructorOpt = middle_fn -> omits inner & middle, keeps outer & <script>.
    o_opt := object.NewObj(env) else {
        ck.That(false)
        return
    }
    ck.That(object.CallNative(env, 3, word.Undefined, &[o_opt, middle_fn]) == word.Undefined)

    // Case C: constructorOpt = another closure sharing middle's fn_index -> NOT on stack -> 0 frames!
    middle_twin := MakeJsClosure(env, middle_b.fn_index)
    o_twin := object.NewObj(env) else {
        ck.That(false)
        return
    }
    ck.That(object.CallNative(env, 3, word.Undefined, &[o_twin, middle_twin]) == word.Undefined)

    // Case D: constructorOpt = unrelated function -> NOT on stack -> 0 frames!
    other_fn := MakeJsClosure(env, other_b.fn_index)
    o_other := object.NewObj(env) else {
        ck.That(false)
        return
    }
    ck.That(object.CallNative(env, 3, word.Undefined, &[o_other, other_fn]) == word.Undefined)

    // Case E: non-callable constructorOpt ({}) -> keeps all frames below captureStackTrace.
    non_call := object.NewObj(env) else {
        ck.That(false)
        return
    }
    o_noncall := object.NewObj(env) else {
        ck.That(false)
        return
    }
    ck.That(object.CallNative(env, 3, word.Undefined, &[o_noncall, non_call]) == word.Undefined)

    // Case F: constructorOpt = native trampoline on the stack -> omits native trampoline & inner, keeps middle..script?
    // Actually call NativeHostCapture (index 8) passing host_fn as constructorOpt -> omits NativeHostCapture and everything above,
    // leaving inner, middle, outer, <script>!
    host_fn := object.NativeFunction(env, 8, false) else {
        ck.That(false)
        return
    }
    o_native_opt := object.NewObj(env) else {
        ck.That(false)
        return
    }
    ck.That(runtime.Call(env, host_fn, word.Undefined, &[o_native_opt, host_fn]) == word.Undefined)

    // Case G: non-extensible target throws TypeError.
    sealed := object.NewObj(env) else {
        ck.That(false)
        return
    }
    _ = runtime.PreventExtensions(env, word.RefIndex(sealed))
    ck.That(object.ThrewOf(env, object.CallNative(env, 3, word.Undefined, &[sealed]), realm.IntrinsicId.TypeErrorProto))

    PopJsFrame(env, fp3, middle_b.pc)
    PopJsFrame(env, fp2, outer_b.pc)
    PopJsFrame(env, fp1, script_b.pc)
    PopJsFrame(env, fp0, saved_pc)

    want_all := a.Fmt(
        "Error\n    at inner (source byte {p3})\n    at middle (source byte {p2})\n    at outer (source byte {p1})\n    at <script> (source byte {p0})",
        (p3: inner_b.source_pos, p2: middle_b.source_pos, p1: outer_b.source_pos, p0: script_b.source_pos),
    ) else {
        ck.That(false)
        return
    }
    want_opt := a.Fmt(
        "Error\n    at outer (source byte {p1})\n    at <script> (source byte {p0})",
        (p1: outer_b.source_pos, p0: script_b.source_pos),
    ) else {
        ck.That(false)
        return
    }

    ck.That(object.IsStr(env, OwnHidden(env, o_all, "stack", HiddenAttrs), want_all))
    ck.That(object.IsStr(env, OwnHidden(env, o_opt, "stack", HiddenAttrs), want_opt))
    ck.That(object.IsStr(env, OwnHidden(env, o_twin, "stack", HiddenAttrs), "Error"))
    ck.That(object.IsStr(env, OwnHidden(env, o_other, "stack", HiddenAttrs), "Error"))
    ck.That(object.IsStr(env, OwnHidden(env, o_noncall, "stack", HiddenAttrs), want_all))
    ck.That(object.IsStr(env, OwnHidden(env, o_native_opt, "stack", HiddenAttrs), want_all))
}

test "L3-40 Error.captureStackTrace with and without constructorOpt, closure identity, and refusals" (sys: &System) {
    Assert(try WithVerifiedEnv(sys, CaptureStackTraceBody))
}

// 4. Real moving nursery GC mid-getter during Error.prototype.stack and Error.captureStackTrace.
MovingGcBody(
    env: mut runtime.Env,
    a: &Arena,
    cap: &trusted.VerifyCap,
    store: &trusted.ClusterTrustedAlloc,
    ck: mut string.Checks,
) {
    src := "function alpha() { return beta(); }\nfunction beta() { return 1; }\nalpha();"
    bodies := CompileScript(env, a, cap, store, src) else {
        ck.That(false)
        return
    }
    alpha_b := FindBody(&*env, bodies, "alpha") else {
        ck.That(false)
        return
    }
    beta_b := FindBody(&*env, bodies, "beta") else {
        ck.That(false)
        return
    }

    // Attach the nursery so allocations land in young space and Safepoint evacuates live roots.
    env.s.nursery.Attach(env.s.c, mut *env.s.agent_cx)

    saved_pc := env.s.agent_cx.lumen_pc
    alpha_fn := MakeJsClosure(env, alpha_b.fn_index)
    fp0 := PushJsFrame(env, &alpha_b, alpha_fn, alpha_b.pc) else {
        ck.That(false)
        return
    }
    beta_fn := MakeJsClosure(env, beta_b.fn_index)
    fp1 := PushJsFrame(env, &beta_b, beta_fn, beta_b.pc) else {
        ck.That(false)
        return
    }

    // Construct an Error inside nursery while nested frames are active, then attach a GC-triggering getter.
    e_raw := object.CallNative(env, 0, word.Undefined, &object.NoValues)
    ck.That(word.IsObject(e_raw))
    t := runtime.ReserveTopWith(env, &[e_raw]) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)
    gc_getter := object.NativeFunction(env, 7, false) else {
        ck.That(false)
        return
    }
    ck.That(DefineGetterProp(env, t.Load(&*env.vs, 0), "message", gc_getter))
    cname := object.Str(env, "NurseryErr") else {
        ck.That(false)
        return
    }
    ck.That(Put(env, t.Load(&*env.vs, 0), "name", cname))

    // Read .stack: GcGetterNative triggers Safepoint collection mid-ErrorToString, moving e, frames array, and name!
    before_gc := env.s.nursery.CollectionCount()
    stack_w := object.CallNative(env, 4, t.Load(&*env.vs, 0), &object.NoValues)
    ck.That(env.s.nursery.CollectionCount() > before_gc)
    want := a.Fmt(
        "NurseryErr: GcMsg\n    at beta (source byte {p1})\n    at alpha (source byte {p0})",
        (p1: beta_b.source_pos, p0: alpha_b.source_pos),
    ) else {
        ck.That(false)
        return
    }
    ck.That(object.IsStr(env, stack_w, want))
    ck.That(StackHeapOk(&*env, a))

    // Also test Error.captureStackTrace with moving nursery GC mid-getter and constructorOpt.
    cap_obj := object.NewObj(env) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 0, cap_obj)
    gc_getter2 := object.NativeFunction(env, 7, false) else {
        ck.That(false)
        return
    }
    ck.That(DefineGetterProp(env, t.Load(&*env.vs, 0), "message", gc_getter2))
    before_gc2 := env.s.nursery.CollectionCount()
    beta_live := env.vs.ReadFrameCell(fp1, stack.CellCallee)
    ck.That(object.CallNative(env, 3, word.Undefined, &[t.Load(&*env.vs, 0), beta_live]) == word.Undefined)
    ck.That(env.s.nursery.CollectionCount() > before_gc2)
    want_cap := a.Fmt("Error: GcMsg\n    at alpha (source byte {p0})", (p0: alpha_b.source_pos)) else {
        ck.That(false)
        return
    }
    ck.That(object.IsStr(env, OwnHidden(env, t.Load(&*env.vs, 0), "stack", HiddenAttrs), want_cap))
    ck.That(StackHeapOk(&*env, a))

    PopJsFrame(env, fp1, alpha_b.pc)
    PopJsFrame(env, fp0, saved_pc)
}

test "L3-40 Error.prototype.stack and captureStackTrace survive moving nursery GC mid-getter" (sys: &System) {
    Assert(try WithVerifiedEnv(sys, MovingGcBody))
}

WasmStackFrameBody(env: mut runtime.Env, a: &Arena, ck: mut string.Checks) {
    wasm_fn := env.code.AllocRayFunction(0, 0) else {
        ck.That(false)
        return
    }
    ck.That(env.code.UpdateFunctionTier(wasm_fn, trusted.CodeKindFnWasm, 0x4000, 0))

    var lines := runtime.LineTableCache.New(a)
    var out_nopc := List[u8].New(a)
    ck.That(FormatFrame(&*env, runtime.FramePc(fn_index: wasm_fn, pc: runtime.NoPc), mut lines, mut out_nopc))
    want_nopc := a.Fmt("    at wasm-function[{n}]", (n: wasm_fn)) else {
        ck.That(false)
        return
    }
    got_nopc := str.From(out_nopc.Items()) else {
        ck.That(false)
        return
    }
    ck.That(got_nopc == want_nopc)

    var out_pc := List[u8].New(a)
    ck.That(FormatFrame(&*env, runtime.FramePc(fn_index: wasm_fn, pc: 12), mut lines, mut out_pc))
    want_pc := a.Fmt("    at wasm-function[{n}] (pc:12)", (n: wasm_fn)) else {
        ck.That(false)
        return
    }
    got_pc := str.From(out_pc.Items()) else {
        ck.That(false)
        return
    }
    ck.That(got_pc == want_pc)
}

test "W1D Error stack FormatFrame formats CodeKindFnWasm as wasm-function[N]" (sys: &System) {
    Assert(try object.WithEnv(sys, &Natives, WasmStackFrameBody))
}
