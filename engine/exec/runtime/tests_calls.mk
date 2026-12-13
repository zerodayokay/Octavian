// Why: Call, Construct, Call0, bound chains, accessors, arguments objects, instanceof,
// and stack overflow checks must interoperate across native and Ray callees.
// What: unit tests exercising calls.mk, invoke.mk, functions.mk, arguments.mk, and
// instanceof.mk against a test native/Ray cluster.
// How: registers test native functions and a Lumen Ray function, then checks frame push/pop,
// bound chains of 100,000 steps, mapped parameter cells, and RangeError stack limits.

import oct_front.lumen
import oct_front.lumen.verify
import oct_front.spectrum.ops
import oct_heap.roots
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.closure
import oct_object.exotic
import oct_object.realm
import oct_object.shape
import oct_object.string

// Provide the same traced arguments as a bind frame for lower-level call tests.
NewBoundFunction(env: mut Env, target: word.Value, bound_this: word.Value, args: []word.Value): word.Value {
    t := ReserveTopWith2(env, &[target, bound_this, word.Undefined], args) else {
        return word.Exc
    }
    defer Release(env, t)
    return BindRooted(env, &t, t.fp, t.first +% 3, Trunc[u32](Cast[u64](args.Len())))
}

// The native functions of the runtime's test cluster (RegisterNatives in the fixture): function entry
// `env.natives.Index(i)` calls TestNatives[i].

/// Native 0: returns `this`.
NativeThis(env: mut Env, fp: u64): word.Value {
    return ThisArg(&*env, fp)
}

/// Native 1: returns its argument count.
NativeArgc(env: mut Env, fp: u64): word.Value {
    return word.BoxInt32(Cast[i32](ArgCount(&*env, fp)))
}

/// Native 2: returns its first argument (undefined when it has none).
NativeFirst(env: mut Env, fp: u64): word.Value {
    return Arg(&*env, fp, 0)
}

/// Native 3: throws a TypeError.
NativeThrow(env: mut Env, fp: u64): word.Value {
    _ = fp
    return ThrowIn(env, ErrorKind.TypeError, "test throw")
}

/// Native 4: returns its `new_target`.
NativeNewTarget(env: mut Env, fp: u64): word.Value {
    return NewTargetArg(&*env, fp)
}

/// Native 5: returns argument `ArgCount - 1` (the last), or undefined.
NativeLast(env: mut Env, fp: u64): word.Value {
    n := ArgCount(&*env, fp)
    return if n == 0 { word.Undefined } else { Arg(&*env, fp, n - 1) }
}

/// Native 6: returns an unmapped arguments object of its own frame.
NativeUnmapped(env: mut Env, fp: u64): word.Value {
    return CreateArgumentsObject(env, fp, false, &NoCells)
}

/// Native 7: returns a mapped arguments object of its own frame whose index 0 maps a fresh cell holding 77.
NativeMapped(env: mut Env, fp: u64): word.Value {
    var h := HeapOf(mut *env.s)
    c := closure.NewCell(mut h, word.BoxInt32(77)) else {
        return word.Exc
    }
    cells := [c]
    return CreateArgumentsObject(env, fp, true, &cells)
}

const NoCells: [0]u32 = []

/// Native 9: calls its own callee with no arguments, recursing in Mk until a limit throws.
NativeRecurse(env: mut Env, fp: u64): word.Value {
    return Call0(env, CalleeArg(&*env, fp), word.Undefined)
}

/// The test cluster's natives, in entry order.
const TestNatives: [17]NativeFn = [NativeThis, NativeArgc, NativeFirst, NativeThrow, NativeNewTarget, NativeLast, NativeUnmapped, NativeMapped, Native42, NativeRecurse, NativeTemps, NativeTooMany, NativeExhaust, NativeScope, NativeMove, PromiseInternalNative, RecordPromiseValue]

/// The function index of the fixture's Lumen function (PublishTestFn): the entry after the natives and the runtime
/// scope frame's entry (`RegisterNatives`).
const TestRayIndex: u32 = 18

/// A record that creates no nested function.
struct NoKids {
    unused: u8
}

impl verify.ChildCaptures for NoKids {
    Captures(&self, fn_index: u32): ?[]lumen.CaptureDesc from self {
        return none
    }
}

const Kids: NoKids = NoKids(unused: 0)
const Limits: verify.Limits = verify.Limits(intrinsics: 4, runtime_fns: 4, messages: 4, module_vars: 4)

/// Makes and verifies the fixture's Lumen function, two parameters and one register: `LdInt r3, 1; Return r3`. Its
/// body never runs (TestRay stands in for Ray); `Call` needs its verified record (LB7). None when any step fails.
PublishTestFn(ct: mut trusted.CodeTable, cap: &trusted.VerifyCap, cta: &trusted.ClusterTrustedAlloc, a: &Arena): ?u32 {
    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 2)
    cb.SetFlags(lumen.FlagStrict)
    cb.SetRegisters(1, 1)
    _ = cb.Emit(ops.Op.LdInt, &[lumen.OpReg(3), lumen.OpImm(1)]) else {
        return none
    }
    _ = cb.Emit(ops.Op.Return, &[lumen.OpReg(3)]) else {
        return none
    }
    rec := cb.Build() else {
        return none
    }
    idx := lumen.MakeFunction(ct, cta, a, &rec) else {
        return none
    }
    var v := verify.Verifier.New(a)
    verify.VerifyAndPublish(mut v, a, cap, ct.States(), idx, &Limits, &Kids) else {
        return none
    }
    return some(idx)
}

/// The test entry in the Ray slot: checks what `Call` hands Ray (pc 0, starting in the pushed frame, a Heap with
/// the code table, the frame at `lumen_fp` with its prologue run: args-only bit clear, A = 2 filled), pops the frame
/// as Run does, and returns the frame's first argument, or `this` when it has none; an internal error when a check
/// fails. It runs no frame loop.
TestRay(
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
    _ = ct
    _ = ih
    _ = exit
    ok := pc == 0 && start_fp == base && raise == word.Undefined && h.Code().IsSome() && h.Cx().lumen_fp == base && !stack.IsArgsOnlyCell(vs.ReadFrameCell(base, stack.CellCodeRecord))
    argc := vs.ReadFrameCell(base, stack.CellArgc)
    filled := argc >= 2 || vs.ReadFrameCell(base, stack.CellArgsBase + 1) == word.Undefined
    res := if argc == 0 { vs.ReadFrameCell(base, stack.CellThis) } else { vs.ReadFrameCell(base, stack.CellArgsBase) }
    _ = PopFrame(h.CxMut(), &*vs, base)
    if !ok || !filled {
        return InternalError(h)
    }
    return res
}

// TestRay's frame loop, which it never runs: a frame reaching it is an internal error.
NoFrameLoop(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, consts: []u8, code: []u8, pc: u32, thrown: mut u32): word.Value {
    _ = thrown
    _ = vs
    _ = fp
    _ = consts
    _ = code
    _ = pc
    return InternalError(h)
}

/// The Ray entry of the test environment: TestRay.
const TestRayEntry: RayEntry = RayEntry(step: TestRay, frame: NoFrameLoop, run_env: none)

/// True when `w` is an internal error (real Error object or placeholder).
IsInternal(w: word.Value): bool {
    if word.IsObject(w) {
        return true
    }
    k := PlaceholderKind(w) else {
        return false
    }
    return k == ErrorKind.Internal
}

/// The builtin function object of native `i`, a constructor when `ctor`; undefined when it cannot be made.
Builtin(env: mut Env, i: u32, ctor: bool): word.Value {
    return NewBuiltinFunction(env, env.natives.Index(i), env.names.name, i, ctor) else { word.Undefined }
}

/// The depth and VM stack top a call must give back.
struct Top {
    sp: u64
    depth: u32
}

TopOf(env: mut Env): Top {
    return Top(sp: env.s.agent_cx.vm_sp, depth: env.s.agent_cx.js_depth)
}

SameTop(env: mut Env, t: Top): bool {
    return env.s.agent_cx.vm_sp == t.sp && env.s.agent_cx.js_depth == t.depth
}

/// True when EXC came back with a TypeError object of the current realm pending, which it clears.
ThrewTypeError(env: mut Env, r: word.Value): bool {
    p := env.s.agent_cx.pending
    env.s.agent_cx.pending = word.Undefined
    if r != word.Exc || !word.IsObject(p) {
        return false
    }
    return GetPrototypeOf(env, word.RefIndex(p)) == env.realm.GetIntrinsic(realm.IntrinsicId.TypeErrorProto)
}

CallNatives(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    top := TopOf(env)
    f_this := Builtin(env, 0, false)
    f_argc := Builtin(env, 1, false)
    f_first := Builtin(env, 2, false)
    f_throw := Builtin(env, 3, false)
    f_nt := Builtin(env, 4, true)
    ck.That(word.IsObject(f_this) && word.IsObject(f_nt))
    three := [word.BoxInt32(10), word.BoxInt32(20), word.BoxInt32(30)]
    // A builtin gets `this` and its arguments in its frame, and the frame is popped after it.
    ck.That(Call(env, f_this, word.BoxInt32(7), &three) == word.BoxInt32(7) && SameTop(env, top))
    ck.That(Call(env, f_argc, word.Undefined, &three) == word.BoxInt32(3) && SameTop(env, top))
    ck.That(Call(env, f_first, word.Undefined, &three) == word.BoxInt32(10))
    ck.That(Call0(env, f_first, word.Undefined) == word.Undefined && SameTop(env, top))
    // A throw comes back as EXC with its Error pending, the frame popped.
    ck.That(ThrewTypeError(env, Call(env, f_throw, word.Undefined, &three)) && SameTop(env, top))
    // [[Construct]] passes new_target; a method has no [[Construct]] and a non-object no [[Call]] (TypeError).
    ck.That(Construct(env, f_nt, &three, f_nt) == f_nt && SameTop(env, top))
    ck.That(ThrewTypeError(env, Construct(env, f_first, &three, f_first)) && SameTop(env, top))
    ck.That(ThrewTypeError(env, Call(env, word.BoxInt32(1), word.Undefined, &three)))
    plain := NewObj(env) else {
        ck.That(false)
        return
    }
    ck.That(ThrewTypeError(env, Call(env, word.EncodeObjectUnchecked(plain), word.Undefined, &three)))
    ck.That(IsCallable(env, f_first) && !IsConstructor(env, f_first) && IsConstructor(env, f_nt))
    ck.That(!IsCallable(env, word.EncodeObjectUnchecked(plain)) && !IsCallable(env, word.Undefined))
}

test "L1-65: Call and Construct call a builtin with its this, arguments and new_target, and pop its frame" (sys: &System) {
    Assert(WithEnv(sys, CallNatives).Must())
}

CallRayKind(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    top := TopOf(env)
    // A function object naming the Lumen function's Ray-kind entry (its object side is a builtin's: the call reads
    // only the entry's kind).
    g := NewBuiltinFunction(env, TestRayIndex, env.names.name, 2, true) else {
        ck.That(false)
        return
    }
    one := [word.BoxInt32(5)]
    three := [word.BoxInt32(1), word.BoxInt32(2), word.BoxInt32(3)]
    // Call reaches the Ray entry with the frame pushed and its prologue run, and the frame comes back popped.
    ck.That(Call(env, g, word.BoxInt32(9), &one) == word.BoxInt32(5) && SameTop(env, top))
    ck.That(Call(env, g, word.BoxInt32(9), &three) == word.BoxInt32(1) && SameTop(env, top))
    ck.That(Call0(env, g, word.BoxInt32(9)) == word.BoxInt32(9) && SameTop(env, top))
    // Construct makes `this` from new_target's `prototype` (none here: %Object.prototype%) and, the body returning
    // no object, answers it.
    // Here the body (TestRay) answers its first argument, a Number, so [[Construct]] answers `this` (10.2.2 step 10)
    // read back from the popped frame; with no argument it answers `this`, an Object, which is answered as it is.
    o := Construct(env, g, &one, g)
    ck.That(word.IsObject(o) && SameTop(env, top))
    if word.IsObject(o) {
        ck.That(GetPrototypeOf(env, word.RefIndex(o)) == env.realm.GetIntrinsic(realm.IntrinsicId.ObjectProto))
    }
    o2 := Construct(env, g, &NoArgs, g)
    ck.That(word.IsObject(o2) && o2 != o && SameTop(env, top))
    // With no Ray entry the call is an internal error, and nothing stays pushed.
    env.ray = none
    ck.That(Call0(env, g, word.Undefined) == word.Exc && IsInternal(env.s.agent_cx.pending))
    ck.That(SameTop(env, top))
    env.s.agent_cx.pending = word.Undefined
    env.ray = some(TestRayEntry)
    // The depth check (CT1.6): at the limit the call throws a RangeError and pushes nothing.
    limit := env.s.agent_cx.js_depth_limit
    env.s.agent_cx.js_depth_limit = env.s.agent_cx.js_depth
    ck.That(Call0(env, g, word.Undefined) == word.Exc && SameTop(env, top))
    env.s.agent_cx.js_depth_limit = limit
    env.s.agent_cx.pending = word.Undefined
}

test "L1-65: Call and Construct reach the Ray slot for a Ray-kind callee, prologue run, frame popped" (sys: &System) {
    Assert(WithEnv(sys, CallRayKind).Must())
}

CallBound(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    top := TopOf(env)
    f_this := Builtin(env, 0, false)
    f_argc := Builtin(env, 1, false)
    f_last := Builtin(env, 5, false)
    f_nt := Builtin(env, 4, true)
    one := [word.BoxInt32(11)]
    two := [word.BoxInt32(12), word.BoxInt32(13)]
    call_args := [word.BoxInt32(14)]
    // b1 = f.bind(9, 11); b2 = b1.bind(10, 12, 13): b2(14) calls f with this 9 and (11, 12, 13, 14).
    b1 := NewBoundFunction(env, f_argc, word.BoxInt32(9), &one)
    b2 := NewBoundFunction(env, b1, word.BoxInt32(10), &two)
    ck.That(Call(env, b2, word.Undefined, &call_args) == word.BoxInt32(4) && SameTop(env, top))
    t1 := NewBoundFunction(env, f_this, word.BoxInt32(9), &one)
    t2 := NewBoundFunction(env, t1, word.BoxInt32(10), &two)
    ck.That(Call(env, t2, word.Undefined, &call_args) == word.BoxInt32(9))
    l1 := NewBoundFunction(env, f_last, word.Undefined, &one)
    l2 := NewBoundFunction(env, l1, word.Undefined, &two)
    ck.That(Call0(env, l2, word.Undefined) == word.BoxInt32(13))
    first := Builtin(env, 2, false)
    p1 := NewBoundFunction(env, first, word.Undefined, &one)
    p2 := NewBoundFunction(env, p1, word.Undefined, &two)
    ck.That(Call0(env, p2, word.Undefined) == word.BoxInt32(11))
    // [[Construct]] through a bound constructor: new_target that is the bound function becomes its target.
    n1 := NewBoundFunction(env, f_nt, word.Undefined, &NoArgs)
    ck.That(IsConstructor(env, n1) && !IsConstructor(env, b1))
    ck.That(Construct(env, n1, &NoArgs, n1) == f_nt && SameTop(env, top))
    ck.That(Construct(env, n1, &NoArgs, f_this) == f_this)
    ck.That(ThrewTypeError(env, Construct(env, b1, &NoArgs, b1)))
    // EX2's 100,000-deep bind: the chain is walked in a loop, not by recursion, and the target gets every argument.
    var b := f_argc
    for _ in 0..100_000 {
        b = NewBoundFunction(env, b, word.Undefined, &NoArgs)
        if !word.IsObject(b) {
            ck.That(false)
            return
        }
    }
    deep := NewBoundFunction(env, b, word.Undefined, &two)
    ck.That(Call(env, deep, word.Undefined, &call_args) == word.BoxInt32(3) && SameTop(env, top))
}

test "L1-65: calls through bound functions (EX2), their arguments and this, and a 100,000-deep bind" (sys: &System) {
    Assert(WithEnv(sys, CallBound).Must())
}

CallAccessors(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    // The accessor seam filled with Call: a getter and a setter that are builtin function objects.
    env.call = Call
    getter := Builtin(env, 0, false)
    setter := Builtin(env, 2, false)
    obj := NewObj(env) else {
        ck.That(false)
        return
    }
    k := Atom(env, "acc") else {
        ck.That(false)
        return
    }
    key := NamedKey(env, k)
    ck.That(DefineOwnProperty(env, obj, key, &AccessorDescriptor(getter, setter, shape.AttrConfigurable)) == word.True)
    recv := word.EncodeObjectUnchecked(obj)
    // [[Get]] calls the getter with the receiver as `this`; [[Set]] calls the setter with the value.
    ck.That(GetProperty(env, obj, key, recv) == recv)
    ck.That(GenericGetNamed(env, recv, k) == recv)
    ck.That(GenericSetNamed(env, recv, k, word.BoxInt32(3), true) != word.Exc)
}

test "L1-65: the accessor paths of L1-64 call a getter and a setter through Call" (sys: &System) {
    Assert(WithEnv(sys, CallAccessors).Must())
}

/// Element `i` of mapped arguments object `m` through its exotic [[Get]] side, or the Fallback-like Hole for none.
MappedElement(env: mut Env, m: word.Value, i: u32): word.Value {
    h := HeapOf(mut *env.s)
    return exotic.ArgumentsGetElement(&h, word.RefIndex(m), i) else { word.Hole }
}

ArgsObjects(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    top := TopOf(env)
    un := Builtin(env, 6, false)
    ma := Builtin(env, 7, false)
    three := [word.BoxInt32(10), word.BoxInt32(20), word.BoxInt32(30)]
    // An unmapped object: `length` is argc and each index its argument, read from the frame (EX4).
    u := Call(env, un, word.Undefined, &three)
    ck.That(word.IsObject(u) && SameTop(env, top))
    if !word.IsObject(u) {
        return
    }
    ck.That(GenericGetNamed(env, u, env.names.length) == word.BoxInt32(3))
    ck.That(GenericGetKeyed(env, u, word.BoxInt32(0)) == word.BoxInt32(10))
    ck.That(GenericGetKeyed(env, u, word.BoxInt32(2)) == word.BoxInt32(30))
    // A mapped object: index 0 reads the parameter's cell, index 1 the argument; `callee` is the function.
    m := Call(env, ma, word.Undefined, &three)
    ck.That(word.IsObject(m) && SameTop(env, top))
    if !word.IsObject(m) {
        return
    }
    ck.That(MappedElement(env, m, 0) == word.BoxInt32(77))
    ck.That(GenericGetNamed(env, m, env.names.callee) == ma)
    ck.That(GenericGetNamed(env, m, env.names.length) == word.BoxInt32(3))
    // A call with more arguments than one buffer holds: the rest are appended in order.
    var many: [70]word.Value = [word.Undefined; 70]
    for i in 0..70 {
        many[i] = word.BoxInt32(Cast[i32](i))
    }
    big := Call(env, un, word.Undefined, &many)
    ck.That(word.IsObject(big) && GenericGetKeyed(env, big, word.BoxInt32(69)) == word.BoxInt32(69))
    ck.That(GenericGetNamed(env, big, env.names.length) == word.BoxInt32(70))
}

test "L1-65: arguments objects (EX4) from a frame, unmapped and mapped with the cell run" (sys: &System) {
    Assert(WithEnv(sys, ArgsObjects).Must())
}

ParameterCells(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    plain := NewObj(env) else {
        ck.That(false)
        return
    }
    var h := HeapOf(mut *env.s)
    ok := closure.NewCell(mut h, word.BoxInt32(7)) else {
        ck.That(false)
        return
    }
    uninit := closure.NewCell(mut h, closure.TdzSpecial) else {
        ck.That(false)
        return
    }
    s := &*env.s
    ck.That((ParameterCell(s, word.Undefined) else { 1 }) == 0)
    ck.That((ParameterCell(s, closure.CellCapture(ok)) else { 0 }) == ok)
    ck.That(ParameterCell(s, word.BoxInt32(7)).IsNone())
    ck.That(ParameterCell(s, closure.CellCapture(plain)).IsNone())
    ck.That(ParameterCell(s, closure.CellCapture(1)).IsNone())
    ck.That(ParameterCell(s, closure.CellCapture(uninit)).IsNone())
    // No allocation or safepoint while presenting a different agent id to the lookup.
    owner := env.s.agent_cx.agent_id
    env.s.agent_cx.agent_id = owner +% 1
    ck.That(ParameterCell(&*env.s, closure.CellCapture(ok)).IsNone())
    env.s.agent_cx.agent_id = owner
}

test "CreateArgs accepts only a live initialized parameter cell or undefined" (sys: &System) {
    Assert(WithEnv(sys, ParameterCells).Must())
}

Instanceof(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    ctor := Builtin(env, 4, true)
    p := NewObj(env) else {
        ck.That(false)
        return
    }
    pw := word.EncodeObjectUnchecked(p)
    ck.That(GenericDefineNamed(env, ctor, env.names.prototype, pw) == pw)
    // An object made from the constructor has its `prototype` on its chain; a plain object has not.
    inst := OrdinaryCreateFromConstructor(env, ctor, realm.IntrinsicId.ObjectProto)
    ck.That(word.IsObject(inst) && GetPrototypeOf(env, word.RefIndex(inst)) == pw)
    plain := NewObj(env) else {
        ck.That(false)
        return
    }
    ck.That(InstanceofOperator(env, inst, ctor) == word.True && InstanceofOperator(env, word.EncodeObjectUnchecked(plain), ctor) == word.False)
    ck.That(InstanceofOperator(env, word.BoxInt32(1), ctor) == word.False)
    // Through a bound function: its target's answer (OrdinaryHasInstance step 2).
    b := NewBoundFunction(env, ctor, word.Undefined, &NoArgs)
    ck.That(InstanceofOperator(env, inst, b) == word.True)
    // Through a 100,000-deep bind chain: a loop, no native recursion.
    var deep := b
    for _ in 0..100_000 {
        deep = NewBoundFunction(env, deep, word.Undefined, &NoArgs)
    }
    ck.That(InstanceofOperator(env, inst, deep) == word.True)
    // A target that is no object, or not callable, or whose `prototype` is no object: TypeError.
    ck.That(ThrewTypeError(env, InstanceofOperator(env, inst, word.BoxInt32(1))))
    ck.That(ThrewTypeError(env, InstanceofOperator(env, inst, pw)))
    other := Builtin(env, 0, true)
    ck.That(ThrewTypeError(env, InstanceofOperator(env, inst, other)))
}

test "L1-65: InstanceofOperator and OrdinaryHasInstance over the prototype chain and bound functions" (sys: &System) {
    Assert(WithEnv(sys, Instanceof).Must())
}

Recursion(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    top := TopOf(env)
    rec := Builtin(env, 9, false)
    // With the depth budget out of the way, unbounded Mk recursion through Call stops at CT1.8's native-stack check
    // with a RangeError, never a crash, and every frame is popped.
    limit := env.s.agent_cx.js_depth_limit
    env.s.agent_cx.js_depth_limit = 0xFFFF_FFFF
    r := Call0(env, rec, word.Undefined)
    env.s.agent_cx.js_depth_limit = limit
    ck.That(r == word.Exc && SameTop(env, top))
    p := env.s.agent_cx.pending
    env.s.agent_cx.pending = word.Undefined
    // CheckStack materializes a real realm RangeError object in StackIn.
    ck.That(word.IsObject(p) && GetPrototypeOf(env, word.RefIndex(p)) == env.realm.GetIntrinsic(realm.IntrinsicId.RangeErrorProto))
    // A builtin function object's own `length` and `name` (CreateBuiltinFunction steps 8 to 11).
    ck.That(GenericGetNamed(env, rec, env.names.length) == word.BoxInt32(9))
    ck.That(GenericGetNamed(env, rec, env.names.name) == AtomWord(env.names.name))
}

test "L1-65: Mk recursion through Call ends at CT1.8's native-stack check; a builtin's length and name" (sys: &System) {
    Assert(WithEnv(sys, Recursion).Must())
}
