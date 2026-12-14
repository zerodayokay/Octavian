// Why: Provides an isolated one-agent `runtime.Env` test harness and callback natives for all `Array` builtin unit tests.
// What: `TestSecret`, `TestAgent`, `Body`, `Run`, `Callbacks`, `None`, and array/object/check fixture helpers.
// How: Configures `string.RunOnHeap` with `Array` intrinsics, native table registration, and deterministic test callbacks that inspect, mutate, or rewrite roots on demand.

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

/// The tests' cluster hash secret.
const TestSecret: hash.Secret = hash.Secret(k0: 0x4152_5241_595F_5445, k1: 0x5354_5F4C_3137_3220)

/// The tests' non-zero agent id.
const TestAgent: u32 = 1

/// A test body.
type Body = fn(env: mut runtime.Env, ck: mut string.Checks): void

/// What RunOnHeap carries to the body.
struct Run {
    body: Body
    ck: string.Checks
}

/// Runs `body` over a fresh environment (realm 1, the fixture's intrinsics installed): true when it recorded checks
/// and every one held.
WithEnv(sys: &System, body: Body): string.HeapError!bool {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var no_input: [1]u8 = [0]
    var run := Run(body: body, ck: string.Checks.New())
    try string.RunOnHeap(&a, no_input[0..0], TestSecret, EnvOnHeap, mut run)
    return run.ck.AllHeld()
}

// The test callbacks, registered after the family's natives (Callback gives their function objects).

/// Callback 0: returns its first argument (an identity mapper).
CbFirst(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.Arg(&*env, fp, 0)
}

/// Callback 1: throws a TypeError.
CbThrow(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "callback throw")
}

/// Callback 2: true when its first argument is an even Int32.
CbEven(env: mut runtime.Env, fp: u64): word.Value {
    v := runtime.Arg(&*env, fp, 0)
    return word.BoxBool(word.IsInt32(v) && (word.UnboxInt32(v) & 1) == 0)
}

/// Callback 3: twice its first argument (an Int32).
CbDouble(env: mut runtime.Env, fp: u64): word.Value {
    v := runtime.Arg(&*env, fp, 0)
    return if word.IsInt32(v) { word.BoxInt32(word.UnboxInt32(v) *% 2) } else { word.Undefined }
}

/// Callback 4: on its call for index 0 sets the `length` of its third argument (the array being walked) to 2, so a walk
/// must re-read what it reads after every call; returns undefined.
CbMutate(env: mut runtime.Env, fp: u64): word.Value {
    o := runtime.Arg(&*env, fp, 2)
    if runtime.Arg(&*env, fp, 1) != word.BoxInt32(0) || !word.IsObject(o) {
        return word.Undefined
    }
    r := SetLength(env, o, 2)
    return if word.IsSentinel(r) { r } else { word.Undefined }
}

/// Callback 5: the sum of its first two arguments (Int32s), a reducer.
CbAdd(env: mut runtime.Env, fp: u64): word.Value {
    a := runtime.Arg(&*env, fp, 0)
    b := runtime.Arg(&*env, fp, 1)
    if !word.IsInt32(a) || !word.IsInt32(b) {
        return word.Undefined
    }
    return word.BoxInt32(word.UnboxInt32(a) +% word.UnboxInt32(b))
}

/// Callback 6: a comparator on the tens of each Int32 argument, so values with equal tens tie (a stable sort keeps
/// their order).
CbCmpTens(env: mut runtime.Env, fp: u64): word.Value {
    a := runtime.Arg(&*env, fp, 0)
    b := runtime.Arg(&*env, fp, 1)
    if !word.IsInt32(a) || !word.IsInt32(b) {
        return word.BoxInt32(0)
    }
    return word.BoxInt32(word.UnboxInt32(a) / 10 -% word.UnboxInt32(b) / 10)
}

/// The test callbacks, in Callback's order (7 to 9: tests_roots.mk's movers).
const Callbacks: [10]runtime.NativeFn = [CbFirst, CbThrow, CbEven, CbDouble, CbMutate, CbAdd, CbCmpTens, CbMoveFirst, CbMoveCmp, CbMoveStr]

/// RunOnHeap's body: the shape space, the agent's shapes, the old space, realm 1, the VM stack and the code table with
/// the natives around the test's body.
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
    state := s.state
    var agent := try shape.AgentShapes.New(&talloc, state, TestAgent)
    defer agent.Release()
    // The agent's old-space cycle beside its single old allocator; a small worklist so no cycle runs.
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
    run.body(mut env, mut run.ck)
}

/// Makes the intrinsics the builtins read: %Object.prototype% (prototype null), %Function.prototype%, the error
/// prototypes and %String.prototype% and %Number.prototype% as plain objects over it, %Array.prototype% as an array
/// over it, and %Array% as the function object of native 0. True when all were made.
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
    if !env.realm.SetIntrinsic(realm.IntrinsicId.Array, try FnObj(env, 0, true)) {
        return false
    }
    // %Array.prototype%'s `join` and `toString`, which a nested array's join and ToString reach through [[Get]].
    for name in ["join", "toString"] {
        atom := try env.s.InternBytes(env.atoms, name.AsBytes())
        if word.IsSentinel(runtime.GenericDefineNamed(env, word.EncodeObjectUnchecked(ap), atom, Method(env, name))) {
            return false
        }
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

/// Calls the family's builtin `name` with `this` and `args`.
CallM(env: mut runtime.Env, name: str, this: word.Value, args: []word.Value): word.Value {
    f := Method(env, name)
    return runtime.Call(env, f, this, args)
}

/// No arguments.
const None: [0]word.Value = []

/// The String of ASCII `text` (interned).
S(env: mut runtime.Env, text: str): word.Value {
    return AtomString(env, text)
}

/// True when `w` is a String of the same code units as ASCII or WTF-8 `text`.
IsText(env: mut runtime.Env, w: word.Value, text: []u8): bool {
    if !word.IsString(w) {
        return false
    }
    want := NewString(env, text)
    return !word.IsSentinel(want) && runtime.SameValueZero(env, w, want) == word.True
}

/// An Int32 word.
I(n: i32): word.Value {
    return word.BoxInt32(n)
}

/// A new array of `values` (holes where a value is `word.Hole`, which only this fixture passes).
Arr(env: mut runtime.Env, values: []word.Value): word.Value {
    a := NewArray(env, 0)
    if word.IsSentinel(a) {
        return a
    }
    for i in 0..values.Len() {
        if values[i] != word.Hole {
            _ = StoreElement(env, word.RefIndex(a), Trunc[u32](Cast[u64](i)), values[i])
        }
    }
    _ = SetLength(env, a, Cast[u64](values.Len()))
    return a
}

/// True when `a` is an array whose length is `want.Len()` and whose element `i` is `want[i]` (by word; a
/// `word.Hole` in `want` asks for an absent element).
Holds(env: mut runtime.Env, a: word.Value, want: []word.Value): bool {
    if !IsArray(env, a) || u64(ArrayLen(env, word.RefIndex(a))) != Cast[u64](want.Len()) {
        return false
    }
    for i in 0..want.Len() {
        k := Cast[u64](i)
        present := HasIndex(env, a, k) == word.True
        if want[i] == word.Hole {
            if present {
                return false
            }
        } else if !present || GetIndex(env, a, k) != want[i] {
            return false
        }
    }
    return true
}

/// True when the pending exception is an Error of the realm's %TypeError.prototype% (or %RangeError.prototype% when
/// `range`); clears it.
ThrewKind(env: mut runtime.Env, r: word.Value, range: bool): bool {
    e := env.s.agent_cx.pending
    env.s.agent_cx.pending = word.Undefined
    if r != word.Exc || !word.IsObject(e) {
        return false
    }
    want := env.realm.GetIntrinsic(if range { realm.IntrinsicId.RangeErrorProto } else { realm.IntrinsicId.TypeErrorProto })
    return runtime.GetPrototypeOf(env, word.RefIndex(e)) == want
}
