// Why: Tests `SharedStruct` and `SharedArray` creation from blobs/constants, instantiation, property dispatch, and nursery string publishing.
// What: Two `test` blocks covering `CreateSharedStructIn`, `NewSharedStructIn`, `SharedArrayConstructor`, property ops, and `CreateSharedStructFromConst` edge cases.
// How: Builds `StructBlueprint` payloads and Lumen constant pools in an isolated heap environment to test happy paths and error cases.

import atomics = builtins.atomics
import oct_base.bits
import oct_base.hash
import oct_front.lumen
import oct_front.prism
import oct_heap.cage
import oct_heap.cx
import oct_heap.halo
import oct_heap.roots
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.bigint
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.exotic
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_platform.vm
import runtime

const RtTestSecret: hash.Secret = hash.Secret(k0: 0x5254_5F53_4852_4431, k1: 0x4C36_5F32_385F_5254)
const RtTestAgent: u32 = 1

type RtBody = fn(env: mut runtime.Env, a: &Arena, ck: mut string.Checks): void

view struct RtRun {
    body: RtBody
    ck: string.Checks
}

WithRtEnv(sys: &System, body: RtBody): string.HeapError!bool {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var no_input: [1]u8 = [0]
    var run := RtRun(body: body, ck: string.Checks.New())
    try string.RunOnHeap(&a, no_input[0..0], RtTestSecret, RtEnvOnHeap, mut run)
    return run.ck.AllHeld()
}

RtDummyNative(env: mut runtime.Env, fp: u64): word.Value {
    _ = env
    _ = fp
    return word.Undefined
}

const RtTestNatives: [1]runtime.NativeFn = [RtDummyNative]

RtEnvOnHeap(input: []u8, a: &Arena, s: mut string.StrHeap, henv: &string.HeapEnv, run: mut RtRun): string.HeapError!void {
    _ = input
    var ss_store := trusted.ClusterTrustedAlloc.New(henv.pool, trusted.UnlimitedTrustedBytes)
    defer { _ = ss_store.Release() }
    var ss := try shape.ShapeSpace.New(henv.pool, &ss_store, 4096, 64, cx.NoChecksHooks)
    defer { _ = ss.Release() }
    var talloc := trusted.AgentTrustedAlloc.New(henv.pool, 262_144)
    defer { _ = talloc.Release() }
    s.agent_cx.agent_id = RtTestAgent
    state := s.state
    var agent := try shape.AgentShapes.New(&talloc, state, RtTestAgent)
    defer agent.Release()
    var cyc := try halo.OldCycle.New(a, henv.pool, RtTestAgent, s.old.SweepEpoch(), 1024)
    defer cyc.Release()
    var r1 := try realm.Realm.NewWithStores(a, &ss, none, 1, 0, RtTestAgent, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), RtTestSecret, s.c, 256)
    defer r1.Release()
    names := try runtime.InternNames(mut *s, henv.atoms)
    var vs := try stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes)
    defer vs.Release()
    var ct := try trusted.CodeTable.New(128, 128)
    defer ct.Release()
    if !runtime.StartAgentLimits(mut *s.agent_cx, henv.pk, &vs) {
        fail vm.Unsupported
    }
    var fns := List[runtime.NativeFn].New(a)
    try fns.Push(RtTestNatives[0])
    try fns.Push(SharedArrayConstructor)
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
    try bigint.RegisterTypes(mut types)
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
    run.body(mut env, a, mut run.ck)
}

EncodeStructBlob(a: &Arena, name_atom: u32, has_super: bool, field_atoms: []u32, ck: mut string.Checks): List[u8] from a {
    var buf := List[u8].New(a)
    var u4: [4]u8 = [0; 4]
    _ = bits.WriteU32LE(mut u4[..], 0, name_atom)
    for b in u4 {
        buf.Push(b) else {
            ck.That(false)
            return buf
        }
    }
    buf.Push(if has_super { 1 } else { 0 }) else {
        ck.That(false)
        return buf
    }
    for fa in field_atoms {
        buf.Push(0) else {
            ck.That(false)
            return buf
        }
        _ = bits.WriteU32LE(mut u4[..], 0, fa)
        for b in u4 {
            buf.Push(b) else {
                ck.That(false)
                return buf
            }
        }
    }
    return buf
}

IsExcKind(env: &runtime.Env, w: word.Value, want: runtime.ErrorKind): bool {
    if w != word.Exc {
        return false
    }
    pending := env.s.agent_cx.pending
    if k := runtime.PlaceholderKind(pending) {
        return k == want
    }
    if !word.IsObject(pending) {
        return false
    }
    want_proto := match want {
        runtime.ErrorKind.TypeError { realm.IntrinsicId.TypeErrorProto }
        runtime.ErrorKind.RangeError { realm.IntrinsicId.RangeErrorProto }
        runtime.ErrorKind.SyntaxError { realm.IntrinsicId.SyntaxErrorProto }
        runtime.ErrorKind.ReferenceError { realm.IntrinsicId.ReferenceErrorProto }
        runtime.ErrorKind.EvalError { realm.IntrinsicId.EvalErrorProto }
        runtime.ErrorKind.UriError { realm.IntrinsicId.UriErrorProto }
        runtime.ErrorKind.Internal { realm.IntrinsicId.ErrorProto }
    }
    idx := word.RefIndex(pending)
    sid := env.s.bt.CellLoadShapeId(env.s.c, idx, cage.ObjectHeaderBytes)
    if sid < trusted.FirstDynamicShapeId {
        return false
    }
    return env.ss.GetShape(sid).prototype == realm.EncodeIntrinsicProto(want_proto)
}

BodyRtSharedStructAndArray(env: mut runtime.Env, a: &Arena, ck: mut string.Checks): void {
    // 1. Ray Rt fallbacks for CreateSharedStruct / NewSharedStruct signal NeedsEnv() (`IsFallback`).
    no_code: [0]u8 = []
    var h := roots.Heap.New(mut *env.s.agent_cx, env.pk) else {
        ck.That(false)
        return
    }
    ck.That(IsFallback(Rt.GenericCreateSharedStruct(mut h, mut *env.vs, 0, 0, no_code[..])))
    ck.That(IsFallback(Rt.GenericNewSharedStruct(mut h, mut *env.vs, 0, 0, no_code[..])))

    temps_init: [6]word.Value = [word.Undefined; 6]
    t := runtime.ReserveTopWith(env, temps_init[..]) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)

    point_atom := env.s.InternBytes(env.atoms, "Point".AsBytes()) else {
        ck.That(false)
        return
    }
    x_atom := env.s.InternBytes(env.atoms, "x".AsBytes()) else {
        ck.That(false)
        return
    }
    y_atom := env.s.InternBytes(env.atoms, "y".AsBytes()) else {
        ck.That(false)
        return
    }
    z_atom := env.s.InternBytes(env.atoms, "z".AsBytes()) else {
        ck.That(false)
        return
    }
    zero_atom := env.s.InternBytes(env.atoms, "0".AsBytes()) else {
        ck.That(false)
        return
    }
    one_atom := env.s.InternBytes(env.atoms, "1".AsBytes()) else {
        ck.That(false)
        return
    }
    point_fields: [2]u32 = [x_atom, y_atom]
    var blob_point := EncodeStructBlob(a, point_atom, false, point_fields[..], ck)
    defer { _ = blob_point.Done() }

    // 2. ExperimentalStructs gate: disabled throws TypeError; enabled creates constructor & cluster-interns shape.
    ck.That(!env.jobs.ExperimentalStructs())
    ck.That(IsExcKind(&*env, CreateSharedStructIn(env, word.Undefined, blob_point.Items(), 0x101), runtime.ErrorKind.TypeError))
    ck.That(IsExcKind(&*env, NewSharedArrayIn(env, 2), runtime.ErrorKind.TypeError))

    env.jobs.SetExperimentalStructs(true)
    ctor1 := CreateSharedStructIn(env, word.Undefined, blob_point.Items(), 0x101)
    t.Store(mut *env.vs, 0, ctor1)
    ck.That(word.IsObject(ctor1))
    sid1 := SharedStructShapeOfCtor(&*env, t.Load(&*env.vs, 0)) else {
        ck.That(false)
        return
    }

    // Second evaluation with same eval_token interns the identical cluster shape.
    ctor2 := CreateSharedStructIn(env, word.Undefined, blob_point.Items(), 0x101)
    t.Store(mut *env.vs, 1, ctor2)
    sid2 := SharedStructShapeOfCtor(&*env, t.Load(&*env.vs, 1)) else {
        ck.That(false)
        return
    }
    ck.That(sid2 == sid1)

    // Subclass extends Point (`has_super = true`); non-shared superclass throws TypeError; duplicate field throws SyntaxError.
    point3d_atom := env.s.InternBytes(env.atoms, "Point3D".AsBytes()) else {
        ck.That(false)
        return
    }
    p3d_fields: [1]u32 = [z_atom]
    var blob_p3d := EncodeStructBlob(a, point3d_atom, true, p3d_fields[..], ck)
    defer { _ = blob_p3d.Done() }
    ctor3d := CreateSharedStructIn(env, t.Load(&*env.vs, 0), blob_p3d.Items(), 0x102)
    t.Store(mut *env.vs, 2, ctor3d)
    ck.That(word.IsObject(ctor3d))
    ck.That(IsExcKind(&*env, CreateSharedStructIn(env, word.BoxInt32(5), blob_p3d.Items(), 0x103), runtime.ErrorKind.TypeError))

    dup_fields: [1]u32 = [x_atom]
    var blob_dup := EncodeStructBlob(a, point3d_atom, true, dup_fields[..], ck)
    defer { _ = blob_dup.Done() }
    ck.That(IsExcKind(&*env, CreateSharedStructIn(env, t.Load(&*env.vs, 0), blob_dup.Items(), 0x104), runtime.ErrorKind.SyntaxError))

    // 3. NewSharedStructIn + SharedGetNamed / SharedSetNamed / SharedGetKeyed / SharedSetKeyed.
    no_args: [0]word.Value = []
    inst := NewSharedStructIn(env, t.Load(&*env.vs, 2), no_args[..])
    t.Store(mut *env.vs, 3, inst)
    ck.That(atomics.IsSharedStructOrArray(&*env, t.Load(&*env.vs, 3)))
    ck.That((env.s.bt.CellLoadGc(env.s.c, word.RefIndex(t.Load(&*env.vs, 3)), cage.CellHeaderBytes) & cage.GcPublic) != 0)
    ck.That(SharedGetNamed(env, t.Load(&*env.vs, 3), x_atom) == word.Undefined)
    ck.That(SharedGetNamed(env, t.Load(&*env.vs, 3), z_atom) == word.Undefined)

    ck.That(SharedSetNamed(env, t.Load(&*env.vs, 3), x_atom, word.BoxInt32(10), true) == word.BoxInt32(10))
    ck.That(SharedGetNamed(env, t.Load(&*env.vs, 3), x_atom) == word.BoxInt32(10))

    // Nursery string stored via SharedSetKeyed is published to public space.
    ns := env.s.NewFlat("rt_pub_str".AsBytes()) else {
        ck.That(false)
        return
    }
    wrote_str := SharedSetKeyed(env, t.Load(&*env.vs, 3), word.EncodeStringUnchecked(z_atom), word.EncodeStringUnchecked(ns), true)
    ck.That(word.IsString(wrote_str))
    ck.That((env.s.bt.CellLoadGc(env.s.c, word.RefIndex(wrote_str), cage.CellHeaderBytes) & cage.GcPublic) != 0)
    ck.That(SharedGetKeyed(env, t.Load(&*env.vs, 3), word.EncodeStringUnchecked(z_atom)) == wrote_str)

    // Sealed missing property: strict throws TypeError, sloppy ignores, reading returns undefined.
    ck.That(IsExcKind(&*env, SharedSetNamed(env, t.Load(&*env.vs, 3), zero_atom, word.BoxInt32(1), true), runtime.ErrorKind.TypeError))
    ck.That(SharedSetNamed(env, t.Load(&*env.vs, 3), zero_atom, word.BoxInt32(1), false) == word.BoxInt32(1))
    ck.That(SharedGetNamed(env, t.Load(&*env.vs, 3), zero_atom) == word.Undefined)

    // 4. SharedArray: NewSharedArrayIn + SharedArrayConstructor (`new` required, length check, read-only length, elements).
    sa := NewSharedArrayIn(env, 3)
    t.Store(mut *env.vs, 4, sa)
    ck.That(atomics.IsSharedStructOrArray(&*env, t.Load(&*env.vs, 4)))
    ck.That(SharedGetNamed(env, t.Load(&*env.vs, 4), env.names.length) == word.BoxInt32(3))
    ck.That(SharedGetKeyed(env, t.Load(&*env.vs, 4), word.BoxInt32(0)) == word.Undefined)
    ck.That(SharedSetKeyed(env, t.Load(&*env.vs, 4), word.BoxInt32(1), word.Box(2.5), true) == word.Box(2.5))
    ck.That(SharedGetKeyed(env, t.Load(&*env.vs, 4), word.EncodeStringUnchecked(one_atom)) == word.Box(2.5))
    ck.That(IsExcKind(&*env, SharedSetNamed(env, t.Load(&*env.vs, 4), env.names.length, word.BoxInt32(9), true), runtime.ErrorKind.TypeError))
    ck.That(SharedGetNamed(env, t.Load(&*env.vs, 4), env.names.length) == word.BoxInt32(3))
    ck.That(IsExcKind(&*env, SharedSetKeyed(env, t.Load(&*env.vs, 4), word.BoxInt32(3), word.BoxInt32(1), true), runtime.ErrorKind.TypeError))

    // Test SharedArrayConstructor via runtime.Call (without `new` -> TypeError) and runtime.Construct (valid + OOB).
    ctor_sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceFunction, realm.EncodeIntrinsicProto(realm.IntrinsicId.FunctionProto), 0, Trunc[u8](closure.FunctionInternalWords(0)), env.realm.Subspace(), 0)) else {
        ck.That(false)
        return
    }
    ctor_rec := env.ss.GetShape(ctor_sid)
    var oh := runtime.HeapOf(mut *env.s)
    sa_ctor_idx := closure.NewFunction(mut oh, ctor_sid, &ctor_rec, env.natives.Index(1), word.Undefined, closure.NoSlots[..]) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 5, word.EncodeObjectUnchecked(sa_ctor_idx))
    len_arg: [1]word.Value = [word.BoxInt32(2)]
    ck.That(IsExcKind(&*env, runtime.Call(env, t.Load(&*env.vs, 5), word.Undefined, len_arg[..]), runtime.ErrorKind.TypeError))
    built_sa := runtime.Construct(env, t.Load(&*env.vs, 5), len_arg[..], t.Load(&*env.vs, 5))
    ck.That(atomics.IsSharedStructOrArray(&*env, built_sa))
    ck.That(SharedGetNamed(env, built_sa, env.names.length) == word.BoxInt32(2))
    bad_len: [1]word.Value = [word.BoxInt32(-1)]
    ck.That(IsExcKind(&*env, runtime.Construct(env, t.Load(&*env.vs, 5), bad_len[..], t.Load(&*env.vs, 5)), runtime.ErrorKind.RangeError))
    ck.That(true)
}

test "L6-28 rt CreateSharedStructIn, NewSharedStructIn, SharedArray, and property dispatch" (sys: &System) {
    Assert(try WithRtEnv(sys, BodyRtSharedStructAndArray))
}

view struct RtCaptureSink {
    a: &Arena
    imgs: List[[]u8]
}

impl lumen.RecordSink for RtCaptureSink {
    Make(mut self, rec: &lumen.CodeRecord): lumen.LumenError!u32 {
        img := try lumen.WriteImage(self.a, rec)
        self.imgs.Push(img) else {
            fail OutOfMemory
        }
        return Trunc[u32](self.imgs.Items().Len() - 1)
    }
}

BodyRtConstImageAndEdgeCases(env: mut runtime.Env, a: &Arena, ck: mut string.Checks): void {
    env.jobs.SetExperimentalStructs(true)
    temps_init: [6]word.Value = [word.Undefined; 6]
    t := runtime.ReserveTopWith(env, temps_init[..]) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)

    // 1. Compile real JS `shared struct CompiledPt { px; py; }` via Prism + Lumen -> WriteImage -> CreateSharedStructFromConst.
    var opts := prism.ParseOptions.Default()
    opts.experimental_structs = true
    unit := prism.ParseScript(a, "compiled_struct.js", "shared struct CompiledPt { px; py; }", opts) else {
        ck.That(false)
        return
    }
    ck.That(unit.canonical_error.IsNone())
    n_atoms := unit.atoms.Count()
    ids := a.Slice[u32](n_atoms) else {
        ck.That(false)
        return
    }
    if n_atoms > 0 {
        ids[0] = lumen.ImageNoAtom
    }
    for i in 1..n_atoms {
        ids[i] = env.s.InternBytes(env.atoms, unit.atoms.Name(Trunc[u32](Cast[u64](i))).AsBytes()) else {
            ck.That(false)
            return
        }
    }
    empty_u32: [0]u32 = []
    map := lumen.AtomMap(
        ids: ids[..],
        strings: empty_u32[..],
        quasis: empty_u32[..],
        length: env.names.length,
        prototype: env.names.prototype,
        done: lumen.ImageNoAtom,
        value: lumen.ImageNoAtom,
        throw_atom: lumen.ImageNoAtom,
        return_atom: lumen.ImageNoAtom,
        default_atom: lumen.ImageNoAtom,
    )
    var sink := RtCaptureSink(a: a, imgs: List[[]u8].New(a))
    top_idx := lumen.GenerateScriptWith(a, &unit, mut sink, &map) else {
        ck.That(false)
        return
    }
    img := sink.imgs.Items()[Cast[int](top_idx)]
    consts := runtime.RayRt.Consts(img)
    var bp_idx: u32 = 0xFFFF_FFFF
    var ci: int = 0
    for ci + lumen.ImageConstBytes <= consts.Len() {
        if consts[ci + 28] == lumen.ConstTagToU8(lumen.ConstTag.StructBlueprint) {
            bp_idx = Trunc[u32](Cast[u64](ci / lumen.ImageConstBytes))
            break
        }
        ci += lumen.ImageConstBytes
    }
    ck.That(bp_idx != 0xFFFF_FFFF)

    compiled_ctor := CreateSharedStructFromConst(env, img, bp_idx, word.Undefined, 0x3301)
    t.Store(mut *env.vs, 0, compiled_ctor)
    ck.That(SharedStructShapeOfCtor(&*env, compiled_ctor).IsSome())
    ck.That(ObjectIsNameEq(env, compiled_ctor, "CompiledPt"))

    no_args: [0]word.Value = []
    pt := NewSharedStructIn(env, t.Load(&*env.vs, 0), no_args[..])
    t.Store(mut *env.vs, 1, pt)
    ck.That(atomics.IsSharedStructOrArray(&*env, t.Load(&*env.vs, 1)))
    px_atom := env.s.InternBytes(env.atoms, "px".AsBytes()) else {
        ck.That(false)
        return
    }
    py_atom := env.s.InternBytes(env.atoms, "py".AsBytes()) else {
        ck.That(false)
        return
    }
    ck.That(SharedSetNamed(env, t.Load(&*env.vs, 1), px_atom, word.BoxInt32(17), true) == word.BoxInt32(17))
    ck.That(SharedGetNamed(env, t.Load(&*env.vs, 1), px_atom) == word.BoxInt32(17))
    ck.That(SharedGetNamed(env, t.Load(&*env.vs, 1), py_atom) == word.Undefined)

    // 2. CreateSharedStructFromConst rejects OOB const_idx, wrong ConstTag, and truncated image bytes without panicking.
    ck.That(IsExcKind(&*env, CreateSharedStructFromConst(env, img, 999, word.Undefined, 0x3302), runtime.ErrorKind.Internal))
    _ = runtime.TakePending(env)
    var cb_bad := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 0)
    ki := cb_bad.consts.AddInt32(7) else {
        ck.That(false)
        return
    }
    rec_bad := cb_bad.Build() else {
        ck.That(false)
        return
    }
    img_bad := lumen.WriteImage(a, &rec_bad) else {
        ck.That(false)
        return
    }
    ck.That(IsExcKind(&*env, CreateSharedStructFromConst(env, img_bad, ki, word.Undefined, 0x3303), runtime.ErrorKind.Internal))
    _ = runtime.TakePending(env)
    empty_bytes: [0]u8 = []
    ck.That(IsExcKind(&*env, CreateSharedStructFromConst(env, empty_bytes[..], 0, word.Undefined, 0x3304), runtime.ErrorKind.Internal))
    _ = runtime.TakePending(env)

    // 3. 0-field SharedStruct, >MaxInlineCap refusal, numeric-named field "0", and missing numeric read not interning atoms.
    empty_blob := EncodeStructBlob(a, 0, false, empty_u32[..], ck)
    defer { _ = empty_blob.Done() }
    empty_ctor := CreateSharedStructIn(env, word.Undefined, empty_blob.Items(), 0x3305)
    t.Store(mut *env.vs, 2, empty_ctor)
    empty_inst := NewSharedStructIn(env, t.Load(&*env.vs, 2), no_args[..])
    t.Store(mut *env.vs, 3, empty_inst)
    ck.That(SharedGetKeyed(env, t.Load(&*env.vs, 3), word.BoxInt32(0)) == word.Undefined)
    ck.That(IsExcKind(&*env, SharedSetKeyed(env, t.Load(&*env.vs, 3), word.BoxInt32(0), word.BoxInt32(1), true), runtime.ErrorKind.TypeError))
    _ = runtime.TakePending(env)

    too_many_fields := a.Slice[u32](Cast[int](shape.MaxInlineCap) + 1) else {
        ck.That(false)
        return
    }
    for fi in 0..too_many_fields.Len() {
        var nbuf: [16]u8 = [0; 16]
        var pos: int = 16
        var v := fi + 1
        for v > 0 {
            pos -= 1
            nbuf[pos] = 48 +% Trunc[u8](Cast[u64](v % 10))
            v = v / 10
        }
        too_many_fields[fi] = env.s.InternBytes(env.atoms, nbuf[pos..16]) else {
            ck.That(false)
            return
        }
    }
    over_blob := EncodeStructBlob(a, 0, false, too_many_fields[..], ck)
    defer { _ = over_blob.Done() }
    ck.That(IsExcKind(&*env, CreateSharedStructIn(env, word.Undefined, over_blob.Items(), 0x3306), runtime.ErrorKind.RangeError))
    _ = runtime.TakePending(env)

    k0_atom := env.s.InternBytes(env.atoms, "0".AsBytes()) else {
        ck.That(false)
        return
    }
    num_fields: [1]u32 = [k0_atom]
    num_blob := EncodeStructBlob(a, 0, false, num_fields[..], ck)
    defer { _ = num_blob.Done() }
    num_ctor := CreateSharedStructIn(env, word.Undefined, num_blob.Items(), 0x3307)
    t.Store(mut *env.vs, 4, num_ctor)
    num_inst := NewSharedStructIn(env, t.Load(&*env.vs, 4), no_args[..])
    t.Store(mut *env.vs, 4, num_inst)
    ck.That(SharedSetKeyed(env, t.Load(&*env.vs, 4), word.BoxInt32(0), word.BoxInt32(88), true) == word.BoxInt32(88))
    ck.That(SharedGetNamed(env, t.Load(&*env.vs, 4), k0_atom) == word.BoxInt32(88))

    // Reading missing numeric key 8765432 on SharedStruct must return undefined WITHOUT interning "8765432".
    miss_num := "8765432".AsBytes()
    miss_info := string.InfoOfBytes(miss_num, env.s.secret)
    miss_probe := string.BytesProbe(miss_num)
    ck.That(env.atoms.Find(env.s.Cells(), &miss_probe, miss_info.Key(env.s.secret)).IsNone())
    ck.That(SharedGetKeyed(env, t.Load(&*env.vs, 4), word.BoxInt32(8_765_432)) == word.Undefined)
    ck.That(env.atoms.Find(env.s.Cells(), &miss_probe, miss_info.Key(env.s.secret)).IsNone())

    // 4. GcLarge SharedArray (>8 KiB: 1200 elements), out-of-range / negative / float / NaN index handling, invalid NewSharedStructIn target.
    large_sa := NewSharedArrayIn(env, 1200)
    t.Store(mut *env.vs, 5, large_sa)
    ck.That((env.s.bt.CellLoadGc(env.s.c, word.RefIndex(large_sa), cage.CellHeaderBytes) & (cage.GcPublic | cage.GcLarge)) == (cage.GcPublic | cage.GcLarge))
    ck.That(SharedSetKeyed(env, t.Load(&*env.vs, 5), word.BoxInt32(1199), word.Box(4.25), true) == word.Box(4.25))
    ck.That(SharedGetKeyed(env, t.Load(&*env.vs, 5), word.BoxInt32(1199)) == word.Box(4.25))
    ck.That(SharedGetKeyed(env, t.Load(&*env.vs, 5), word.BoxInt32(-1)) == word.Undefined)
    ck.That(SharedGetKeyed(env, t.Load(&*env.vs, 5), word.Box(1.5)) == word.Undefined)
    ck.That(IsExcKind(&*env, SharedSetKeyed(env, t.Load(&*env.vs, 5), word.BoxInt32(-1), word.BoxInt32(1), true), runtime.ErrorKind.TypeError))
    _ = runtime.TakePending(env)
    ck.That(IsExcKind(&*env, SharedSetKeyed(env, t.Load(&*env.vs, 5), word.CanonicalNaN, word.BoxInt32(1), true), runtime.ErrorKind.TypeError))
    _ = runtime.TakePending(env)
    ck.That(IsExcKind(&*env, NewSharedArrayIn(env, exotic.MaxSharedArrayLength +% 1), runtime.ErrorKind.RangeError))
    _ = runtime.TakePending(env)
    ck.That(IsExcKind(&*env, NewSharedStructIn(env, word.BoxInt32(42), no_args[..]), runtime.ErrorKind.TypeError))
    _ = runtime.TakePending(env)
}

ObjectIsNameEq(env: mut runtime.Env, fn_val: word.Value, want: str): bool {
    nw := SharedGetNamed(env, fn_val, env.names.name)
    if !word.IsString(nw) {
        return false
    }
    w_atom := env.s.InternBytes(env.atoms, want.AsBytes()) else {
        return false
    }
    return nw == word.EncodeStringUnchecked(w_atom)
}

test "L6-28 rt CreateSharedStructFromConst (lumen image + bad consts), 0/MaxInlineCap/numeric fields, and GcLarge SharedArray" (sys: &System) {
    Assert(try WithRtEnv(sys, BodyRtConstImageAndEdgeCases))
}
