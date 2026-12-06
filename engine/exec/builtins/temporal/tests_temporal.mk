// Why: Temporal.Instant and Temporal.Now natives must integrate cleanly with runtime.Env, ClockHooks, TZif time zones, and moving GC.
//
// What: Runtime integration tests for Temporal.Instant lifecycle, errors, rounding, TZif formatting, GC survival, and Temporal.Now ClockHooks.
//
// How: Registers Temporal natives on a single-agent heap fixture and runs safepoint/nursery collections mid-call.

import builtins.string
import oct_base.hash
import oct_base.num
import oct_heap.cx
import oct_heap.halo
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_bigint = oct_object.bigint
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.exotic
import oct_object.prop
import oct_object.realm
import oct_object.shape
import objstr = oct_object.string
import oct_object.value
import oct_platform.vm
import runtime
import std.dyn

const TSecret: hash.Secret = hash.Secret(k0: 0x5445_4D50_4F52_414C, k1: 0x494E_5354_414E_5431)
const TAgent: u32 = 1
const TNoArgs: [0]word.Value = []

// Registered test native indices
const FnInstantCtor: u32 = 0
const FnInstantFrom: u32 = 1
const FnInstantFromMs: u32 = 2
const FnInstantFromNs: u32 = 3
const FnInstantCompare: u32 = 4
const FnInstantGetMs: u32 = 5
const FnInstantGetNs: u32 = 6
const FnInstantAdd: u32 = 7
const FnInstantSub: u32 = 8
const FnInstantUntil: u32 = 9
const FnInstantSince: u32 = 10
const FnInstantRound: u32 = 11
const FnInstantEquals: u32 = 12
const FnInstantToString: u32 = 13
const FnInstantToLocale: u32 = 14
const FnInstantToJson: u32 = 15
const FnInstantValueOf: u32 = 16
const FnInstantToZdt: u32 = 17
const FnNowTzId: u32 = 18
const FnNowInstant: u32 = 19
const FnNowZdtIso: u32 = 20

const TemporalTestNatives: [21]runtime.NativeFn = [
    TemporalInstantConstructor,
    TemporalInstantFrom,
    TemporalInstantFromEpochMilliseconds,
    TemporalInstantFromEpochNanoseconds,
    TemporalInstantCompare,
    TemporalInstantProtoEpochMillisecondsGet,
    TemporalInstantProtoEpochNanosecondsGet,
    TemporalInstantProtoAdd,
    TemporalInstantProtoSubtract,
    TemporalInstantProtoUntil,
    TemporalInstantProtoSince,
    TemporalInstantProtoRound,
    TemporalInstantProtoEquals,
    TemporalInstantProtoToString,
    TemporalInstantProtoToLocaleString,
    TemporalInstantProtoToJSON,
    TemporalInstantProtoValueOf,
    TemporalInstantProtoToZonedDateTimeISO,
    TemporalNowTimeZoneId,
    TemporalNowInstant,
    TemporalNowZonedDateTimeISO,
]

type TBody = fn(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut objstr.Checks): void

view struct TRun {
    body: TBody
    sys: &System
    ck: objstr.Checks
}

WithTemporalEnv(sys: &System, body: TBody): objstr.HeapError!bool {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var no_input: [1]u8 = [0]
    var run := TRun(body: body, sys: sys, ck: objstr.Checks.New())
    try objstr.RunOnHeap(&a, no_input[0..0], TSecret, TEnvOnHeap, mut run)
    return run.ck.AllHeld()
}

TEnvOnHeap(input: []u8, a: &Arena, s: mut objstr.StrHeap, henv: &objstr.HeapEnv, run: mut TRun): objstr.HeapError!void {
    _ = input
    var ss_store := trusted.ClusterTrustedAlloc.New(henv.pool, trusted.UnlimitedTrustedBytes)
    defer { _ = ss_store.Release() }
    var ss := try shape.ShapeSpace.New(henv.pool, &ss_store, 4096, 64, cx.NoChecksHooks)
    defer { _ = ss.Release() }
    var talloc := trusted.AgentTrustedAlloc.New(henv.pool, 262_144)
    defer { _ = talloc.Release() }
    s.agent_cx.agent_id = TAgent
    var agent := try shape.AgentShapes.New(&talloc, s.state, TAgent)
    defer agent.Release()
    var cyc := try halo.OldCycle.New(a, henv.pool, TAgent, s.old.SweepEpoch(), 1024)
    defer cyc.Release()
    var r1 := try realm.Realm.New(a, &ss, none, 1, 0, TAgent, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), TSecret)
    defer r1.Release()
    names := try runtime.InternNames(mut *s, henv.atoms)
    var vs := try stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes)
    defer vs.Release()
    var ct := try trusted.CodeTable.New(1024, 1024)
    defer ct.Release()
    if !runtime.StartAgentLimits(mut *s.agent_cx, henv.pk, &vs) {
        fail vm.Unsupported
    }
    fns := TemporalTestNatives
    natives := try runtime.RegisterNatives(mut ct, fns[..])
    var out := List[u8].New(a)
    var trem := halo.TrustedRemembered.New(a)
    defer trem.Close()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    try cell.PopulateInstanceTypeTable(mut types)
    try closure.RegisterClosureTypes(mut types)
    try exotic.RegisterExoticTypes(mut types)
    try objstr.RegisterTypes(mut types)
    try elements.RegisterStoreTypes(mut types)
    try oct_bigint.RegisterTypes(mut types)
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
    InstallTemporalTestIntrinsics(mut env)
    run.body(mut env, a, run.sys, mut run.ck)
}

MakeTProto(env: mut runtime.Env, proto_id: ?realm.IntrinsicId): word.Value {
    proto_word := if id := proto_id { realm.EncodeIntrinsicProto(id) } else { realm.ProtoNull }
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, proto_word, shape.MaxInlineCap, 0, env.realm.Subspace(), 0)) else {
        return word.Undefined
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, closure.NoSlots[..]) else {
        return word.Undefined
    }
    return word.EncodeObjectUnchecked(o.idx)
}

MakeTFn(env: mut runtime.Env, idx: u32, name: str, length: u8, ctor: bool): word.Value {
    atom := env.s.InternBytes(env.atoms, name.AsBytes()) else { return word.Undefined }
    var h := runtime.HeapOf(mut *env.s)
    return runtime.NewBuiltinFunctionOn(mut h, env.ss, env.realm.Subspace(), &env.names, env.natives.Index(idx), atom, u32(length), ctor) else {
        word.Undefined
    }
}

InstallTemporalTestIntrinsics(env: mut runtime.Env) {
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.ObjectProto, MakeTProto(env, none))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.FunctionProto, MakeTProto(env, some(realm.IntrinsicId.ObjectProto)))
    ep := MakeTProto(env, some(realm.IntrinsicId.ObjectProto))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.ErrorProto, ep)
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.TypeErrorProto, MakeTProto(env, some(realm.IntrinsicId.ErrorProto)))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.RangeErrorProto, MakeTProto(env, some(realm.IntrinsicId.ErrorProto)))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.SyntaxErrorProto, MakeTProto(env, some(realm.IntrinsicId.ErrorProto)))

    ip := MakeTProto(env, some(realm.IntrinsicId.ObjectProto))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.TemporalInstantProto, ip)
    ctor := MakeTFn(env, FnInstantCtor, "Instant", 1, true)
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.TemporalInstant, ctor)
}

CallFn(env: mut runtime.Env, idx: u32, length: u8, ctor: bool, this: word.Value, args: []word.Value): word.Value {
    fn_w := MakeTFn(env, idx, "f", length, ctor)
    return runtime.Call(env, fn_w, this, args)
}

CallConstruct(env: mut runtime.Env, idx: u32, args: []word.Value): word.Value {
    t := runtime.ReserveTop(env, 1) else { return word.Exc }
    defer runtime.Release(env, t)
    fn_w := MakeTFn(env, idx, "Instant", 1, true)
    t.Store(mut *env.vs, 0, fn_w)
    return runtime.Construct(env, t.Load(&*env.vs, 0), args, t.Load(&*env.vs, 0))
}

ExpectThrows(env: mut runtime.Env, res: word.Value, expected_proto: realm.IntrinsicId): bool {
    if !word.IsSentinel(res) {
        return false
    }
    exc := env.s.agent_cx.pending
    env.s.agent_cx.pending = word.Undefined
    if !word.IsObject(exc) {
        return false
    }
    proto := env.realm.GetIntrinsic(expected_proto)
    var h := runtime.HeapOf(mut *env.s)
    parent := env.ss.GetShape(h.ShapeId(word.RefIndex(exc))).prototype
    return parent == realm.EncodeIntrinsicProto(expected_proto) || (word.IsObject(proto) && parent == u64(word.RefIndex(proto)))
}

SetNamed(env: mut runtime.Env, obj: word.Value, name: str, val: word.Value) {
    t := runtime.ReserveTop(env, 2) else { return }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, obj)
    t.Store(mut *env.vs, 1, val)
    atom := env.s.InternBytes(env.atoms, name.AsBytes()) else { return }
    _ = runtime.DefineOwnProperty(env, word.RefIndex(t.Load(&*env.vs, 0)), prop.AtomPropertyKey(env.s.Cells(), atom), &runtime.DataDescriptor(t.Load(&*env.vs, 1), shape.AttrWritable | shape.AttrEnumerable | shape.AttrConfigurable))
}

NewPlainObj(env: mut runtime.Env): word.Value {
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), shape.MaxInlineCap, 0, env.realm.Subspace(), 0)) else {
        return word.Undefined
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, closure.NoSlots[..]) else {
        return word.Undefined
    }
    return word.EncodeObjectUnchecked(o.idx)
}

StrEquals(env: mut runtime.Env, w: word.Value, expected: str): bool {
    if !word.IsString(w) {
        return false
    }
    b := StringWordBytes(env, w) else { return false }
    return BytesEq(b, expected.AsBytes())
}

test "temporal: runtime Temporal.Instant lifecycle, errors, rounding, TZif formatting, and GC survival" (sys: &System) {
    ok := try WithTemporalEnv(sys, fn(env: mut runtime.Env, a: &Arena, s: &System, ck: mut objstr.Checks) {
        _ = a
        _ = s
        t := runtime.ReserveTop(env, 4) else {
            Assert(false)
            return
        }
        defer runtime.Release(env, t)

        // 1. Constructor without `new` throws TypeError; valid BigInt succeeds
        bad_call := CallFn(env, FnInstantCtor, 1, true, word.Undefined, TNoArgs[..])
        Assert(ExpectThrows(env, bad_call, realm.IntrinsicId.TypeErrorProto))

        bi_epoch := string.NewString(env, "2024-03-10T07:00:00.123456789Z".AsBytes())
        t.Store(mut *env.vs, 0, bi_epoch)
        a_from: [1]word.Value = [t.Load(&*env.vs, 0)]
        inst := CallFn(env, FnInstantFrom, 1, false, word.Undefined, a_from[..])
        Assert(!word.IsSentinel(inst) && IsTemporalInstant(env, inst))
        t.Store(mut *env.vs, 0, inst)

        // 2. Getters: epochNanoseconds (BigInt) and epochMilliseconds (Number)
        ns_w := CallFn(env, FnInstantGetNs, 0, false, t.Load(&*env.vs, 0), TNoArgs[..])
        Assert(word.IsBigInt(ns_w))
        t.Store(mut *env.vs, 1, ns_w)
        // `new Temporal.Instant(ns)` constructs identical epoch instant
        a_ctor: [1]word.Value = [t.Load(&*env.vs, 1)]
        inst2 := CallConstruct(env, FnInstantCtor, a_ctor[..])
        Assert(!word.IsSentinel(inst2) && IsTemporalInstant(env, inst2))
        t.Store(mut *env.vs, 2, inst2)
        a_eq: [1]word.Value = [t.Load(&*env.vs, 2)]
        eq := CallFn(env, FnInstantEquals, 1, false, t.Load(&*env.vs, 0), a_eq[..])
        Assert(eq == word.True)

        // 3. Nursery GC mid-execution preserves Temporal.Instant and its BigInt [[EpochNanoseconds]]
        env.s.agent_cx.collect_due = 1
        runtime.Safepoint(env)
        s_after_gc := CallFn(env, FnInstantToString, 0, false, t.Load(&*env.vs, 0), TNoArgs[..])
        Assert(StrEquals(env, s_after_gc, "2024-03-10T07:00:00.123456789Z"))

        // 4. toString with TZif zone (`America/New_York` DST -> -04:00) and precision
        opts := NewPlainObj(env)
        t.Store(mut *env.vs, 3, opts)
        tz_s := string.NewString(env, "America/New_York".AsBytes())
        SetNamed(env, t.Load(&*env.vs, 3), "timeZone", tz_s)
        SetNamed(env, t.Load(&*env.vs, 3), "fractionalSecondDigits", word.BoxInt32(3))
        a_opts: [1]word.Value = [t.Load(&*env.vs, 3)]
        s_ny := CallFn(env, FnInstantToString, 0, false, t.Load(&*env.vs, 0), a_opts[..])
        Assert(StrEquals(env, s_ny, "2024-03-10T03:00:00.123-04:00"))

        // 5. add / subtract & day-unit rejection (RangeError)
        add_arg := string.NewString(env, "PT1H0.000000001S".AsBytes())
        t.Store(mut *env.vs, 1, add_arg)
        a_add: [1]word.Value = [t.Load(&*env.vs, 1)]
        added := CallFn(env, FnInstantAdd, 1, false, t.Load(&*env.vs, 0), a_add[..])
        Assert(IsTemporalInstant(env, added))
        t.Store(mut *env.vs, 1, added)
        s_add := CallFn(env, FnInstantToString, 0, false, t.Load(&*env.vs, 1), TNoArgs[..])
        Assert(StrEquals(env, s_add, "2024-03-10T08:00:00.12345679Z"))

        bad_day := string.NewString(env, "P1D".AsBytes())
        t.Store(mut *env.vs, 2, bad_day)
        a_bad_day: [1]word.Value = [t.Load(&*env.vs, 2)]
        Assert(ExpectThrows(env, CallFn(env, FnInstantAdd, 1, false, t.Load(&*env.vs, 0), a_bad_day[..]), realm.IntrinsicId.RangeErrorProto))

        // 6. round shorthand & compare
        unit_s := string.NewString(env, "second".AsBytes())
        t.Store(mut *env.vs, 2, unit_s)
        a_unit: [1]word.Value = [t.Load(&*env.vs, 2)]
        rounded := CallFn(env, FnInstantRound, 1, false, t.Load(&*env.vs, 0), a_unit[..])
        t.Store(mut *env.vs, 2, rounded)
        Assert(StrEquals(env, CallFn(env, FnInstantToJson, 0, false, t.Load(&*env.vs, 2), TNoArgs[..]), "2024-03-10T07:00:00Z"))
        a_cmp: [2]word.Value = [t.Load(&*env.vs, 0), t.Load(&*env.vs, 2)]
        cmp := CallFn(env, FnInstantCompare, 2, false, word.Undefined, a_cmp[..])
        Assert(cmp == word.BoxInt32(1))

        // 7. valueOf always throws TypeError; fromEpochMilliseconds rejects non-integral
        Assert(ExpectThrows(env, CallFn(env, FnInstantValueOf, 0, false, t.Load(&*env.vs, 0), TNoArgs[..]), realm.IntrinsicId.TypeErrorProto))
        bad_ms: [1]word.Value = [value.FromNumber(1.5)]
        Assert(ExpectThrows(env, CallFn(env, FnInstantFromMs, 1, false, word.Undefined, bad_ms[..]), realm.IntrinsicId.RangeErrorProto))

        // 8. Negative epochMilliseconds floor semantics (`-1n` -> `-1`)
        neg1 := I128ToBigIntWord(env, num.I128NegOne)
        t.Store(mut *env.vs, 2, neg1)
        a_neg1: [1]word.Value = [t.Load(&*env.vs, 2)]
        inst_neg1 := CallFn(env, FnInstantFromNs, 1, false, word.Undefined, a_neg1[..])
        t.Store(mut *env.vs, 2, inst_neg1)
        ms_neg1 := CallFn(env, FnInstantGetMs, 0, false, t.Load(&*env.vs, 2), TNoArgs[..])
        Assert(ms_neg1 == word.BoxInt32(-1))

        // 9. Temporal.Now.timeZoneId() and timeZone validation
        Assert(StrEquals(env, CallFn(env, FnNowTzId, 0, false, word.Undefined, TNoArgs[..]), "UTC"))
        bad_tz: [1]word.Value = [word.BoxInt32(42)]
        Assert(ExpectThrows(env, CallFn(env, FnNowZdtIso, 0, false, word.Undefined, bad_tz[..]), realm.IntrinsicId.TypeErrorProto))
        bad_tz2 := string.NewString(env, "Invalid/Zone".AsBytes())
        t.Store(mut *env.vs, 2, bad_tz2)
        a_bad_tz2: [1]word.Value = [t.Load(&*env.vs, 2)]
        Assert(ExpectThrows(env, CallFn(env, FnNowZdtIso, 0, false, word.Undefined, a_bad_tz2[..]), realm.IntrinsicId.RangeErrorProto))
        ck.That(true)
    })
    Assert(ok)
}

const TempFakeNowNs: i64 = 1710057600_123_456_789 // 2024-03-10T08:00:00.123456789Z

TempClockNowNs(host: ?dyn.SharedRef, ctx: u64): i64 {
    _ = host
    _ = ctx
    return TempFakeNowNs
}

TempClockTzId(host: ?dyn.SharedRef, ctx: u64, dst: mut []u8): int {
    _ = host
    _ = ctx
    s := "America/New_York".AsBytes()
    n := if s.Len() < dst.Len() { s.Len() } else { dst.Len() }
    for i in 0..n {
        dst[i] = s[i]
    }
    return n
}

test "O07A Temporal.Now wired to host ClockHooks (timeZoneId, instant, zonedDateTimeISO)" (sys: &System) {
    ok := try WithTemporalEnv(sys, fn(env: mut runtime.Env, a: &Arena, s: &System, ck: mut objstr.Checks) {
        _ = a
        _ = s
        env.clock = some(runtime.ClockHooks(
            host: none,
            ctx: 0,
            now_epoch_ns: some(TempClockNowNs),
            local_offset_sec: none,
            local_tz_id: some(TempClockTzId),
        ))
        t := runtime.ReserveTop(env, 2) else {
            Assert(false)
            return
        }
        defer runtime.Release(env, t)
        Assert(StrEquals(env, CallFn(env, FnNowTzId, 0, false, word.Undefined, TNoArgs[..]), "America/New_York"))
        inst := CallFn(env, FnNowInstant, 0, false, word.Undefined, TNoArgs[..])
        Assert(!word.IsSentinel(inst) && IsTemporalInstant(env, inst))
        t.Store(mut *env.vs, 0, inst)
        Assert(StrEquals(env, CallFn(env, FnInstantToString, 0, false, t.Load(&*env.vs, 0), TNoArgs[..]), "2024-03-10T08:00:00.123456789Z"))
        zdt := CallFn(env, FnNowZdtIso, 0, false, word.Undefined, TNoArgs[..])
        Assert(!word.IsSentinel(zdt) && word.IsObject(zdt))
        env.clock = none
        ck.That(true)
    })
    Assert(ok)
}
