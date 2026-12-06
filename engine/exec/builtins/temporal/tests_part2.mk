// Why: Temporal.Duration, PlainTime, PlainDate, PlainDateTime, and Instant.{until,since} must pass exactness, spec, and GC-survival checks.
//
// What: Unit tests for duration bounds/ISO limits and runtime tests for Duration, PlainTime, PlainDate, PlainDateTime, and Instant.until/since.
//
// How: Exercises exact integer/I128 math directly and runs native calls against a runtime.Env with moving nursery GC.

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
import oct_platform.vm
import runtime

const P2Secret: hash.Secret = hash.Secret(k0: 0x5041_5254_3254_454D, k1: 0x504F_5241_4C32_3032)
const P2Agent: u32 = 2
const P2NoArgs: [0]word.Value = []

const P2FnInstantCtor: u32 = 0
const P2FnInstantUntil: u32 = 1
const P2FnInstantSince: u32 = 2
const P2FnDurCtor: u32 = 3
const P2FnDurFrom: u32 = 4
const P2FnDurCompare: u32 = 5
const P2FnDurGetYears: u32 = 6
const P2FnDurGetSeconds: u32 = 7
const P2FnDurGetSign: u32 = 8
const P2FnDurGetBlank: u32 = 9
const P2FnDurNegated: u32 = 10
const P2FnDurAbs: u32 = 11
const P2FnDurWith: u32 = 12
const P2FnDurAdd: u32 = 13
const P2FnDurSub: u32 = 14
const P2FnDurRound: u32 = 15
const P2FnDurTotal: u32 = 16
const P2FnDurToString: u32 = 17
const P2FnDurToJson: u32 = 18
const P2FnDurValueOf: u32 = 19
const P2FnPtCtor: u32 = 20
const P2FnPtFrom: u32 = 21
const P2FnPtCompare: u32 = 22
const P2FnPtGetHour: u32 = 23
const P2FnPtGetMinute: u32 = 24
const P2FnPtGetSecond: u32 = 25
const P2FnPtGetNs: u32 = 26
const P2FnPtWith: u32 = 27
const P2FnPtAdd: u32 = 28
const P2FnPtSub: u32 = 29
const P2FnPtUntil: u32 = 30
const P2FnPtSince: u32 = 31
const P2FnPtRound: u32 = 32
const P2FnPtEquals: u32 = 33
const P2FnPtToString: u32 = 34
const P2FnPtValueOf: u32 = 35
const P2FnPdCtor: u32 = 36
const P2FnPdFrom: u32 = 37
const P2FnPdCompare: u32 = 38
const P2FnPdGetYear: u32 = 39
const P2FnPdGetMonth: u32 = 40
const P2FnPdGetDay: u32 = 41
const P2FnPdGetCal: u32 = 42
const P2FnPdGetEra: u32 = 43
const P2FnPdGetMonthCode: u32 = 44
const P2FnPdGetWeek: u32 = 45
const P2FnPdGetInLeap: u32 = 46
const P2FnPdWith: u32 = 47
const P2FnPdWithCal: u32 = 48
const P2FnPdAdd: u32 = 49
const P2FnPdSub: u32 = 50
const P2FnPdUntil: u32 = 51
const P2FnPdSince: u32 = 52
const P2FnPdEquals: u32 = 53
const P2FnPdToPdt: u32 = 54
const P2FnPdToString: u32 = 55
const P2FnPdValueOf: u32 = 56
const P2FnPdtCtor: u32 = 57
const P2FnPdtFrom: u32 = 58
const P2FnPdtCompare: u32 = 59
const P2FnPdtGetYear: u32 = 60
const P2FnPdtGetHour: u32 = 61
const P2FnPdtGetMonthCode: u32 = 62
const P2FnPdtWith: u32 = 63
const P2FnPdtWithPt: u32 = 64
const P2FnPdtAdd: u32 = 65
const P2FnPdtUntil: u32 = 66
const P2FnPdtRound: u32 = 67
const P2FnPdtToPd: u32 = 68
const P2FnPdtToPt: u32 = 69
const P2FnPdtToString: u32 = 70
const P2FnPdtValueOf: u32 = 71

const P2TestNatives: [72]runtime.NativeFn = [
    TemporalInstantConstructor,
    TemporalInstantProtoUntil,
    TemporalInstantProtoSince,
    TemporalDurationConstructor,
    TemporalDurationFrom,
    TemporalDurationCompare,
    TemporalDurationProtoYearsGet,
    TemporalDurationProtoSecondsGet,
    TemporalDurationProtoSignGet,
    TemporalDurationProtoBlankGet,
    TemporalDurationProtoNegated,
    TemporalDurationProtoAbs,
    TemporalDurationProtoWith,
    TemporalDurationProtoAdd,
    TemporalDurationProtoSubtract,
    TemporalDurationProtoRound,
    TemporalDurationProtoTotal,
    TemporalDurationProtoToString,
    TemporalDurationProtoToJSON,
    TemporalDurationProtoValueOf,
    TemporalPlainTimeConstructor,
    TemporalPlainTimeFrom,
    TemporalPlainTimeCompare,
    TemporalPlainTimeProtoHourGet,
    TemporalPlainTimeProtoMinuteGet,
    TemporalPlainTimeProtoSecondGet,
    TemporalPlainTimeProtoNanosecondGet,
    TemporalPlainTimeProtoWith,
    TemporalPlainTimeProtoAdd,
    TemporalPlainTimeProtoSubtract,
    TemporalPlainTimeProtoUntil,
    TemporalPlainTimeProtoSince,
    TemporalPlainTimeProtoRound,
    TemporalPlainTimeProtoEquals,
    TemporalPlainTimeProtoToString,
    TemporalPlainTimeProtoValueOf,
    TemporalPlainDateConstructor,
    TemporalPlainDateFrom,
    TemporalPlainDateCompare,
    TemporalPlainDateProtoYearGet,
    TemporalPlainDateProtoMonthGet,
    TemporalPlainDateProtoDayGet,
    TemporalPlainDateProtoCalendarIdGet,
    TemporalPlainDateProtoEraGet,
    TemporalPlainDateProtoMonthCodeGet,
    TemporalPlainDateProtoWeekOfYearGet,
    TemporalPlainDateProtoInLeapYearGet,
    TemporalPlainDateProtoWith,
    TemporalPlainDateProtoWithCalendar,
    TemporalPlainDateProtoAdd,
    TemporalPlainDateProtoSubtract,
    TemporalPlainDateProtoUntil,
    TemporalPlainDateProtoSince,
    TemporalPlainDateProtoEquals,
    TemporalPlainDateProtoToPlainDateTime,
    TemporalPlainDateProtoToString,
    TemporalPlainDateProtoValueOf,
    TemporalPlainDateTimeConstructor,
    TemporalPlainDateTimeFrom,
    TemporalPlainDateTimeCompare,
    TemporalPlainDateTimeProtoYearGet,
    TemporalPlainDateTimeProtoHourGet,
    TemporalPlainDateTimeProtoMonthCodeGet,
    TemporalPlainDateTimeProtoWith,
    TemporalPlainDateTimeProtoWithPlainTime,
    TemporalPlainDateTimeProtoAdd,
    TemporalPlainDateTimeProtoUntil,
    TemporalPlainDateTimeProtoRound,
    TemporalPlainDateTimeProtoToPlainDate,
    TemporalPlainDateTimeProtoToPlainTime,
    TemporalPlainDateTimeProtoToString,
    TemporalPlainDateTimeProtoValueOf,
]

type P2Body = fn(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut objstr.Checks): void

view struct P2Run {
    body: P2Body
    sys: &System
    ck: objstr.Checks
}

P2WithEnv(sys: &System, body: P2Body): objstr.HeapError!bool {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var no_input: [1]u8 = [0]
    var run := P2Run(body: body, sys: sys, ck: objstr.Checks.New())
    try objstr.RunOnHeap(&a, no_input[0..0], P2Secret, P2EnvOnHeap, mut run)
    return run.ck.AllHeld()
}

P2EnvOnHeap(input: []u8, a: &Arena, s: mut objstr.StrHeap, henv: &objstr.HeapEnv, run: mut P2Run): objstr.HeapError!void {
    _ = input
    var ss_store := trusted.ClusterTrustedAlloc.New(henv.pool, trusted.UnlimitedTrustedBytes)
    defer { _ = ss_store.Release() }
    var ss := try shape.ShapeSpace.New(henv.pool, &ss_store, 4096, 64, cx.NoChecksHooks)
    defer { _ = ss.Release() }
    var talloc := trusted.AgentTrustedAlloc.New(henv.pool, 262_144)
    defer { _ = talloc.Release() }
    s.agent_cx.agent_id = P2Agent
    var agent := try shape.AgentShapes.New(&talloc, s.state, P2Agent)
    defer agent.Release()
    var cyc := try halo.OldCycle.New(a, henv.pool, P2Agent, s.old.SweepEpoch(), 1024)
    defer cyc.Release()
    var r1 := try realm.Realm.New(a, &ss, none, 1, 0, P2Agent, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), P2Secret)
    defer r1.Release()
    names := try runtime.InternNames(mut *s, henv.atoms)
    var vs := try stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes)
    defer vs.Release()
    var ct := try trusted.CodeTable.New(1024, 1024)
    defer ct.Release()
    if !runtime.StartAgentLimits(mut *s.agent_cx, henv.pk, &vs) {
        fail vm.Unsupported
    }
    fns := P2TestNatives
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
    P2InstallIntrinsics(mut env)
    run.body(mut env, a, run.sys, mut run.ck)
}

P2MakeProto(env: mut runtime.Env, proto_id: ?realm.IntrinsicId): word.Value {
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

P2MakeFn(env: mut runtime.Env, idx: u32, name: str, length: u8, ctor: bool): word.Value {
    atom := env.s.InternBytes(env.atoms, name.AsBytes()) else { return word.Undefined }
    var h := runtime.HeapOf(mut *env.s)
    return runtime.NewBuiltinFunctionOn(mut h, env.ss, env.realm.Subspace(), &env.names, env.natives.Index(idx), atom, u32(length), ctor) else {
        word.Undefined
    }
}

P2InstallIntrinsics(env: mut runtime.Env) {
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.ObjectProto, P2MakeProto(env, none))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.FunctionProto, P2MakeProto(env, some(realm.IntrinsicId.ObjectProto)))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.ErrorProto, P2MakeProto(env, some(realm.IntrinsicId.ObjectProto)))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.TypeErrorProto, P2MakeProto(env, some(realm.IntrinsicId.ErrorProto)))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.RangeErrorProto, P2MakeProto(env, some(realm.IntrinsicId.ErrorProto)))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.SyntaxErrorProto, P2MakeProto(env, some(realm.IntrinsicId.ErrorProto)))

    _ = env.realm.SetIntrinsic(realm.IntrinsicId.TemporalInstantProto, P2MakeProto(env, some(realm.IntrinsicId.ObjectProto)))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.TemporalInstant, P2MakeFn(env, P2FnInstantCtor, "Instant", 1, true))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.TemporalDurationProto, P2MakeProto(env, some(realm.IntrinsicId.ObjectProto)))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.TemporalDuration, P2MakeFn(env, P2FnDurCtor, "Duration", 0, true))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.TemporalPlainTimeProto, P2MakeProto(env, some(realm.IntrinsicId.ObjectProto)))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.TemporalPlainTime, P2MakeFn(env, P2FnPtCtor, "PlainTime", 0, true))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.TemporalPlainDateProto, P2MakeProto(env, some(realm.IntrinsicId.ObjectProto)))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.TemporalPlainDate, P2MakeFn(env, P2FnPdCtor, "PlainDate", 3, true))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.TemporalPlainDateTimeProto, P2MakeProto(env, some(realm.IntrinsicId.ObjectProto)))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.TemporalPlainDateTime, P2MakeFn(env, P2FnPdtCtor, "PlainDateTime", 3, true))
}

P2CallFn(env: mut runtime.Env, idx: u32, length: u8, ctor: bool, this: word.Value, args: []word.Value): word.Value {
    t := runtime.ReserveTop(env, 2) else { return word.Exc }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, this)
    fn_w := P2MakeFn(env, idx, "f", length, ctor)
    t.Store(mut *env.vs, 1, fn_w)
    return runtime.Call(env, t.Load(&*env.vs, 1), t.Load(&*env.vs, 0), args)
}

P2CallConstruct(env: mut runtime.Env, idx: u32, args: []word.Value): word.Value {
    t := runtime.ReserveTop(env, 1) else { return word.Exc }
    defer runtime.Release(env, t)
    fn_w := P2MakeFn(env, idx, "Ctor", 0, true)
    t.Store(mut *env.vs, 0, fn_w)
    return runtime.Construct(env, t.Load(&*env.vs, 0), args, t.Load(&*env.vs, 0))
}

P2ExpectThrows(env: mut runtime.Env, res: word.Value, expected_proto: realm.IntrinsicId): bool {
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

P2SetNamed(env: mut runtime.Env, obj: word.Value, name: str, val: word.Value) {
    t := runtime.ReserveTop(env, 2) else { return }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, obj)
    t.Store(mut *env.vs, 1, val)
    atom := env.s.InternBytes(env.atoms, name.AsBytes()) else { return }
    _ = runtime.DefineOwnProperty(env, word.RefIndex(t.Load(&*env.vs, 0)), prop.AtomPropertyKey(env.s.Cells(), atom), &runtime.DataDescriptor(t.Load(&*env.vs, 1), shape.AttrWritable | shape.AttrEnumerable | shape.AttrConfigurable))
}

P2StrEq(env: mut runtime.Env, v: word.Value, expected: str): bool {
    if !word.IsString(v) {
        return false
    }
    b := StringWordBytes(env, v) else { return false }
    return BytesEq(b, expected.AsBytes())
}

// --- Pure unit & exactness tests (zero f64 double arithmetic) ---

test "temporal: part 2 BI9 exactness, duration bounds, ISO limits, and calendars" {
    // 1. Duration validation boundaries (2^32 - 1 for calendar fields; MaxTimeDuration for time fields).
    var d := ZeroDurationRecord()
    Assert(DurationSign(&d) == 0 && IsValidDuration(&d))

    d.years = num.I128.FromI64(MaxCalendarDurationField)
    Assert(IsValidDuration(&d) && DurationSign(&d) == 1)
    d.years = num.I128.FromI64(MaxCalendarDurationField + 1)
    Assert(!IsValidDuration(&d))

    var d_mixed := ZeroDurationRecord()
    d_mixed.days = num.I128.FromI64(1)
    d_mixed.nanoseconds = num.I128.FromI64(-1)
    Assert(!IsValidDuration(&d_mixed))

    var d_max_t := ZeroDurationRecord()
    d_max_t.days = num.I128.FromI64(104_249_991_374)
    d_max_t.seconds = num.I128.FromI64(27_391)
    d_max_t.nanoseconds = num.I128.FromI64(999_999_999)
    Assert(IsValidDuration(&d_max_t))
    d_max_t.nanoseconds = num.I128.FromI64(1_000_000_000)
    Assert(!IsValidDuration(&d_max_t))

    // 2. Bit-exact IEEE-754 conversion via RationalI128ToF64 / I128ToF64 (no f64 math).
    Assert(I128ToF64(num.I128Zero).Bits() == 0)
    Assert(I128ToF64(num.I128.FromI64(1)).Bits() == 0x3FF0_0000_0000_0000)
    Assert(I128ToF64(num.I128.FromI64(-1)).Bits() == 0xBFF0_0000_0000_0000)
    Assert(RationalI128ToF64(num.I128.FromI64(1), num.I128.FromI64(2)).Bits() == 0x3FE0_0000_0000_0000)
    // Ties-to-even at 2^53 boundary: (2^53 + 1) -> 2^53, (2^53 + 3) -> 2^53 + 4.
    tie_even := num.I128.FromI64(9_007_199_254_740_993)
    tie_odd := num.I128.FromI64(9_007_199_254_740_995)
    Assert(I128ToF64(tie_even).Bits() == 0x4340_0000_0000_0000)
    Assert(I128ToF64(tie_odd).Bits() == 0x4340_0000_0000_0002)
    // Check non-binary repeating fraction 1/3 exact IEEE-754 representation (no f64 intermediate).
    Assert(RationalI128ToF64(num.I128.FromI64(1), num.I128.FromI64(3)).Bits() == 0x3FD5_5555_5555_5555)

    // 3. ISODateWithinLimits & ISOWeekOfYear & O(1) CalendarISODateUntil.
    Assert(ISODateWithinLimits(ISODate(year: -271_821, month: 4, day: 19)))
    Assert(!ISODateWithinLimits(ISODate(year: -271_821, month: 4, day: 18)))
    Assert(ISODateWithinLimits(ISODate(year: 275_760, month: 9, day: 13)))
    Assert(!ISODateWithinLimits(ISODate(year: 275_760, month: 9, day: 14)))
    // 2021-01-01 was Friday -> ISO week 53 of 2020.
    wk := ISOWeekOfYear(ISODate(year: 2021, month: 1, day: 1))
    Assert(wk.year == 2020 && wk.week == 53)
    // 2020-01-31 to 2024-03-01 in years -> 4 years, 1 month, 1 day? Check: 2020-01-31 + 4y = 2024-01-31 + 1m = 2024-02-29 + 1d = 2024-03-01.
    diff_ym := CalendarISODateUntil(ISODate(year: 2020, month: 1, day: 31), ISODate(year: 2024, month: 3, day: 1), TemporalUnit.Year)
    Assert(diff_ym.years == 4 && diff_ym.months == 1 && diff_ym.days == 1)

    // 4. ParseTemporalTimeString disambiguation against YearMonth / MonthDay.
    if t1 := ParseTemporalTimeString(b"05:24") { Assert(t1.hour == 5 && t1.minute == 24) } else { Assert(false) }
    if t2 := ParseTemporalTimeString(b"T0524") { Assert(t2.hour == 5 && t2.minute == 24) } else { Assert(false) }
    if t3 := ParseTemporalTimeString(b"2020-01") {
        _ = t3
        Assert(false)
    }
    if t4 := ParseTemporalTimeString(b"05-24") {
        _ = t4
        Assert(false)
    }

    // 5. RoundRelativeDuration & TotalRelativeDuration exactness.
    var dt_rel := ZeroDurationRecord()
    dt_rel.hours = num.I128.FromI64(36)
    tot := TotalRelativeDuration(&dt_rel, none, TemporalUnit.Day) else {
        Assert(false)
        return
    }
    Assert(tot.Bits() == 0x3FF8_0000_0000_0000) // exact 1.5
    rd := RoundRelativeDuration(&dt_rel, none, TemporalUnit.Day, TemporalUnit.Day, 1, RoundingMode.HalfExpand) else {
        Assert(false)
        return
    }
    two := num.I128.FromI64(2)
    Assert(rd.days.Eq(&two) && rd.hours.IsZero())
}

// --- Runtime & GC-survival tests ---

test "temporal: Duration runtime lifecycle, Instant.until, and GC survival" (sys: &System) {
    ok := try P2WithEnv(sys, fn(env: mut runtime.Env, a: &Arena, s2: &System, ck: mut objstr.Checks) {
        _ = a
        _ = s2
        t := runtime.ReserveTop(env, 4) else {
            Assert(false)
            return
        }
        defer runtime.Release(env, t)

        // Construct Duration with large >i32 seconds (BigInt slot) and verify GC survival!
        var ctor_args: [10]word.Value = [
            word.BoxInt32(0),
            word.BoxInt32(0),
            word.BoxInt32(0),
            word.BoxInt32(1),
            word.BoxInt32(0),
            word.BoxInt32(0),
            word.Box(Cast[f64](5_000_000_000)),
            word.BoxInt32(0),
            word.BoxInt32(0),
            word.BoxInt32(123),
        ]
        dur := P2CallConstruct(env, P2FnDurCtor, ctor_args[..])
        Assert(IsTemporalDuration(env, dur))
        t.Store(mut *env.vs, 0, dur)

        // Force nursery GC before reading slots & calling methods.
        env.s.agent_cx.collect_due = 1
        runtime.Safepoint(env)

        secs := P2CallFn(env, P2FnDurGetSeconds, 0, false, t.Load(&*env.vs, 0), P2NoArgs[..])
        Assert(word.IsDouble(secs) && word.UnboxDouble(secs) == 5_000_000_000.0)
        sign_v := P2CallFn(env, P2FnDurGetSign, 0, false, t.Load(&*env.vs, 0), P2NoArgs[..])
        Assert(word.IsInt32(sign_v) && word.UnboxInt32(sign_v) == 1)

        // Instant.prototype.until / since returns real Temporal.Duration!
        t.Store(mut *env.vs, 1, CreateTemporalInstant(env, &t, num.I128.FromI64(1_000_000_000_000), word.Undefined, 2, 3))
        t.Store(mut *env.vs, 2, CreateTemporalInstant(env, &t, num.I128.FromI64(1_003_500_000_000), word.Undefined, 3, 3))
        var diff_args: [1]word.Value = [t.Load(&*env.vs, 2)]
        inst_dur := P2CallFn(env, P2FnInstantUntil, 1, false, t.Load(&*env.vs, 1), diff_args[..])
        Assert(IsTemporalDuration(env, inst_dur))
        t.Store(mut *env.vs, 2, inst_dur)
        Assert(P2StrEq(env, P2CallFn(env, P2FnDurToString, 0, false, t.Load(&*env.vs, 2), P2NoArgs[..]), "PT3.5S"))

        // Duration.prototype.with({ seconds: 4 }) -> "PT4.5S".
        t.Store(mut *env.vs, 1, P2MakeProto(env, some(realm.IntrinsicId.ObjectProto)))
        P2SetNamed(env, t.Load(&*env.vs, 1), "seconds", word.BoxInt32(4))
        var with_args: [1]word.Value = [t.Load(&*env.vs, 1)]
        dur2 := P2CallFn(env, P2FnDurWith, 1, false, t.Load(&*env.vs, 2), with_args[..])
        Assert(P2StrEq(env, P2CallFn(env, P2FnDurToString, 0, false, dur2, P2NoArgs[..]), "PT4.5S"))

        // Duration.prototype.valueOf throws TypeError.
        Assert(P2ExpectThrows(env, P2CallFn(env, P2FnDurValueOf, 0, false, t.Load(&*env.vs, 0), P2NoArgs[..]), realm.IntrinsicId.TypeErrorProto))
        ck.That(true)
    })
    Assert(ok)
}

test "temporal: PlainTime, PlainDate, PlainDateTime runtime lifecycle and GC survival" (sys: &System) {
    ok := try P2WithEnv(sys, fn(env: mut runtime.Env, a: &Arena, s2: &System, ck: mut objstr.Checks) {
        _ = a
        _ = s2
        t := runtime.ReserveTop(env, 4) else {
            Assert(false)
            return
        }
        defer runtime.Release(env, t)

        // PlainTime
        pt_str := string.NewString(env, "23:45:12.123456789".AsBytes())
        t.Store(mut *env.vs, 0, pt_str)
        var pt_from_args: [1]word.Value = [t.Load(&*env.vs, 0)]
        pt := P2CallFn(env, P2FnPtFrom, 1, false, word.Undefined, pt_from_args[..])
        Assert(IsTemporalPlainTime(env, pt))
        t.Store(mut *env.vs, 0, pt)

        // PlainDate
        pd_str := string.NewString(env, "2024-02-29".AsBytes())
        t.Store(mut *env.vs, 1, pd_str)
        var pd_from_args: [1]word.Value = [t.Load(&*env.vs, 1)]
        pd := P2CallFn(env, P2FnPdFrom, 1, false, word.Undefined, pd_from_args[..])
        Assert(IsTemporalPlainDate(env, pd))
        t.Store(mut *env.vs, 1, pd)

        // PlainDateTime
        var pdt_args: [1]word.Value = [t.Load(&*env.vs, 0)]
        pdt := P2CallFn(env, P2FnPdToPdt, 1, false, t.Load(&*env.vs, 1), pdt_args[..])
        Assert(IsTemporalPlainDateTime(env, pdt))
        t.Store(mut *env.vs, 2, pdt)

        // Force nursery GC!
        env.s.agent_cx.collect_due = 1
        runtime.Safepoint(env)

        // Verify getters & operations survive GC cleanly.
        Assert(P2StrEq(env, P2CallFn(env, P2FnPtToString, 0, false, t.Load(&*env.vs, 0), P2NoArgs[..]), "23:45:12.123456789"))
        Assert(P2StrEq(env, P2CallFn(env, P2FnPdGetCal, 0, false, t.Load(&*env.vs, 1), P2NoArgs[..]), "iso8601"))
        Assert(word.IsUndefined(P2CallFn(env, P2FnPdGetEra, 0, false, t.Load(&*env.vs, 1), P2NoArgs[..])))
        Assert(P2StrEq(env, P2CallFn(env, P2FnPdGetMonthCode, 0, false, t.Load(&*env.vs, 1), P2NoArgs[..]), "M02"))
        Assert(P2CallFn(env, P2FnPdGetInLeap, 0, false, t.Load(&*env.vs, 1), P2NoArgs[..]) == word.True)
        Assert(P2StrEq(env, P2CallFn(env, P2FnPdtToString, 0, false, t.Load(&*env.vs, 2), P2NoArgs[..]), "2024-02-29T23:45:12.123456789"))

        // Reject unknown calendar with RangeError.
        t.Store(mut *env.vs, 3, string.NewString(env, "gregory".AsBytes()))
        var bad_cal_args: [1]word.Value = [t.Load(&*env.vs, 3)]
        Assert(P2ExpectThrows(env, P2CallFn(env, P2FnPdWithCal, 1, false, t.Load(&*env.vs, 1), bad_cal_args[..]), realm.IntrinsicId.RangeErrorProto))

        // PlainDate.add("P1Y") -> 2025-02-28 (constrain).
        t.Store(mut *env.vs, 3, string.NewString(env, "P1Y".AsBytes()))
        var add_args: [1]word.Value = [t.Load(&*env.vs, 3)]
        pd2 := P2CallFn(env, P2FnPdAdd, 1, false, t.Load(&*env.vs, 1), add_args[..])
        t.Store(mut *env.vs, 3, pd2)
        Assert(P2StrEq(env, P2CallFn(env, P2FnPdToString, 0, false, t.Load(&*env.vs, 3), P2NoArgs[..]), "2025-02-28"))

        // valueOf throws TypeError on all three.
        Assert(P2ExpectThrows(env, P2CallFn(env, P2FnPtValueOf, 0, false, t.Load(&*env.vs, 0), P2NoArgs[..]), realm.IntrinsicId.TypeErrorProto))
        Assert(P2ExpectThrows(env, P2CallFn(env, P2FnPdValueOf, 0, false, t.Load(&*env.vs, 1), P2NoArgs[..]), realm.IntrinsicId.TypeErrorProto))
        Assert(P2ExpectThrows(env, P2CallFn(env, P2FnPdtValueOf, 0, false, t.Load(&*env.vs, 2), P2NoArgs[..]), realm.IntrinsicId.TypeErrorProto))
        ck.That(true)
    })
    Assert(ok)
}
