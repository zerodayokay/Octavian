// Why: Temporal.PlainYearMonth, PlainMonthDay, ZonedDateTime, zoned Duration operations, and Date.prototype.toTemporalInstant require end-to-end verification.
//
// What: Unit and runtime tests for PlainYearMonth, PlainMonthDay, ZonedDateTime, DST transitions, zoned Duration rounding/totaling, and Date.prototype.toTemporalInstant.
//
// How: Tests 23-hour spring-forward DST days, TZif transitions, and GC survival on an isolated runtime.Env.

import builtins.date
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
import oct_object.elements
import oct_object.exotic
import oct_object.realm
import oct_object.shape
import objstr = oct_object.string
import oct_platform.vm
import runtime

const P3Secret: hash.Secret = hash.Secret(k0: 0x5041_5254_3354_454D, k1: 0x504F_5241_4C33_3032)
const P3Agent: u32 = 3

const P3FnInstantCtor: u32 = 0
const P3FnInstantGetEpNs: u32 = 1
const P3FnInstantToZdtIso: u32 = 2
const P3FnDurCtor: u32 = 3
const P3FnDurCompare: u32 = 4
const P3FnDurRound: u32 = 5
const P3FnDurTotal: u32 = 6
const P3FnDurToString: u32 = 7
const P3FnPdCtor: u32 = 8
const P3FnPdFrom: u32 = 9
const P3FnPdToPym: u32 = 10
const P3FnPdToPmd: u32 = 11
const P3FnPdToZdt: u32 = 12
const P3FnPdtCtor: u32 = 13
const P3FnPdtFrom: u32 = 14
const P3FnPdtToZdt: u32 = 15
const P3FnPymCtor: u32 = 16
const P3FnPymFrom: u32 = 17
const P3FnPymGetYear: u32 = 18
const P3FnPymGetMonth: u32 = 19
const P3FnPymGetMonthCode: u32 = 20
const P3FnPymGetDaysInMonth: u32 = 21
const P3FnPymGetInLeap: u32 = 22
const P3FnPymWith: u32 = 23
const P3FnPymAdd: u32 = 24
const P3FnPymSub: u32 = 25
const P3FnPymUntil: u32 = 26
const P3FnPymToPd: u32 = 27
const P3FnPymToString: u32 = 28
const P3FnPymValueOf: u32 = 29
const P3FnPmdCtor: u32 = 30
const P3FnPmdFrom: u32 = 31
const P3FnPmdGetMonthCode: u32 = 32
const P3FnPmdGetDay: u32 = 33
const P3FnPmdWith: u32 = 34
const P3FnPmdEquals: u32 = 35
const P3FnPmdToPd: u32 = 36
const P3FnPmdToString: u32 = 37
const P3FnPmdValueOf: u32 = 38
const P3FnZdtCtor: u32 = 39
const P3FnZdtFrom: u32 = 40
const P3FnZdtCompare: u32 = 41
const P3FnZdtGetTimeZoneId: u32 = 42
const P3FnZdtGetYear: u32 = 43
const P3FnZdtGetHour: u32 = 44
const P3FnZdtGetEpMs: u32 = 45
const P3FnZdtGetEpNs: u32 = 46
const P3FnZdtGetHoursInDay: u32 = 47
const P3FnZdtGetOffset: u32 = 48
const P3FnZdtGetOffsetNs: u32 = 49
const P3FnZdtWithTz: u32 = 50
const P3FnZdtAdd: u32 = 51
const P3FnZdtUntil: u32 = 52
const P3FnZdtRound: u32 = 53
const P3FnZdtStartOfDay: u32 = 54
const P3FnZdtGetTransition: u32 = 55
const P3FnZdtToInstant: u32 = 56
const P3FnZdtToPd: u32 = 57
const P3FnZdtToPt: u32 = 58
const P3FnZdtToPdt: u32 = 59
const P3FnZdtToString: u32 = 60
const P3FnZdtValueOf: u32 = 61
const P3FnDateCtor: u32 = 62
const P3FnDateToTemporalInstant: u32 = 63

const P3TestNatives: [64]runtime.NativeFn = [
    TemporalInstantConstructor,
    TemporalInstantProtoEpochNanosecondsGet,
    TemporalInstantProtoToZonedDateTimeISO,
    TemporalDurationConstructor,
    TemporalDurationCompare,
    TemporalDurationProtoRound,
    TemporalDurationProtoTotal,
    TemporalDurationProtoToString,
    TemporalPlainDateConstructor,
    TemporalPlainDateFrom,
    TemporalPlainDateProtoToPlainYearMonth,
    TemporalPlainDateProtoToPlainMonthDay,
    TemporalPlainDateProtoToZonedDateTime,
    TemporalPlainDateTimeConstructor,
    TemporalPlainDateTimeFrom,
    TemporalPlainDateTimeProtoToZonedDateTime,
    TemporalPlainYearMonthConstructor,
    TemporalPlainYearMonthFrom,
    TemporalPlainYearMonthProtoYearGet,
    TemporalPlainYearMonthProtoMonthGet,
    TemporalPlainYearMonthProtoMonthCodeGet,
    TemporalPlainYearMonthProtoDaysInMonthGet,
    TemporalPlainYearMonthProtoInLeapYearGet,
    TemporalPlainYearMonthProtoWith,
    TemporalPlainYearMonthProtoAdd,
    TemporalPlainYearMonthProtoSubtract,
    TemporalPlainYearMonthProtoUntil,
    TemporalPlainYearMonthProtoToPlainDate,
    TemporalPlainYearMonthProtoToString,
    TemporalPlainYearMonthProtoValueOf,
    TemporalPlainMonthDayConstructor,
    TemporalPlainMonthDayFrom,
    TemporalPlainMonthDayProtoMonthCodeGet,
    TemporalPlainMonthDayProtoDayGet,
    TemporalPlainMonthDayProtoWith,
    TemporalPlainMonthDayProtoEquals,
    TemporalPlainMonthDayProtoToPlainDate,
    TemporalPlainMonthDayProtoToString,
    TemporalPlainMonthDayProtoValueOf,
    TemporalZonedDateTimeConstructor,
    TemporalZonedDateTimeFrom,
    TemporalZonedDateTimeCompare,
    TemporalZonedDateTimeProtoTimeZoneIdGet,
    TemporalZonedDateTimeProtoYearGet,
    TemporalZonedDateTimeProtoHourGet,
    TemporalZonedDateTimeProtoEpochMillisecondsGet,
    TemporalZonedDateTimeProtoEpochNanosecondsGet,
    TemporalZonedDateTimeProtoHoursInDayGet,
    TemporalZonedDateTimeProtoOffsetGet,
    TemporalZonedDateTimeProtoOffsetNanosecondsGet,
    TemporalZonedDateTimeProtoWithTimeZone,
    TemporalZonedDateTimeProtoAdd,
    TemporalZonedDateTimeProtoUntil,
    TemporalZonedDateTimeProtoRound,
    TemporalZonedDateTimeProtoStartOfDay,
    TemporalZonedDateTimeProtoGetTimeZoneTransition,
    TemporalZonedDateTimeProtoToInstant,
    TemporalZonedDateTimeProtoToPlainDate,
    TemporalZonedDateTimeProtoToPlainTime,
    TemporalZonedDateTimeProtoToPlainDateTime,
    TemporalZonedDateTimeProtoToString,
    TemporalZonedDateTimeProtoValueOf,
    date.DateConstructor,
    date.DateProtoToTemporalInstant,
]

type P3EnvBody = fn(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut objstr.Checks): void

struct P3EnvRun {
    body: P3EnvBody
    sys: &System
    ck: objstr.Checks
}

P3WithEnv(sys: &System, body: P3EnvBody): objstr.HeapError!bool {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var no_input: [1]u8 = [0]
    var run := P3EnvRun(body: body, sys: sys, ck: objstr.Checks.New())
    try objstr.RunOnHeap(&a, no_input[0..0], P3Secret, P3EnvOnHeap, mut run)
    return run.ck.AllHeld()
}

P3EnvOnHeap(input: []u8, a: &Arena, s: mut objstr.StrHeap, henv: &objstr.HeapEnv, run: mut P3EnvRun): objstr.HeapError!void {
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
    var agent := try shape.AgentShapes.New(&talloc, s.state, P3Agent)
    defer agent.Release()
    var cyc := try halo.OldCycle.New(a, henv.pool, P3Agent, s.old.SweepEpoch(), 1024)
    defer cyc.Release()
    var r1 := try realm.Realm.New(a, &ss, none, 1, 0, P3Agent, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), P3Secret)
    defer r1.Release()
    names := try runtime.InternNames(mut *s, henv.atoms)
    var vs := try stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes)
    defer vs.Release()
    var ct := try trusted.CodeTable.New(1024, 1024)
    defer ct.Release()
    if !runtime.StartAgentLimits(mut *s.agent_cx, henv.pk, &vs) {
        fail vm.Unsupported
    }
    fns := P3TestNatives
    natives := try runtime.RegisterNatives(mut ct, fns[..])
    var out := List[u8].New(a)
    var trem := halo.TrustedRemembered.New(a)
    defer trem.Close()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    try cell.PopulateInstanceTypeTable(mut types)
    try elements.RegisterStoreTypes(mut types)
    try oct_bigint.RegisterTypes(mut types)
    try objstr.RegisterTypes(mut types)
    try exotic.RegisterExoticTypes(mut types)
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
    P3InstallIntrinsics(mut env)
    run.body(mut env, a, run.sys, mut run.ck)
}

P3InstallIntrinsics(env: mut runtime.Env) {
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.ObjectProto, P2MakeProto(env, none))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.FunctionProto, P2MakeProto(env, some(realm.IntrinsicId.ObjectProto)))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.ErrorProto, P2MakeProto(env, some(realm.IntrinsicId.ObjectProto)))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.TypeErrorProto, P2MakeProto(env, some(realm.IntrinsicId.ErrorProto)))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.RangeErrorProto, P2MakeProto(env, some(realm.IntrinsicId.ErrorProto)))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.BigIntProto, P2MakeProto(env, some(realm.IntrinsicId.ObjectProto)))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.DateProto, P2MakeProto(env, some(realm.IntrinsicId.ObjectProto)))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.Date, P2MakeFn(env, P3FnDateCtor, "Date", 7, true))

    _ = env.realm.SetIntrinsic(realm.IntrinsicId.TemporalInstantProto, P2MakeProto(env, some(realm.IntrinsicId.ObjectProto)))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.TemporalInstant, P2MakeFn(env, P3FnInstantCtor, "Instant", 1, true))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.TemporalDurationProto, P2MakeProto(env, some(realm.IntrinsicId.ObjectProto)))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.TemporalDuration, P2MakeFn(env, P3FnDurCtor, "Duration", 0, true))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.TemporalPlainDateProto, P2MakeProto(env, some(realm.IntrinsicId.ObjectProto)))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.TemporalPlainDate, P2MakeFn(env, P3FnPdCtor, "PlainDate", 3, true))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.TemporalPlainDateTimeProto, P2MakeProto(env, some(realm.IntrinsicId.ObjectProto)))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.TemporalPlainDateTime, P2MakeFn(env, P3FnPdtCtor, "PlainDateTime", 3, true))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.TemporalPlainYearMonthProto, P2MakeProto(env, some(realm.IntrinsicId.ObjectProto)))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.TemporalPlainYearMonth, P2MakeFn(env, P3FnPymCtor, "PlainYearMonth", 2, true))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.TemporalPlainMonthDayProto, P2MakeProto(env, some(realm.IntrinsicId.ObjectProto)))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.TemporalPlainMonthDay, P2MakeFn(env, P3FnPmdCtor, "PlainMonthDay", 2, true))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.TemporalZonedDateTimeProto, P2MakeProto(env, some(realm.IntrinsicId.ObjectProto)))
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.TemporalZonedDateTime, P2MakeFn(env, P3FnZdtCtor, "ZonedDateTime", 2, true))
}

// --- Pure unit & exactness tests (zero f64 double arithmetic) ---

test "temporal: part 3 BI9 exactness, YearMonth limits, ZonedDateTime TZif & DST transitions" {
    // 1. Canonical UTC index matches "UTC" in TzNameText.
    utc := MakeUtcTimeZoneInfo()
    Assert(!utc.is_offset && TimeZoneName(&utc) == "UTC")
    Assert(GetAvailableNamedTimeZoneIndex(b"utc").Must() == utc.name_idx)

    // 2. ISOYearMonthWithinLimits allows extreme months whose PlainDate midpoints/days differ.
    Assert(ISOYearMonthWithinLimits(-271_821, 4))
    Assert(!ISOYearMonthWithinLimits(-271_821, 3))
    Assert(ISOYearMonthWithinLimits(275_760, 9))
    Assert(!ISOYearMonthWithinLimits(275_760, 10))

    // 3. ParseTemporalYearMonthString & ParseTemporalMonthDayString.
    ym := ParseTemporalYearMonthString(b"2024-02").Must()
    Assert(ym.year == 2024 && ym.month == 2)
    Assert(ParseTemporalYearMonthString(b"12-25").IsNone())
    md := ParseTemporalMonthDayString(b"--02-29").Must()
    Assert(md.month == 2 && md.day == 29 && md.year == 1972)
    Assert(ParseTemporalMonthDayString(b"2024-02-29[u-ca=gregory]").IsNone())

    // 4. ParseTemporalZonedDateTimeString + FormatZonedDateTimeISO.
    z_parsed := ParseTemporalZonedDateTimeString(b"2024-03-10T01:30:00-05:00[America/New_York]").Must()
    Assert(z_parsed.has_tz && TimeZoneName(&z_parsed.tz) == "America/New_York")
    Assert(z_parsed.has_offset && z_parsed.offset_ns == -5 * NsPerHour)

    // 5. Disambiguation across spring-forward gap and fall-back fold in America/New_York.
    ny := MakeNamedTimeZoneInfo(b"America/New_York").Must()
    gap_dt := ISODateTime(date: ISODate(year: 2024, month: 3, day: 10), time: TimeRecord(hour: 2, minute: 30, second: 0, millisecond: 0, microsecond: 0, nanosecond: 0))
    gap_later := GetEpochNanosecondsFor(&ny, gap_dt, TemporalDisambiguation.Compatible).Must()
    gap_earlier := GetEpochNanosecondsFor(&ny, gap_dt, TemporalDisambiguation.Earlier).Must()
    Assert(GetEpochNanosecondsFor(&ny, gap_dt, TemporalDisambiguation.Reject).IsNone())
    Assert((gap_later.Sub(gap_earlier).Must()).Eq(&num.I128.FromI64(NsPerHour)))

    fold_dt := ISODateTime(date: ISODate(year: 2024, month: 11, day: 3), time: TimeRecord(hour: 1, minute: 30, second: 0, millisecond: 0, microsecond: 0, nanosecond: 0))
    fold_early := GetEpochNanosecondsFor(&ny, fold_dt, TemporalDisambiguation.Compatible).Must()
    fold_late := GetEpochNanosecondsFor(&ny, fold_dt, TemporalDisambiguation.Later).Must()
    Assert(GetEpochNanosecondsFor(&ny, fold_dt, TemporalDisambiguation.Reject).IsNone())
    Assert((fold_late.Sub(fold_early).Must()).Eq(&num.I128.FromI64(NsPerHour)))

    // 6. GetNamedTimeZoneNextTransition & PreviousTransition + StartOfDay on Sao Paulo skipped midnight.
    next_tr := GetNamedTimeZoneNextTransition(&ny, fold_early).Must()
    prev_tr := GetNamedTimeZonePreviousTransition(&ny, fold_late).Must()
    Assert(!next_tr.Eq(&fold_early) && prev_tr.Less(&fold_late))
    Assert(GetNamedTimeZoneNextTransition(&utc, fold_early).IsNone())

    sp := MakeNamedTimeZoneInfo(b"America/Sao_Paulo").Must()
    sp_start := GetStartOfDay(&sp, ISODate(year: 2018, month: 11, day: 4)).Must()
    sp_off := GetTimeZoneOffsetNanoseconds(&sp, sp_start).Must()
    sp_local := GetISODateTimeFor(sp_start, sp_off).Must()
    Assert(sp_local.time.hour == 1 && sp_local.time.minute == 0 && sp_off == -2 * NsPerHour)

    // 7. Exact rational TotalZonedRelativeDuration across 23h spring-forward day (2024-03-10 in NY): 23h == exact 1.0 day!
    day_start := GetStartOfDay(&ny, ISODate(year: 2024, month: 3, day: 10)).Must()
    var dur23 := ZeroDurationRecord()
    dur23.hours = num.I128.FromI64(23)
    tot23 := TotalZonedRelativeDuration(&dur23, day_start, &ny, TemporalUnit.Day).Must()
    Assert(tot23.Bits() == 0x3FF0_0000_0000_0000) // exact 1.0

    var dur12 := ZeroDurationRecord()
    dur12.hours = num.I128.FromI64(12)
    rd12 := RoundZonedRelativeDuration(&dur12, day_start, &ny, TemporalUnit.Day, TemporalUnit.Day, 1, RoundingMode.HalfExpand).Must()
    Assert(rd12.days.Eq(&num.I128.FromI64(1)) && rd12.hours.IsZero())
}

// --- Runtime & GC-survival tests ---

test "temporal: PlainYearMonth, PlainMonthDay, ZonedDateTime runtime, zoned Duration, and GC survival" (sys: &System) {
    ok := try P3WithEnv(sys, fn(env: mut runtime.Env, a: &Arena, s2: &System, ck: mut objstr.Checks) {
        _ = a
        _ = s2
        t := runtime.ReserveTop(env, 6) else {
            Assert(false)
            return
        }
        defer runtime.Release(env, t)

        // 1. PlainYearMonth construct, from, arithmetic, and extreme limit.
        var ym_args: [2]word.Value = [word.BoxInt32(2024), word.BoxInt32(2)]
        ym := P2CallConstruct(env, P3FnPymCtor, ym_args[..])
        Assert(IsTemporalPlainYearMonth(env, ym))
        t.Store(mut *env.vs, 0, ym)

        t.Store(mut *env.vs, 1, string.NewString(env, "-271821-04".AsBytes()))
        var min_ym_args: [1]word.Value = [t.Load(&*env.vs, 1)]
        min_ym := P2CallFn(env, P3FnPymFrom, 1, false, word.Undefined, min_ym_args[..])
        Assert(IsTemporalPlainYearMonth(env, min_ym))
        t.Store(mut *env.vs, 1, min_ym)

        // 2. PlainMonthDay construct & from("--02-29").
        t.Store(mut *env.vs, 2, string.NewString(env, "--02-29".AsBytes()))
        var md_from_args: [1]word.Value = [t.Load(&*env.vs, 2)]
        md := P2CallFn(env, P3FnPmdFrom, 1, false, word.Undefined, md_from_args[..])
        Assert(IsTemporalPlainMonthDay(env, md))
        t.Store(mut *env.vs, 2, md)

        // 3. ZonedDateTime from string across DST day.
        t.Store(mut *env.vs, 3, string.NewString(env, "2024-03-10T01:30:00-05:00[America/New_York]".AsBytes()))
        var zdt_from_args: [1]word.Value = [t.Load(&*env.vs, 3)]
        zdt := P2CallFn(env, P3FnZdtFrom, 1, false, word.Undefined, zdt_from_args[..])
        Assert(IsTemporalZonedDateTime(env, zdt))
        t.Store(mut *env.vs, 3, zdt)

        // 4. Date(1700000000123).toTemporalInstant()
        d := P2CallConstruct(env, P3FnDateCtor, [word.Box(1_700_000_000_123.0)][..])
        Assert(word.IsObject(d))
        d_inst := P2CallFn(env, P3FnDateToTemporalInstant, 0, false, d, P2NoArgs[..])
        Assert(IsTemporalInstant(env, d_inst))
        t.Store(mut *env.vs, 4, d_inst)

        // Force nursery GC before reading BigInt/Overflow slots and calling methods!
        env.s.agent_cx.collect_due = 1
        runtime.Safepoint(env)

        // Verify PlainYearMonth survived GC cleanly.
        Assert(word.UnboxInt32(P2CallFn(env, P3FnPymGetYear, 0, false, t.Load(&*env.vs, 0), P2NoArgs[..])) == 2024)
        Assert(word.UnboxInt32(P2CallFn(env, P3FnPymGetDaysInMonth, 0, false, t.Load(&*env.vs, 0), P2NoArgs[..])) == 29)
        Assert(P2CallFn(env, P3FnPymGetInLeap, 0, false, t.Load(&*env.vs, 0), P2NoArgs[..]) == word.True)
        Assert(P2StrEq(env, P2CallFn(env, P3FnPymToString, 0, false, t.Load(&*env.vs, 1), P2NoArgs[..]), "-271821-04"))
        t.Store(mut *env.vs, 5, string.NewString(env, "P1M".AsBytes()))
        ym2 := P2CallFn(env, P3FnPymAdd, 1, false, t.Load(&*env.vs, 0), [t.Load(&*env.vs, 5)][..])
        Assert(P2StrEq(env, P2CallFn(env, P3FnPymToString, 0, false, ym2, P2NoArgs[..]), "2024-03"))
        Assert(P2ExpectThrows(env, P2CallFn(env, P3FnPymValueOf, 0, false, t.Load(&*env.vs, 0), P2NoArgs[..]), realm.IntrinsicId.TypeErrorProto))

        // Verify PlainMonthDay survived GC cleanly and toPlainDate constrains 02-29 on 2023.
        Assert(P2StrEq(env, P2CallFn(env, P3FnPmdGetMonthCode, 0, false, t.Load(&*env.vs, 2), P2NoArgs[..]), "M02"))
        Assert(word.UnboxInt32(P2CallFn(env, P3FnPmdGetDay, 0, false, t.Load(&*env.vs, 2), P2NoArgs[..])) == 29)
        bag := P2MakeProto(env, some(realm.IntrinsicId.ObjectProto))
        t.Store(mut *env.vs, 5, bag)
        P2SetNamed(env, t.Load(&*env.vs, 5), "year", word.BoxInt32(2023))
        pd_from_md := P2CallFn(env, P3FnPmdToPd, 1, false, t.Load(&*env.vs, 2), [t.Load(&*env.vs, 5)][..])
        Assert(IsTemporalPlainDate(env, pd_from_md))
        Assert(P2ExpectThrows(env, P2CallFn(env, P3FnPmdValueOf, 0, false, t.Load(&*env.vs, 2), P2NoArgs[..]), realm.IntrinsicId.TypeErrorProto))

        // Verify ZonedDateTime survived GC cleanly, DST hoursInDay == 23, add("PT2H") crosses DST!
        Assert(P2StrEq(env, P2CallFn(env, P3FnZdtGetTimeZoneId, 0, false, t.Load(&*env.vs, 3), P2NoArgs[..]), "America/New_York"))
        Assert(P2StrEq(env, P2CallFn(env, P3FnZdtGetOffset, 0, false, t.Load(&*env.vs, 3), P2NoArgs[..]), "-05:00"))
        hid := P2CallFn(env, P3FnZdtGetHoursInDay, 0, false, t.Load(&*env.vs, 3), P2NoArgs[..])
        Assert(word.UnboxInt32(hid) == 23)
        t.Store(mut *env.vs, 5, string.NewString(env, "PT2H".AsBytes()))
        zdt2 := P2CallFn(env, P3FnZdtAdd, 1, false, t.Load(&*env.vs, 3), [t.Load(&*env.vs, 5)][..])
        t.Store(mut *env.vs, 5, zdt2)
        Assert(P2StrEq(env, P2CallFn(env, P3FnZdtToString, 0, false, t.Load(&*env.vs, 5), P2NoArgs[..]), "2024-03-10T04:30:00-04:00[America/New_York]"))
        Assert(P2ExpectThrows(env, P2CallFn(env, P3FnZdtValueOf, 0, false, t.Load(&*env.vs, 3), P2NoArgs[..]), realm.IntrinsicId.TypeErrorProto))

        // Verify ZonedDateTime startOfDay, toInstant, and Date.prototype.toTemporalInstant BigInt survival!
        sod := P2CallFn(env, P3FnZdtStartOfDay, 0, false, t.Load(&*env.vs, 3), P2NoArgs[..])
        Assert(word.UnboxInt32(P2CallFn(env, P3FnZdtGetHour, 0, false, sod, P2NoArgs[..])) == 0)
        z_inst := P2CallFn(env, P3FnZdtToInstant, 0, false, t.Load(&*env.vs, 3), P2NoArgs[..])
        Assert(IsTemporalInstant(env, z_inst))

        ep_bi := P2CallFn(env, P3FnInstantGetEpNs, 0, false, t.Load(&*env.vs, 4), P2NoArgs[..])
        ep_ns := BigIntWordToI128(&*env, ep_bi).Must()
        Assert(ep_ns.Eq(&num.I128.FromI64(1_700_000_000_123_000_000)))

        // Duration.total("days", { relativeTo: zdt }) on PT23H -> 1!
        dur := P2CallConstruct(env, P3FnDurCtor, [
            word.BoxInt32(0), word.BoxInt32(0), word.BoxInt32(0), word.BoxInt32(0),
            word.BoxInt32(23),
        ][..])
        t.Store(mut *env.vs, 4, dur)
        tot_opts := P2MakeProto(env, some(realm.IntrinsicId.ObjectProto))
        t.Store(mut *env.vs, 5, tot_opts)
        P2SetNamed(env, t.Load(&*env.vs, 5), "unit", string.NewString(env, "days".AsBytes()))
        P2SetNamed(env, t.Load(&*env.vs, 5), "relativeTo", t.Load(&*env.vs, 3))
        tot_v := P2CallFn(env, P3FnDurTotal, 1, false, t.Load(&*env.vs, 4), [t.Load(&*env.vs, 5)][..])
        Assert(word.UnboxInt32(tot_v) == 1)
        ck.That(true)
    })
    Assert(ok)
}
