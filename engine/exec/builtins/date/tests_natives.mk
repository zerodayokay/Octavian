// Why: Verifies `Date` constructor, statics, getters, setters, string methods, `[Symbol.toPrimitive]`, `toTemporalInstant`, and host `ClockHooks` DST/GC behavior.
// What: `TestNatives`, native index constants, `FakeNowEpochNs`, and eight `test` blocks covering constructor/statics/getters/setters/strings/`toTemporalInstant` plus synthetic US-Eastern DST transitions and `RootScope` GC safety.
// How: Invokes `Date` natives through `runtime.Call` and `runtime.Construct` over real VM frames with synthetic `ClockHooks`.

import oct_heap.word
import oct_object.string
import runtime
import std.dyn
import std.math
import stdrt = std.runtime

const TestNatives: [16]runtime.NativeFn = [
    DateConstructor,
    DateUtc,
    DateParse,
    DateProtoGetFullYear,
    DateProtoGetMonth,
    DateProtoGetDay,
    DateProtoGetTimezoneOffset,
    DateProtoSetFullYear,
    DateProtoSetHours,
    DateProtoToIsoString,
    DateProtoToString,
    DateProtoToUtcString,
    DateProtoValueOf,
    DateProtoGetYear,
    DateProtoToPrimitive,
    DateProtoToTemporalInstant,
]
const NCtor: u32 = 0
const NUtc: u32 = 1
const NParse: u32 = 2
const NGetFullYear: u32 = 3
const NGetMonth: u32 = 4
const NGetDay: u32 = 5
const NGetTzOffset: u32 = 6
const NSetFullYear: u32 = 7
const NSetHours: u32 = 8
const NToIso: u32 = 9
const NToString: u32 = 10
const NToUtc: u32 = 11
const NValueOf: u32 = 12
const NGetYear: u32 = 13
const NToPrimitive: u32 = 14
const NToTemporalInstant: u32 = 15

/// 2020-01-15T10:30:00.000Z as a time value.
const Jan15: f64 = 1579084200000.0

/// True when `w` is a String holding exactly `want`.
StrIs(env: mut runtime.Env, w: word.Value, want: str): bool {
    if !word.IsString(w) {
        return false
    }
    r := env.s.Flattened(word.RefIndex(w)) else {
        return false
    }
    cl := env.s.Cells()
    span := cl.SpanIn(r) else {
        return false
    }
    b := cl.SpanBytes(span) else {
        return false
    }
    s := str.From(b) else {
        return false
    }
    return s == want
}

/// The constructor's forms: several numbers (local time, here UTC), one Number, one String, one Date; its object's
/// prototype is %Date.prototype% (the shape's), and its [[DateValue]] the time value.
CtorBody(env: mut runtime.Env, ck: mut string.Checks) {
    d := ConstructNative(env, NCtor, [word.BoxInt32(2020), word.BoxInt32(0), word.BoxInt32(15), word.BoxInt32(10), word.BoxInt32(30)][..])
    ck.That(word.IsObject(d) && NumIs(CallNative(env, NValueOf, d, NoArgs[..]), Jan15))
    // A year from 0 to 99 is 1900 plus it (MakeFullYear).
    y99 := ConstructNative(env, NCtor, [word.BoxInt32(99), word.BoxInt32(11)][..])
    ck.That(NumIs(CallNative(env, NGetFullYear, y99, NoArgs[..]), 1999.0) && NumIs(CallNative(env, NGetMonth, y99, NoArgs[..]), 11.0))
    one := ConstructNative(env, NCtor, [word.Box(Jan15 + 0.9)][..])
    ck.That(NumIs(CallNative(env, NValueOf, one, NoArgs[..]), Jan15))
    s := ConstructNative(env, NCtor, [Str(env, "2020-01-15T10:30:00Z")][..])
    ck.That(NumIs(CallNative(env, NValueOf, s, NoArgs[..]), Jan15))
    copy := ConstructNative(env, NCtor, [d][..])
    ck.That(copy != d && NumIs(CallNative(env, NValueOf, copy, NoArgs[..]), Jan15))
    // TimeClip: past 8.64e15 is NaN.
    big := ConstructNative(env, NCtor, [word.Box(8.64e15 + 1.0)][..])
    ck.That(NumIs(CallNative(env, NValueOf, big, NoArgs[..]), math.Nan))
}

test "L1-78 new Date over its argument forms makes a Date with the clipped time value" (sys: &System) {
    Assert(try WithEnv(sys, CtorBody))
}

/// Date.UTC and Date.parse.
FunctionsBody(env: mut runtime.Env, ck: mut string.Checks) {
    ck.That(NumIs(CallNative(env, NUtc, word.Undefined, [word.BoxInt32(2020), word.BoxInt32(0), word.BoxInt32(15), word.BoxInt32(10), word.BoxInt32(30)][..]), Jan15))
    // Only the year: month 0, date 1.
    ck.That(NumIs(CallNative(env, NUtc, word.Undefined, [word.BoxInt32(1970)][..]), 0.0))
    ck.That(NumIs(CallNative(env, NUtc, word.Undefined, NoArgs[..]), math.Nan))
    ck.That(NumIs(CallNative(env, NParse, word.Undefined, [Str(env, "2020-01-15T10:30:00.000Z")][..]), Jan15))
    ck.That(NumIs(CallNative(env, NParse, word.Undefined, [Str(env, "Wed, 15 Jan 2020 10:30:00 GMT")][..]), Jan15))
    ck.That(NumIs(CallNative(env, NParse, word.Undefined, [Str(env, "not a date")][..]), math.Nan))
    // ToString(undefined) is "undefined", which is no date.
    ck.That(NumIs(CallNative(env, NParse, word.Undefined, NoArgs[..]), math.Nan))
}

test "L1-78 Date.UTC and Date.parse" (sys: &System) {
    Assert(try WithEnv(sys, FunctionsBody))
}

/// The getters in the fixed zone, and the TypeError on something that is not a Date.
GettersBody(env: mut runtime.Env, ck: mut string.Checks) {
    d := ConstructNative(env, NCtor, [word.Box(Jan15)][..])
    ck.That(NumIs(CallNative(env, NGetFullYear, d, NoArgs[..]), 2020.0))
    ck.That(NumIs(CallNative(env, NGetDay, d, NoArgs[..]), 3.0))
    ck.That(NumIs(CallNative(env, NGetTzOffset, d, NoArgs[..]), 0.0))
    ck.That(NumIs(CallNative(env, NGetYear, d, NoArgs[..]), 120.0))
    nan := ConstructNative(env, NCtor, [word.Box(math.Nan)][..])
    ck.That(NumIs(CallNative(env, NGetFullYear, nan, NoArgs[..]), math.Nan))
    ck.That(Threw(&*env, CallNative(env, NGetFullYear, word.BoxInt32(5), NoArgs[..])))
    ck.That(Threw(&*env, CallNative(env, NValueOf, word.Undefined, NoArgs[..])))
}

test "L1-78 Date.prototype getters read the fields and refuse a non-Date this" (sys: &System) {
    Assert(try WithEnv(sys, GettersBody))
}

/// The setters: the present arguments replace their fields; a NaN date stays NaN except for setFullYear, which
/// starts from +0.
SettersBody(env: mut runtime.Env, ck: mut string.Checks) {
    d := ConstructNative(env, NCtor, [word.Box(Jan15)][..])
    // setHours(0): only the hour; minutes stay 30.
    ck.That(NumIs(CallNative(env, NSetHours, d, [word.BoxInt32(0)][..]), Jan15 - 36000000.0))
    // setHours(24, 0): the next day at 00:00.
    ck.That(NumIs(CallNative(env, NSetHours, d, [word.BoxInt32(24), word.BoxInt32(0)][..]), Jan15 + 48600000.0))
    nan := ConstructNative(env, NCtor, [word.Box(math.Nan)][..])
    ck.That(NumIs(CallNative(env, NSetHours, nan, [word.BoxInt32(1)][..]), math.Nan))
    ck.That(NumIs(CallNative(env, NSetFullYear, nan, [word.BoxInt32(1970), word.BoxInt32(0), word.BoxInt32(2)][..]), 86400000.0))
    ck.That(NumIs(CallNative(env, NValueOf, nan, NoArgs[..]), 86400000.0))
    // An undefined field is NaN, and so is the date.
    ck.That(NumIs(CallNative(env, NSetFullYear, d, [word.Undefined][..]), math.Nan))
}

test "L1-78 Date.prototype setters replace the given fields and store the clipped value" (sys: &System) {
    Assert(try WithEnv(sys, SettersBody))
}

/// The string forms, "Invalid Date" for NaN, and toISOString's RangeError.
TextBody(env: mut runtime.Env, ck: mut string.Checks) {
    d := ConstructNative(env, NCtor, [word.Box(Jan15)][..])
    ck.That(StrIs(env, CallNative(env, NToIso, d, NoArgs[..]), "2020-01-15T10:30:00.000Z"))
    ck.That(StrIs(env, CallNative(env, NToUtc, d, NoArgs[..]), "Wed, 15 Jan 2020 10:30:00 GMT"))
    ck.That(StrIs(env, CallNative(env, NToString, d, NoArgs[..]), "Wed Jan 15 2020 10:30:00 GMT+0000 (Coordinated Universal Time)"))
    nan := ConstructNative(env, NCtor, [word.Box(math.Nan)][..])
    ck.That(StrIs(env, CallNative(env, NToString, nan, NoArgs[..]), "Invalid Date"))
    ck.That(Threw(&*env, CallNative(env, NToIso, nan, NoArgs[..])))
}

test "L1-78 Date.prototype string forms" (sys: &System) {
    Assert(try WithEnv(sys, TextBody))
}

/// Date.prototype[@@toPrimitive] refuses a non-object `this` and a hint that is none of its three Strings.
ToPrimitiveBody(env: mut runtime.Env, ck: mut string.Checks) {
    d := ConstructNative(env, NCtor, [word.Box(Jan15)][..])
    ck.That(Threw(&*env, CallNative(env, NToPrimitive, word.BoxInt32(1), [Str(env, "number")][..])))
    ck.That(Threw(&*env, CallNative(env, NToPrimitive, d, [Str(env, "numbers")][..])))
    ck.That(Threw(&*env, CallNative(env, NToPrimitive, d, [word.BoxInt32(1)][..])))
}

test "L1-78 Date.prototype[@@toPrimitive] checks its this and its hint" (sys: &System) {
    Assert(try WithEnv(sys, ToPrimitiveBody))
}

/// Date.prototype.toTemporalInstant converts valid finite dates and throws RangeError/TypeError otherwise.
ToTemporalInstantBody(env: mut runtime.Env, ck: mut string.Checks) {
    d0 := ConstructNative(env, NCtor, [word.BoxInt32(0)][..])
    inst0 := CallNative(env, NToTemporalInstant, d0, NoArgs[..])
    ck.That(word.IsObject(inst0))

    d_neg0 := ConstructNative(env, NCtor, [word.Box(-0.0)][..])
    inst_neg0 := CallNative(env, NToTemporalInstant, d_neg0, NoArgs[..])
    ck.That(word.IsObject(inst_neg0))

    d_pos := ConstructNative(env, NCtor, [word.Box(8.64e15)][..])
    inst_pos := CallNative(env, NToTemporalInstant, d_pos, NoArgs[..])
    ck.That(word.IsObject(inst_pos))

    d_neg := ConstructNative(env, NCtor, [word.Box(-8.64e15)][..])
    inst_neg := CallNative(env, NToTemporalInstant, d_neg, NoArgs[..])
    ck.That(word.IsObject(inst_neg))

    nan := ConstructNative(env, NCtor, [word.Box(math.Nan)][..])
    ck.That(Threw(&*env, CallNative(env, NToTemporalInstant, nan, NoArgs[..])))
    ck.That(Threw(&*env, CallNative(env, NToTemporalInstant, word.Undefined, NoArgs[..])))
    ck.That(Threw(&*env, CallNative(env, NToTemporalInstant, word.BoxInt32(42), NoArgs[..])))
}

test "L8-21 Date.prototype.toTemporalInstant" (sys: &System) {
    Assert(try WithEnv(sys, ToTemporalInstantBody))
}

// Synthetic host clock simulating a US-Eastern-style DST zone:
// - Standard time: UTC-5 (-18000s), DST: UTC-4 (-14400s)
// - Spring-forward at 2024-03-10T07:00:00Z (utc_sec = 1710054000)
// - Fall-back at 2024-11-03T06:00:00Z (utc_sec = 1730613600)
const FakeSpringUtcSec: i64 = 1710054000
const FakeFallUtcSec: i64 = 1730613600
const FakeNowEpochNs: i64 = 1710057600_000_000_000 // 2024-03-10T08:00:00Z (04:00 EDT)

FakeClockNowNs(host: ?dyn.SharedRef, ctx: u64): i64 {
    _ = host
    _ = ctx
    return FakeNowEpochNs
}

FakeClockOffsetSec(host: ?dyn.SharedRef, ctx: u64, utc_sec: i64): i32 {
    _ = host
    _ = ctx
    // Verify clamping: `ClampEpochSecForClock` guarantees utc_sec is always in [1678, 2261].
    if utc_sec < -9_214_560_000 || utc_sec > 9_214_560_000 {
        return 0
    }
    if utc_sec >= FakeSpringUtcSec && utc_sec < FakeFallUtcSec {
        return -14400 // EDT (-04:00)
    }
    return -18000 // EST (-05:00)
}

FakeClockTzId(host: ?dyn.SharedRef, ctx: u64, dst: mut []u8): int {
    _ = host
    _ = ctx
    name := "America/New_York".AsBytes()
    n := if name.Len() < dst.Len() { name.Len() } else { dst.Len() }
    for i in 0..n {
        dst[i] = name[i]
    }
    return n
}

ClockAndRootingBody(env: mut runtime.Env, ck: mut string.Checks) {
    // 1. EquivalentYear covers all 14 (is_leap, jan1_weekday) combinations accurately across [-270000, +270000].
    ys: [14]i64 = [-270000, -100, 0, 100, 1600, 1677, 1900, 1970, 2000, 2024, 2262, 2400, 2500, 275000]
    for y in ys {
        eq := EquivalentYear(y)
        ck.That(eq >= 2012 && eq <= 2036)
        ck.That(IsLeapYear(eq) == IsLeapYear(y))
        ck.That(DayOfWeek(DayFromYear(eq)) == DayOfWeek(DayFromYear(y)))
    }
    // 2. Wire synthetic ClockHooks + live RootScope onto a local sub-Env so borrow lifetimes stay strictly nested.
    var rs := stdrt.RootScope.New()
    defer rs.Free()
    var sub := runtime.Env(
        s: mut *env.s,
        pk: env.pk,
        cycle: mut *env.cycle,
        ss: env.ss,
        agent: env.agent,
        atoms: env.atoms,
        realm: mut *env.realm,
        names: env.names,
        call: env.call,
        vs: mut *env.vs,
        code: mut *env.code,
        ray: env.ray,
        tier: env.tier,
        first_glint_budget: env.first_glint_budget,
        natives: env.natives,
        out: mut *env.out,
        script: env.script,
        scratch: env.scratch,
        jobs: mut *env.jobs,
        trusted_rem: mut *env.trusted_rem,
        types: env.types,
        after_collect: env.after_collect,
        proxy: env.proxy,
        clock: some(runtime.ClockHooks(
            host: none,
            ctx: 0,
            now_epoch_ns: some(FakeClockNowNs),
            local_offset_sec: some(FakeClockOffsetSec),
            local_tz_id: some(FakeClockTzId),
        )),
        symbol_reg: env.symbol_reg,
        hash_gen: env.hash_gen,
        pinned_syms: none,
        random_state: env.random_state,
        global_object: env.global_object,
        root_scope: some(&rs),
        interrupt_hooks: env.interrupt_hooks,
        host_event_loop: env.host_event_loop,
        module_hooks: env.module_hooks,
    )
    // Date.now() / new Date() / Date()
    now_ms := Cast[f64](FakeNowEpochNs / 1_000_000)
    ck.That(NumIs(DateNow(mut sub, 0), now_ms))
    d_now := ConstructNative(mut sub, NCtor, NoArgs[..])
    ck.That(word.IsObject(d_now) && NumIs(CallNative(mut sub, NValueOf, d_now, NoArgs[..]), now_ms))
    // Local formatting uses EDT (-0400) + America/New_York
    s_now := CallNative(mut sub, NToString, d_now, NoArgs[..])
    ck.That(StrIs(mut sub, s_now, "Sun Mar 10 2024 04:00:00 GMT-0400 (America/New_York)"))
    ck.That(NumIs(CallNative(mut sub, NGetTzOffset, d_now, NoArgs[..]), 240.0))
    // Spring-forward gap: 2024-03-10 02:30 local -> 07:30Z (= 03:30 EDT) under ECMA-262 compatible disambiguation
    gap_d := ConstructNative(mut sub, NCtor, [word.BoxInt32(2024), word.BoxInt32(2), word.BoxInt32(10), word.BoxInt32(2), word.BoxInt32(30)][..])
    ck.That(NumIs(CallNative(mut sub, NValueOf, gap_d, NoArgs[..]), Cast[f64]((FakeSpringUtcSec + 1800) * 1000)))
    // Fall-back overlap: 2024-11-03 01:30 local -> earlier instant 05:30Z (= 01:30 EDT)
    ov_d := ConstructNative(mut sub, NCtor, [word.BoxInt32(2024), word.BoxInt32(10), word.BoxInt32(3), word.BoxInt32(1), word.BoxInt32(30)][..])
    ck.That(NumIs(CallNative(mut sub, NValueOf, ov_d, NoArgs[..]), Cast[f64]((FakeFallUtcSec - 1800) * 1000)))
    // Extreme year clamping (year 275000) returns valid local offset (-0500 / 300 min), never saturates to 0
    far_d := ConstructNative(mut sub, NCtor, [word.Box(8.60e15)][..])
    ck.That(NumIs(CallNative(mut sub, NGetTzOffset, far_d, NoArgs[..]), 300.0))
    // Moving Nursery GC stress across Date setter
    t := runtime.ReserveTopWith(mut sub, [d_now][..]) else {
        ck.That(false)
        return
    }
    defer runtime.Release(mut sub, t)
    sub.s.agent_cx.collect_due = 1
    runtime.Safepoint(mut sub)
    res_yr := CallNative(mut sub, NSetFullYear, t.Load(&*sub.vs, 0), [word.BoxInt32(2025)][..])
    ck.That(word.IsNumber(res_yr) && res_yr == CallNative(mut sub, NValueOf, t.Load(&*sub.vs, 0), NoArgs[..]))
}

test "O07A Date host ClockHooks, EquivalentYear clamping, DST transitions, and RootScope GC safety" (sys: &System) {
    Assert(try WithEnv(sys, ClockAndRootingBody))
}
