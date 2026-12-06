// Why: The Temporal.Now namespace exposes the host system time zone identifier and current instant, date, time, and zoned date-time.
//
// What: SystemTimeZoneIdentifier, TemporalNowTimeZoneId, TemporalNowInstant, TemporalNowZonedDateTimeISO, TemporalNowPlainDateTimeISO, TemporalNowPlainDateISO, and TemporalNowPlainTimeISO.
//
// How: Reads wall-clock epoch nanoseconds and local zone from env.clock, falling back to UTC when no clock hook is attached.

import builtins.date
import builtins.string
import oct_base.num
import oct_heap.word
import runtime

// ECMA-262 21.4.1.24 SystemTimeZoneIdentifier (sec-systemtimezoneidentifier)
/// Returns the UTC fallback time-zone identifier when no `runtime.Env` is supplied.
export SystemTimeZoneIdentifier(): str {
    return date.SystemTimeZoneIdentifier()
}

/// Returns the system UTC epoch nanoseconds from `env.clock`, or `none` when no wall-clock hook is attached.
SystemUTCEpochNanosecondsIn(env: &runtime.Env): ?num.I128 {
    if clk := env.clock {
        if ns := clk.NowEpochNs() {
            return some(num.I128.FromI64(ns))
        }
    }
    return none
}

/// Resolves the host's local `TimeZoneInfo` from `env.clock` (IANA zone via `std.time.tzdata`, falling back to
/// a fixed-offset zone if the OS label is non-IANA, or `"UTC"` when no clock hook is attached).
SystemTimeZoneInfoIn(env: &runtime.Env): TimeZoneInfo {
    var buf: [64]u8 = [0; 64]
    n := date.WriteSystemTimeZoneIdIn(env, mut buf[..])
    if n > 0 {
        if tz := MakeNamedTimeZoneInfo(buf[0..n]) {
            return tz
        }
    }
    if clk := env.clock {
        epoch_sec: i64 = if ns := clk.NowEpochNs() {
            if ns >= 0 { ns / 1_000_000_000 } else { (ns - 999_999_999) / 1_000_000_000 }
        } else {
            0
        }
        off_sec := i64(clk.LocalOffsetSec(epoch_sec))
        if off_sec != 0 {
            return MakeOffsetTimeZoneInfo(off_sec * 1_000_000_000)
        }
    }
    return MakeUtcTimeZoneInfo()
}

// Temporal 2.2.1 Temporal.Now.timeZoneId (sec-temporal.now.timezoneid)
/// `Temporal.Now.timeZoneId()`: returns the canonical IANA/offset string of the system time zone.
export TemporalNowTimeZoneId(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    tz := SystemTimeZoneInfoIn(&*env)
    if !tz.is_offset {
        return string.NewString(env, TimeZoneName(&tz).AsBytes())
    }
    // Fixed-offset fallback formatted as `±HH:MM`.
    var buf: [16]u8 = [0; 16]
    neg := tz.offset_ns < 0
    mag_sec := (if neg { -tz.offset_ns } else { tz.offset_ns }) / 1_000_000_000
    total_min := mag_sec / 60
    hrs := total_min / 60
    mins := total_min % 60
    buf[0] = if neg { b'-' } else { b'+' }
    buf[1] = b'0' + Trunc[u8]((hrs / 10) % 10)
    buf[2] = b'0' + Trunc[u8](hrs % 10)
    buf[3] = b':'
    buf[4] = b'0' + Trunc[u8]((mins / 10) % 10)
    buf[5] = b'0' + Trunc[u8](mins % 10)
    return string.NewString(env, buf[0..6])
}

// Temporal 2.2.2 Temporal.Now.instant (sec-temporal.now.instant)
/// `Temporal.Now.instant()`: returns current UTC time as a `Temporal.Instant`.
export TemporalNowInstant(env: mut runtime.Env, fp: u64): word.Value {
    ns := SystemUTCEpochNanosecondsIn(&*env) else {
        return runtime.InternalIn(env)
    }
    t := runtime.Reserve(env, fp, 0, NowCells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return CreateTemporalInstant(env, &t, ns, word.Undefined, NowProtoSlot, NowBiSlot)
}

const NowProtoSlot: u64 = 0
const NowAuxSlot: u64 = 1
const NowBiSlot: u64 = 2
const NowCells: u64 = 3

const NowKindZonedDateTime: u8 = 0
const NowKindPlainDateTime: u8 = 1
const NowKindPlainDate: u8 = 2
const NowKindPlainTime: u8 = 3

/// Shared step 1-3 of `Temporal.Now.{zonedDateTimeISO,plainDateTimeISO,plainDateISO,plainTimeISO}`:
/// validates `temporalTimeZoneLike` via `ToTemporalTimeZoneIdentifier`, reads system wall clock, and builds the ISO result.
NowWithTimeZone(env: mut runtime.Env, fp: u64, kind: u8): word.Value {
    tz_arg := runtime.Arg(&*env, fp, 0)
    var tz := MakeUtcTimeZoneInfo()
    if !word.IsUndefined(tz_arg) {
        tz = ToTemporalTimeZoneIdentifier(env, tz_arg) else {
            return word.Exc
        }
    } else {
        tz = SystemTimeZoneInfoIn(&*env)
    }
    ns := SystemUTCEpochNanosecondsIn(&*env) else {
        return runtime.InternalIn(env)
    }
    t := runtime.Reserve(env, fp, 1, NowCells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    if kind == NowKindZonedDateTime {
        return CreateTemporalZonedDateTime(env, &t, ns, &tz, TemporalCalendarId.Iso8601, word.Undefined, NowProtoSlot, NowAuxSlot, NowBiSlot)
    }
    off_ns := GetTimeZoneOffsetNanoseconds(&tz, ns) else {
        return runtime.InternalIn(env)
    }
    iso_dt := GetISODateTimeFor(ns, off_ns) else {
        return runtime.InternalIn(env)
    }
    if kind == NowKindPlainDateTime {
        return CreateTemporalPlainDateTime(env, &t, iso_dt, TemporalCalendarId.Iso8601, word.Undefined, NowProtoSlot, NowAuxSlot)
    }
    if kind == NowKindPlainDate {
        return CreateTemporalPlainDate(env, &t, iso_dt.date, TemporalCalendarId.Iso8601, word.Undefined, NowProtoSlot, NowAuxSlot)
    }
    return CreateTemporalPlainTime(env, &t, iso_dt.time, word.Undefined, NowProtoSlot)
}

// Temporal 2.2.3 Temporal.Now.zonedDateTimeISO (sec-temporal.now.zoneddatetimeiso)
/// `Temporal.Now.zonedDateTimeISO(temporalTimeZoneLike?)`: validates `timeZone` and reads the wall clock to construct a `ZonedDateTime`.
export TemporalNowZonedDateTimeISO(env: mut runtime.Env, fp: u64): word.Value {
    return NowWithTimeZone(env, fp, NowKindZonedDateTime)
}

// Temporal 2.2.4 Temporal.Now.plainDateTimeISO (sec-temporal.now.plaindatetimeiso)
/// `Temporal.Now.plainDateTimeISO(temporalTimeZoneLike?)`: validates `timeZone`; returns `PlainDateTime` when wall-clock hook lands.
export TemporalNowPlainDateTimeISO(env: mut runtime.Env, fp: u64): word.Value {
    return NowWithTimeZone(env, fp, NowKindPlainDateTime)
}

// Temporal 2.2.5 Temporal.Now.plainDateISO (sec-temporal.now.plaindateiso)
/// `Temporal.Now.plainDateISO(temporalTimeZoneLike?)`: validates `timeZone`; returns `PlainDate` when wall-clock hook lands.
export TemporalNowPlainDateISO(env: mut runtime.Env, fp: u64): word.Value {
    return NowWithTimeZone(env, fp, NowKindPlainDate)
}

// Temporal 2.2.6 Temporal.Now.plainTimeISO (sec-temporal.now.plaintimeiso)
/// `Temporal.Now.plainTimeISO(temporalTimeZoneLike?)`: validates `timeZone`; returns `PlainTime` when wall-clock hook lands.
export TemporalNowPlainTimeISO(env: mut runtime.Env, fp: u64): word.Value {
    return NowWithTimeZone(env, fp, NowKindPlainTime)
}
