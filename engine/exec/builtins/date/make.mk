// Why: Implements ECMA-262 Date number-domain operations (`MakeTime`, `MakeDay`, `MakeDate`, `MakeFullYear`, `TimeClip`) and host timezone/clock bridge helpers (`NowIn`, `LocalTimeIn`, `UTCIn`, `EquivalentYear`).
// What: `MaxTimeValue`, `SystemTimeZoneIdentifier`, `WriteSystemTimeZoneIdIn`, `NowIn`, `EquivalentYear`, `ClampEpochSecForClock`, `LocalOffsetMsIn`, `LocalTime`, `LocalTimeIn`, `LocalTimeMsIn`, `UTC`, `UTCIn`, `MakeTime`, `MakeDay`, `MakeDate`, `MakeFullYear`, `TimeClip`.
// How: Evaluates `MakeTime`/`MakeDay`/`MakeDate`/`TimeClip` in exact `f64` spec order (using `i64` day arithmetic for `MakeDay`), maps out-of-range years via `EquivalentYear` before querying `ClockHooks`, and falls back to UTC offset zero when no host clock hook is attached.

import jsmath = builtins.math
import runtime
import std.math

/// MaxTimeValue is the greatest magnitude of a time value, 8.64e15 ms (ECMA-262 21.4.1.1).
export const MaxTimeValue: f64 = 8.64e15

// The fixed local zone when no host clock hook is attached (UTC, offset zero).
const LocalOffsetMilliseconds: i64 = 0

// Inclusive year bounds guaranteed to lie inside `std.time.Time`'s safe non-saturating
// range `[1677-09-21, 2262-04-11]`. Years outside this window map through `EquivalentYear`
// (ECMA-262 21.4.1.24 / historical equivalent-year rule) before querying `ClockHooks`.
const MinDirectClockYear: i64 = 1678
const MaxDirectClockYear: i64 = 2261

// Modern Gregorian years in `[2012, 2036]` covering every `(is_leap, jan1_weekday)` calendar
// shape (0 = Sunday .. 6 = Saturday) for `EquivalentYear`.
const EquivalentCommonYears: [7]i64 = [2023, 2018, 2019, 2025, 2026, 2021, 2022]
const EquivalentLeapYears: [7]i64 = [2012, 2024, 2036, 2020, 2032, 2016, 2028]

// Maximum finite magnitude accepted by `UTCIn` before returning `t` directly so `TimeClip`
// produces NaN without overflowing `i64` conversion.
const MaxUtcProbeMs: f64 = 8.64e15 + 2.0 * 86400000.0

// The year bound of MakeDay's step 8: years beyond it are "not possible" (see MakeDay).
const MaxMakeDayYear: f64 = 1000000.0

// 2^63: below it in magnitude every integral f64 converts to i64 exactly.
const TwoPow63: f64 = 9223372036854775808.0

/// SystemTimeZoneIdentifier returns `"UTC"` when no host clock is supplied.
// ECMA-262 21.4.1.24 SystemTimeZoneIdentifier (sec-systemtimezoneidentifier)
export SystemTimeZoneIdentifier(): str {
    return "UTC"
}

/// Writes the active system time-zone identifier from `env.clock` into `dst`, returning the
/// byte length written (`"UTC"` when no host clock is attached or the hook writes nothing).
// ECMA-262 21.4.1.24 SystemTimeZoneIdentifier (sec-systemtimezoneidentifier)
export WriteSystemTimeZoneIdIn(env: &runtime.Env, dst: mut []u8): int {
    if clk := env.clock {
        n := clk.WriteLocalTzId(dst)
        if n > 0 {
            return n
        }
    }
    utc := "UTC".AsBytes()
    n := if utc.Len() < dst.Len() { utc.Len() } else { dst.Len() }
    for i in 0..n {
        dst[i] = utc[i]
    }
    return n
}

/// Returns the current wall-clock UTC time value in milliseconds from `env.clock`, or `none`
/// when no host wall clock is attached.
export NowIn(env: &runtime.Env): ?f64 {
    if clk := env.clock {
        if ns := clk.NowEpochNs() {
            return some(Cast[f64](FloorDiv(ns, 1_000_000)))
        }
    }
    return none
}

/// EquivalentYear maps any proleptic Gregorian year `y` to a modern year in `[2012, 2036]`
/// with the same leap-year status and January 1 weekday (ECMA-262 21.4.1.24). O(1).
export EquivalentYear(y: i64): i64 {
    dow := DayOfWeek(DayFromYear(y))
    if IsLeapYear(y) {
        return EquivalentLeapYears[dow]
    }
    return EquivalentCommonYears[dow]
}

/// Clamps UTC millisecond timestamp `tv_ms` into `std.time.Time`'s safe `[1678, 2261]` year
/// window via `EquivalentYear`, returning UTC epoch seconds for `ClockHooks.LocalOffsetSec`.
export ClampEpochSecForClock(tv_ms: i64): i64 {
    day := Day(tv_ms)
    civil := CivilFromDay(day)
    if civil.year >= MinDirectClockYear && civil.year <= MaxDirectClockYear {
        return FloorDiv(tv_ms, MillisecondsPerSecond)
    }
    eq_year := EquivalentYear(civil.year)
    eq_day := DayFromCivil(eq_year, civil.month) + civil.date - 1
    eq_ms := eq_day * MillisecondsPerDay + TimeWithinDay(tv_ms)
    return FloorDiv(eq_ms, MillisecondsPerSecond)
}

/// Returns the local time-zone offset in milliseconds at UTC time value `utc_tv_ms` using
/// `env.clock` (with `EquivalentYear` clamping outside `[1678, 2261]`), or `0` when UTC.
export LocalOffsetMsIn(env: &runtime.Env, utc_tv_ms: i64): i64 {
    if clk := env.clock {
        sec := ClampEpochSecForClock(utc_tv_ms)
        return i64(clk.LocalOffsetSec(sec)) * MillisecondsPerSecond
    }
    return LocalOffsetMilliseconds
}

/// LocalTime converts the finite time value tv from UTC to local time (UTC-only overload). O(1).
// ECMA-262 21.4.1.25 LocalTime (sec-localtime)
export LocalTime(tv: f64): f64 {
    // 1 to 4. UTC fallback when no host clock is supplied.
    // 5. Return tv + F(offsetMilliseconds).
    return tv + Cast[f64](LocalOffsetMilliseconds)
}

/// LocalTimeIn converts finite UTC time value `tv` to local time using `env.clock`. O(1).
// ECMA-262 21.4.1.25 LocalTime (sec-localtime)
export LocalTimeIn(env: &runtime.Env, tv: f64): f64 {
    if !math.IsFinite(tv) {
        return math.Nan
    }
    if env.clock.IsNone() {
        return tv
    }
    if math.Abs(tv) > MaxUtcProbeMs {
        return tv
    }
    off := LocalOffsetMsIn(env, Cast[i64](tv))
    return tv + Cast[f64](off)
}

// LocalTimeMs is LocalTime on an i64 time value, for the UTC-only formatters.
LocalTimeMs(tv: i64): i64 {
    return tv + LocalOffsetMilliseconds
}

/// LocalTimeMsIn converts i64 UTC time value `tv` to local time using `env.clock`.
export LocalTimeMsIn(env: &runtime.Env, tv: i64): i64 {
    return tv + LocalOffsetMsIn(env, tv)
}

/// UTC converts the Number t from local time to a UTC time value (UTC-only overload). O(1).
// ECMA-262 21.4.1.26 UTC (sec-utc-t)
export UTC(t: f64): f64 {
    // 1. If t is not finite, return NaN.
    if !math.IsFinite(t) {
        return math.Nan
    }
    // 2 to 5. UTC fallback when no host clock is supplied.
    // 6. Return t - F(offsetMilliseconds).
    return t - Cast[f64](LocalOffsetMilliseconds)
}

/// UTCIn converts local time Number `t` to a UTC time value using `env.clock` with
/// `"compatible"` DST disambiguation (earlier instant on fall-back overlap, forward shift
/// on spring-forward gap). O(1).
// ECMA-262 21.4.1.26 UTC (sec-utc-t)
export UTCIn(env: &runtime.Env, t: f64): f64 {
    // 1. If t is not finite, return NaN.
    if !math.IsFinite(t) {
        return math.Nan
    }
    if env.clock.IsNone() {
        return t
    }
    // Outside TimeClip's reachable window (+-8.64e15 +- 2 days): avoid i64 overflow; TimeClip clips to NaN.
    if math.Abs(t) > MaxUtcProbeMs {
        return t
    }
    t_ms := Cast[i64](t)
    off_before := LocalOffsetMsIn(env, t_ms - MillisecondsPerDay)
    off_after := LocalOffsetMsIn(env, t_ms + MillisecondsPerDay)
    u1 := t_ms - off_before
    off1 := LocalOffsetMsIn(env, u1)
    if off1 == off_before {
        // Unambiguous before-transition instant OR fall-back overlap (compatible = earlier instant).
        return t - Cast[f64](off_before)
    }
    if off_after != off_before {
        u2 := t_ms - off_after
        if LocalOffsetMsIn(env, u2) == off_after {
            return t - Cast[f64](off_after)
        }
        if off_after > off_before {
            // Spring-forward gap: compatible shifts forward by (off_after - off_before) into off_after,
            // yielding t + (off_after - off_before) - off_after = t - off_before.
            return t - Cast[f64](off_before)
        }
    }
    return t - Cast[f64](off1)
}

/// MakeTime is a count of milliseconds from hour, minute, second and millisecond, computed
/// with IEEE 754 double arithmetic in the specification's order. O(1).
// ECMA-262 21.4.1.27 MakeTime (sec-maketime)
export MakeTime(hour: f64, minute: f64, second: f64, millisecond: f64): f64 {
    // 1. If any argument is not finite, return NaN.
    if !math.IsFinite(hour) || !math.IsFinite(minute) || !math.IsFinite(second) || !math.IsFinite(millisecond) {
        return math.Nan
    }
    // 2 to 5. Truncate each to an integer.
    hour_mv := jsmath.IntegerOrInfinity(hour)
    minute_mv := jsmath.IntegerOrInfinity(minute)
    second_mv := jsmath.IntegerOrInfinity(second)
    millisecond_mv := jsmath.IntegerOrInfinity(millisecond)
    // 6. ((h x msPerHour + m x msPerMinute) + s x msPerSecond) + ms, in doubles.
    return ((hour_mv * 3600000.0 + minute_mv * 60000.0) + second_mv * 1000.0) + millisecond_mv
}

/// MakeDay is a count of days from year, month and day: NaN when an argument is not finite
/// or the month's first day cannot be found. O(1).
// ECMA-262 21.4.1.28 MakeDay (sec-makeday)
export MakeDay(year: f64, month: f64, day: f64): f64 {
    // 1. If any argument is not finite, return NaN.
    if !math.IsFinite(year) || !math.IsFinite(month) || !math.IsFinite(day) {
        return math.Nan
    }
    // 2 to 4. Truncate each to an integer.
    year_mv := jsmath.IntegerOrInfinity(year)
    month_mv := jsmath.IntegerOrInfinity(month)
    day_mv := jsmath.IntegerOrInfinity(day)
    // OCT: step 8 returns NaN when "some argument is out of range"; Octavian counts as out of
    // range a month count of 2^63 or more, which no longer splits exactly in i64, and a
    // balanced year beyond +-1,000,000 (V8's bound), whose months start past the 2^53 ms
    // where time values stop being exact. Both keep the arithmetic below exact in i64.
    if !(math.Abs(month_mv) < TwoPow63) {
        return math.Nan
    }
    // An integral double below 2^63 in magnitude converts to i64 exactly, so the floor and
    // the modulo are exact, and the quotient's Cast[f64] is step 5's one rounding, F().
    months := Cast[i64](month_mv)
    // 5. Let balancedYear be F(yearMV) + F(floor(monthMV / 12)).
    balanced_year := year_mv + Cast[f64](FloorDiv(months, 12))
    // 6. If balancedYear is not finite, return NaN.
    // 8 (bound). See the OCTAVIAN mark above.
    if !math.IsFinite(balanced_year) || math.Abs(balanced_year) > MaxMakeDayYear {
        return math.Nan
    }
    // 7. Let balancedMonthMV be monthMV modulo 12.
    // 8. Find tv on date 1 of that month: its day number.
    first_day := DayFromCivil(Cast[i64](balanced_year), FloorMod(months, 12))
    // 9. Return F(Day(tv)) + F(dayMV) - 1, in doubles.
    return Cast[f64](first_day) + day_mv - 1.0
}

/// MakeDate is a count of milliseconds from a day count and a time within the day, in
/// doubles. O(1).
// ECMA-262 21.4.1.29 MakeDate (sec-makedate)
export MakeDate(day: f64, time: f64): f64 {
    // 1. If day or time is not finite, return NaN.
    if !math.IsFinite(day) || !math.IsFinite(time) {
        return math.Nan
    }
    // 2. Let tv be day x F(MillisecondsPerDay) + time.
    tv := day * 86400000.0 + time
    // 3. If tv is not finite, return NaN.
    if !math.IsFinite(tv) {
        return math.Nan
    }
    // 4. Return tv.
    return tv
}

/// MakeFullYear is the full year of the integer part of year, 0 to 99 meaning 1900 to
/// 1999. O(1).
// ECMA-262 21.4.1.30 MakeFullYear (sec-makefullyear)
export MakeFullYear(year: f64): f64 {
    // 1. If year is NaN or an infinity, return NaN.
    if !math.IsFinite(year) {
        return math.Nan
    }
    // 2. Let truncated be ToIntegerOrInfinity(year).
    truncated := jsmath.IntegerOrInfinity(year)
    // 3. If truncated is in 0 to 99, return 1900 + truncated.
    if truncated >= 0.0 && truncated <= 99.0 {
        return 1900.0 + truncated
    }
    // 4. Return F(truncated).
    return truncated
}

/// TimeClip is a time value from a count of milliseconds: NaN when it is not finite or its
/// magnitude exceeds 8.64e15, else its integer part, +0 for a zero. O(1).
// ECMA-262 21.4.1.31 TimeClip (sec-timeclip)
export TimeClip(time: f64): f64 {
    // 1. If time is not finite, return NaN.
    if !math.IsFinite(time) {
        return math.Nan
    }
    // 2. If abs(R(time)) > 8.64e15, return NaN.
    if math.Abs(time) > MaxTimeValue {
        return math.Nan
    }
    // 3. Return F(ToIntegerOrInfinity(time)).
    return jsmath.IntegerOrInfinity(time)
}
