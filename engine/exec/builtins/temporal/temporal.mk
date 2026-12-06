// Why: Temporal submodules share unit/rounding/option enums, exact nanosecond constants, duration record helpers, and the package layer witness.
//
// What: Layer, nanosecond and epoch-bound constants, CalendarIdIso8601, DurationRecord, option enums, TemporalUnit, RoundingMode, and duration/unit utility functions.
//
// How: Provides allocation-free enums, parsers, and exact I128 bounds shared across all Temporal types.

import builtins
import oct_base.num

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + builtins.Layer()
}

/// Nanoseconds per microsecond (`10^3`).
export const NsPerUs: i64 = 1_000

/// Nanoseconds per millisecond (`10^6`).
export const NsPerMs: i64 = 1_000_000

/// Nanoseconds per second (`10^9`).
export const NsPerSecond: i64 = 1_000_000_000

/// Nanoseconds per minute (`60 * 10^9`).
export const NsPerMinute: i64 = 60_000_000_000

/// Nanoseconds per hour (`3600 * 10^9`).
export const NsPerHour: i64 = 3_600_000_000_000

/// Nanoseconds per 24-hour day (`86400 * 10^9`).
export const NsPerDay: i64 = 86_400_000_000_000

/// Seconds per 24-hour day (`86,400`).
export const SecondsPerDay: i64 = 86_400

/// Milliseconds per 24-hour day (`86,400,000`).
export const MsPerDay: i64 = 86_400_000

/// Minimum representable epoch day (`-10^8`, ECMA-Temporal).
export const MinEpochDays: i64 = -100_000_000

/// Maximum representable epoch day (`+10^8`, ECMA-Temporal).
export const MaxEpochDays: i64 = 100_000_000

/// Minimum representable `Temporal.Instant` epoch nanoseconds (`-8.64e21`).
export const MinEpochNs: num.I128 = num.I128(hi: -469, lo: 0x9FE9_D0AE_9100_0000)

/// Maximum representable `Temporal.Instant` epoch nanoseconds (`+8.64e21`).
export const MaxEpochNs: num.I128 = num.I128(hi: 468, lo: 0x6016_2F51_6F00_0000)

/// Minimum valid `TimeDuration` in nanoseconds (`-((2^53 - 1) * 10^9 + 999_999_999)`).
export const MinTimeDuration: num.I128 = num.I128(hi: -488_282, lo: 0xC000_0000_0000_0001)

/// Maximum valid `TimeDuration` in nanoseconds (`(2^53 - 1) * 10^9 + 999_999_999`).
export const MaxTimeDuration: num.I128 = num.I128(hi: 488_281, lo: 0x3FFF_FFFF_FFFF_FFFF)

/// Canonical ISO 8601 calendar identifier.
export const CalendarIdIso8601: str = "iso8601"

/// Supported Temporal calendar kinds (`TemporalCalendarId.Iso8601` only in `iso8601`-only build; value type avoids `str` borrows).
export enum TemporalCalendarId {
    Iso8601
}

/// Maximum magnitude of calendar duration fields `years`, `months`, `weeks` (`2^32 - 1`).
export const MaxCalendarDurationField: i64 = 4_294_967_295

/// Complete 10-field ECMA-Temporal `Duration` record in exact `num.I128`.
export struct DurationRecord {
    /// Calendar years (`|years| < 2^32`).
    export years: num.I128
    /// Calendar months (`|months| < 2^32`).
    export months: num.I128
    /// Calendar weeks (`|weeks| < 2^32`).
    export weeks: num.I128
    /// Days.
    export days: num.I128
    /// Hours.
    export hours: num.I128
    /// Minutes.
    export minutes: num.I128
    /// Seconds.
    export seconds: num.I128
    /// Milliseconds.
    export milliseconds: num.I128
    /// Microseconds.
    export microseconds: num.I128
    /// Nanoseconds.
    export nanoseconds: num.I128
}

/// Overflow handling option for `from`, `with`, `add`, and `subtract`.
export enum TemporalOverflow: u8 {
    Constrain
    Reject
}

/// Calendar annotation display option for `PlainDate`/`PlainDateTime` `toString`.
export enum TemporalCalendarName: u8 {
    Auto
    Always
    Never
    Critical
}

/// Disambiguation option for `PlainDateTime.prototype.toZonedDateTime`.
export enum TemporalDisambiguation: u8 {
    Compatible
    Earlier
    Later
    Reject
}

/// Offset handling option for `ZonedDateTime.from` and `ZonedDateTime.prototype.with`.
export enum TemporalOffsetOption: u8 {
    Prefer
    Use
    Ignore
    Reject
}

/// Offset display option for `ZonedDateTime.prototype.toString`.
export enum ZonedOffsetDisplay: u8 {
    Auto
    Never
}

/// Time zone name display option for `ZonedDateTime.prototype.toString`.
export enum ZonedTimeZoneNameDisplay: u8 {
    Auto
    Never
    Critical
}

/// Transition search direction for `ZonedDateTime.prototype.getTimeZoneTransition`.
export enum TransitionDirection: u8 {
    Next
    Previous
}

/// Temporal unit values across calendar and time units, plus `Auto`.
export enum TemporalUnit: u8 {
    Unset
    Auto
    Year
    Month
    Week
    Day
    Hour
    Minute
    Second
    Millisecond
    Microsecond
    Nanosecond
}

/// ECMA-Temporal rounding modes (`RoundNumberToIncrement`).
export enum RoundingMode: u8 {
    Ceil
    Floor
    Expand
    Trunc
    HalfCeil
    HalfFloor
    HalfExpand
    HalfTrunc
    HalfEven
}

/// Returns `true` iff `u` is a time unit (`hour` through `nanosecond`).
export IsTimeUnit(u: TemporalUnit): bool {
    return match u {
        .Hour | .Minute | .Second | .Millisecond | .Microsecond | .Nanosecond { true }
        _ { false }
    }
}

/// Returns `true` iff `u` is a date/calendar unit (`year` through `day`).
export IsDateUnit(u: TemporalUnit): bool {
    return match u {
        .Year | .Month | .Week | .Day { true }
        _ { false }
    }
}

/// Returns the number of nanoseconds in time unit `u`, or `none` for non-time units.
export UnitNanoseconds(u: TemporalUnit): ?i64 {
    return match u {
        .Hour { some(NsPerHour) }
        .Minute { some(NsPerMinute) }
        .Second { some(NsPerSecond) }
        .Millisecond { some(NsPerMs) }
        .Microsecond { some(NsPerUs) }
        .Nanosecond { some(1) }
        _ { none }
    }
}

/// Byte-wise slice equality helper (`BytesEq(a, b)`).
export BytesEq(a: []u8, b: []u8): bool {
    if a.Len() != b.Len() {
        return false
    }
    for i in 0..a.Len() {
        if a[i] != b[i] {
            return false
        }
    }
    return true
}

/// Parses a singular or plural unit string (or `"auto"`) into `TemporalUnit`, or `none` if unrecognized.
export ParseTemporalUnit(s: []u8): ?TemporalUnit {
    if BytesEq(s, b"year") || BytesEq(s, b"years") {
        return some(TemporalUnit.Year)
    }
    if BytesEq(s, b"month") || BytesEq(s, b"months") {
        return some(TemporalUnit.Month)
    }
    if BytesEq(s, b"week") || BytesEq(s, b"weeks") {
        return some(TemporalUnit.Week)
    }
    if BytesEq(s, b"day") || BytesEq(s, b"days") {
        return some(TemporalUnit.Day)
    }
    if BytesEq(s, b"hour") || BytesEq(s, b"hours") {
        return some(TemporalUnit.Hour)
    }
    if BytesEq(s, b"minute") || BytesEq(s, b"minutes") {
        return some(TemporalUnit.Minute)
    }
    if BytesEq(s, b"second") || BytesEq(s, b"seconds") {
        return some(TemporalUnit.Second)
    }
    if BytesEq(s, b"millisecond") || BytesEq(s, b"milliseconds") {
        return some(TemporalUnit.Millisecond)
    }
    if BytesEq(s, b"microsecond") || BytesEq(s, b"microseconds") {
        return some(TemporalUnit.Microsecond)
    }
    if BytesEq(s, b"nanosecond") || BytesEq(s, b"nanoseconds") {
        return some(TemporalUnit.Nanosecond)
    }
    if BytesEq(s, b"auto") {
        return some(TemporalUnit.Auto)
    }
    return none
}

/// Parses a rounding-mode string into `RoundingMode`, or `none` if unrecognized.
export ParseRoundingMode(s: []u8): ?RoundingMode {
    if BytesEq(s, b"ceil") {
        return some(RoundingMode.Ceil)
    }
    if BytesEq(s, b"floor") {
        return some(RoundingMode.Floor)
    }
    if BytesEq(s, b"expand") {
        return some(RoundingMode.Expand)
    }
    if BytesEq(s, b"trunc") {
        return some(RoundingMode.Trunc)
    }
    if BytesEq(s, b"halfCeil") {
        return some(RoundingMode.HalfCeil)
    }
    if BytesEq(s, b"halfFloor") {
        return some(RoundingMode.HalfFloor)
    }
    if BytesEq(s, b"halfExpand") {
        return some(RoundingMode.HalfExpand)
    }
    if BytesEq(s, b"halfTrunc") {
        return some(RoundingMode.HalfTrunc)
    }
    if BytesEq(s, b"halfEven") {
        return some(RoundingMode.HalfEven)
    }
    return none
}

/// ASCII case-insensitive equality against an all-lowercase literal slice `lower_lit`.
export BytesAsciiLowerEq(a: []u8, lower_lit: []u8): bool {
    if a.Len() != lower_lit.Len() {
        return false
    }
    for i in 0..a.Len() {
        c := a[i]
        lc := if c >= b'A' && c <= b'Z' { c + 32 } else { c }
        if lc != lower_lit[i] {
            return false
        }
    }
    return true
}

/// Returns a blank (all-zero) `DurationRecord`.
export ZeroDurationRecord(): DurationRecord {
    return DurationRecord(
        years: num.I128Zero,
        months: num.I128Zero,
        weeks: num.I128Zero,
        days: num.I128Zero,
        hours: num.I128Zero,
        minutes: num.I128Zero,
        seconds: num.I128Zero,
        milliseconds: num.I128Zero,
        microseconds: num.I128Zero,
        nanoseconds: num.I128Zero,
    )
}

// Temporal 7.5.9 DurationSign (sec-temporal-durationsign)
/// Returns `-1`, `0`, or `1` indicating the sign of the first non-zero field of `d`.
export DurationSign(d: &DurationRecord): int {
    fields_: [10]num.I128 = [d.years, d.months, d.weeks, d.days, d.hours, d.minutes, d.seconds, d.milliseconds, d.microseconds, d.nanoseconds]
    for f in fields_ {
        s := f.Sign()
        if s != 0 {
            return s
        }
    }
    return 0
}

// Temporal 7.5.10 IsValidDuration (sec-temporal-isvalidduration)
/// Returns `true` iff `d` has consistent signs, `|years,months,weeks| < 2^32`, and `|days*86400e9 + time_ns| <= MaxTimeDuration`.
export IsValidDuration(d: &DurationRecord): bool {
    var sign := 0
    fields_: [10]num.I128 = [d.years, d.months, d.weeks, d.days, d.hours, d.minutes, d.seconds, d.milliseconds, d.microseconds, d.nanoseconds]
    for f in fields_ {
        s := f.Sign()
        if s != 0 {
            if sign != 0 && s != sign {
                return false
            }
            sign = s
        }
    }
    max_cal := num.I128.FromI64(MaxCalendarDurationField)
    y_abs := d.years.Abs() else { return false }
    m_abs := d.months.Abs() else { return false }
    w_abs := d.weeks.Abs() else { return false }
    if y_abs.Cmp(max_cal) > 0 || m_abs.Cmp(max_cal) > 0 || w_abs.Cmp(max_cal) > 0 {
        return false
    }
    _ = DurationToTotalTimeNs(d) else { return false }
    return true
}

/// Computes exact `hours..nanoseconds` in `I128` nanoseconds (checking `IsValidTimeDuration`).
export DurationToTimeNs(d: &DurationRecord): ?num.I128 {
    return TimeDurationFromComponents(d.hours, d.minutes, d.seconds, d.milliseconds, d.microseconds, d.nanoseconds)
}

/// Computes exact `days * NsPerDay + hours..nanoseconds` in `I128` nanoseconds (checking `IsValidTimeDuration`).
export DurationToTotalTimeNs(d: &DurationRecord): ?num.I128 {
    time_ns := TimeDurationFromComponents(d.hours, d.minutes, d.seconds, d.milliseconds, d.microseconds, d.nanoseconds) else {
        return none
    }
    day_ns := d.days.MulI64(NsPerDay) else { return none }
    total := day_ns.Add(time_ns) else { return none }
    if !IsValidTimeDuration(total) {
        return none
    }
    return some(total)
}

// Temporal 7.5.11 DefaultTemporalLargestUnit (sec-temporal-defaulttemporallargestunit)
/// Returns the largest non-zero unit in `d`, or `Nanosecond` if `d` is blank.
export DefaultTemporalLargestUnit(d: &DurationRecord): TemporalUnit {
    if !d.years.IsZero() {
        return TemporalUnit.Year
    }
    if !d.months.IsZero() {
        return TemporalUnit.Month
    }
    if !d.weeks.IsZero() {
        return TemporalUnit.Week
    }
    if !d.days.IsZero() {
        return TemporalUnit.Day
    }
    if !d.hours.IsZero() {
        return TemporalUnit.Hour
    }
    if !d.minutes.IsZero() {
        return TemporalUnit.Minute
    }
    if !d.seconds.IsZero() {
        return TemporalUnit.Second
    }
    if !d.milliseconds.IsZero() {
        return TemporalUnit.Millisecond
    }
    if !d.microseconds.IsZero() {
        return TemporalUnit.Microsecond
    }
    return TemporalUnit.Nanosecond
}

/// Returns the larger (coarser) of two `TemporalUnit` values (`Year` < `Month` < ... < `Nanosecond`).
export LargerOfTwoTemporalUnits(u1: TemporalUnit, u2: TemporalUnit): TemporalUnit {
    return if u8(u1) < u8(u2) { u1 } else { u2 }
}

/// Returns the maximum rounding dividend (`24, 60, 60, 1000, 1000, 1000`) for time units, or `none` for calendar/day units.
export TimeUnitDividend(u: TemporalUnit): ?i64 {
    return match u {
        .Hour { some(24) }
        .Minute { some(60) }
        .Second { some(60) }
        .Millisecond | .Microsecond | .Nanosecond { some(1_000) }
        _ { none }
    }
}

// Temporal 11.6.13 TimeZoneEquals (sec-temporal-timezoneequals)
/// Returns `true` iff `a` and `b` represent the same Temporal time zone identifier.
export TimeZoneEquals(a: &TimeZoneInfo, b: &TimeZoneInfo): bool {
    if a.is_offset != b.is_offset {
        return false
    }
    if a.is_offset {
        return a.offset_ns == b.offset_ns
    }
    return a.name_idx == b.name_idx
}
