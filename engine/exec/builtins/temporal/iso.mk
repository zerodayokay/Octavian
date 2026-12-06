// Why: Temporal types share proleptic Gregorian ISO 8601 calendar arithmetic, range checks, balancing, and ISO string formatting.
//
// What: ISODate, TimeRecord, ISODateTime, FractionalPrecision, and ISO arithmetic, validation, balancing, and formatting functions.
//
// How: Computes all mathematical date/time values and +-10^8 day epoch bounds in exact integer and I128 arithmetic.

import oct_base.num

/// Proleptic Gregorian ISO 8601 date record (`year`, `month` in `1..12`, `day` in `1..31`).
export struct ISODate {
    /// Proleptic Gregorian year (`-271821..+275760` for representable instants).
    export year: i64
    /// Month of year, `1` (January) through `12` (December).
    export month: i32
    /// Day of month, `1` through `31`.
    export day: i32
}

/// ISO 8601 time-of-day record (`hour` in `0..23`, `minute`/`second` in `0..59`, sub-second fields in `0..999`).
export struct TimeRecord {
    /// Hour of day, `0..23`.
    export hour: i32
    /// Minute of hour, `0..59`.
    export minute: i32
    /// Second of minute, `0..59`.
    export second: i32
    /// Millisecond of second, `0..999`.
    export millisecond: i32
    /// Microsecond of millisecond, `0..999`.
    export microsecond: i32
    /// Nanosecond of microsecond, `0..999`.
    export nanosecond: i32
}

/// Combined ISO 8601 date and time-of-day record.
export struct ISODateTime {
    /// ISO date part.
    export date: ISODate
    /// ISO time-of-day part.
    export time: TimeRecord
}

/// Precision specifier for `FormatISODateTimeString` / `TemporalInstantToString`.
export enum FractionalPrecision: u8 {
    Minute
    Auto
    Digits0
    Digits1
    Digits2
    Digits3
    Digits4
    Digits5
    Digits6
    Digits7
    Digits8
    Digits9
}

/// Exact floor division `floor(a / b)` for `b > 0`.
export FloorDivI64(a: i64, b: i64): i64
    // INVARIANT temporal-iso-div: callers pass positive unit divisors (12, 60, 1000, 86400, etc.)
    requires b > 0
{
    q := a / b
    return if a % b < 0 { q - 1 } else { q }
}

/// Exact floor modulo `a - b * floor(a / b)` in `[0, b)` for `b > 0`.
export FloorModI64(a: i64, b: i64): i64
    // INVARIANT temporal-iso-mod: callers pass positive unit divisors
    requires b > 0
    // INVARIANT temporal-iso-mod-range: remainder adjusted into [0, b)
    ensures result >= 0 && result < b
{
    r := a % b
    return if r < 0 { r + b } else { r }
}

// Temporal 12.1.1 MathematicalInLeapYear (sec-temporal-mathematicalinleapyear)
/// Returns `1` iff `year` is a proleptic Gregorian leap year, else `0`.
export MathematicalInLeapYear(year: i64): i32 {
    // 1. If year modulo 4 != 0, return 0.
    if FloorModI64(year, 4) != 0 {
        return 0
    }
    // 2. If year modulo 400 = 0, return 1.
    if FloorModI64(year, 400) == 0 {
        return 1
    }
    // 3. If year modulo 100 = 0, return 0.
    if FloorModI64(year, 100) == 0 {
        return 0
    }
    // 4. Return 1.
    return 1
}

// Temporal 12.1.2 MathematicalDaysInYear (sec-temporal-mathematicaldaysinyear)
/// Returns `365` or `366` as `year` is a common or leap year.
export MathematicalDaysInYear(year: i64): i32 {
    // 1. If MathematicalInLeapYear(year) = 1, return 366; otherwise return 365.
    return 365 + MathematicalInLeapYear(year)
}

// Temporal 12.1.3 ISODaysInMonth (sec-temporal-isodaysinmonth)
/// Returns the number of days in ISO `month` (`1..12`) of `year`.
export ISODaysInMonth(year: i64, month: i32): i32 {
    if month == 2 {
        // 2. If month = 2, return 28 + MathematicalInLeapYear(year).
        return 28 + MathematicalInLeapYear(year)
    }
    // 1. If month is 1, 3, 5, 7, 8, 10, or 12, return 31.
    if month == 1 || month == 3 || month == 5 || month == 7 || month == 8 || month == 10 || month == 12 {
        return 31
    }
    // 3. Return 30.
    return 30
}

// Temporal 3.5.4 IsValidISODate (sec-temporal-isovalidisodate)
/// Returns `true` iff `(year, month, day)` is a valid proleptic Gregorian date (`month in 1..12`, `day in 1..ISODaysInMonth`).
export IsValidISODate(year: i64, month: i32, day: i32): bool {
    // 1. If month < 1 or month > 12, return false.
    if month < 1 || month > 12 {
        return false
    }
    // 2. Let daysInMonth be ISODaysInMonth(year, month).
    days_in_month := ISODaysInMonth(year, month)
    // 3. If day < 1 or day > daysInMonth, return false.
    if day < 1 || day > days_in_month {
        return false
    }
    // 4. Return true.
    return true
}

// Temporal 4.5.1 IsValidTime (sec-temporal-isvalidtime)
/// Returns `true` iff `(hour, minute, second, ms, us, ns)` is a valid ISO time-of-day.
export IsValidTime(hour: i32, minute: i32, second: i32, ms: i32, us: i32, ns: i32): bool {
    // 1. If hour < 0 or hour > 23, return false.
    if hour < 0 || hour > 23 {
        return false
    }
    // 2. If minute < 0 or minute > 59, return false.
    if minute < 0 || minute > 59 {
        return false
    }
    // 3. If second < 0 or second > 59, return false.
    if second < 0 || second > 59 {
        return false
    }
    // 4. If millisecond < 0 or millisecond > 999, return false.
    if ms < 0 || ms > 999 {
        return false
    }
    // 5. If microsecond < 0 or microsecond > 999, return false.
    if us < 0 || us > 999 {
        return false
    }
    // 6. If nanosecond < 0 or nanosecond > 999, return false.
    if ns < 0 || ns > 999 {
        return false
    }
    // 7. Return true.
    return true
}

// Temporal 3.5.7 ISODateToEpochDays (sec-temporal-isodatetoepochdays)
/// Returns exact epoch days since `1970-01-01` for `year`, `month` (`0`-based `0..11` in spec, or `1`-based via `ISODateToEpochDays1`), and `date` (`1..31`).
/// Uses Howard Hinnant's O(1) exact integer civil-to-days algorithm (`|year| <= 10^9`).
export ISODateToEpochDays(year: i64, month0: i64, date: i64): i64 {
    // 1-8. Adjust month0 into [0, 11] with year carry, then apply exact Gregorian civil-to-days.
    y_adj := year + FloorDivI64(month0, 12)
    m := Cast[i32](FloorModI64(month0, 12)) + 1
    yy := if m <= 2 { y_adj - 1 } else { y_adj }
    era := FloorDivI64(yy, 400)
    yoe := yy - era * 400
    mp := if m > 2 { m - 3 } else { m + 9 }
    doy := Cast[i64]((153 * mp + 2) / 5) + date - 1
    doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
    return era * 146_097 + doe - 719_468
}

/// Convenience wrapper for `1`-based `ISODate` (`month in 1..12`, `day in 1..31`).
export EpochDaysFromISODate(d: ISODate): i64 {
    return ISODateToEpochDays(d.year, Cast[i64](d.month - 1), Cast[i64](d.day))
}

// Temporal 3.5.8 EpochDaysToISODate (sec-temporal-epochdaystoisodate)
/// Converts exact epoch days since `1970-01-01` to proleptic Gregorian `ISODate` in O(1) integer arithmetic.
export EpochDaysToISODate(epoch_days: i64): ISODate {
    // 1-4. Hinnant's exact days-to-civil conversion over 400-year Gregorian cycles.
    z := epoch_days + 719_468
    era := FloorDivI64(z, 146_097)
    doe := z - era * 146_097
    yoe := (doe - doe / 1_460 + doe / 36_524 - doe / 146_096) / 365
    doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
    mp := (5 * doy + 2) / 153
    d := Cast[i32](doy - (153 * mp + 2) / 5 + 1)
    m := Cast[i32](if mp < 10 { mp + 3 } else { mp - 9 })
    y := yoe + era * 400 + (if m <= 2 { 1 } else { 0 })
    return ISODate(year: y, month: m, day: d)
}

// Temporal 3.5.14 CheckISODaysRange (sec-temporal-checkisodaysrange)
/// Returns `true` iff `iso_date` lies within `[-10^8, +10^8]` epoch days.
export CheckISODaysRange(iso_date: ISODate): bool {
    // 1. If abs(ISODateToEpochDays(isoDate.[[Year]], isoDate.[[Month]] - 1, isoDate.[[Day]])) > 10^8, throw RangeError.
    days := EpochDaysFromISODate(iso_date)
    return days >= MinEpochDays && days <= MaxEpochDays
}

// Temporal 8.5.3 IsValidEpochNanoseconds (sec-temporal-isvalidepochnanoseconds)
/// Returns `true` iff `ns` lies within `[-8.64e21, +8.64e21]` inclusive.
export IsValidEpochNanoseconds(ns: num.I128): bool {
    // 1. If ℝ(epochNanoseconds) < nsMinInstant or ℝ(epochNanoseconds) > nsMaxInstant, return false.
    // 2. Return true.
    return ns.Cmp(MinEpochNs) >= 0 && ns.Cmp(MaxEpochNs) <= 0
}

/// Returns `true` iff `ns` lies within `[-MaxTimeDuration, +MaxTimeDuration]` inclusive.
export IsValidTimeDuration(ns: num.I128): bool {
    return ns.Cmp(MinTimeDuration) >= 0 && ns.Cmp(MaxTimeDuration) <= 0
}

// ECMA-262 21.4.1.18 GetUTCEpochNanoseconds (sec-getutcepochnanoseconds)
/// Converts `iso_dt` (with `|year| <= 10^6`) to exact `I128` UTC epoch nanoseconds without `f64` math.
export GetUTCEpochNanoseconds(iso_dt: ISODateTime): num.I128Overflow!num.I128 {
    // 1. Let date be isoDateTime.[[ISODate]].
    // 2. Let time be isoDateTime.[[Time]].
    // 3. Let epochDays be ISODateToEpochDays(date.[[Year]], date.[[Month]] - 1, date.[[Day]]).
    epoch_days := EpochDaysFromISODate(iso_dt.date)
    t := iso_dt.time
    // 4. Let ns be (((epochDays * 86400 + hour * 3600 + minute * 60 + second) * 1000 + ms) * 1000 + us) * 1000 + ns.
    day_ns := try num.I128.FromI64(epoch_days).MulI64(NsPerDay)
    tod_ns := Cast[i64](t.hour) * NsPerHour + Cast[i64](t.minute) * NsPerMinute + Cast[i64](t.second) * NsPerSecond + Cast[i64](t.millisecond) * NsPerMs + Cast[i64](t.microsecond) * NsPerUs + Cast[i64](t.nanosecond)
    // 5. Return ns.
    return try day_ns.AddI64(tod_ns)
}

// Temporal 5.5.5 GetISODateTimeFor (sec-temporal-getisodatetimefor)
/// Converts `epoch_ns` + UTC `offset_ns` into an `ISODateTime` in exact `I128` arithmetic.
export GetISODateTimeFor(epoch_ns: num.I128, offset_ns: i64): num.I128DivError!ISODateTime {
    // 1. Let remainderNs be epochNs + offsetNs.
    local_ns := try epoch_ns.AddI64(offset_ns)
    // 2. Split local_ns into floor(local_ns / NsPerDay) days and [0, NsPerDay) time-of-day nanoseconds.
    dr := try local_ns.DivRemFloorI64(NsPerDay)
    days := try dr.q.ToI64()
    iso_date := EpochDaysToISODate(days)
    rem := dr.r
    hour := Cast[i32](rem / NsPerHour)
    rem_h := rem % NsPerHour
    minute := Cast[i32](rem_h / NsPerMinute)
    rem_m := rem_h % NsPerMinute
    second := Cast[i32](rem_m / NsPerSecond)
    sub := rem_m % NsPerSecond
    ms := Cast[i32](sub / NsPerMs)
    rem_ms := sub % NsPerMs
    us := Cast[i32](rem_ms / NsPerUs)
    ns := Cast[i32](rem_ms % NsPerUs)
    return ISODateTime(
        date: iso_date,
        time: TimeRecord(hour: hour, minute: minute, second: second, millisecond: ms, microsecond: us, nanosecond: ns),
    )
}

// Temporal 3.5.9 BalanceISODate (sec-temporal-balanceisodate)
/// Balances `(year, month, day)` via `EpochDaysToISODate(ISODateToEpochDays(year, month - 1, day))`.
export BalanceISODate(year: i64, month: i64, day: i64): ISODate {
    // 1. Let epochDays be ISODateToEpochDays(year, month - 1, day).
    epoch_days := ISODateToEpochDays(year, month - 1, day)
    // 2. Return EpochDaysToISODate(epochDays).
    return EpochDaysToISODate(epoch_days)
}

// Temporal 4.5.3 BalanceTime (sec-temporal-balancetime)
/// Balances time fields into `(days, TimeRecord)` using exact `I128` arithmetic.
export BalanceTime(hour: i64, minute: i64, second: i64, ms: i64, us: i64, ns: i64): num.I128DivError!(days: i64, time: TimeRecord) {
    // 1-6. Compute exact total nanoseconds and split by NsPerDay.
    var total := try num.I128.FromI64(hour).MulI64(NsPerHour)
    total = try total.Add(try num.I128.FromI64(minute).MulI64(NsPerMinute))
    total = try total.Add(try num.I128.FromI64(second).MulI64(NsPerSecond))
    total = try total.Add(try num.I128.FromI64(ms).MulI64(NsPerMs))
    total = try total.Add(try num.I128.FromI64(us).MulI64(NsPerUs))
    total = try total.AddI64(ns)
    dr := try total.DivRemFloorI64(NsPerDay)
    days := try dr.q.ToI64()
    rem := dr.r
    h := Cast[i32](rem / NsPerHour)
    rem_h := rem % NsPerHour
    m := Cast[i32](rem_h / NsPerMinute)
    rem_m := rem_h % NsPerMinute
    s := Cast[i32](rem_m / NsPerSecond)
    sub := rem_m % NsPerSecond
    mms := Cast[i32](sub / NsPerMs)
    rem_ms := sub % NsPerMs
    mus := Cast[i32](rem_ms / NsPerUs)
    mns := Cast[i32](rem_ms % NsPerUs)
    return (days: days, time: TimeRecord(hour: h, minute: m, second: s, millisecond: mms, microsecond: mus, nanosecond: mns))
}

// Temporal 5.5.2 BalanceISODateTime (sec-temporal-balanceisodatetime)
/// Balances a date and potentially out-of-range time fields into a normalized `ISODateTime`.
export BalanceISODateTime(year: i64, month: i32, day: i32, hour: i64, minute: i64, second: i64, ms: i64, us: i64, ns: i64): num.I128DivError!ISODateTime {
    // 1. Let balancedTime be BalanceTime(hour, minute, second, millisecond, microsecond, nanosecond).
    bt := try BalanceTime(hour, minute, second, ms, us, ns)
    // 2. Let balancedDate be BalanceISODate(year, month, day + balancedTime.[[Days]]).
    bd := BalanceISODate(year, Cast[i64](month), Cast[i64](day) + bt.days)
    // 3. Return CombineISODateAndTimeRecord(balancedDate, balancedTime).
    return CombineISODateAndTimeRecord(bd, bt.time)
}

// Temporal 5.5.1 CombineISODateAndTimeRecord (sec-temporal-combineisodateandtimerecord)
/// Combines `iso_date` and `time` into an `ISODateTime` record.
export CombineISODateAndTimeRecord(iso_date: ISODate, time: TimeRecord): ISODateTime {
    return ISODateTime(date: iso_date, time: time)
}

/// Writes `v` (`0..99`) as two zero-padded ASCII digits at `buf[at..at + 2]`.
PutDigits2(buf: mut []u8, at: int, v: i32) {
    buf[at] = Trunc[u8](48 + v / 10)
    buf[at + 1] = Trunc[u8](48 + v % 10)
}

/// Formats `ISOYear` (`buf` needs >= 8 bytes for `+-YYYYYY`): 4 digits for `0..9999`, else sign + 6 digits.
export FormatISOYear(buf: mut []u8, year: i64): int {
    if year >= 0 && year <= 9999 {
        y := Cast[i32](year)
        PutDigits2(buf, 0, y / 100)
        PutDigits2(buf, 2, y % 100)
        return 4
    }
    var abs_y: i64 = year
    if year < 0 {
        buf[0] = b'-'
        abs_y = -year
    } else {
        buf[0] = b'+'
    }
    var pos := 6
    for pos >= 1 {
        buf[pos] = Trunc[u8](48 + abs_y % 10)
        abs_y /= 10
        pos -= 1
    }
    return 7
}

// Temporal 11.1.33 FormatUTCOffsetNanoseconds (sec-temporal-formatutcoffsetnanoseconds)
/// Formats `offset_ns` (`[-86400e9, +86400e9]`) as `[+-]HH:MM` (or `[+-]HH:MM:SS(.frac)` if sub-minute), returning byte count.
export FormatUTCOffsetNanoseconds(buf: mut []u8, offset_ns: i64): int {
    // 1. If offsetNanoseconds >= 0, let sign be "+"; else let sign be "-".
    var abs_ns := offset_ns
    if offset_ns < 0 {
        buf[0] = b'-'
        abs_ns = -offset_ns
    } else {
        buf[0] = b'+'
    }
    // 2-5. Split into hours, minutes, seconds, subseconds.
    total_secs := abs_ns / NsPerSecond
    sub_ns := abs_ns % NsPerSecond
    hours := Cast[i32](total_secs / 3600)
    minutes := Cast[i32]((total_secs / 60) % 60)
    seconds := Cast[i32](total_secs % 60)
    PutDigits2(buf, 1, hours)
    buf[3] = b':'
    PutDigits2(buf, 4, minutes)
    var n := 6
    if seconds != 0 || sub_ns != 0 {
        buf[n] = b':'
        PutDigits2(buf, n + 1, seconds)
        n += 3
        if sub_ns != 0 {
            buf[n] = b'.'
            var f := sub_ns
            for k in 0..9 {
                buf[n + 9 - k] = Trunc[u8](48 + f % 10)
                f /= 10
            }
            n += 10
            for buf[n - 1] == b'0' {
                n -= 1
            }
        }
    }
    return n
}

/// Formats `epoch_ns` into `buf` (must have >= 48 bytes) as an ISO 8601 instant string, returning byte length.
/// If `offset_ns_opt` is `none`, appends `"Z"`; if `some(off_ns)`, formats at local time with `[+-]HH:MM(:SS...)`.
export FormatTemporalInstantISO(
    buf: mut []u8,
    epoch_ns: num.I128,
    offset_ns_opt: ?i64,
    precision: FractionalPrecision,
): num.I128DivError!int {
    off := offset_ns_opt else { 0 }
    dt := try GetISODateTimeFor(epoch_ns, off)
    var pos := FormatISOYear(buf, dt.date.year)
    buf[pos] = b'-'
    PutDigits2(buf, pos + 1, dt.date.month)
    buf[pos + 3] = b'-'
    PutDigits2(buf, pos + 4, dt.date.day)
    buf[pos + 6] = b'T'
    PutDigits2(buf, pos + 7, dt.time.hour)
    buf[pos + 9] = b':'
    PutDigits2(buf, pos + 10, dt.time.minute)
    pos += 12
    if precision != FractionalPrecision.Minute {
        buf[pos] = b':'
        PutDigits2(buf, pos + 1, dt.time.second)
        pos += 3
        sub := dt.time.millisecond * 1_000_000 + dt.time.microsecond * 1_000 + dt.time.nanosecond
        if precision == FractionalPrecision.Auto {
            if sub != 0 {
                buf[pos] = b'.'
                var f := sub
                for k in 0..9 {
                    buf[pos + 9 - k] = Trunc[u8](48 + f % 10)
                    f /= 10
                }
                pos += 10
                for buf[pos - 1] == b'0' {
                    pos -= 1
                }
            }
        } else {
            digits := match precision {
                .Digits0 { 0 }
                .Digits1 { 1 }
                .Digits2 { 2 }
                .Digits3 { 3 }
                .Digits4 { 4 }
                .Digits5 { 5 }
                .Digits6 { 6 }
                .Digits7 { 7 }
                .Digits8 { 8 }
                .Digits9 { 9 }
                _ { 0 }
            }
            if digits > 0 {
                buf[pos] = b'.'
                var nine: [9]u8 = [0; 9]
                var f := sub
                for k in 0..9 {
                    nine[8 - k] = Trunc[u8](48 + f % 10)
                    f /= 10
                }
                for k in 0..digits {
                    buf[pos + 1 + k] = nine[k]
                }
                pos += 1 + digits
            }
        }
    }
    if o := offset_ns_opt {
        pos += FormatUTCOffsetNanoseconds(mut buf[pos..], o)
    } else {
        buf[pos] = b'Z'
        pos += 1
    }
    return pos
}

/// Noon `TimeRecord` (`12:00:00.000000000`) for `ISODateWithinLimits`.
export NoonTimeRecord(): TimeRecord {
    return TimeRecord(hour: 12, minute: 0, second: 0, millisecond: 0, microsecond: 0, nanosecond: 0)
}

/// Midnight `TimeRecord` (`00:00:00.000000000`).
export MidnightTimeRecord(): TimeRecord {
    return TimeRecord(hour: 0, minute: 0, second: 0, millisecond: 0, microsecond: 0, nanosecond: 0)
}

/// Converts `TimeRecord` into exact nanosecond offset in `[0, NsPerDay)`.
export TimeRecordToNs(t: TimeRecord): i64 {
    return Cast[i64](t.hour) * NsPerHour + Cast[i64](t.minute) * NsPerMinute + Cast[i64](t.second) * NsPerSecond + Cast[i64](t.millisecond) * NsPerMs + Cast[i64](t.microsecond) * NsPerUs + Cast[i64](t.nanosecond)
}

/// Converts exact non-negative nanosecond offset in `[0, NsPerDay)` into `TimeRecord`.
export NsToTimeRecord(ns: i64): TimeRecord {
    hour := Cast[i32](ns / NsPerHour)
    rem_h := ns % NsPerHour
    minute := Cast[i32](rem_h / NsPerMinute)
    rem_m := rem_h % NsPerMinute
    second := Cast[i32](rem_m / NsPerSecond)
    sub := rem_m % NsPerSecond
    ms := Cast[i32](sub / NsPerMs)
    rem_ms := sub % NsPerMs
    us := Cast[i32](rem_ms / NsPerUs)
    rem_ns := Cast[i32](rem_ms % NsPerUs)
    return TimeRecord(hour: hour, minute: minute, second: second, millisecond: ms, microsecond: us, nanosecond: rem_ns)
}

// Temporal 5.5.3 ISODateTimeWithinLimits (sec-temporal-isodatetimewithinlimits)
/// Returns `true` iff `iso_dt` lies strictly within `(MinEpochNs - NsPerDay, MaxEpochNs + NsPerDay)`.
export ISODateTimeWithinLimits(iso_dt: ISODateTime): bool {
    if iso_dt.date.year < -300_000 || iso_dt.date.year > 300_000 {
        return false
    }
    ns := GetUTCEpochNanoseconds(iso_dt) else { return false }
    lo := MinEpochNs.SubI64(NsPerDay) else { return false }
    hi := MaxEpochNs.AddI64(NsPerDay) else { return false }
    return ns.Cmp(lo) > 0 && ns.Cmp(hi) < 0
}

// Temporal 3.5.5 ISODateWithinLimits (sec-temporal-isodatewithinlimits)
/// Returns `true` iff `iso_date` at noon lies within `ISODateTimeWithinLimits` (`-271821-04-19 .. +275760-09-13`).
export ISODateWithinLimits(iso_date: ISODate): bool {
    return ISODateTimeWithinLimits(ISODateTime(date: iso_date, time: NoonTimeRecord()))
}

// Temporal 9.5.4 ISOYearMonthWithinLimits (sec-temporal-isoyearmonthwithinlimits)
/// Returns `true` iff `(year, month)` lies within `[-271821-04, +275760-09]`.
export ISOYearMonthWithinLimits(year: i64, month: i32): bool {
    if year < -271_821 || year > 275_760 {
        return false
    }
    if year == -271_821 && month < 4 {
        return false
    }
    if year == 275_760 && month > 9 {
        return false
    }
    return true
}

// Temporal 3.5.10 CompareISODate (sec-temporal-compareisodate)
/// Compares two `ISODate` records lexicographically, returning `-1`, `0`, or `1`.
export CompareISODate(d1: ISODate, d2: ISODate): int {
    if d1.year != d2.year {
        return if d1.year < d2.year { -1 } else { 1 }
    }
    if d1.month != d2.month {
        return if d1.month < d2.month { -1 } else { 1 }
    }
    if d1.day != d2.day {
        return if d1.day < d2.day { -1 } else { 1 }
    }
    return 0
}

// Temporal 4.5.4 CompareTimeRecord (sec-temporal-comparetimerecord)
/// Compares two `TimeRecord` values, returning `-1`, `0`, or `1`.
export CompareTimeRecord(t1: TimeRecord, t2: TimeRecord): int {
    n1 := TimeRecordToNs(t1)
    n2 := TimeRecordToNs(t2)
    if n1 < n2 {
        return -1
    }
    if n1 > n2 {
        return 1
    }
    return 0
}

// Temporal 5.5.4 CompareISODateTime (sec-temporal-compareisodatetime)
/// Compares two `ISODateTime` values lexicographically, returning `-1`, `0`, or `1`.
export CompareISODateTime(dt1: ISODateTime, dt2: ISODateTime): int {
    dc := CompareISODate(dt1.date, dt2.date)
    if dc != 0 {
        return dc
    }
    return CompareTimeRecord(dt1.time, dt2.time)
}

// Temporal 12.1.4 ISODayOfWeek (sec-temporal-isodayofweek)
/// Returns ISO day of week (`1` = Monday through `7` = Sunday) for `d`.
export ISODayOfWeek(d: ISODate): i32 {
    // 1970-01-01 (epoch_days = 0) was Thursday (4 = index 3 zero-based).
    epoch_days := EpochDaysFromISODate(d)
    return Cast[i32](FloorModI64(epoch_days + 3, 7)) + 1
}

// Temporal 12.1.5 ISODayOfYear (sec-temporal-isodayofyear)
/// Returns 1-based day of year (`1..366`) for `d`.
export ISODayOfYear(d: ISODate): i32 {
    cum: [12]i32 = [0, 31, 59, 90, 120, 151, 181, 212, 243, 273, 304, 334]
    leap_extra: i32 = if d.month > 2 { MathematicalInLeapYear(d.year) } else { 0 }
    return cum[Cast[int](d.month - 1)] + d.day + leap_extra
}

/// Returns the number of ISO weeks (`52` or `53`) in `year`.
export ISOWeeksInYear(year: i64): i32 {
    jan1_dow := ISODayOfWeek(ISODate(year: year, month: 1, day: 1))
    if jan1_dow == 4 || (MathematicalInLeapYear(year) == 1 && jan1_dow == 3) {
        return 53
    }
    return 52
}

// Temporal 12.1.6 ISOWeekOfYear (sec-temporal-isoweekofyear)
/// Returns `(week, year)` of the ISO 8601 week calendar for `d`.
export ISOWeekOfYear(d: ISODate): (week: i32, year: i64) {
    doy := Cast[i64](ISODayOfYear(d))
    dow := Cast[i64](ISODayOfWeek(d))
    week := FloorDivI64(doy - dow + 10, 7)
    if week < 1 {
        return (week: ISOWeeksInYear(d.year - 1), year: d.year - 1)
    }
    weeks_in_y := ISOWeeksInYear(d.year)
    if week > Cast[i64](weeks_in_y) {
        return (week: 1, year: d.year + 1)
    }
    return (week: Cast[i32](week), year: d.year)
}

// Temporal 3.5.6 RegulateISODate (sec-temporal-regulateisodate)
/// Validates or constrains `(year, month, day)` under `overflow` (`month` and `day` must be >= 1).
export RegulateISODate(year: i64, month: i64, day: i64, overflow: TemporalOverflow): ?ISODate {
    if overflow == TemporalOverflow.Reject {
        if month < 1 || month > 12 || day < 1 || day > 31 {
            return none
        }
        m32 := Cast[i32](month)
        d32 := Cast[i32](day)
        if !IsValidISODate(year, m32, d32) {
            return none
        }
        return some(ISODate(year: year, month: m32, day: d32))
    }
    if month < 1 || day < 1 {
        return none
    }
    m := Cast[i32](if month > 12 { 12 } else { month })
    max_d := Cast[i64](ISODaysInMonth(year, m))
    d := Cast[i32](if day > max_d { max_d } else { day })
    return some(ISODate(year: year, month: m, day: d))
}

// Temporal 4.5.2 RegulateTime (sec-temporal-regulatetime)
/// Validates or constrains `(hour..nanosecond)` under `overflow` (negative fields always fail).
export RegulateTime(hour: i64, minute: i64, second: i64, ms: i64, us: i64, ns: i64, overflow: TemporalOverflow): ?TimeRecord {
    if hour < 0 || minute < 0 || second < 0 || ms < 0 || us < 0 || ns < 0 {
        return none
    }
    if overflow == TemporalOverflow.Reject {
        if hour > 23 || minute > 59 || second > 59 || ms > 999 || us > 999 || ns > 999 {
            return none
        }
        return some(TimeRecord(
            hour: Cast[i32](hour),
            minute: Cast[i32](minute),
            second: Cast[i32](second),
            millisecond: Cast[i32](ms),
            microsecond: Cast[i32](us),
            nanosecond: Cast[i32](ns),
        ))
    }
    return some(TimeRecord(
        hour: Cast[i32](if hour > 23 { 23 } else { hour }),
        minute: Cast[i32](if minute > 59 { 59 } else { minute }),
        second: Cast[i32](if second > 59 { 59 } else { second }),
        millisecond: Cast[i32](if ms > 999 { 999 } else { ms }),
        microsecond: Cast[i32](if us > 999 { 999 } else { us }),
        nanosecond: Cast[i32](if ns > 999 { 999 } else { ns }),
    ))
}

/// Adds calendar duration `(years, months, weeks, days)` to `d` in the `iso8601` calendar (without `ISODateWithinLimits` check).
export ISODateAddRaw(d: ISODate, years: i64, months: i64, weeks: i64, days: i64, overflow: TemporalOverflow): ?ISODate {
    // Check magnitude bounds so intermediate y_bal cannot overflow i64.
    if years < -5_000_000_000 || years > 5_000_000_000 || months < -5_000_000_000 || months > 5_000_000_000 {
        return none
    }
    if weeks < -5_000_000_000 || weeks > 5_000_000_000 || days < -200_000_000_000 || days > 200_000_000_000 {
        return none
    }
    total_m := Cast[i64](d.month) - 1 + months
    y_bal := d.year + years + FloorDivI64(total_m, 12)
    m_bal := FloorModI64(total_m, 12) + 1
    reg := RegulateISODate(y_bal, m_bal, Cast[i64](d.day), overflow) else {
        return none
    }
    epoch_days := EpochDaysFromISODate(reg) + weeks * 7 + days
    return some(EpochDaysToISODate(epoch_days))
}

// Temporal 12.5.4 CalendarDateAdd for iso8601 (sec-temporal-calendar-date-add)
/// Adds `(years, months, weeks, days)` to `d` in `iso8601` and checks `ISODateWithinLimits`.
export ISODateAdd(d: ISODate, years: i64, months: i64, weeks: i64, days: i64, overflow: TemporalOverflow): ?ISODate {
    res := ISODateAddRaw(d, years, months, weeks, days, overflow) else { return none }
    if !ISODateWithinLimits(res) {
        return none
    }
    return some(res)
}

/// Clamps `(year, month, day)` (`1 <= month <= 12`) into a valid `ISODate` (`Constrain`).
ConstrainISODate(year: i64, month: i32, day: i32): ISODate {
    dim := ISODaysInMonth(year, month)
    return ISODate(year: year, month: month, day: if day > dim { dim } else { day })
}

// Temporal 12.5.5 CalendarDateUntil for iso8601 (sec-temporal-calendar-date-until)
/// Computes exact `iso8601` date difference from `one` to `two` balanced up to `largest_unit` (`Year..Day`) in O(1).
export CalendarISODateUntil(one: ISODate, two: ISODate, largest_unit: TemporalUnit): (years: i64, months: i64, weeks: i64, days: i64) {
    sign := CompareISODate(two, one)
    if sign == 0 {
        return (years: 0, months: 0, weeks: 0, days: 0)
    }
    if largest_unit == TemporalUnit.Day {
        d := EpochDaysFromISODate(two) - EpochDaysFromISODate(one)
        return (years: 0, months: 0, weeks: 0, days: d)
    }
    if largest_unit == TemporalUnit.Week {
        diff := EpochDaysFromISODate(two) - EpochDaysFromISODate(one)
        return (years: 0, months: 0, weeks: diff / 7, days: diff % 7)
    }
    var years: i64 = 0
    if largest_unit == TemporalUnit.Year {
        years = two.year - one.year
        plus_y := ConstrainISODate(one.year + years, one.month, one.day)
        if sign > 0 && CompareISODate(plus_y, two) > 0 {
            years -= 1
        } else if sign < 0 && CompareISODate(plus_y, two) < 0 {
            years += 1
        }
    }
    inter := ConstrainISODate(one.year + years, one.month, one.day)
    var months: i64 = (two.year - inter.year) * 12 + Cast[i64](two.month - inter.month)
    // Re-evaluate from `one` with `(years, months)` in case `one.day` was > `inter.day` (e.g. Jan 31 -> Feb 29 -> Mar 31).
    after_m := ISODateAddRaw(one, years, months, 0, 0, TemporalOverflow.Constrain) else { inter }
    if sign > 0 && CompareISODate(after_m, two) > 0 {
        months -= 1
    } else if sign < 0 && CompareISODate(after_m, two) < 0 {
        months += 1
    }
    base_d := ISODateAddRaw(one, years, months, 0, 0, TemporalOverflow.Constrain) else { inter }
    days := EpochDaysFromISODate(two) - EpochDaysFromISODate(base_d)
    return (years: years, months: months, weeks: 0, days: days)
}

// Temporal 5.5.8 DifferenceISODateTime (sec-temporal-differenceisodatetime)
/// Computes exact `InternalDurationRecord` difference `dt2 - dt1` balanced up to `largest_unit`.
export DifferenceISODateTime(dt1: ISODateTime, dt2: ISODateTime, largest_unit: TemporalUnit): num.I128Overflow!(years: i64, months: i64, weeks: i64, days: i64, time_ns: num.I128) {
    var time_dur := TimeRecordToNs(dt2.time) - TimeRecordToNs(dt1.time)
    date_sign := CompareISODate(dt2.date, dt1.date)
    var adjusted := dt2.date
    if date_sign > 0 && time_dur < 0 {
        adjusted = BalanceISODate(dt2.date.year, Cast[i64](dt2.date.month), Cast[i64](dt2.date.day) - 1)
        time_dur += NsPerDay
    } else if date_sign < 0 && time_dur > 0 {
        adjusted = BalanceISODate(dt2.date.year, Cast[i64](dt2.date.month), Cast[i64](dt2.date.day) + 1)
        time_dur -= NsPerDay
    }
    date_largest := if IsDateUnit(largest_unit) { largest_unit } else { TemporalUnit.Day }
    dd := CalendarISODateUntil(dt1.date, adjusted, date_largest)
    if IsTimeUnit(largest_unit) {
        day_ns := try num.I128.FromI64(dd.days).MulI64(NsPerDay)
        combined := try day_ns.AddI64(time_dur)
        return (years: 0, months: 0, weeks: 0, days: 0, time_ns: combined)
    }
    return (years: dd.years, months: dd.months, weeks: dd.weeks, days: dd.days, time_ns: num.I128.FromI64(time_dur))
}

/// Writes `monthCode` (`"M01".."M12"`) into `buf[0..3]`.
export FormatMonthCode(buf: mut []u8, month: i32): int {
    buf[0] = b'M'
    PutDigits2(buf, 1, month)
    return 3
}

/// Formats `TimeRecord` into `buf` (needs >= 20 bytes) with `precision` (`Minute`, `Auto`, `Digits0..Digits9`).
export FormatPlainTimeISO(buf: mut []u8, t: TimeRecord, precision: FractionalPrecision): int {
    PutDigits2(buf, 0, t.hour)
    buf[2] = b':'
    PutDigits2(buf, 3, t.minute)
    var pos := 5
    if precision != FractionalPrecision.Minute {
        buf[pos] = b':'
        PutDigits2(buf, pos + 1, t.second)
        pos += 3
        sub := t.millisecond * 1_000_000 + t.microsecond * 1_000 + t.nanosecond
        if precision == FractionalPrecision.Auto {
            if sub != 0 {
                buf[pos] = b'.'
                var f := sub
                for k in 0..9 {
                    buf[pos + 9 - k] = Trunc[u8](48 + f % 10)
                    f /= 10
                }
                pos += 10
                for buf[pos - 1] == b'0' {
                    pos -= 1
                }
            }
        } else {
            digits := match precision {
                .Digits0 { 0 }
                .Digits1 { 1 }
                .Digits2 { 2 }
                .Digits3 { 3 }
                .Digits4 { 4 }
                .Digits5 { 5 }
                .Digits6 { 6 }
                .Digits7 { 7 }
                .Digits8 { 8 }
                .Digits9 { 9 }
                _ { 0 }
            }
            if digits > 0 {
                buf[pos] = b'.'
                var nine: [9]u8 = [0; 9]
                var f := sub
                for k in 0..9 {
                    nine[8 - k] = Trunc[u8](48 + f % 10)
                    f /= 10
                }
                for k in 0..digits {
                    buf[pos + 1 + k] = nine[k]
                }
                pos += 1 + digits
            }
        }
    }
    return pos
}

/// Appends optional `[u-ca=iso8601]` or `[!u-ca=iso8601]` annotation into `buf` according to `cal_mode`.
FormatCalendarAnnotation(buf: mut []u8, cal_mode: TemporalCalendarName): int {
    if cal_mode == TemporalCalendarName.Always {
        src := b"[u-ca=iso8601]"
        for i in 0..src.Len() {
            buf[i] = src[i]
        }
        return src.Len()
    }
    if cal_mode == TemporalCalendarName.Critical {
        src := b"[!u-ca=iso8601]"
        for i in 0..src.Len() {
            buf[i] = src[i]
        }
        return src.Len()
    }
    return 0
}

/// Formats `ISODate` with `cal_mode` into `buf` (needs >= 32 bytes).
export FormatPlainDateISO(buf: mut []u8, d: ISODate, cal_mode: TemporalCalendarName): int {
    var pos := FormatISOYear(buf, d.year)
    buf[pos] = b'-'
    PutDigits2(buf, pos + 1, d.month)
    buf[pos + 3] = b'-'
    PutDigits2(buf, pos + 4, d.day)
    pos += 6
    pos += FormatCalendarAnnotation(mut buf[pos..], cal_mode)
    return pos
}

/// Formats `ISODateTime` with `precision` and `cal_mode` into `buf` (needs >= 64 bytes).
export FormatPlainDateTimeISO(buf: mut []u8, dt: ISODateTime, precision: FractionalPrecision, cal_mode: TemporalCalendarName): int {
    var pos := FormatISOYear(buf, dt.date.year)
    buf[pos] = b'-'
    PutDigits2(buf, pos + 1, dt.date.month)
    buf[pos + 3] = b'-'
    PutDigits2(buf, pos + 4, dt.date.day)
    buf[pos + 6] = b'T'
    pos += 7
    pos += FormatPlainTimeISO(mut buf[pos..], dt.time, precision)
    pos += FormatCalendarAnnotation(mut buf[pos..], cal_mode)
    return pos
}

// Temporal 9.3.18 TemporalYearMonthToString (sec-temporal-temporalyearmonthtostring)
/// Formats `PlainYearMonth` `ISODate` with `cal_mode` into `buf` (needs >= 36 bytes).
export FormatPlainYearMonthISO(buf: mut []u8, d: ISODate, cal_mode: TemporalCalendarName): int {
    var pos := FormatISOYear(buf, d.year)
    buf[pos] = b'-'
    PutDigits2(buf, pos + 1, d.month)
    pos += 3
    if cal_mode == TemporalCalendarName.Always || cal_mode == TemporalCalendarName.Critical {
        buf[pos] = b'-'
        PutDigits2(buf, pos + 1, d.day)
        pos += 3
        pos += FormatCalendarAnnotation(mut buf[pos..], cal_mode)
    }
    return pos
}

// Temporal 10.3.10 TemporalMonthDayToString (sec-temporal-temporalmonthdaytostring)
/// Formats `PlainMonthDay` `ISODate` with `cal_mode` into `buf` (needs >= 36 bytes).
export FormatPlainMonthDayISO(buf: mut []u8, d: ISODate, cal_mode: TemporalCalendarName): int {
    if cal_mode == TemporalCalendarName.Always || cal_mode == TemporalCalendarName.Critical {
        return FormatPlainDateISO(buf, d, cal_mode)
    }
    PutDigits2(buf, 0, d.month)
    buf[2] = b'-'
    PutDigits2(buf, 3, d.day)
    return 5
}

// Temporal 6.5.3 TemporalZonedDateTimeToString (sec-temporal-temporalzoneddatetimetostring)
/// Formats `epoch_ns` + `tz` with `precision`, `offset_display`, `tz_display`, and `cal_mode` into `buf` (needs >= 160 bytes).
export FormatZonedDateTimeISO(
    buf: mut []u8,
    epoch_ns: num.I128,
    tz: &TimeZoneInfo,
    precision: FractionalPrecision,
    offset_display: ZonedOffsetDisplay,
    tz_display: ZonedTimeZoneNameDisplay,
    cal_mode: TemporalCalendarName,
): num.I128DivError!int {
    off_ns := GetTimeZoneOffsetNanoseconds(tz, epoch_ns) else {
        fail num.I128DivByZero
    }
    dt := try GetISODateTimeFor(epoch_ns, off_ns)
    var pos := FormatISOYear(buf, dt.date.year)
    buf[pos] = b'-'
    PutDigits2(buf, pos + 1, dt.date.month)
    buf[pos + 3] = b'-'
    PutDigits2(buf, pos + 4, dt.date.day)
    buf[pos + 6] = b'T'
    pos += 7
    pos += FormatPlainTimeISO(mut buf[pos..], dt.time, precision)
    if offset_display == ZonedOffsetDisplay.Auto {
        pos += FormatUTCOffsetNanoseconds(mut buf[pos..], off_ns)
    }
    if tz_display != ZonedTimeZoneNameDisplay.Never {
        buf[pos] = b'['
        pos += 1
        if tz_display == ZonedTimeZoneNameDisplay.Critical {
            buf[pos] = b'!'
            pos += 1
        }
        if tz.is_offset {
            off_id := FormatOffsetTimeZoneIdentifier(tz.offset_ns)
            for i in 0..6 {
                buf[pos + i] = off_id[i]
            }
            pos += 6
        } else {
            nb := TimeZoneName(tz).AsBytes()
            for i in 0..nb.Len() {
                buf[pos + i] = nb[i]
            }
            pos += nb.Len()
        }
        buf[pos] = b']'
        pos += 1
    }
    pos += FormatCalendarAnnotation(mut buf[pos..], cal_mode)
    return pos
}

/// Formats a non-negative `I128` magnitude `mag` in base 10 into `buf` (needs >= 40 bytes), returning byte count.
export FormatI128AbsDecimal(buf: mut []u8, mag: num.I128): int {
    if mag.IsZero() {
        buf[0] = b'0'
        return 1
    }
    var tmp: [40]u8 = [0; 40]
    var count := 0
    var cur := mag
    for !cur.IsZero() {
        dr := cur.DivRemI64(10) else { break }
        tmp[count] = Trunc[u8](48 + dr.r)
        count += 1
        cur = dr.q
    }
    for i in 0..count {
        buf[i] = tmp[count - 1 - i]
    }
    return count
}

/// Formats `DurationRecord` (after rounding/subsecond balancing) into `buf` (needs >= 256 bytes).
export FormatTemporalDurationISO(buf: mut []u8, d: &DurationRecord, precision: FractionalPrecision): ?int {
    sign := DurationSign(d)
    var pos := 0
    if sign < 0 {
        buf[pos] = b'-'
        pos += 1
    }
    buf[pos] = b'P'
    pos += 1

    if !d.years.IsZero() {
        ay := d.years.Abs() else { return none }
        pos += FormatI128AbsDecimal(mut buf[pos..], ay)
        buf[pos] = b'Y'
        pos += 1
    }
    if !d.months.IsZero() {
        am := d.months.Abs() else { return none }
        pos += FormatI128AbsDecimal(mut buf[pos..], am)
        buf[pos] = b'M'
        pos += 1
    }
    if !d.weeks.IsZero() {
        aw := d.weeks.Abs() else { return none }
        pos += FormatI128AbsDecimal(mut buf[pos..], aw)
        buf[pos] = b'W'
        pos += 1
    }
    if !d.days.IsZero() {
        ad := d.days.Abs() else { return none }
        pos += FormatI128AbsDecimal(mut buf[pos..], ad)
        buf[pos] = b'D'
        pos += 1
    }

    // Balance subseconds (milliseconds, microseconds, nanoseconds) into seconds.
    var sub_ns := d.nanoseconds.Add(d.microseconds.MulI64(NsPerUs) else { return none }) else { return none }
    sub_ns = sub_ns.Add(d.milliseconds.MulI64(NsPerMs) else { return none }) else { return none }
    sub_ns = sub_ns.Add(d.seconds.MulI64(NsPerSecond) else { return none }) else { return none }
    sec_dr := sub_ns.DivRemI64(NsPerSecond) else { return none }
    whole_sec_abs := sec_dr.q.Abs() else { return none }
    frac_abs := if sec_dr.r < 0 { -sec_dr.r } else { sec_dr.r }

    has_hms := !d.hours.IsZero() || !d.minutes.IsZero() || !whole_sec_abs.IsZero() || frac_abs != 0
    is_blank := sign == 0
    if has_hms || is_blank || precision != FractionalPrecision.Auto {
        buf[pos] = b'T'
        pos += 1
        if !d.hours.IsZero() {
            ah := d.hours.Abs() else { return none }
            pos += FormatI128AbsDecimal(mut buf[pos..], ah)
            buf[pos] = b'H'
            pos += 1
        }
        if !d.minutes.IsZero() {
            amin := d.minutes.Abs() else { return none }
            pos += FormatI128AbsDecimal(mut buf[pos..], amin)
            buf[pos] = b'M'
            pos += 1
        }
        need_sec := !whole_sec_abs.IsZero() || frac_abs != 0 || precision != FractionalPrecision.Auto || (d.hours.IsZero() && d.minutes.IsZero())
        if need_sec {
            pos += FormatI128AbsDecimal(mut buf[pos..], whole_sec_abs)
            if precision == FractionalPrecision.Auto {
                if frac_abs != 0 {
                    buf[pos] = b'.'
                    var f := frac_abs
                    for k in 0..9 {
                        buf[pos + 9 - k] = Trunc[u8](48 + f % 10)
                        f /= 10
                    }
                    pos += 10
                    for buf[pos - 1] == b'0' {
                        pos -= 1
                    }
                }
            } else {
                digits := match precision {
                    .Digits0 { 0 }
                    .Digits1 { 1 }
                    .Digits2 { 2 }
                    .Digits3 { 3 }
                    .Digits4 { 4 }
                    .Digits5 { 5 }
                    .Digits6 { 6 }
                    .Digits7 { 7 }
                    .Digits8 { 8 }
                    .Digits9 { 9 }
                    _ { 0 }
                }
                if digits > 0 {
                    buf[pos] = b'.'
                    var nine: [9]u8 = [0; 9]
                    var f := frac_abs
                    for k in 0..9 {
                        nine[8 - k] = Trunc[u8](48 + f % 10)
                        f /= 10
                    }
                    for k in 0..digits {
                        buf[pos + 1 + k] = nine[k]
                    }
                    pos += 1 + digits
                }
            }
            buf[pos] = b'S'
            pos += 1
        }
    }
    return some(pos)
}

/// Compares exact UTC epoch nanoseconds of two `ISODateTime` values, returning `none` if either overflows `I128`.
export CompareISODateTimeNs(a: ISODateTime, b: ISODateTime): ?i32 {
    ns1 := GetUTCEpochNanoseconds(a) else { return none }
    ns2 := GetUTCEpochNanoseconds(b) else { return none }
    return some(Cast[i32](ns1.Cmp(ns2)))
}

/// Pure exact-`I128` `PlainDate` add/subtract (`is_sub == true` negates `dur`).
export AddPlainDatePure(d: ISODate, dur: &DurationRecord, overflow: TemporalOverflow, is_sub: bool): ?ISODate {
    total_ns := DurationToTotalTimeNs(dur) else { return none }
    bal_days := (total_ns.DivI64(NsPerDay) else { return none }).ToI64() else { return none }
    var years := dur.years.ToI64() else { return none }
    var months := dur.months.ToI64() else { return none }
    var weeks := dur.weeks.ToI64() else { return none }
    var days := bal_days
    if is_sub {
        years = -years
        months = -months
        weeks = -weeks
        days = -days
    }
    return ISODateAdd(d, years, months, weeks, days, overflow)
}

/// Pure exact-`I128` `PlainDateTime` add/subtract (`is_sub == true` negates `dur`).
export AddPlainDateTimePure(dt: ISODateTime, dur: &DurationRecord, overflow: TemporalOverflow, is_sub: bool): ?ISODateTime {
    var years := dur.years.ToI64() else { return none }
    var months := dur.months.ToI64() else { return none }
    var weeks := dur.weeks.ToI64() else { return none }
    var days := dur.days.ToI64() else { return none }
    var time_ns := DurationToTimeNs(dur) else { return none }
    if is_sub {
        years = -years
        months = -months
        weeks = -weeks
        days = -days
        time_ns = time_ns.Neg() else { return none }
    }
    tod_total := num.I128.FromI64(TimeRecordToNs(dt.time)).Add(time_ns) else { return none }
    dr := tod_total.DivRemFloorI64(NsPerDay) else { return none }
    carry_days := dr.q.ToI64() else { return none }
    next_date := ISODateAddRaw(dt.date, years, months, weeks, days + carry_days, overflow) else { return none }
    next_dt := ISODateTime(date: next_date, time: NsToTimeRecord(dr.r))
    if !ISODateTimeWithinLimits(next_dt) {
        return none
    }
    return some(next_dt)
}
