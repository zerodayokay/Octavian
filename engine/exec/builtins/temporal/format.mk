// Why: ISO strings must preserve years, offsets and subsecond precision.
// What: Format plain and zoned Temporal values and ISO durations.
// How: Write digits directly to caller-provided buffers using integer arithmetic.

import oct_base.num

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
