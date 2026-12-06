// Why: Temporal string coercions must parse RFC 9557 / ECMA-Temporal ISO 8601 dates, times, instants, offsets, durations, and annotations.
//
// What: ParsedDateTimeString, ParsedDuration, MonthCodeParts, ParseDateTimeCore, and ParseTemporal* / ParseOffsetString functions.
//
// How: Validates grammar strictly with ASCII-only signs, sub-second accumulation in exact I128, and RFC 9557 critical annotation checks.

import oct_base.num

/// Parsed `ISODateTime` + optional UTC offset (`Z` or numeric offset) + optional time zone & calendar annotations.
export struct ParsedDateTimeString {
    /// Parsed proleptic Gregorian date and time-of-day (leap second `60` clamped to `59`).
    export dt: ISODateTime
    /// `true` iff an explicit `'T'`/`'t'`/`' '` time component was present.
    export has_time: bool
    /// `true` iff a `Z`/`z` UTC designator was present.
    export has_z: bool
    /// `true` iff a numeric `[+-]HH...` UTC offset was present.
    export has_offset: bool
    /// Parsed UTC offset in nanoseconds (valid when `has_offset`).
    export offset_ns: i64
    /// `true` iff the numeric UTC offset carried seconds or sub-seconds precision.
    export offset_has_subminute: bool
    /// `true` iff a `[TimeZoneAnnotation]` was present.
    export has_tz: bool
    /// Extracted time-zone annotation (valid when `has_tz`).
    export tz: TimeZoneInfo
    /// `true` iff a `[u-ca=...]` calendar annotation was present.
    export has_cal: bool
    /// `true` iff the first `[u-ca=...]` calendar annotation is `"iso8601"` (ASCII case-insensitive).
    export cal_is_iso: bool
}

/// Parsed Temporal duration components in exact `num.I128` (for `Instant.prototype.add` / `subtract`).
export struct ParsedDuration {
    /// Calendar year magnitude (non-negative before sign; signed by `sign`).
    export years: num.I128
    /// Calendar month magnitude (signed by `sign`).
    export months: num.I128
    /// Calendar week magnitude (signed by `sign`).
    export weeks: num.I128
    /// Calendar day magnitude (signed by `sign`).
    export days: num.I128
    /// Exact time duration total in nanoseconds (`hours..nanoseconds`, signed by `sign`).
    export time_ns: num.I128
}

IsDigit(c: u8): bool {
    return c >= b'0' && c <= b'9'
}

IsAlpha(c: u8): bool {
    return (c >= b'a' && c <= b'z') || (c >= b'A' && c <= b'Z')
}

IsLowerAlpha(c: u8): bool {
    return c >= b'a' && c <= b'z'
}

IsAlnum(c: u8): bool {
    return IsDigit(c) || IsAlpha(c)
}

/// Reads exactly `count` ASCII digits at `*pos` into a non-negative `i64`.
ReadExactDigits(b: []u8, pos: mut int, count: int): ?i64 {
    if *pos + count > b.Len() {
        return none
    }
    var val: i64 = 0
    for i in 0..count {
        c := b[*pos + i]
        if !IsDigit(c) {
            return none
        }
        val = val * 10 + Cast[i64](c - b'0')
    }
    *pos += count
    return some(val)
}

/// Parses 1..9 fractional digits scaled to nanoseconds `[0, 999_999_999]`, starting after `'.'` or `','`.
ReadFrac9(b: []u8, pos: mut int): ?i64 {
    n := b.Len()
    if *pos >= n {
        return none
    }
    var digits := 0
    var scale: i64 = 100_000_000
    var frac_ns: i64 = 0
    for *pos < n && IsDigit(b[*pos]) {
        if digits >= 9 {
            return none
        }
        frac_ns += Cast[i64](b[*pos] - b'0') * scale
        scale /= 10
        digits += 1
        *pos += 1
    }
    if digits == 0 {
        return none
    }
    return some(frac_ns)
}

/// Parses `DateYear`: `YYYY` or `[+-]YYYYYY` (rejecting `-000000` and non-ASCII signs).
ParseISOYear(b: []u8, pos: mut int): ?i64 {
    n := b.Len()
    if *pos >= n {
        return none
    }
    c0 := b[*pos]
    if c0 == b'+' || c0 == b'-' {
        neg := c0 == b'-'
        *pos += 1
        y6 := ReadExactDigits(b, pos, 6) else {
            return none
        }
        if neg && y6 == 0 {
            return none
        }
        return some(if neg { -y6 } else { y6 })
    }
    y4 := ReadExactDigits(b, pos, 4) else {
        return none
    }
    return some(y4)
}

/// Parses `TimeSpec` starting after the `'T'`/`'t'`/`' '` separator (`hour`..subseconds).
ParseTimeSpec(b: []u8, pos: mut int): ?TimeRecord {
    n := b.Len()
    hour := Cast[i32](ReadExactDigits(b, pos, 2) else { return none })
    if hour < 0 || hour > 23 {
        return none
    }
    if *pos >= n {
        return some(TimeRecord(hour: hour, minute: 0, second: 0, millisecond: 0, microsecond: 0, nanosecond: 0))
    }
    var minute: i32 = 0
    var second: i32 = 0
    var ms: i32 = 0
    var us: i32 = 0
    var ns: i32 = 0
    has_colon := b[*pos] == b':'
    if has_colon {
        *pos += 1
        minute = Cast[i32](ReadExactDigits(b, pos, 2) else { return none })
    } else if IsDigit(b[*pos]) {
        minute = Cast[i32](ReadExactDigits(b, pos, 2) else { return none })
    } else {
        return some(TimeRecord(hour: hour, minute: 0, second: 0, millisecond: 0, microsecond: 0, nanosecond: 0))
    }
    if minute < 0 || minute > 59 {
        return none
    }
    if *pos < n {
        if has_colon {
            if b[*pos] == b':' {
                *pos += 1
                raw_sec := Cast[i32](ReadExactDigits(b, pos, 2) else { return none })
                if raw_sec < 0 || raw_sec > 60 {
                    return none
                }
                second = if raw_sec == 60 { 59 } else { raw_sec }
                if *pos < n && (b[*pos] == b'.' || b[*pos] == b',') {
                    *pos += 1
                    frac := ReadFrac9(b, pos) else { return none }
                    ms = Cast[i32](frac / 1_000_000)
                    us = Cast[i32]((frac / 1_000) % 1_000)
                    ns = Cast[i32](frac % 1_000)
                }
            }
        } else if IsDigit(b[*pos]) {
            raw_sec := Cast[i32](ReadExactDigits(b, pos, 2) else { return none })
            if raw_sec < 0 || raw_sec > 60 {
                return none
            }
            second = if raw_sec == 60 { 59 } else { raw_sec }
            if *pos < n && (b[*pos] == b'.' || b[*pos] == b',') {
                *pos += 1
                frac := ReadFrac9(b, pos) else { return none }
                ms = Cast[i32](frac / 1_000_000)
                us = Cast[i32]((frac / 1_000) % 1_000)
                ns = Cast[i32](frac % 1_000)
            }
        }
    }
    return some(TimeRecord(hour: hour, minute: minute, second: second, millisecond: ms, microsecond: us, nanosecond: ns))
}

/// Parses `UTCOffset` starting at `'+'` or `'-'`, returning `(offset_ns, has_subminute)`.
ParseUTCOffset(b: []u8, pos: mut int): ?(ns: i64, subminute: bool) {
    n := b.Len()
    if *pos >= n {
        return none
    }
    sign_c := b[*pos]
    if sign_c != b'+' && sign_c != b'-' {
        return none
    }
    neg := sign_c == b'-'
    *pos += 1
    oh := ReadExactDigits(b, pos, 2) else { return none }
    if oh > 23 {
        return none
    }
    var om: i64 = 0
    var os: i64 = 0
    var ofrac: i64 = 0
    var subminute := false
    if *pos < n {
        has_colon := b[*pos] == b':'
        if has_colon {
            *pos += 1
            om = ReadExactDigits(b, pos, 2) else { return none }
            if om > 59 {
                return none
            }
            if *pos < n && b[*pos] == b':' {
                subminute = true
                *pos += 1
                os = ReadExactDigits(b, pos, 2) else { return none }
                if os > 59 {
                    return none
                }
                if *pos < n && (b[*pos] == b'.' || b[*pos] == b',') {
                    *pos += 1
                    ofrac = ReadFrac9(b, pos) else { return none }
                }
            }
        } else if IsDigit(b[*pos]) {
            om = ReadExactDigits(b, pos, 2) else { return none }
            if om > 59 {
                return none
            }
            if *pos < n && IsDigit(b[*pos]) {
                subminute = true
                os = ReadExactDigits(b, pos, 2) else { return none }
                if os > 59 {
                    return none
                }
                if *pos < n && (b[*pos] == b'.' || b[*pos] == b',') {
                    *pos += 1
                    ofrac = ReadFrac9(b, pos) else { return none }
                }
            }
        }
    }
    abs_ns := oh * NsPerHour + om * NsPerMinute + os * NsPerSecond + ofrac
    return some((ns: if neg { -abs_ns } else { abs_ns }, subminute: subminute))
}

IsTzLead(c: u8): bool {
    return IsAlpha(c) || c == b'.' || c == b'_'
}

IsTzCont(c: u8): bool {
    return IsAlnum(c) || c == b'.' || c == b'_' || c == b'+' || c == b'-'
}

/// Parses `TimeZoneIANAName` starting at `*pos`: `TZLeadingChar TZChar* ('/' TZLeadingChar TZChar*)*` without `.` or `..` segments.
ParseIANANameSlice(b: []u8, pos: mut int): ?[]u8 {
    n := b.Len()
    start := *pos
    if *pos >= n {
        return none
    }
    for {
        seg_start := *pos
        if *pos >= n || !IsTzLead(b[*pos]) {
            return none
        }
        *pos += 1
        for *pos < n && IsTzCont(b[*pos]) {
            *pos += 1
        }
        seg := b[seg_start..*pos]
        if BytesEq(seg, b".") || BytesEq(seg, b"..") {
            return none
        }
        if *pos < n && b[*pos] == b'/' {
            *pos += 1
            continue
        }
        break
    }
    return some(b[start..*pos])
}

/// Parses RFC 9557 `[TimeZoneAnnotation]` or `[Annotation]` list starting at `*pos` to end of `b`.
/// If `require_valid_tz` is `true`, a `[TimeZoneIANAName]` annotation must resolve via `GetAvailableNamedTimeZoneIdentifier`.
ParseAnnotations(b: []u8, pos: mut int, require_valid_tz: bool): ?(has_tz: bool, tz: TimeZoneInfo, has_cal: bool, cal_is_iso: bool) {
    n := b.Len()
    var has_tz := false
    var tz := MakeOffsetTimeZoneInfo(0)
    var saw_first := false
    var cal_count := 0
    var cal_critical := false
    var cal_is_iso := true

    for *pos < n {
        if b[*pos] != b'[' {
            return none
        }
        *pos += 1
        if *pos >= n {
            return none
        }
        var critical := false
        if b[*pos] == b'!' {
            critical = true
            *pos += 1
            if *pos >= n {
                return none
            }
        }
        c0 := b[*pos]
        if !saw_first && (c0 == b'+' || c0 == b'-' || IsTzLead(c0)) {
            if c0 == b'+' || c0 == b'-' {
                off := ParseUTCOffset(b, pos) else { return none }
                if off.subminute || *pos >= n || b[*pos] != b']' {
                    return none
                }
                *pos += 1
                has_tz = true
                tz = MakeOffsetTimeZoneInfo(off.ns)
                saw_first = true
                continue
            }
            // Distinguish `[TimeZoneIANAName]` from `[key=value]` by checking for `=` before `]`.
            tz_save := *pos
            if tz_bytes := ParseIANANameSlice(b, pos) {
                if *pos < n && b[*pos] == b']' {
                    *pos += 1
                    has_tz = true
                    if named_tz := MakeNamedTimeZoneInfo(tz_bytes) {
                        tz = named_tz
                    } else {
                        if require_valid_tz {
                            return none
                        }
                        // Non-TZ-validated strings accept syntactically valid IANA-shaped annotations.
                        tz = MakeUtcTimeZoneInfo()
                    }
                    saw_first = true
                    continue
                }
            }
            *pos = tz_save
        }
        saw_first = true

        // Must be `AnnotationKey '=' AnnotationValue` (`AnnotationKey`: `[a-z_][a-z0-9_-]*`).
        key_start := *pos
        if !(IsLowerAlpha(b[*pos]) || b[*pos] == b'_') {
            return none
        }
        *pos += 1
        for *pos < n && (IsLowerAlpha(b[*pos]) || IsDigit(b[*pos]) || b[*pos] == b'_' || b[*pos] == b'-') {
            *pos += 1
        }
        key := b[key_start..*pos]
        if *pos >= n || b[*pos] != b'=' {
            return none
        }
        *pos += 1
        // AnnotationValue: `[A-Za-z0-9]+ ('-' [A-Za-z0-9]+)*`.
        val_start := *pos
        for {
            var sl := 0
            for *pos < n && IsAlnum(b[*pos]) {
                sl += 1
                *pos += 1
            }
            if sl == 0 {
                return none
            }
            if *pos < n && b[*pos] == b'-' {
                *pos += 1
                continue
            }
            break
        }
        val := b[val_start..*pos]
        if *pos >= n || b[*pos] != b']' {
            return none
        }
        *pos += 1
        if BytesEq(key, b"u-ca") {
            if cal_count == 0 {
                cal_is_iso = BytesAsciiLowerEq(val, b"iso8601")
            }
            cal_count += 1
            if critical {
                cal_critical = true
            }
            if cal_count > 1 && cal_critical {
                return none
            }
        } else if critical {
            return none
        }
    }
    return some((has_tz: has_tz, tz: tz, has_cal: cal_count > 0, cal_is_iso: cal_is_iso))
}

/// Parses an ISO date + optional time/Z/offset/annotations into `ParsedDateTimeString`.
export ParseDateTimeCore(b: []u8, require_valid_tz: bool): ?ParsedDateTimeString {
    n := b.Len()
    var pos := 0
    year := ParseISOYear(b, mut pos) else { return none }
    if pos >= n {
        return none
    }
    has_dash := b[pos] == b'-'
    if has_dash {
        pos += 1
    }
    month := Cast[i32](ReadExactDigits(b, mut pos, 2) else { return none })
    if has_dash {
        if pos >= n || b[pos] != b'-' {
            return none
        }
        pos += 1
    } else if pos < n && b[pos] == b'-' {
        return none
    }
    day := Cast[i32](ReadExactDigits(b, mut pos, 2) else { return none })
    if !IsValidISODate(year, month, day) {
        return none
    }

    var time := MidnightTimeRecord()
    var has_time := false
    var has_z := false
    var has_offset := false
    var offset_ns: i64 = 0
    var offset_subminute := false

    if pos < n && (b[pos] == b'T' || b[pos] == b't' || b[pos] == b' ') {
        has_time = true
        pos += 1
        time = ParseTimeSpec(b, mut pos) else { return none }
        if pos < n {
            if b[pos] == b'Z' || b[pos] == b'z' {
                has_z = true
                pos += 1
            } else if b[pos] == b'+' || b[pos] == b'-' {
                off := ParseUTCOffset(b, mut pos) else { return none }
                has_offset = true
                offset_ns = off.ns
                offset_subminute = off.subminute
            }
        }
    }

    ann := ParseAnnotations(b, mut pos, require_valid_tz) else { return none }
    if pos != n {
        return none
    }
    return some(ParsedDateTimeString(
        dt: ISODateTime(date: ISODate(year: year, month: month, day: day), time: time),
        has_time: has_time,
        has_z: has_z,
        has_offset: has_offset,
        offset_ns: offset_ns,
        offset_has_subminute: offset_subminute,
        has_tz: ann.has_tz,
        tz: ann.tz,
        has_cal: ann.has_cal,
        cal_is_iso: ann.cal_is_iso,
    ))
}

// Temporal 3.5.1 / 5.5.1 / 13.30 ParseTemporalDateTimeString (sec-temporal-parsetemporaldatetimestring)
/// Parses an ISO date/date-time string without `'Z'` UTC designator and with `"iso8601"` calendar (or none).
export ParseTemporalDateTimeString(b: []u8): ?ParsedDateTimeString {
    parsed := ParseDateTimeCore(b, false) else { return none }
    if parsed.has_z {
        return none
    }
    if parsed.has_cal && !parsed.cal_is_iso {
        return none
    }
    return some(parsed)
}

// Temporal 3.5.1 ParseTemporalDateString (sec-temporal-parsetemporaldatestring)
/// Parses `b` into an `ISODate` within `ISODateWithinLimits`, rejecting `'Z'` and non-ISO calendars.
export ParseTemporalPlainDateString(b: []u8): ?ISODate {
    parsed := ParseTemporalDateTimeString(b) else { return none }
    if !ISODateWithinLimits(parsed.dt.date) {
        return none
    }
    return some(parsed.dt.date)
}

// Temporal 5.5.1 ParseTemporalDateTimeString (sec-temporal-parsetemporaldatetimestring)
/// Parses `b` into an `ISODateTime` within `ISODateTimeWithinLimits`, rejecting `'Z'` and non-ISO calendars.
export ParseTemporalPlainDateTimeString(b: []u8): ?ISODateTime {
    parsed := ParseTemporalDateTimeString(b) else { return none }
    if !ISODateTimeWithinLimits(parsed.dt) {
        return none
    }
    return some(parsed.dt)
}

Parse2DigitsAt(b: []u8, at: int): ?i32 {
    if !IsDigit(b[at]) || !IsDigit(b[at + 1]) {
        return none
    }
    return some(Cast[i32]((b[at] - b'0') * 10 + (b[at + 1] - b'0')))
}

/// Returns `true` iff `prefix` (time+offset part before `[`) matches `YYYY-MM`, `YYYYMM`, `MM-DD`, or `MMDD`.
IsAmbiguousYearMonthOrMonthDay(prefix: []u8): bool {
    plen := prefix.Len()
    if plen == 4 {
        m := Parse2DigitsAt(prefix, 0) else { return false }
        d := Parse2DigitsAt(prefix, 2) else { return false }
        return m >= 1 && m <= 12 && d >= 1 && d <= ISODaysInMonth(1972, m)
    }
    if plen == 5 && prefix[2] == b'-' {
        m := Parse2DigitsAt(prefix, 0) else { return false }
        d := Parse2DigitsAt(prefix, 3) else { return false }
        return m >= 1 && m <= 12 && d >= 1 && d <= ISODaysInMonth(1972, m)
    }
    if plen == 6 {
        _ = Parse2DigitsAt(prefix, 0) else { return false }
        _ = Parse2DigitsAt(prefix, 2) else { return false }
        m := Parse2DigitsAt(prefix, 4) else { return false }
        return m >= 1 && m <= 12
    }
    if plen == 7 && prefix[4] == b'-' {
        _ = Parse2DigitsAt(prefix, 0) else { return false }
        _ = Parse2DigitsAt(prefix, 2) else { return false }
        m := Parse2DigitsAt(prefix, 5) else { return false }
        return m >= 1 && m <= 12
    }
    return false
}

// Temporal 4.5.1 / 13.30 ParseTemporalTimeString (sec-temporal-parsetemporaltimestring)
/// Parses `b` as a Temporal ISO time string (date+time, `'T'`/`'t'`+time, or unambiguous bare time), rejecting `'Z'`.
export ParseTemporalTimeString(b: []u8): ?TimeRecord {
    n := b.Len()
    if n == 0 {
        return none
    }
    // 1. Try full DateTime string (must have explicit time and no `Z`).
    if parsed := ParseDateTimeCore(b, false) {
        if parsed.has_time && !parsed.has_z {
            return some(parsed.dt.time)
        }
        return none
    }
    // 2. Try bare TimeSpec (optionally prefixed with `'T'`/`'t'`).
    var pos := 0
    has_t := b[0] == b'T' || b[0] == b't'
    if has_t {
        pos = 1
    }
    time := ParseTimeSpec(b, mut pos) else { return none }
    if pos < n {
        if b[pos] == b'Z' || b[pos] == b'z' {
            return none
        }
        if b[pos] == b'+' || b[pos] == b'-' {
            _ = ParseUTCOffset(b, mut pos) else { return none }
        }
    }
    prefix_end := pos
    _ = ParseAnnotations(b, mut pos, false) else { return none }
    if pos != n {
        return none
    }
    if !has_t && IsAmbiguousYearMonthOrMonthDay(b[0..prefix_end]) {
        return none
    }
    return some(time)
}

/// Parsed syntax of an ECMA-Temporal `MonthCode` (`"M01"`..`"M99"` or `"M01L"`..`"M99L"`).
export struct MonthCodeParts {
    export month: i32
    export is_leap: bool
}

/// Validates ONLY the syntactic form of `MonthCode` (`'M' + Digit + Digit + ['L']`) per Temporal 12.2.
export ParseMonthCodeSyntax(b: []u8): ?MonthCodeParts {
    n := b.Len()
    if (n != 3 && n != 4) || b[0] != b'M' || !IsDigit(b[1]) || !IsDigit(b[2]) {
        return none
    }
    if n == 4 && b[3] != b'L' {
        return none
    }
    m := Cast[i32]((b[1] - b'0') * 10 + (b[2] - b'0'))
    return some(MonthCodeParts(month: m, is_leap: n == 4))
}

/// Parses an ISO 8601 `monthCode` (`"M01".."M12"`) into month `1..12`.
export ParseMonthCode(b: []u8): ?i32 {
    mc := ParseMonthCodeSyntax(b) else { return none }
    if mc.is_leap || mc.month < 1 || mc.month > 12 {
        return none
    }
    return some(mc.month)
}

/// Parses `DateSpecYearMonth` (`YYYY-MM`, `[+-]YYYYYY-MM`, `YYYYMM`, `[+-]YYYYYYMM`) or `DateSpecMonthDay` (`--MM-DD`, `--MMDD`, `MM-DD`, `MMDD`) + annotations.
ParseYearMonthOrMonthDayPrefix(b: []u8): ?(has_cal: bool, cal_is_iso: bool) {
    n := b.Len()
    var pos := 0
    // Try YearMonth: ISOYear ['-'] MM
    if y := ParseISOYear(b, mut pos) {
        _ = y
        if pos < n && b[pos] == b'-' {
            pos += 1
        }
        if m := ReadExactDigits(b, mut pos, 2) {
            if m >= 1 && m <= 12 {
                if ann := ParseAnnotations(b, mut pos, false) {
                    if pos == n {
                        return some((has_cal: ann.has_cal, cal_is_iso: ann.cal_is_iso))
                    }
                }
            }
        }
    }
    // Try MonthDay: ['--'] MM ['-'] DD
    pos = 0
    if n >= 2 && b[0] == b'-' && b[1] == b'-' {
        pos = 2
    }
    m := ReadExactDigits(b, mut pos, 2) else { return none }
    if m < 1 || m > 12 {
        return none
    }
    if pos < n && b[pos] == b'-' {
        pos += 1
    }
    d := ReadExactDigits(b, mut pos, 2) else { return none }
    if d < 1 || d > Cast[i64](ISODaysInMonth(1972, Cast[i32](m))) {
        return none
    }
    ann := ParseAnnotations(b, mut pos, false) else { return none }
    if pos != n {
        return none
    }
    return some((has_cal: ann.has_cal, cal_is_iso: ann.cal_is_iso))
}

// Temporal 12.3.1 ParseTemporalCalendarString (sec-temporal-parsetemporalcalendarstring)
/// Parses a calendar identifier or ISO 8601 string with optional `[u-ca=...]` into `"iso8601"`, or `none` if unsupported.
export ParseTemporalCalendarString(b: []u8): ?str {
    if BytesAsciiLowerEq(b, b"iso8601") {
        return some(CalendarIdIso8601)
    }
    if parsed := ParseDateTimeCore(b, false) {
        if parsed.has_cal && !parsed.cal_is_iso {
            return none
        }
        return some(CalendarIdIso8601)
    }
    if ym := ParseYearMonthOrMonthDayPrefix(b) {
        if ym.has_cal && !ym.cal_is_iso {
            return none
        }
        return some(CalendarIdIso8601)
    }
    // Also accept TimeString with optional calendar annotation.
    n := b.Len()
    if n > 0 {
        var pos := 0
        if b[0] == b'T' || b[0] == b't' {
            pos = 1
        }
        if ts := ParseTimeSpec(b, mut pos) {
            _ = ts
            if pos < n && (b[pos] == b'+' || b[pos] == b'-') {
                if uoff := ParseUTCOffset(b, mut pos) { _ = uoff } else { return none }
            } else if pos < n && (b[pos] == b'Z' || b[pos] == b'z') {
                pos += 1
            }
            if ann := ParseAnnotations(b, mut pos, false) {
                if pos == n {
                    if ann.has_cal && !ann.cal_is_iso {
                        return none
                    }
                    return some(CalendarIdIso8601)
                }
            }
        }
    }
    return none
}

// Temporal 8.5.1 / 13.30 ParseTemporalInstantString (sec-temporal-parsetemporalinstantstring)
/// Parses `b` as a Temporal ISO instant string (`date + time + (Z | UTCOffset) + annotations`) into exact `I128` epoch nanoseconds.
export ParseTemporalInstantString(b: []u8): ?num.I128 {
    // 1. Must contain date, time separator (verified by has_z || has_offset since ParseDateTimeCore only parses Z/offset after time), and Z or numeric offset.
    parsed := ParseDateTimeCore(b, false) else {
        return none
    }
    if !parsed.has_z && !parsed.has_offset {
        return none
    }
    utc_ns := GetUTCEpochNanoseconds(parsed.dt) else {
        return none
    }
    off: i64 = if parsed.has_offset { parsed.offset_ns } else { 0 }
    instant_ns := utc_ns.SubI64(off) else {
        return none
    }
    if !IsValidEpochNanoseconds(instant_ns) {
        return none
    }
    return some(instant_ns)
}

// Temporal 11.1.3 ParseTimeZoneIdentifier (sec-temporal-parsetimezoneidentifier)
/// Parses `b` as a bare `TimeZoneIdentifier` (IANA name or non-subminute `[+-]HH[:MM]`), rejecting full ISO date-time strings.
export ParseTimeZoneIdentifier(b: []u8): ?TimeZoneInfo {
    n := b.Len()
    if n == 0 {
        return none
    }
    // 1. Try bare UTCOffset[~SubMinutePrecision] (`[+-]HH`, `[+-]HHMM`, `[+-]HH:MM`).
    if (b[0] == b'+' || b[0] == b'-') && n <= 6 {
        var pos := 0
        if off := ParseUTCOffset(b, mut pos) {
            if pos == n && !off.subminute {
                return some(MakeOffsetTimeZoneInfo(off.ns))
            }
        }
    }
    // 2. Try bare `TimeZoneIANAName`.
    if IsTzLead(b[0]) {
        var pos := 0
        if tz_bytes := ParseIANANameSlice(b, mut pos) {
            if pos == n {
                return MakeNamedTimeZoneInfo(tz_bytes)
            }
        }
    }
    return none
}

// Temporal 11.6.11 ParseTemporalTimeZoneString (sec-temporal-parsetemporaltimezonestring)
/// Parses `b` as a `TimeZoneIdentifier` (IANA name or `[+-]HH:MM`) or a zoned/offset ISO date-time string into canonical `TimeZoneInfo`.
export ParseTemporalTimeZoneString(b: []u8): ?TimeZoneInfo {
    if bare := ParseTimeZoneIdentifier(b) {
        return some(bare)
    }
    // 3. Try ISO date-time string containing `[tz]`, `Z`, or non-subminute numeric offset.
    parsed := ParseDateTimeCore(b, true) else {
        return none
    }
    if parsed.has_tz {
        return some(parsed.tz)
    }
    if parsed.has_z {
        return some(MakeUtcTimeZoneInfo())
    }
    if parsed.has_offset && !parsed.offset_has_subminute {
        return some(MakeOffsetTimeZoneInfo(parsed.offset_ns))
    }
    return none
}

/// Reads a variable-length non-negative decimal integer in `I128` at `*pos`.
ReadUIntI128(b: []u8, pos: mut int): ?num.I128 {
    n := b.Len()
    var v := num.I128Zero
    var digits := 0
    for *pos < n && IsDigit(b[*pos]) {
        v = v.MulI64(10) else { return none }
        v = v.AddI64(Cast[i64](b[*pos] - b'0')) else { return none }
        digits += 1
        *pos += 1
    }
    if digits == 0 {
        return none
    }
    return some(v)
}

// Temporal 7.5.20 ParseTemporalDurationString (sec-temporal-parsetemporaldurationstring)
/// Parses an ISO 8601 duration string into a full 10-field `DurationRecord` using exact `I128` arithmetic.
export ParseTemporalDurationRecord(b: []u8): ?DurationRecord {
    n := b.Len()
    var pos := 0
    if pos >= n {
        return none
    }
    var neg := false
    if b[pos] == b'+' || b[pos] == b'-' {
        neg = b[pos] == b'-'
        pos += 1
    }
    if pos >= n || (b[pos] != b'P' && b[pos] != b'p') {
        return none
    }
    pos += 1
    if pos >= n {
        return none
    }

    var years := num.I128Zero
    var months := num.I128Zero
    var weeks := num.I128Zero
    var days := num.I128Zero
    var hours := num.I128Zero
    var minutes := num.I128Zero
    var seconds := num.I128Zero
    var ms := num.I128Zero
    var us := num.I128Zero
    var ns := num.I128Zero
    var has_any := false
    var date_stage := 0 // 0: before Y, 1: after Y, 2: after M, 3: after W, 4: after D

    // Date part before `T`/`t`.
    for pos < n && b[pos] != b'T' && b[pos] != b't' {
        val := ReadUIntI128(b, mut pos) else { return none }
        if pos >= n {
            return none
        }
        unit_c := b[pos]
        pos += 1
        if (unit_c == b'Y' || unit_c == b'y') && date_stage < 1 {
            years = val
            date_stage = 1
        } else if (unit_c == b'M' || unit_c == b'm') && date_stage < 2 {
            months = val
            date_stage = 2
        } else if (unit_c == b'W' || unit_c == b'w') && date_stage < 3 {
            weeks = val
            date_stage = 3
        } else if (unit_c == b'D' || unit_c == b'd') && date_stage < 4 {
            days = val
            date_stage = 4
        } else {
            return none
        }
        has_any = true
    }

    // Time part after `T`/`t`.
    if pos < n && (b[pos] == b'T' || b[pos] == b't') {
        pos += 1
        if pos >= n {
            return none
        }
        var time_stage := 0 // 0: before H, 1: after H, 2: after M, 3: after S
        var saw_frac := false
        var has_time_unit := false
        for pos < n {
            if saw_frac {
                return none
            }
            val := ReadUIntI128(b, mut pos) else { return none }
            var frac9: i64 = 0
            if pos < n && (b[pos] == b'.' || b[pos] == b',') {
                pos += 1
                frac9 = ReadFrac9(b, mut pos) else { return none }
                saw_frac = true
            }
            if pos >= n {
                return none
            }
            uc := b[pos]
            pos += 1
            if (uc == b'H' || uc == b'h') && time_stage < 1 {
                hours = val
                if frac9 != 0 {
                    var rem := frac9 * 3_600
                    minutes = num.I128.FromI64(rem / NsPerMinute)
                    rem %= NsPerMinute
                    seconds = num.I128.FromI64(rem / NsPerSecond)
                    rem %= NsPerSecond
                    ms = num.I128.FromI64(rem / NsPerMs)
                    rem %= NsPerMs
                    us = num.I128.FromI64(rem / NsPerUs)
                    ns = num.I128.FromI64(rem % NsPerUs)
                }
                time_stage = 1
            } else if (uc == b'M' || uc == b'm') && time_stage < 2 {
                minutes = val
                if frac9 != 0 {
                    var rem := frac9 * 60
                    seconds = num.I128.FromI64(rem / NsPerSecond)
                    rem %= NsPerSecond
                    ms = num.I128.FromI64(rem / NsPerMs)
                    rem %= NsPerMs
                    us = num.I128.FromI64(rem / NsPerUs)
                    ns = num.I128.FromI64(rem % NsPerUs)
                }
                time_stage = 2
            } else if (uc == b'S' || uc == b's') && time_stage < 3 {
                seconds = val
                if frac9 != 0 {
                    ms = num.I128.FromI64(frac9 / NsPerMs)
                    rem := frac9 % NsPerMs
                    us = num.I128.FromI64(rem / NsPerUs)
                    ns = num.I128.FromI64(rem % NsPerUs)
                }
                time_stage = 3
            } else {
                return none
            }
            has_time_unit = true
            has_any = true
        }
        if !has_time_unit {
            return none
        }
    }

    if !has_any || pos != n {
        return none
    }
    if neg {
        years = years.Neg() else { return none }
        months = months.Neg() else { return none }
        weeks = weeks.Neg() else { return none }
        days = days.Neg() else { return none }
        hours = hours.Neg() else { return none }
        minutes = minutes.Neg() else { return none }
        seconds = seconds.Neg() else { return none }
        ms = ms.Neg() else { return none }
        us = us.Neg() else { return none }
        ns = ns.Neg() else { return none }
    }
    rec := DurationRecord(
        years: years,
        months: months,
        weeks: weeks,
        days: days,
        hours: hours,
        minutes: minutes,
        seconds: seconds,
        milliseconds: ms,
        microseconds: us,
        nanoseconds: ns,
    )
    if !IsValidDuration(&rec) {
        return none
    }
    return some(rec)
}

// Temporal 7.5.20 ParseTemporalDurationString (sec-temporal-parsetemporaldurationstring)
/// Parses an ISO 8601 duration string into `ParsedDuration` using exact `I128` arithmetic (no `f64`).
export ParseTemporalDurationString(b: []u8): ?ParsedDuration {
    rec := ParseTemporalDurationRecord(b) else { return none }
    time_ns := DurationToTimeNs(&rec) else { return none }
    return some(ParsedDuration(
        years: rec.years,
        months: rec.months,
        weeks: rec.weeks,
        days: rec.days,
        time_ns: time_ns,
    ))
}

// Temporal 9.5.1 / 13.30 ParseTemporalYearMonthString (sec-temporal-parsetemporalyearmonthstring)
/// Parses `b` as a Temporal ISO year-month string (`YYYY-MM` or ISO DateTime without `'Z'`), returning `(year, month, 1)`.
export ParseTemporalYearMonthString(b: []u8): ?ISODate {
    n := b.Len()
    if n == 0 {
        return none
    }
    if parsed := ParseDateTimeCore(b, false) {
        if parsed.has_z || (parsed.has_cal && !parsed.cal_is_iso) {
            return none
        }
        if !ISOYearMonthWithinLimits(parsed.dt.date.year, parsed.dt.date.month) {
            return none
        }
        return some(ISODate(year: parsed.dt.date.year, month: parsed.dt.date.month, day: 1))
    }
    var pos := 0
    y := ParseISOYear(b, mut pos) else { return none }
    if pos < n && b[pos] == b'-' {
        pos += 1
    }
    m := ReadExactDigits(b, mut pos, 2) else { return none }
    if m < 1 || m > 12 {
        return none
    }
    ann := ParseAnnotations(b, mut pos, false) else { return none }
    if pos != n || (ann.has_cal && !ann.cal_is_iso) {
        return none
    }
    m32 := Cast[i32](m)
    if !ISOYearMonthWithinLimits(y, m32) {
        return none
    }
    return some(ISODate(year: y, month: m32, day: 1))
}

// Temporal 10.5.1 / 13.30 ParseTemporalMonthDayString (sec-temporal-parsetemporalmonthdaystring)
/// Parses `b` as a Temporal ISO month-day string (`[--]MM[-]DD` or ISO DateTime without `'Z'`), returning `(1972, month, day)`.
export ParseTemporalMonthDayString(b: []u8): ?ISODate {
    n := b.Len()
    if n == 0 {
        return none
    }
    if parsed := ParseDateTimeCore(b, false) {
        if parsed.has_z || (parsed.has_cal && !parsed.cal_is_iso) {
            return none
        }
        return some(ISODate(year: 1972, month: parsed.dt.date.month, day: parsed.dt.date.day))
    }
    var pos := 0
    if n >= 2 && b[0] == b'-' && b[1] == b'-' {
        pos = 2
    }
    m := ReadExactDigits(b, mut pos, 2) else { return none }
    if m < 1 || m > 12 {
        return none
    }
    if pos < n && b[pos] == b'-' {
        pos += 1
    }
    d := ReadExactDigits(b, mut pos, 2) else { return none }
    m32 := Cast[i32](m)
    if d < 1 || d > Cast[i64](ISODaysInMonth(1972, m32)) {
        return none
    }
    ann := ParseAnnotations(b, mut pos, false) else { return none }
    if pos != n || (ann.has_cal && !ann.cal_is_iso) {
        return none
    }
    return some(ISODate(year: 1972, month: m32, day: Cast[i32](d)))
}

// Temporal 6.5.1 / 13.30 ParseTemporalZonedDateTimeString (sec-temporal-parsetemporalzoneddatetimestring)
/// Parses `b` as a zoned ISO 8601 date-time string with a valid `[TimeZoneAnnotation]` and ISO calendar.
export ParseTemporalZonedDateTimeString(b: []u8): ?ParsedDateTimeString {
    parsed := ParseDateTimeCore(b, true) else { return none }
    if !parsed.has_tz {
        return none
    }
    if parsed.has_cal && !parsed.cal_is_iso {
        return none
    }
    return some(parsed)
}

/// Parses a standalone UTC offset string (`[+-]HH...`) for `ZonedDateTime` property-bag `offset` fields.
export ParseOffsetString(b: []u8): ?(ns: i64, subminute: bool) {
    var pos := 0
    off := ParseUTCOffset(b, mut pos) else { return none }
    if pos != b.Len() {
        return none
    }
    return some(off)
}
