// Why: Formats finite `i64` time values into ISO-8601, `toString`, `toDateString`, `toTimeString`, `toUTCString`, and host-zone date strings with zero heap allocation.
// What: `DateTextCap`, `DateLocalTextCap`, `FormatToISOString`, `FormatToString`, `FormatToDateString`, `FormatToTimeString`, `FormatToUTCString`, `FormatToStringWithZone`, `FormatToDateStringWithZone`, `FormatToTimeStringWithZone`.
// How: Extracts civil date and clock fields once per call and writes ASCII bytes into caller-provided fixed stack buffers, returning `none` when `toISOString` years exceed `[-999999, 999999]`.

/// DateTextCap is the size of the buffer every UTC formatter writes into: the longest form,
/// toString's with a negative nine-digit year (the widest of any i64 time value), is 68 bytes.
export const DateTextCap: int = 80

/// DateLocalTextCap is the buffer capacity for host-zone formatters whose parenthesized zone
/// identifier (e.g. `"America/Argentina/ComodRivadavia"`) can exceed `DateTextCap`.
export const DateLocalTextCap: int = 192

const WeekdayNames: [7]str = ["Sun", "Mon", "Tue", "Wed", "Thu", "Fri", "Sat"]
const MonthNames: [12]str = ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"]

// The implementation-defined zone name of TimeZoneString's step 9, for the UTC fallback.
const TimeZoneName: str = " (Coordinated Universal Time)"

// The greatest year magnitude an expanded year's six digits hold.
const MaxIsoYear: i64 = 999999

/// FormatToISOString writes toISOString's form of tv, "YYYY-MM-DDTHH:mm:ss.sssZ" with an
/// expanded year outside 0 to 9999, and returns its length; none when the year has no form
/// (step 6's RangeError). O(1); no allocation.
// ECMA-262 21.4.4.36 Date.prototype.toISOString (sec-date.prototype.toisostring)
export FormatToISOString(tv: i64, out: mut [DateTextCap]u8): ?int {
    day := Day(tv)
    civil := CivilFromDay(day)
    // 6. If tv's year cannot be represented in the Date Time String Format, throw.
    if civil.year < -MaxIsoYear || civil.year > MaxIsoYear {
        return none
    }
    // 7. The format with every element and the offset "Z", on the UTC time scale.
    var at := 0
    if civil.year >= 0 && civil.year <= 9999 {
        at = PutDigits(out, at, civil.year, 4)
    } else {
        // An expanded year: a sign, then six digits (21.4.1.32.1); year 0 never comes here.
        out[at] = if civil.year < 0 { 0x2D } else { 0x2B } // '-' or '+'
        at = PutDigits(out, at + 1, Abs(civil.year), 6)
    }
    out[at] = 0x2D // '-'
    at = PutDigits(out, at + 1, civil.month + 1, 2)
    out[at] = 0x2D // '-'
    at = PutDigits(out, at + 1, civil.date, 2)
    out[at] = 0x54 // 'T'
    time := TimeWithinDay(tv)
    at = PutClock(out, at + 1, time)
    out[at] = 0x2E // '.'
    at = PutDigits(out, at + 1, time % MillisecondsPerSecond, 3)
    out[at] = 0x5A // 'Z'
    return some(at + 1)
}

/// FormatToString writes toString's form of tv (ToDateString): the local date, time and
/// zone, as "Thu Jan 01 1970 00:00:00 GMT+0000 (Coordinated Universal Time)", and returns
/// its length. O(1); no allocation.
// ECMA-262 21.4.4.41.4 ToDateString (sec-todatestring)
export FormatToString(tv: i64, out: mut [DateTextCap]u8): int {
    // 2. Let localTime be LocalTime(tv).
    local := LocalTimeMs(tv)
    // 3. DateString(localTime), a space, TimeString(localTime) and TimeZoneString(tv).
    var at := DateString(out, 0, local)
    out[at] = 0x20 // ' '
    at = TimeString(out, at + 1, TimeWithinDay(local))
    return TimeZoneString(out, at, tv)
}

/// FormatToDateString writes toDateString's form of tv, DateString of its local time, and
/// returns its length. O(1); no allocation.
// ECMA-262 21.4.4.35 Date.prototype.toDateString (sec-date.prototype.todatestring)
export FormatToDateString(tv: i64, out: mut [DateTextCap]u8): int {
    // 5 and 6. Return DateString(LocalTime(tv)).
    return DateString(out, 0, LocalTimeMs(tv))
}

/// FormatToTimeString writes toTimeString's form of tv, TimeString of its local time then
/// TimeZoneString, and returns its length. O(1); no allocation.
// ECMA-262 21.4.4.42 Date.prototype.toTimeString (sec-date.prototype.totimestring)
export FormatToTimeString(tv: i64, out: mut [DateTextCap]u8): int {
    // 5 and 6. TimeString(LocalTime(tv)) then TimeZoneString(tv).
    at := TimeString(out, 0, TimeWithinDay(LocalTimeMs(tv)))
    return TimeZoneString(out, at, tv)
}

/// FormatToUTCString writes toUTCString's form of tv, "Thu, 01 Jan 1970 00:00:00 GMT", and
/// returns its length. O(1); no allocation.
// ECMA-262 21.4.4.43 Date.prototype.toUTCString (sec-date.prototype.toutcstring)
export FormatToUTCString(tv: i64, out: mut [DateTextCap]u8): int {
    day := Day(tv)
    civil := CivilFromDay(day)
    // 5. The weekday's name.
    var at := PutText(out, 0, WeekdayNames[DayOfWeek(day)])
    out[at] = 0x2C     // ','
    out[at + 1] = 0x20 // ' '
    // 7. The day, two digits.
    at = PutDigits(out, at + 2, civil.date, 2)
    out[at] = 0x20 // ' '
    // 6. The month's name.
    at = PutText(out, at + 1, MonthNames[civil.month])
    out[at] = 0x20 // ' '
    // 8 to 10. The year's sign and at least four digits.
    at = PutYear(out, at + 1, civil.year)
    out[at] = 0x20 // ' '
    // 11. Then TimeString(tv).
    return TimeString(out, at + 1, TimeWithinDay(tv))
}

// DateString writes "Www Mmm DD YYYY" for tv at out[at..] and returns the end.
// ECMA-262 21.4.4.41.2 DateString (sec-datestring)
DateString(out: mut [DateTextCap]u8, at: int, tv: i64): int {
    day := Day(tv)
    civil := CivilFromDay(day)
    // 1. The weekday's name.
    var end := PutText(out, at, WeekdayNames[DayOfWeek(day)])
    out[end] = 0x20 // ' '
    // 2. The month's name.
    end = PutText(out, end + 1, MonthNames[civil.month])
    out[end] = 0x20 // ' '
    // 3. The day, two digits.
    end = PutDigits(out, end + 1, civil.date, 2)
    out[end] = 0x20 // ' '
    // 4 to 7. The year's sign and at least four digits.
    return PutYear(out, end + 1, civil.year)
}

// TimeString writes "HH:mm:ss GMT" at out[at..] for a time value whose time within the day
// is time (callers have its day split already), and returns the end.
// ECMA-262 21.4.4.41.1 TimeString (sec-timestring)
TimeString(out: mut [DateTextCap]u8, at: int, time: i64): int {
    // 1 to 4. Hour, minute and second, two digits each, then " GMT".
    end := PutClock(out, at, time)
    return PutText(out, end, " GMT")
}

// TimeZoneString writes the zone's offset and name for tv at out[at..] and returns the end.
// ECMA-262 21.4.4.41.3 TimeZoneString (sec-timezoneestring)
TimeZoneString(out: mut [DateTextCap]u8, at: int, tv: i64): int {
    // 1 to 4. The system zone is "UTC": the offset is 0 at every tv.
    offset := LocalTimeMs(tv) - tv
    // 5 and 6. The sign, and the offset's magnitude.
    out[at] = if offset >= 0 { 0x2B } else { 0x2D } // '+' or '-'
    magnitude := Abs(offset)
    // 7 and 8. The offset's hours and minutes, two digits each.
    var end := PutDigits(out, at + 1, HourFromTime(magnitude), 2)
    end = PutDigits(out, end, MinuteFromTime(magnitude), 2)
    // 9 and 10. The implementation-defined name in parentheses.
    return PutText(out, end, TimeZoneName)
}

// PutClock writes "HH:mm:ss" for the time within a day, time in [0, MillisecondsPerDay), at
// out[at..] and returns the end. On that non-negative time a truncating division is the
// floor, so each field is HourFromTime, MinuteFromTime or SecondFromTime of its time value.
PutClock(out: mut [DateTextCap]u8, at: int, time: i64): int {
    var end := PutDigits(out, at, time / MillisecondsPerHour, 2)
    out[end] = 0x3A // ':'
    end = PutDigits(out, end + 1, time / MillisecondsPerMinute % MinutesPerHour, 2)
    out[end] = 0x3A // ':'
    return PutDigits(out, end + 1, time / MillisecondsPerSecond % SecondsPerMinute, 2)
}

// PutYear writes DateString's year, "-" for a negative year and then
// ToZeroPaddedDecimalString(abs(year), 4), and returns the end.
PutYear(out: mut [DateTextCap]u8, at: int, year: i64): int {
    if year < 0 {
        out[at] = 0x2D // '-'
        return PutDigits(out, at + 1, Abs(year), 4)
    }
    return PutDigits(out, at, year, 4)
}

// PutDigits writes the decimal digits of value (>= 0), zero-padded to at least width,
// and returns the end: ToZeroPaddedDecimalString (ECMA-262 22.1.3.17.3).
PutDigits(out: mut [DateTextCap]u8, at: int, value: i64, width: int): int {
    var count := 1
    var rest := value / 10
    for rest > 0 {
        count += 1
        rest = rest / 10
    }
    if count < width {
        count = width
    }
    var v := value
    for i in 0..count {
        out[at + count - 1 - i] = Trunc[u8](v % 10) + 0x30
        v = v / 10
    }
    return at + count
}

// PutText copies text's bytes to out[at..] and returns the end.
PutText(out: mut [DateTextCap]u8, at: int, text: str): int {
    b := text.AsBytes()
    for i in 0..b.Len() {
        out[at + i] = b[i]
    }
    return at + b.Len()
}

// Abs is the magnitude of a time value or year: never i64's minimum here.
Abs(v: i64): i64 {
    return if v < 0 { -v } else { v }
}

/// FormatToStringWithZone writes `ToDateString(tv)` for UTC time value `tv` with local zone
/// offset `offset_ms` and zone label `tz_name` (empty omits parenthesized name) into `out`.
// ECMA-262 21.4.4.41.4 ToDateString (sec-todatestring)
export FormatToStringWithZone(tv: i64, offset_ms: i64, tz_name: []u8, out: mut []u8): int {
    local := tv + offset_ms
    var at := DateStringTo(out, 0, local)
    at = PutByteTo(out, at, 0x20)
    at = TimeStringTo(out, at, TimeWithinDay(local))
    return TimeZoneStringTo(out, at, offset_ms, tz_name)
}

/// FormatToDateStringWithZone writes `DateString(tv + offset_ms)` into `out`.
// ECMA-262 21.4.4.35 Date.prototype.toDateString (sec-date.prototype.todatestring)
export FormatToDateStringWithZone(tv: i64, offset_ms: i64, out: mut []u8): int {
    return DateStringTo(out, 0, tv + offset_ms)
}

/// FormatToTimeStringWithZone writes `TimeString(tv + offset_ms)` + `TimeZoneString` into `out`.
// ECMA-262 21.4.4.42 Date.prototype.toTimeString (sec-date.prototype.totimestring)
export FormatToTimeStringWithZone(tv: i64, offset_ms: i64, tz_name: []u8, out: mut []u8): int {
    at := TimeStringTo(out, 0, TimeWithinDay(tv + offset_ms))
    return TimeZoneStringTo(out, at, offset_ms, tz_name)
}

DateStringTo(out: mut []u8, at: int, tv: i64): int {
    day := Day(tv)
    civil := CivilFromDay(day)
    var end := PutTextTo(out, at, WeekdayNames[DayOfWeek(day)])
    end = PutByteTo(out, end, 0x20)
    end = PutTextTo(out, end, MonthNames[civil.month])
    end = PutByteTo(out, end, 0x20)
    end = PutDigitsTo(out, end, civil.date, 2)
    end = PutByteTo(out, end, 0x20)
    return PutYearTo(out, end, civil.year)
}

TimeStringTo(out: mut []u8, at: int, time: i64): int {
    var end := PutDigitsTo(out, at, time / MillisecondsPerHour, 2)
    end = PutByteTo(out, end, 0x3A)
    end = PutDigitsTo(out, end, time / MillisecondsPerMinute % MinutesPerHour, 2)
    end = PutByteTo(out, end, 0x3A)
    end = PutDigitsTo(out, end, time / MillisecondsPerSecond % SecondsPerMinute, 2)
    return PutTextTo(out, end, " GMT")
}

TimeZoneStringTo(out: mut []u8, at: int, offset_ms: i64, tz_name: []u8): int {
    var end := PutByteTo(out, at, if offset_ms >= 0 { 0x2B } else { 0x2D })
    magnitude := Abs(offset_ms)
    total_min := magnitude / MillisecondsPerMinute
    end = PutDigitsTo(out, end, total_min / MinutesPerHour, 2)
    end = PutDigitsTo(out, end, total_min % MinutesPerHour, 2)
    if tz_name.Len() == 0 {
        return end
    }
    end = PutTextTo(out, end, " (")
    end = PutBytesTo(out, end, tz_name)
    return PutByteTo(out, end, 0x29)
}

PutYearTo(out: mut []u8, at: int, year: i64): int {
    if year < 0 {
        end := PutByteTo(out, at, 0x2D)
        return PutDigitsTo(out, end, Abs(year), 4)
    }
    return PutDigitsTo(out, at, year, 4)
}

PutDigitsTo(out: mut []u8, at: int, value: i64, width: int): int {
    var count := 1
    var rest := value / 10
    for rest > 0 {
        count += 1
        rest = rest / 10
    }
    if count < width {
        count = width
    }
    if at + count > out.Len() {
        return at
    }
    var v := value
    for i in 0..count {
        out[at + count - 1 - i] = Trunc[u8](v % 10) + 0x30
        v = v / 10
    }
    return at + count
}

PutByteTo(out: mut []u8, at: int, c: u8): int {
    if at < out.Len() {
        out[at] = c
        return at + 1
    }
    return at
}

PutTextTo(out: mut []u8, at: int, text: str): int {
    return PutBytesTo(out, at, text.AsBytes())
}

PutBytesTo(out: mut []u8, at: int, b: []u8): int {
    rem := out.Len() - at
    n := if b.Len() < rem { b.Len() } else { rem }
    for i in 0..n {
        out[at + i] = b[i]
    }
    return at + n
}
