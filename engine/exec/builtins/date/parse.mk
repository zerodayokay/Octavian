// Why: Implements panic-free parsing for `Date.parse` across ECMA-262 Date Time String Format (with expanded years) and `toString`/`toUTCString` outputs.
// What: `ParseDate`, `ParseDateIn`.
// How: Scans untrusted WTF-8 bytes with explicit bounds and digit-count caps (`MaxYearDigits`, `MaxParsedYear`) so malformed inputs yield `NaN` without overflowing `i64` or panicking, and resolves local-zone strings through `UTCIn`.

import runtime
import std.math

/// DateFields is a parsed date-time before it becomes a time value: the year, month 0 to
/// 11, date, hour, minute, second, millisecond, and either a UTC offset in milliseconds or
/// the local zone.
struct DateFields {
    year: i64
    month: i64
    date: i64
    hour: i64
    minute: i64
    second: i64
    millisecond: i64
    offset_ms: i64
    local: bool
}

// A digit run's value and the position after it; next is -1 when the run is not there.
struct DigitRun {
    value: i64
    next: int
}

const NoRun: DigitRun = DigitRun(value: 0, next: -1)

// The longest year the toString and toUTCString forms are read with: nine digits hold every
// year of an i64 time value, and bound the run so it cannot overflow.
const MaxYearDigits: int = 9

// The greatest year magnitude turned into a time value; every year of the time value range
// lies within it.
const MaxParsedYear: i64 = 300000

/// ParseDate is Date.parse on its argument's string (ToString already applied) using UTC for
/// local ISO date-times when no `runtime.Env` is supplied. O(n); allocates nothing.
// ECMA-262 21.4.3.2 Date.parse (sec-date.parse)
export ParseDate(s: []u8): f64 {
    // The Date Time String Format first, including expanded years; then the forms of
    // toString and toUTCString, which begin with a weekday's name.
    parsed := if s.Len() > 0 && (IsDigit(s[0]) || s[0] == 0x2B || s[0] == 0x2D) {
        ParseIsoFormat(s)
    } else {
        ParseToStringForms(s)
    }
    if f := parsed {
        return TimeValueOf(f)
    }
    return math.Nan
}

/// ParseDateIn is Date.parse using `env.clock` for offset-less local ISO date-time forms.
// ECMA-262 21.4.3.2 Date.parse (sec-date.parse)
export ParseDateIn(env: &runtime.Env, s: []u8): f64 {
    parsed := if s.Len() > 0 && (IsDigit(s[0]) || s[0] == 0x2B || s[0] == 0x2D) {
        ParseIsoFormat(s)
    } else {
        ParseToStringForms(s)
    }
    if f := parsed {
        return TimeValueOfIn(env, f)
    }
    return math.Nan
}

// ParseIsoFormat reads the Date Time String Format: a date-only form, YYYY, YYYY-MM or
// YYYY-MM-DD, optionally followed by THH:mm, THH:mm:ss or THH:mm:ss.sss and a UTC offset.
// ECMA-262 21.4.1.32 Date Time String Format (sec-date-time-string-format)
ParseIsoFormat(s: []u8): ?DateFields {
    if s.Len() == 0 {
        return none
    }
    var f := DateFields(year: 0, month: 0, date: 1, hour: 0, minute: 0, second: 0, millisecond: 0, offset_ms: 0, local: false)
    // YYYY, or an expanded year: a sign and six digits, where -000000 is invalid (21.4.1.32.1).
    var at := 0
    if s[0] == 0x2B || s[0] == 0x2D {
        year := Fixed(s, 1, 6)
        if year.next < 0 || (s[0] == 0x2D && year.value == 0) {
            return none
        }
        f.year = if s[0] == 0x2D { -year.value } else { year.value }
        at = year.next
    } else {
        year := Fixed(s, 0, 4)
        if year.next < 0 {
            return none
        }
        f.year = year.value
        at = year.next
    }
    // -MM and -DD; absent elements are "01" (21.4.3.2).
    if At(s, at, 0x2D) {
        month := Fixed(s, at + 1, 2)
        if month.next < 0 {
            return none
        }
        f.month = month.value - 1
        at = month.next
        if At(s, at, 0x2D) {
            date := Fixed(s, at + 1, 2)
            if date.next < 0 {
                return none
            }
            f.date = date.value
            at = date.next
        }
    }
    // A date-only form is UTC.
    if at == s.Len() {
        return some(f)
    }
    if !At(s, at, 0x54) {
        // 'T'
        return none
    }
    at = ParseIsoTime(s, at + 1, mut f)
    if at < 0 {
        return none
    }
    // A date-time form without an offset is local time; with one, "Z" or +-HH:mm.
    at = ParseIsoOffset(s, at, mut f)
    if at != s.Len() {
        return none
    }
    return some(f)
}

// ParseIsoTime reads HH:mm, HH:mm:ss or HH:mm:ss.sss at s[at..] into f and returns the
// position after it, or -1. Absent elements are "00" and "000" (21.4.3.2).
ParseIsoTime(s: []u8, at: int, f: mut DateFields): int {
    hour := Fixed(s, at, 2)
    if hour.next < 0 || !At(s, hour.next, 0x3A) {
        // ':'
        return -1
    }
    minute := Fixed(s, hour.next + 1, 2)
    if minute.next < 0 {
        return -1
    }
    f.hour = hour.value
    f.minute = minute.value
    var end := minute.next
    if !At(s, end, 0x3A) {
        return end
    }
    second := Fixed(s, end + 1, 2)
    if second.next < 0 {
        return -1
    }
    f.second = second.value
    end = second.next
    if !At(s, end, 0x2E) {
        // '.'
        return end
    }
    // OCT: the format's sss is three digits; one or more are read, the first three as
    // milliseconds and the rest truncated, as V8 and SpiderMonkey do (the clause leaves a
    // non-conforming string implementation-defined).
    var n := 0
    var ms := 0
    end += 1
    for end < s.Len() && IsDigit(s[end]) {
        if n < 3 {
            ms = ms * 10 + Cast[int](s[end] - 0x30)
        }
        n += 1
        end += 1
    }
    if n == 0 {
        return -1
    }
    for n < 3 {
        ms *= 10
        n += 1
    }
    f.millisecond = Cast[i64](ms)
    return end
}

// ParseIsoOffset reads an optional UTC offset, "Z" or +-HH:mm, at s[at..] into f and
// returns the position after it; with none, f is local time and at is returned unchanged.
ParseIsoOffset(s: []u8, at: int, f: mut DateFields): int {
    if At(s, at, 0x5A) {
        // 'Z'
        return at + 1
    }
    if !At(s, at, 0x2B) && !At(s, at, 0x2D) {
        f.local = true
        return at
    }
    return ParseOffset(s, at, true, f)
}

// ParseToStringForms reads the forms of toString (21.4.4.41), "Thu Jan 01 1970 00:00:00
// GMT+0000 (zone name)" with the name optional, and of toUTCString (21.4.4.43), "Thu, 01
// Jan 1970 00:00:00 GMT". The weekday's name must be one, but is not checked against the
// date: the string's date decides, as in other engines.
ParseToStringForms(s: []u8): ?DateFields {
    var f := DateFields(year: 0, month: 0, date: 1, hour: 0, minute: 0, second: 0, millisecond: 0, offset_ms: 0, local: false)
    if NameIndex(s, 0, WeekdayNames[0..7]) < 0 {
        return none
    }
    var at := 3
    utc_form := At(s, at, 0x2C) // ','
    if utc_form {
        // ", DD Mmm YYYY"
        if !At(s, at + 1, 0x20) {
            return none
        }
        date := Fixed(s, at + 2, 2)
        if date.next < 0 || !At(s, date.next, 0x20) {
            return none
        }
        f.date = date.value
        f.month = i64(NameIndex(s, date.next + 1, MonthNames[0..12]))
        at = date.next + 4
    } else {
        // " Mmm DD YYYY"
        if !At(s, at, 0x20) {
            return none
        }
        f.month = i64(NameIndex(s, at + 1, MonthNames[0..12]))
        if f.month < 0 || !At(s, at + 4, 0x20) {
            return none
        }
        date := Fixed(s, at + 5, 2)
        if date.next < 0 {
            return none
        }
        f.date = date.value
        at = date.next
    }
    if f.month < 0 || !At(s, at, 0x20) {
        return none
    }
    at = ParseYear(s, at + 1, mut f)
    // " HH:mm:ss GMT"
    if at < 0 || !At(s, at, 0x20) {
        return none
    }
    at = ParseClock(s, at + 1, mut f)
    if at < 0 || !Literal(s, at, " GMT") {
        return none
    }
    at += 4
    if utc_form {
        return if at == s.Len() { some(f) } else { none }
    }
    // toString: "+HHMM", then optionally " (" name ")".
    at = ParseOffset(s, at, false, mut f)
    if at < 0 {
        return none
    }
    if at == s.Len() {
        return some(f)
    }
    if !Literal(s, at, " (") || s[s.Len() - 1] != 0x29 {
        // ')'
        return none
    }
    return some(f)
}

// ParseYear reads DateString's year, an optional "-" and four to nine digits, at s[at..]
// into f and returns the position after it, or -1.
ParseYear(s: []u8, at: int, f: mut DateFields): int {
    negative := At(s, at, 0x2D)
    start := if negative { at + 1 } else { at }
    year := Run(s, start, MaxYearDigits)
    if year.next < 0 || year.next - start < 4 {
        return -1
    }
    f.year = if negative { -year.value } else { year.value }
    return year.next
}

// ParseClock reads TimeString's "HH:mm:ss" at s[at..] into f and returns the position
// after it, or -1.
ParseClock(s: []u8, at: int, f: mut DateFields): int {
    hour := Fixed(s, at, 2)
    if hour.next < 0 || !At(s, hour.next, 0x3A) {
        return -1
    }
    minute := Fixed(s, hour.next + 1, 2)
    if minute.next < 0 || !At(s, minute.next, 0x3A) {
        return -1
    }
    second := Fixed(s, minute.next + 1, 2)
    if second.next < 0 || hour.value > 23 {
        return -1
    }
    f.hour = hour.value
    f.minute = minute.value
    f.second = second.value
    return second.next
}

// ParseOffset reads a UTC offset at s[at..] into f, "+HH:mm" or "-HH:mm" in the Date Time
// String Format (colon) and TimeZoneString's "+HHMM" or "-HHMM" otherwise, and returns the
// position after it, or -1.
ParseOffset(s: []u8, at: int, colon: bool, f: mut DateFields): int {
    if !At(s, at, 0x2B) && !At(s, at, 0x2D) {
        return -1
    }
    hours := Fixed(s, at + 1, 2)
    if hours.next < 0 || (colon && !At(s, hours.next, 0x3A)) {
        return -1
    }
    minutes := Fixed(s, if colon { hours.next + 1 } else { hours.next }, 2)
    if minutes.next < 0 || hours.value > 23 || minutes.value > 59 {
        return -1
    }
    magnitude := hours.value * MillisecondsPerHour + minutes.value * MillisecondsPerMinute
    f.offset_ms = if s[at] == 0x2D { -magnitude } else { magnitude }
    return minutes.next
}

// TimeValueOf checks the fields' ranges and turns them into a time value, or NaN: the
// month 1 to 12, the date within the month, the hour 0 to 24 with 24 only as 24:00:00.000
// (the next day's midnight, 21.4.1.32's note), minutes and seconds 0 to 59; then local time
// through UTC (21.4.1.26), and TimeClip's range (21.4.1.31).
TimeValueOf(f: DateFields): f64 {
    nan := math.Nan
    // Years past the time value range's (about +-275,760) are out of range anyway; the
    // bound keeps the arithmetic below within i64.
    if f.year < -MaxParsedYear || f.year > MaxParsedYear {
        return nan
    }
    if f.month < 0 || f.month > 11 || f.date < 1 || f.date > DaysInMonth(f.year, f.month) {
        return nan
    }
    if f.minute > 59 || f.second > 59 || f.hour > 24 {
        return nan
    }
    if f.hour == 24 && (f.minute != 0 || f.second != 0 || f.millisecond != 0) {
        return nan
    }
    day := DayFromCivil(f.year, f.month) + f.date - 1
    time := f.hour * MillisecondsPerHour + f.minute * MillisecondsPerMinute + f.second * MillisecondsPerSecond + f.millisecond
    local := day * MillisecondsPerDay + time
    // Local time converts through UTC(t); a stated offset is subtracted as given.
    tv := if f.local { UTC(Cast[f64](local)) } else { Cast[f64](local - f.offset_ms) }
    return TimeClip(tv)
}

TimeValueOfIn(env: &runtime.Env, f: DateFields): f64 {
    nan := math.Nan
    if f.year < -MaxParsedYear || f.year > MaxParsedYear {
        return nan
    }
    if f.month < 0 || f.month > 11 || f.date < 1 || f.date > DaysInMonth(f.year, f.month) {
        return nan
    }
    if f.minute > 59 || f.second > 59 || f.hour > 24 {
        return nan
    }
    if f.hour == 24 && (f.minute != 0 || f.second != 0 || f.millisecond != 0) {
        return nan
    }
    day := DayFromCivil(f.year, f.month) + f.date - 1
    time := f.hour * MillisecondsPerHour + f.minute * MillisecondsPerMinute + f.second * MillisecondsPerSecond + f.millisecond
    local := day * MillisecondsPerDay + time
    tv := if f.local { UTCIn(env, Cast[f64](local)) } else { Cast[f64](local - f.offset_ms) }
    return TimeClip(tv)
}

// Fixed reads exactly `count` decimal digits at s[at..].
Fixed(s: []u8, at: int, count: int): DigitRun {
    if at + count > s.Len() {
        return NoRun
    }
    var value: i64 = 0
    for i in at..at + count {
        if !IsDigit(s[i]) {
            return NoRun
        }
        value = value * 10 + Cast[i64](s[i] - 0x30)
    }
    return DigitRun(value: value, next: at + count)
}

// Run reads one to `max` decimal digits at s[at..]; a longer run is not read.
Run(s: []u8, at: int, max: int): DigitRun {
    var value: i64 = 0
    var end := at
    for end < s.Len() && IsDigit(s[end]) {
        if end - at == max {
            return NoRun
        }
        value = value * 10 + Cast[i64](s[end] - 0x30)
        end += 1
    }
    return if end == at { NoRun } else { DigitRun(value: value, next: end) }
}

// NameIndex is the index of the three-letter name at s[at..] in names, or -1.
NameIndex(s: []u8, at: int, names: []str): int {
    for i in 0..names.Len() {
        if Literal(s, at, names[i]) {
            return i
        }
    }
    return -1
}

// Literal reports whether text's bytes appear at s[at..].
Literal(s: []u8, at: int, text: str): bool {
    b := text.AsBytes()
    if at < 0 || at + b.Len() > s.Len() {
        return false
    }
    for i in 0..b.Len() {
        if s[at + i] != b[i] {
            return false
        }
    }
    return true
}

// At reports whether s[at] is the byte c.
At(s: []u8, at: int, c: u8): bool {
    return at >= 0 && at < s.Len() && s[at] == c
}

// IsDigit reports whether b is an ASCII decimal digit.
IsDigit(b: u8): bool {
    return b >= 0x30 && b <= 0x39
}
