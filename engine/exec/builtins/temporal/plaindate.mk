// Why: Temporal.PlainDate represents a calendar date without time or time zone.
//
// What: TemporalPlainDateConstructor, TemporalPlainDateFrom, TemporalPlainDateCompare, and all Temporal.PlainDate.prototype getters and methods.
//
// How: Stores packed ISO date fields in cell aux32 and supports arithmetic, field merging, and conversions to PlainDateTime, PlainYearMonth, PlainMonthDay, and ZonedDateTime.

import builtins.string
import oct_base.num
import oct_heap.word
import runtime

const PdThisSlot: u64 = 0
const PdProtoSlot: u64 = 1
const PdAuxSlot: u64 = 2
const PdArgSlot: u64 = 3
const PdArg2Slot: u64 = 4
const PdOptsSlot: u64 = 5
const PdBiSlot: u64 = 6
const PdCells: u64 = 7

RequireRootedPlainDate(env: mut runtime.Env, t: &runtime.Temps, slot: u64): ?(date: ISODate, calendar: TemporalCalendarId) {
    return RequireTemporalPlainDate(env, t.Load(&*env.vs, slot))
}

FormatPlainDateWord(env: mut runtime.Env, d: ISODate, cal_mode: TemporalCalendarName): word.Value {
    var buf: [36]u8 = [0; 36]
    n := FormatPlainDateISO(mut buf[..], d, cal_mode)
    return string.NewString(env, buf[0..n])
}

// Temporal 3.2.1 Temporal.PlainDate (sec-temporal.plaindate)
/// `new Temporal.PlainDate(isoYear, isoMonth, isoDay, calendar?)`.
export TemporalPlainDateConstructor(env: mut runtime.Env, fp: u64): word.Value {
    if word.IsUndefined(runtime.NewTargetArg(&*env, fp)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Constructor Temporal.PlainDate requires 'new'")
    }
    return runtime.WithTemps(env, fp, 4, PdCells, PlainDateConstructorIn)
}

PlainDateConstructorIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    var dvals: [3]i64 = [0; 3]
    for i in 0..3 {
        iv := ToIntegerWithTruncation(env, runtime.Arg(&*env, fp, Trunc[u32](Cast[u64](i)))) else { return word.Exc }
        dvals[i] = iv.ToI64() else { return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "PlainDate field out of range") }
    }
    cal_arg := runtime.Arg(&*env, fp, 3)
    var cal := TemporalCalendarId.Iso8601
    if !word.IsUndefined(cal_arg) {
        if !word.IsString(cal_arg) {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Temporal.PlainDate calendar must be a string")
        }
        cal = CanonicalizeCalendarString(env, cal_arg) else { return word.Exc }
    }
    iso := RegulateISODate(dvals[0], dvals[1], dvals[2], TemporalOverflow.Reject) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid Temporal.PlainDate date")
    }
    return CreateTemporalPlainDate(env, t, iso, cal, runtime.NewTargetArg(&*env, fp), PdProtoSlot, PdAuxSlot)
}

// Temporal 3.2.2 Temporal.PlainDate.from (sec-temporal.plaindate.from)
/// `Temporal.PlainDate.from(item, options?)`.
export TemporalPlainDateFrom(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, PdCells, PlainDateFromIn)
}

PlainDateFromIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, PdArgSlot, runtime.Arg(&*env, fp, 0))
    if !GetOptionsObject(env, t, runtime.Arg(&*env, fp, 1), PdOptsSlot) {
        return word.Exc
    }
    res := ToTemporalDate(env, t, PdArgSlot, PdOptsSlot, true) else { return word.Exc }
    return CreateTemporalPlainDate(env, t, res.date, res.calendar, word.Undefined, PdProtoSlot, PdAuxSlot)
}

// Temporal 3.2.3 Temporal.PlainDate.compare (sec-temporal.plaindate.compare)
/// `Temporal.PlainDate.compare(one, two)`: returns `-1`, `0`, or `1`.
export TemporalPlainDateCompare(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, PdCells, PlainDateCompareIn)
}

PlainDateCompareIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, PdArgSlot, runtime.Arg(&*env, fp, 0))
    t.Store(mut *env.vs, PdArg2Slot, runtime.Arg(&*env, fp, 1))
    d1 := ToTemporalDate(env, t, PdArgSlot, PdOptsSlot, false) else { return word.Exc }
    d2 := ToTemporalDate(env, t, PdArg2Slot, PdOptsSlot, false) else { return word.Exc }
    return word.BoxInt32(Cast[i32](CompareISODate(d1.date, d2.date)))
}

// Temporal 3.3.3 get Temporal.PlainDate.prototype.calendarId
/// Returns `[[Calendar]]` (`"iso8601"`).
export TemporalPlainDateProtoCalendarIdGet(env: mut runtime.Env, fp: u64): word.Value {
    d := RequireTemporalPlainDate(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    _ = d.calendar
    return string.NamedString(env, CalendarIdIso8601)
}

// Temporal 3.3.4 get Temporal.PlainDate.prototype.era
/// Returns `undefined` for `iso8601`.
export TemporalPlainDateProtoEraGet(env: mut runtime.Env, fp: u64): word.Value {
    _ = RequireTemporalPlainDate(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return word.Undefined
}

// Temporal 3.3.5 get Temporal.PlainDate.prototype.eraYear
/// Returns `undefined` for `iso8601`.
export TemporalPlainDateProtoEraYearGet(env: mut runtime.Env, fp: u64): word.Value {
    _ = RequireTemporalPlainDate(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return word.Undefined
}

// Temporal 3.3.6 get Temporal.PlainDate.prototype.year
/// Returns ISO year.
export TemporalPlainDateProtoYearGet(env: mut runtime.Env, fp: u64): word.Value {
    d := RequireTemporalPlainDate(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return word.BoxInt32(Trunc[i32](d.date.year))
}

// Temporal 3.3.7 get Temporal.PlainDate.prototype.month
/// Returns ISO month `1..12`.
export TemporalPlainDateProtoMonthGet(env: mut runtime.Env, fp: u64): word.Value {
    d := RequireTemporalPlainDate(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return word.BoxInt32(d.date.month)
}

// Temporal 3.3.8 get Temporal.PlainDate.prototype.monthCode
/// Returns ISO monthCode `"M01".."M12"`.
export TemporalPlainDateProtoMonthCodeGet(env: mut runtime.Env, fp: u64): word.Value {
    d := RequireTemporalPlainDate(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    var buf: [3]u8 = [0; 3]
    _ = FormatMonthCode(mut buf[..], d.date.month)
    return string.NewString(env, buf[..])
}

// Temporal 3.3.9 get Temporal.PlainDate.prototype.day
/// Returns ISO day `1..31`.
export TemporalPlainDateProtoDayGet(env: mut runtime.Env, fp: u64): word.Value {
    d := RequireTemporalPlainDate(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return word.BoxInt32(d.date.day)
}

// Temporal 3.3.10 get Temporal.PlainDate.prototype.dayOfWeek
/// Returns ISO day of week `1` (Mon) .. `7` (Sun).
export TemporalPlainDateProtoDayOfWeekGet(env: mut runtime.Env, fp: u64): word.Value {
    d := RequireTemporalPlainDate(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return word.BoxInt32(ISODayOfWeek(d.date))
}

// Temporal 3.3.11 get Temporal.PlainDate.prototype.dayOfYear
/// Returns ISO day of year `1..366`.
export TemporalPlainDateProtoDayOfYearGet(env: mut runtime.Env, fp: u64): word.Value {
    d := RequireTemporalPlainDate(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return word.BoxInt32(ISODayOfYear(d.date))
}

// Temporal 3.3.12 get Temporal.PlainDate.prototype.weekOfYear
/// Returns ISO week of year `1..53`.
export TemporalPlainDateProtoWeekOfYearGet(env: mut runtime.Env, fp: u64): word.Value {
    d := RequireTemporalPlainDate(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return word.BoxInt32(ISOWeekOfYear(d.date).week)
}

// Temporal 3.3.13 get Temporal.PlainDate.prototype.yearOfWeek
/// Returns ISO week-numbering year.
export TemporalPlainDateProtoYearOfWeekGet(env: mut runtime.Env, fp: u64): word.Value {
    d := RequireTemporalPlainDate(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return word.BoxInt32(Trunc[i32](ISOWeekOfYear(d.date).year))
}

// Temporal 3.3.14 get Temporal.PlainDate.prototype.daysInWeek
/// Returns `7`.
export TemporalPlainDateProtoDaysInWeekGet(env: mut runtime.Env, fp: u64): word.Value {
    _ = RequireTemporalPlainDate(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return word.BoxInt32(7)
}

// Temporal 3.3.15 get Temporal.PlainDate.prototype.daysInMonth
/// Returns number of days in this month (`28..31`).
export TemporalPlainDateProtoDaysInMonthGet(env: mut runtime.Env, fp: u64): word.Value {
    d := RequireTemporalPlainDate(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return word.BoxInt32(ISODaysInMonth(d.date.year, d.date.month))
}

// Temporal 3.3.16 get Temporal.PlainDate.prototype.daysInYear
/// Returns `365` or `366`.
export TemporalPlainDateProtoDaysInYearGet(env: mut runtime.Env, fp: u64): word.Value {
    d := RequireTemporalPlainDate(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return word.BoxInt32(MathematicalDaysInYear(d.date.year))
}

// Temporal 3.3.17 get Temporal.PlainDate.prototype.monthsInYear
/// Returns `12`.
export TemporalPlainDateProtoMonthsInYearGet(env: mut runtime.Env, fp: u64): word.Value {
    _ = RequireTemporalPlainDate(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return word.BoxInt32(12)
}

// Temporal 3.3.18 get Temporal.PlainDate.prototype.inLeapYear
/// Returns `true` iff `year` is an ISO leap year.
export TemporalPlainDateProtoInLeapYearGet(env: mut runtime.Env, fp: u64): word.Value {
    d := RequireTemporalPlainDate(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return if MathematicalInLeapYear(d.date.year) == 1 { word.True } else { word.False }
}

// Temporal 3.3.19 Temporal.PlainDate.prototype.toPlainYearMonth (sec-temporal.plaindate.prototype.toplainyearmonth)
/// `plainDate.toPlainYearMonth()`.
export TemporalPlainDateProtoToPlainYearMonth(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 0, PdCells, PlainDateToPlainYearMonthIn)
}

PlainDateToPlainYearMonthIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, PdThisSlot, runtime.ThisArg(&*env, fp))
    pd := RequireRootedPlainDate(env, t, PdThisSlot) else { return word.Exc }
    ym_date := ISODate(year: pd.date.year, month: pd.date.month, day: 1)
    return CreateTemporalPlainYearMonth(env, t, ym_date, pd.calendar, word.Undefined, PdProtoSlot, PdAuxSlot)
}

// Temporal 3.3.20 Temporal.PlainDate.prototype.toPlainMonthDay (sec-temporal.plaindate.prototype.toplainmonthday)
/// `plainDate.toPlainMonthDay()`.
export TemporalPlainDateProtoToPlainMonthDay(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 0, PdCells, PlainDateToPlainMonthDayIn)
}

PlainDateToPlainMonthDayIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, PdThisSlot, runtime.ThisArg(&*env, fp))
    pd := RequireRootedPlainDate(env, t, PdThisSlot) else { return word.Exc }
    md_date := ISODate(year: 1972, month: pd.date.month, day: pd.date.day)
    return CreateTemporalPlainMonthDay(env, t, md_date, pd.calendar, word.Undefined, PdProtoSlot, PdAuxSlot)
}

// Temporal 3.3.21 Temporal.PlainDate.prototype.toPlainDateTime (sec-temporal.plaindate.prototype.toplaindatetime)
/// `plainDate.toPlainDateTime(temporalTime?)`.
export TemporalPlainDateProtoToPlainDateTime(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, PdCells, PlainDateToPlainDateTimeIn)
}

PlainDateToPlainDateTimeIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, PdThisSlot, runtime.ThisArg(&*env, fp))
    pd := RequireRootedPlainDate(env, t, PdThisSlot) else { return word.Exc }
    arg := runtime.Arg(&*env, fp, 0)
    var tr := MidnightTimeRecord()
    if !word.IsUndefined(arg) {
        t.Store(mut *env.vs, PdArgSlot, arg)
        tr = ToTemporalTime(env, t, PdArgSlot, PdOptsSlot, false) else { return word.Exc }
    }
    return CreateTemporalPlainDateTime(env, t, ISODateTime(date: pd.date, time: tr), pd.calendar, word.Undefined, PdProtoSlot, PdAuxSlot)
}

// Temporal 3.3.22 Temporal.PlainDate.prototype.toZonedDateTime (sec-temporal.plaindate.prototype.tozoneddatetime)
/// `plainDate.toZonedDateTime(item)`.
export TemporalPlainDateProtoToZonedDateTime(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, PdCells, PlainDateToZonedDateTimeIn)
}

PlainDateToZonedDateTimeIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, PdThisSlot, runtime.ThisArg(&*env, fp))
    pd := RequireRootedPlainDate(env, t, PdThisSlot) else { return word.Exc }
    item := runtime.Arg(&*env, fp, 0)
    t.Store(mut *env.vs, PdArgSlot, item)
    if word.IsObject(item) && !IsTemporalZonedDateTime(env, item) {
        tz_raw := GetOptionProperty(env, t, PdArgSlot, "timeZone")
        if word.IsSentinel(tz_raw) { return tz_raw }
        tz := ToTemporalTimeZoneIdentifier(env, tz_raw) else { return word.Exc }
        pt := GetOptionProperty(env, t, PdArgSlot, "plainTime")
        if word.IsSentinel(pt) { return pt }
        if word.IsUndefined(pt) {
            ns := GetStartOfDay(&tz, pd.date) else {
                return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "ZonedDateTime out of representable range")
            }
            return CreateTemporalZonedDateTime(env, t, ns, &tz, pd.calendar, word.Undefined, PdProtoSlot, PdAuxSlot, PdBiSlot)
        }
        t.Store(mut *env.vs, PdArg2Slot, pt)
        tr := ToTemporalTime(env, t, PdArg2Slot, PdOptsSlot, false) else { return word.Exc }
        ns := GetEpochNanosecondsFor(&tz, ISODateTime(date: pd.date, time: tr), TemporalDisambiguation.Compatible) else {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "ZonedDateTime out of representable range")
        }
        return CreateTemporalZonedDateTime(env, t, ns, &tz, pd.calendar, word.Undefined, PdProtoSlot, PdAuxSlot, PdBiSlot)
    }
    tz := ToTemporalTimeZoneIdentifier(env, t.Load(&*env.vs, PdArgSlot)) else { return word.Exc }
    ns := GetStartOfDay(&tz, pd.date) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "ZonedDateTime out of representable range")
    }
    return CreateTemporalZonedDateTime(env, t, ns, &tz, pd.calendar, word.Undefined, PdProtoSlot, PdAuxSlot, PdBiSlot)
}

AddOrSubPlainDateIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps, is_sub: bool): word.Value {
    t.Store(mut *env.vs, PdThisSlot, runtime.ThisArg(&*env, fp))
    pd := RequireRootedPlainDate(env, t, PdThisSlot) else { return word.Exc }
    t.Store(mut *env.vs, PdArgSlot, runtime.Arg(&*env, fp, 0))
    dur := ToTemporalDurationRecordFull(env, t, PdArgSlot) else { return word.Exc }
    if !GetOptionsObject(env, t, runtime.Arg(&*env, fp, 1), PdOptsSlot) {
        return word.Exc
    }
    overflow := GetTemporalOverflowOption(env, t, PdOptsSlot) else { return word.Exc }
    next_date := AddPlainDatePure(pd.date, &dur, overflow, is_sub) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "PlainDate arithmetic out of range")
    }
    return CreateTemporalPlainDate(env, t, next_date, pd.calendar, word.Undefined, PdProtoSlot, PdAuxSlot)
}

PlainDateAddIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return AddOrSubPlainDateIn(env, fp, t, false) }
PlainDateSubIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return AddOrSubPlainDateIn(env, fp, t, true) }

// Temporal 3.3.23 Temporal.PlainDate.prototype.add (sec-temporal.plaindate.prototype.add)
/// `plainDate.add(durationLike, options?)`.
export TemporalPlainDateProtoAdd(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, PdCells, PlainDateAddIn)
}

// Temporal 3.3.24 Temporal.PlainDate.prototype.subtract (sec-temporal.plaindate.prototype.subtract)
/// `plainDate.subtract(durationLike, options?)`.
export TemporalPlainDateProtoSubtract(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, PdCells, PlainDateSubIn)
}

// Temporal 3.3.25 Temporal.PlainDate.prototype.with (sec-temporal.plaindate.prototype.with)
/// `plainDate.with(temporalDateLike, options?)`.
export TemporalPlainDateProtoWith(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, PdCells, PlainDateWithIn)
}

PlainDateWithIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, PdThisSlot, runtime.ThisArg(&*env, fp))
    pd := RequireRootedPlainDate(env, t, PdThisSlot) else { return word.Exc }
    arg := runtime.Arg(&*env, fp, 0)
    if !word.IsObject(arg) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "PlainDate.prototype.with requires an object")
    }
    t.Store(mut *env.vs, PdArgSlot, arg)
    if !RejectObjectWithCalendarOrTimeZone(env, t, PdArgSlot) {
        return word.Exc
    }
    // Alphabetical: day, month, monthCode, year.
    var day_def := false
    day := ReadOptIntTruncField(env, t, PdArgSlot, "day", Cast[i64](pd.date.day), mut day_def) else { return word.Exc }
    var month_def := false
    month_raw := ReadOptIntTruncField(env, t, PdArgSlot, "month", 0, mut month_def) else { return word.Exc }
    mc_opt := ReadMonthCodeProp(env, t, PdArgSlot) else { return word.Exc }
    var year_def := false
    year := ReadOptIntTruncField(env, t, PdArgSlot, "year", pd.date.year, mut year_def) else { return word.Exc }

    if !day_def && !month_def && mc_opt.IsNone() && !year_def {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "PlainDate.prototype.with requires at least one defined date property")
    }
    if day_def && day <= 0 {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal 'day' must be > 0")
    }
    if month_def && month_raw <= 0 {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal 'month' must be > 0")
    }
    var month := Cast[i64](pd.date.month)
    if month_def || mc_opt.IsSome() {
        month_opt: ?i64 = if month_def { some(month_raw) } else { none }
        month = ResolveMonthAndMonthCode(env, month_opt, mc_opt) else { return word.Exc }
    }
    if !GetOptionsObject(env, t, runtime.Arg(&*env, fp, 1), PdOptsSlot) {
        return word.Exc
    }
    overflow := GetTemporalOverflowOption(env, t, PdOptsSlot) else { return word.Exc }
    iso := RegulateISODate(year, month, day, overflow) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal.PlainDate field out of range")
    }
    return CreateTemporalPlainDate(env, t, iso, pd.calendar, word.Undefined, PdProtoSlot, PdAuxSlot)
}

// Temporal 3.3.26 Temporal.PlainDate.prototype.withCalendar (sec-temporal.plaindate.prototype.withcalendar)
/// `plainDate.withCalendar(calendarLike)`.
export TemporalPlainDateProtoWithCalendar(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, PdCells, PlainDateWithCalendarIn)
}

PlainDateWithCalendarIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, PdThisSlot, runtime.ThisArg(&*env, fp))
    pd := RequireRootedPlainDate(env, t, PdThisSlot) else { return word.Exc }
    cal := ToTemporalCalendarIdentifier(env, runtime.Arg(&*env, fp, 0)) else { return word.Exc }
    return CreateTemporalPlainDate(env, t, pd.date, cal, word.Undefined, PdProtoSlot, PdAuxSlot)
}

DifferencePlainDateIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps, is_since: bool): word.Value {
    t.Store(mut *env.vs, PdThisSlot, runtime.ThisArg(&*env, fp))
    d1 := RequireRootedPlainDate(env, t, PdThisSlot) else { return word.Exc }
    t.Store(mut *env.vs, PdArgSlot, runtime.Arg(&*env, fp, 0))
    d2 := ToTemporalDate(env, t, PdArgSlot, PdOptsSlot, false) else { return word.Exc }
    if !GetOptionsObject(env, t, runtime.Arg(&*env, fp, 1), PdOptsSlot) {
        return word.Exc
    }
    // Alphabetical: largestUnit, roundingIncrement, roundingMode, smallestUnit.
    var largest := GetTemporalUnitOption(env, t, PdOptsSlot, "largestUnit", true, false, true, false) else { return word.Exc }
    inc := GetRoundingIncrementOption(env, t, PdOptsSlot) else { return word.Exc }
    mode := GetRoundingModeOption(env, t, PdOptsSlot, RoundingMode.Trunc) else { return word.Exc }
    var smallest := GetTemporalUnitOption(env, t, PdOptsSlot, "smallestUnit", true, false, false, false) else { return word.Exc }
    if smallest == TemporalUnit.Unset {
        smallest = TemporalUnit.Day
    }
    if largest == TemporalUnit.Unset || largest == TemporalUnit.Auto {
        largest = LargerOfTwoTemporalUnits(TemporalUnit.Day, smallest)
    }
    if u8(largest) > u8(smallest) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "smallestUnit cannot be larger than largestUnit")
    }
    dd := CalendarISODateUntil(d1.date, d2.date, largest)
    var dur := DurationRecord(
        years: num.I128.FromI64(dd.years),
        months: num.I128.FromI64(dd.months),
        weeks: num.I128.FromI64(dd.weeks),
        days: num.I128.FromI64(dd.days),
        hours: num.I128Zero,
        minutes: num.I128Zero,
        seconds: num.I128Zero,
        milliseconds: num.I128Zero,
        microseconds: num.I128Zero,
        nanoseconds: num.I128Zero,
    )
    if smallest != TemporalUnit.Day || inc != 1 {
        eff_mode := if is_since { NegateRoundingMode(mode) } else { mode }
        rel_dt := ISODateTime(date: d1.date, time: MidnightTimeRecord())
        dur = RoundRelativeDuration(&dur, some(rel_dt), largest, smallest, inc, eff_mode) else {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "PlainDate difference rounding out of range")
        }
    }
    if is_since {
        dur = DurationRecord(
            years: dur.years.Neg() else { return runtime.InternalIn(env) },
            months: dur.months.Neg() else { return runtime.InternalIn(env) },
            weeks: dur.weeks.Neg() else { return runtime.InternalIn(env) },
            days: dur.days.Neg() else { return runtime.InternalIn(env) },
            hours: num.I128Zero,
            minutes: num.I128Zero,
            seconds: num.I128Zero,
            milliseconds: num.I128Zero,
            microseconds: num.I128Zero,
            nanoseconds: num.I128Zero,
        )
    }
    return CreateTemporalDuration(env, t, &dur, word.Undefined, PdProtoSlot)
}

PlainDateUntilIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return DifferencePlainDateIn(env, fp, t, false) }
PlainDateSinceIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return DifferencePlainDateIn(env, fp, t, true) }

// Temporal 3.3.27 Temporal.PlainDate.prototype.until (sec-temporal.plaindate.prototype.until)
/// `plainDate.until(other, options?)`.
export TemporalPlainDateProtoUntil(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, PdCells, PlainDateUntilIn)
}

// Temporal 3.3.28 Temporal.PlainDate.prototype.since (sec-temporal.plaindate.prototype.since)
/// `plainDate.since(other, options?)`.
export TemporalPlainDateProtoSince(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, PdCells, PlainDateSinceIn)
}

// Temporal 3.3.29 Temporal.PlainDate.prototype.equals (sec-temporal.plaindate.prototype.equals)
/// `plainDate.equals(other)`.
export TemporalPlainDateProtoEquals(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, PdCells, PlainDateEqualsIn)
}

PlainDateEqualsIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, PdThisSlot, runtime.ThisArg(&*env, fp))
    d1 := RequireRootedPlainDate(env, t, PdThisSlot) else { return word.Exc }
    t.Store(mut *env.vs, PdArgSlot, runtime.Arg(&*env, fp, 0))
    d2 := ToTemporalDate(env, t, PdArgSlot, PdOptsSlot, false) else { return word.Exc }
    return if CompareISODate(d1.date, d2.date) == 0 && d1.calendar == d2.calendar { word.True } else { word.False }
}

// Temporal 3.3.30 Temporal.PlainDate.prototype.toString (sec-temporal.plaindate.prototype.tostring)
/// `plainDate.toString(options?)`.
export TemporalPlainDateProtoToString(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, PdCells, PlainDateToStringIn)
}

PlainDateToStringIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, PdThisSlot, runtime.ThisArg(&*env, fp))
    pd := RequireRootedPlainDate(env, t, PdThisSlot) else { return word.Exc }
    if !GetOptionsObject(env, t, runtime.Arg(&*env, fp, 0), PdOptsSlot) {
        return word.Exc
    }
    cal_mode := GetTemporalCalendarNameOption(env, t, PdOptsSlot) else { return word.Exc }
    return FormatPlainDateWord(env, pd.date, cal_mode)
}

// Temporal 3.3.31 Temporal.PlainDate.prototype.toLocaleString (sec-temporal.plaindate.prototype.tolocalestring)
/// `plainDate.toLocaleString()`: falls back to ISO string formatting without `Intl.DateTimeFormat`.
// OCT: no Intl.DateTimeFormat yet; falls back to auto-precision ISO string matching Instant.prototype.toLocaleString.
export TemporalPlainDateProtoToLocaleString(env: mut runtime.Env, fp: u64): word.Value {
    pd := RequireTemporalPlainDate(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return FormatPlainDateWord(env, pd.date, TemporalCalendarName.Auto)
}

// Temporal 3.3.32 Temporal.PlainDate.prototype.toJSON (sec-temporal.plaindate.prototype.tojson)
/// `plainDate.toJSON()`.
export TemporalPlainDateProtoToJSON(env: mut runtime.Env, fp: u64): word.Value {
    pd := RequireTemporalPlainDate(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return FormatPlainDateWord(env, pd.date, TemporalCalendarName.Auto)
}

// Temporal 3.3.33 Temporal.PlainDate.prototype.valueOf (sec-temporal.plaindate.prototype.valueof)
/// `plainDate.valueOf()`: always throws `TypeError`.
export TemporalPlainDateProtoValueOf(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Cannot convert Temporal.PlainDate to a primitive value")
}
