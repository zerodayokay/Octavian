// Why: Temporal.PlainDateTime represents a calendar date paired with a wall-clock time without a time zone.
//
// What: TemporalPlainDateTimeConstructor, TemporalPlainDateTimeFrom, TemporalPlainDateTimeCompare, and all Temporal.PlainDateTime.prototype getters and methods.
//
// How: Stores ISODate, TimeRecord, and sub-second nanoseconds in GC-safe Temporal cells and executes calendar/time arithmetic in exact I128.

import builtins.string
import oct_base.num
import oct_heap.word
import runtime

const PdtThisSlot: u64 = 0
const PdtProtoSlot: u64 = 1
const PdtAuxSlot: u64 = 2
const PdtArgSlot: u64 = 3
const PdtArg2Slot: u64 = 4
const PdtOptsSlot: u64 = 5
const PdtBiSlot: u64 = 6
const PdtCells: u64 = 7

RequireRootedPlainDateTime(env: mut runtime.Env, t: &runtime.Temps, slot: u64): ?(dt: ISODateTime, calendar: TemporalCalendarId) {
    return RequireTemporalPlainDateTime(env, t.Load(&*env.vs, slot))
}

FormatPlainDateTimeWord(env: mut runtime.Env, dt: ISODateTime, precision: FractionalPrecision, cal_mode: TemporalCalendarName): word.Value {
    var buf: [64]u8 = [0; 64]
    n := FormatPlainDateTimeISO(mut buf[..], dt, precision, cal_mode)
    return string.NewString(env, buf[0..n])
}

// Temporal 5.2.1 Temporal.PlainDateTime (sec-temporal.plaindatetime)
/// `new Temporal.PlainDateTime(year, month, day, hour?, minute?, second?, millisecond?, microsecond?, nanosecond?, calendar?)`.
export TemporalPlainDateTimeConstructor(env: mut runtime.Env, fp: u64): word.Value {
    if word.IsUndefined(runtime.NewTargetArg(&*env, fp)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Constructor Temporal.PlainDateTime requires 'new'")
    }
    return runtime.WithTemps(env, fp, 10, PdtCells, PlainDateTimeConstructorIn)
}

PlainDateTimeConstructorIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    var dvals: [3]i64 = [0; 3]
    for i in 0..3 {
        iv := ToIntegerWithTruncation(env, runtime.Arg(&*env, fp, Trunc[u32](Cast[u64](i)))) else { return word.Exc }
        dvals[i] = iv.ToI64() else { return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "PlainDateTime date field out of range") }
    }

    var tv: [6]i64 = [0; 6]
    for i in 0..6 {
        arg := runtime.Arg(&*env, fp, Trunc[u32](Cast[u64](i + 3)))
        if !word.IsUndefined(arg) {
            iv := ToIntegerWithTruncation(env, arg) else { return word.Exc }
            tv[i] = iv.ToI64() else { return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "PlainDateTime time field out of range") }
        }
    }

    cal_arg := runtime.Arg(&*env, fp, 9)
    var cal := TemporalCalendarId.Iso8601
    if !word.IsUndefined(cal_arg) {
        if !word.IsString(cal_arg) {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Temporal.PlainDateTime calendar must be a string")
        }
        cal = CanonicalizeCalendarString(env, cal_arg) else { return word.Exc }
    }

    iso_d := RegulateISODate(dvals[0], dvals[1], dvals[2], TemporalOverflow.Reject) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid Temporal.PlainDateTime date")
    }
    iso_t := RegulateTime(tv[0], tv[1], tv[2], tv[3], tv[4], tv[5], TemporalOverflow.Reject) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid Temporal.PlainDateTime time")
    }
    dt := ISODateTime(date: iso_d, time: iso_t)
    return CreateTemporalPlainDateTime(env, t, dt, cal, runtime.NewTargetArg(&*env, fp), PdtProtoSlot, PdtAuxSlot)
}

// Temporal 5.2.2 Temporal.PlainDateTime.from (sec-temporal.plaindatetime.from)
/// `Temporal.PlainDateTime.from(item, options?)`.
export TemporalPlainDateTimeFrom(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, PdtCells, PlainDateTimeFromIn)
}

PlainDateTimeFromIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, PdtArgSlot, runtime.Arg(&*env, fp, 0))
    if !GetOptionsObject(env, t, runtime.Arg(&*env, fp, 1), PdtOptsSlot) {
        return word.Exc
    }
    res := ToTemporalDateTime(env, t, PdtArgSlot, PdtOptsSlot, true) else { return word.Exc }
    return CreateTemporalPlainDateTime(env, t, res.dt, res.calendar, word.Undefined, PdtProtoSlot, PdtAuxSlot)
}

// Temporal 5.2.3 Temporal.PlainDateTime.compare (sec-temporal.plaindatetime.compare)
/// `Temporal.PlainDateTime.compare(one, two)`: returns `-1`, `0`, or `1`.
export TemporalPlainDateTimeCompare(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, PdtCells, PlainDateTimeCompareIn)
}

PlainDateTimeCompareIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, PdtArgSlot, runtime.Arg(&*env, fp, 0))
    t.Store(mut *env.vs, PdtArg2Slot, runtime.Arg(&*env, fp, 1))
    d1 := ToTemporalDateTime(env, t, PdtArgSlot, PdtOptsSlot, false) else { return word.Exc }
    d2 := ToTemporalDateTime(env, t, PdtArg2Slot, PdtOptsSlot, false) else { return word.Exc }
    return word.BoxInt32(Cast[i32](CompareISODateTime(d1.dt, d2.dt)))
}

// Temporal 5.3.3..5.3.24 getters
/// Returns `[[Calendar]]`.
export TemporalPlainDateTimeProtoCalendarIdGet(env: mut runtime.Env, fp: u64): word.Value {
    pdt := RequireTemporalPlainDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    _ = pdt.calendar
    return string.NamedString(env, CalendarIdIso8601)
}
/// Returns `undefined` for `iso8601`.
export TemporalPlainDateTimeProtoEraGet(env: mut runtime.Env, fp: u64): word.Value {
    _ = RequireTemporalPlainDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return word.Undefined
}
/// Returns `undefined` for `iso8601`.
export TemporalPlainDateTimeProtoEraYearGet(env: mut runtime.Env, fp: u64): word.Value {
    _ = RequireTemporalPlainDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return word.Undefined
}
/// Returns ISO year.
export TemporalPlainDateTimeProtoYearGet(env: mut runtime.Env, fp: u64): word.Value {
    pdt := RequireTemporalPlainDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return word.BoxInt32(Trunc[i32](pdt.dt.date.year))
}
/// Returns ISO month `1..12`.
export TemporalPlainDateTimeProtoMonthGet(env: mut runtime.Env, fp: u64): word.Value {
    pdt := RequireTemporalPlainDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return word.BoxInt32(pdt.dt.date.month)
}
/// Returns ISO monthCode `"M01".."M12"`.
export TemporalPlainDateTimeProtoMonthCodeGet(env: mut runtime.Env, fp: u64): word.Value {
    pdt := RequireTemporalPlainDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    var buf: [3]u8 = [0; 3]
    _ = FormatMonthCode(mut buf[..], pdt.dt.date.month)
    return string.NewString(env, buf[..])
}
/// Returns ISO day `1..31`.
export TemporalPlainDateTimeProtoDayGet(env: mut runtime.Env, fp: u64): word.Value {
    pdt := RequireTemporalPlainDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return word.BoxInt32(pdt.dt.date.day)
}
/// Returns hour `0..23`.
export TemporalPlainDateTimeProtoHourGet(env: mut runtime.Env, fp: u64): word.Value {
    pdt := RequireTemporalPlainDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return word.BoxInt32(pdt.dt.time.hour)
}
/// Returns minute `0..59`.
export TemporalPlainDateTimeProtoMinuteGet(env: mut runtime.Env, fp: u64): word.Value {
    pdt := RequireTemporalPlainDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return word.BoxInt32(pdt.dt.time.minute)
}
/// Returns second `0..59`.
export TemporalPlainDateTimeProtoSecondGet(env: mut runtime.Env, fp: u64): word.Value {
    pdt := RequireTemporalPlainDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return word.BoxInt32(pdt.dt.time.second)
}
/// Returns millisecond `0..999`.
export TemporalPlainDateTimeProtoMillisecondGet(env: mut runtime.Env, fp: u64): word.Value {
    pdt := RequireTemporalPlainDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return word.BoxInt32(pdt.dt.time.millisecond)
}
/// Returns microsecond `0..999`.
export TemporalPlainDateTimeProtoMicrosecondGet(env: mut runtime.Env, fp: u64): word.Value {
    pdt := RequireTemporalPlainDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return word.BoxInt32(pdt.dt.time.microsecond)
}
/// Returns nanosecond `0..999`.
export TemporalPlainDateTimeProtoNanosecondGet(env: mut runtime.Env, fp: u64): word.Value {
    pdt := RequireTemporalPlainDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return word.BoxInt32(pdt.dt.time.nanosecond)
}
/// Returns ISO day of week `1..7`.
export TemporalPlainDateTimeProtoDayOfWeekGet(env: mut runtime.Env, fp: u64): word.Value {
    pdt := RequireTemporalPlainDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return word.BoxInt32(ISODayOfWeek(pdt.dt.date))
}
/// Returns ISO day of year `1..366`.
export TemporalPlainDateTimeProtoDayOfYearGet(env: mut runtime.Env, fp: u64): word.Value {
    pdt := RequireTemporalPlainDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return word.BoxInt32(ISODayOfYear(pdt.dt.date))
}
/// Returns ISO week of year `1..53`.
export TemporalPlainDateTimeProtoWeekOfYearGet(env: mut runtime.Env, fp: u64): word.Value {
    pdt := RequireTemporalPlainDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return word.BoxInt32(ISOWeekOfYear(pdt.dt.date).week)
}
/// Returns ISO week-numbering year.
export TemporalPlainDateTimeProtoYearOfWeekGet(env: mut runtime.Env, fp: u64): word.Value {
    pdt := RequireTemporalPlainDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return word.BoxInt32(Trunc[i32](ISOWeekOfYear(pdt.dt.date).year))
}
/// Returns `7`.
export TemporalPlainDateTimeProtoDaysInWeekGet(env: mut runtime.Env, fp: u64): word.Value {
    _ = RequireTemporalPlainDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return word.BoxInt32(7)
}
/// Returns days in month `28..31`.
export TemporalPlainDateTimeProtoDaysInMonthGet(env: mut runtime.Env, fp: u64): word.Value {
    pdt := RequireTemporalPlainDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return word.BoxInt32(ISODaysInMonth(pdt.dt.date.year, pdt.dt.date.month))
}
/// Returns days in year `365` or `366`.
export TemporalPlainDateTimeProtoDaysInYearGet(env: mut runtime.Env, fp: u64): word.Value {
    pdt := RequireTemporalPlainDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return word.BoxInt32(MathematicalDaysInYear(pdt.dt.date.year))
}
/// Returns `12`.
export TemporalPlainDateTimeProtoMonthsInYearGet(env: mut runtime.Env, fp: u64): word.Value {
    _ = RequireTemporalPlainDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return word.BoxInt32(12)
}
/// Returns `true` iff `year` is an ISO leap year.
export TemporalPlainDateTimeProtoInLeapYearGet(env: mut runtime.Env, fp: u64): word.Value {
    pdt := RequireTemporalPlainDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return if MathematicalInLeapYear(pdt.dt.date.year) == 1 { word.True } else { word.False }
}

// Temporal 5.3.25 Temporal.PlainDateTime.prototype.with (sec-temporal.plaindatetime.prototype.with)
/// `plainDateTime.with(temporalDateTimeLike, options?)`.
export TemporalPlainDateTimeProtoWith(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, PdtCells, PlainDateTimeWithIn)
}

PlainDateTimeWithIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, PdtThisSlot, runtime.ThisArg(&*env, fp))
    pdt := RequireRootedPlainDateTime(env, t, PdtThisSlot) else { return word.Exc }
    arg := runtime.Arg(&*env, fp, 0)
    if !word.IsObject(arg) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "PlainDateTime.prototype.with requires an object")
    }
    t.Store(mut *env.vs, PdtArgSlot, arg)
    if !RejectObjectWithCalendarOrTimeZone(env, t, PdtArgSlot) {
        return word.Exc
    }
    // Alphabetical: day, hour, microsecond, millisecond, minute, month, monthCode, nanosecond, second, year.
    var day_def := false
    day := ReadOptIntTruncField(env, t, PdtArgSlot, "day", Cast[i64](pdt.dt.date.day), mut day_def) else { return word.Exc }
    var time_def := false
    hour := ReadOptIntTruncField(env, t, PdtArgSlot, "hour", Cast[i64](pdt.dt.time.hour), mut time_def) else { return word.Exc }
    us := ReadOptIntTruncField(env, t, PdtArgSlot, "microsecond", Cast[i64](pdt.dt.time.microsecond), mut time_def) else { return word.Exc }
    ms := ReadOptIntTruncField(env, t, PdtArgSlot, "millisecond", Cast[i64](pdt.dt.time.millisecond), mut time_def) else { return word.Exc }
    minute := ReadOptIntTruncField(env, t, PdtArgSlot, "minute", Cast[i64](pdt.dt.time.minute), mut time_def) else { return word.Exc }
    var month_def := false
    month_raw := ReadOptIntTruncField(env, t, PdtArgSlot, "month", 0, mut month_def) else { return word.Exc }
    mc_opt := ReadMonthCodeProp(env, t, PdtArgSlot) else { return word.Exc }
    ns := ReadOptIntTruncField(env, t, PdtArgSlot, "nanosecond", Cast[i64](pdt.dt.time.nanosecond), mut time_def) else { return word.Exc }
    second := ReadOptIntTruncField(env, t, PdtArgSlot, "second", Cast[i64](pdt.dt.time.second), mut time_def) else { return word.Exc }
    var year_def := false
    year := ReadOptIntTruncField(env, t, PdtArgSlot, "year", pdt.dt.date.year, mut year_def) else { return word.Exc }

    if !day_def && !time_def && !month_def && mc_opt.IsNone() && !year_def {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "PlainDateTime.prototype.with requires at least one defined property")
    }
    if day_def && day <= 0 {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal 'day' must be > 0")
    }
    if month_def && month_raw <= 0 {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal 'month' must be > 0")
    }
    var month := Cast[i64](pdt.dt.date.month)
    if month_def || mc_opt.IsSome() {
        month_opt: ?i64 = if month_def { some(month_raw) } else { none }
        month = ResolveMonthAndMonthCode(env, month_opt, mc_opt) else { return word.Exc }
    }
    if !GetOptionsObject(env, t, runtime.Arg(&*env, fp, 1), PdtOptsSlot) {
        return word.Exc
    }
    overflow := GetTemporalOverflowOption(env, t, PdtOptsSlot) else { return word.Exc }
    iso_d := RegulateISODate(year, month, day, overflow) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal.PlainDateTime date field out of range")
    }
    iso_t := RegulateTime(hour, minute, second, ms, us, ns, overflow) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal.PlainDateTime time field out of range")
    }
    return CreateTemporalPlainDateTime(env, t, ISODateTime(date: iso_d, time: iso_t), pdt.calendar, word.Undefined, PdtProtoSlot, PdtAuxSlot)
}

// Temporal 5.3.26 Temporal.PlainDateTime.prototype.withPlainTime (sec-temporal.plaindatetime.prototype.withplaintime)
/// `plainDateTime.withPlainTime(plainTimeLike?)`.
export TemporalPlainDateTimeProtoWithPlainTime(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, PdtCells, PlainDateTimeWithPlainTimeIn)
}

PlainDateTimeWithPlainTimeIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, PdtThisSlot, runtime.ThisArg(&*env, fp))
    pdt := RequireRootedPlainDateTime(env, t, PdtThisSlot) else { return word.Exc }
    arg := runtime.Arg(&*env, fp, 0)
    var tr := MidnightTimeRecord()
    if !word.IsUndefined(arg) {
        t.Store(mut *env.vs, PdtArgSlot, arg)
        tr = ToTemporalTime(env, t, PdtArgSlot, PdtOptsSlot, false) else { return word.Exc }
    }
    return CreateTemporalPlainDateTime(env, t, ISODateTime(date: pdt.dt.date, time: tr), pdt.calendar, word.Undefined, PdtProtoSlot, PdtAuxSlot)
}

// Temporal 5.3.27 Temporal.PlainDateTime.prototype.withCalendar (sec-temporal.plaindatetime.prototype.withcalendar)
/// `plainDateTime.withCalendar(calendarLike)`.
export TemporalPlainDateTimeProtoWithCalendar(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, PdtCells, PlainDateTimeWithCalendarIn)
}

PlainDateTimeWithCalendarIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, PdtThisSlot, runtime.ThisArg(&*env, fp))
    pdt := RequireRootedPlainDateTime(env, t, PdtThisSlot) else { return word.Exc }
    cal := ToTemporalCalendarIdentifier(env, runtime.Arg(&*env, fp, 0)) else { return word.Exc }
    return CreateTemporalPlainDateTime(env, t, pdt.dt, cal, word.Undefined, PdtProtoSlot, PdtAuxSlot)
}

AddOrSubPlainDateTimeIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps, is_sub: bool): word.Value {
    t.Store(mut *env.vs, PdtThisSlot, runtime.ThisArg(&*env, fp))
    pdt := RequireRootedPlainDateTime(env, t, PdtThisSlot) else { return word.Exc }
    t.Store(mut *env.vs, PdtArgSlot, runtime.Arg(&*env, fp, 0))
    dur := ToTemporalDurationRecordFull(env, t, PdtArgSlot) else { return word.Exc }
    if !GetOptionsObject(env, t, runtime.Arg(&*env, fp, 1), PdtOptsSlot) {
        return word.Exc
    }
    overflow := GetTemporalOverflowOption(env, t, PdtOptsSlot) else { return word.Exc }
    next_dt := AddPlainDateTimePure(pdt.dt, &dur, overflow, is_sub) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "PlainDateTime arithmetic out of range")
    }
    return CreateTemporalPlainDateTime(env, t, next_dt, pdt.calendar, word.Undefined, PdtProtoSlot, PdtAuxSlot)
}

PlainDateTimeAddIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return AddOrSubPlainDateTimeIn(env, fp, t, false) }
PlainDateTimeSubIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return AddOrSubPlainDateTimeIn(env, fp, t, true) }

// Temporal 5.3.28 Temporal.PlainDateTime.prototype.add (sec-temporal.plaindatetime.prototype.add)
/// `plainDateTime.add(durationLike, options?)`.
export TemporalPlainDateTimeProtoAdd(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, PdtCells, PlainDateTimeAddIn)
}

// Temporal 5.3.29 Temporal.PlainDateTime.prototype.subtract (sec-temporal.plaindatetime.prototype.subtract)
/// `plainDateTime.subtract(durationLike, options?)`.
export TemporalPlainDateTimeProtoSubtract(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, PdtCells, PlainDateTimeSubIn)
}

DifferencePlainDateTimeIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps, is_since: bool): word.Value {
    t.Store(mut *env.vs, PdtThisSlot, runtime.ThisArg(&*env, fp))
    dt1 := RequireRootedPlainDateTime(env, t, PdtThisSlot) else { return word.Exc }
    t.Store(mut *env.vs, PdtArgSlot, runtime.Arg(&*env, fp, 0))
    dt2 := ToTemporalDateTime(env, t, PdtArgSlot, PdtOptsSlot, false) else { return word.Exc }
    if !GetOptionsObject(env, t, runtime.Arg(&*env, fp, 1), PdtOptsSlot) {
        return word.Exc
    }
    // Alphabetical: largestUnit, roundingIncrement, roundingMode, smallestUnit.
    var largest := GetTemporalUnitOption(env, t, PdtOptsSlot, "largestUnit", true, true, true, false) else { return word.Exc }
    inc := GetRoundingIncrementOption(env, t, PdtOptsSlot) else { return word.Exc }
    mode := GetRoundingModeOption(env, t, PdtOptsSlot, RoundingMode.Trunc) else { return word.Exc }
    var smallest := GetTemporalUnitOption(env, t, PdtOptsSlot, "smallestUnit", true, true, false, false) else { return word.Exc }
    if smallest == TemporalUnit.Unset {
        smallest = TemporalUnit.Nanosecond
    }
    if largest == TemporalUnit.Unset || largest == TemporalUnit.Auto {
        largest = LargerOfTwoTemporalUnits(TemporalUnit.Day, smallest)
    }
    if u8(largest) > u8(smallest) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "smallestUnit cannot be larger than largestUnit")
    }
    if IsTimeUnit(smallest) {
        if !ValidateTemporalRoundingIncrement(env, inc, TimeUnitDividend(smallest), false) {
            return word.Exc
        }
    }
    diff := DifferenceISODateTime(dt1.dt, dt2.dt, largest) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "PlainDateTime difference overflow")
    }
    bal_unit := if IsTimeUnit(largest) { largest } else { TemporalUnit.Hour }
    bal := BalanceTimeDuration(diff.time_ns, bal_unit) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "PlainDateTime difference balance overflow")
    }
    var dur := DurationRecord(
        years: num.I128.FromI64(diff.years),
        months: num.I128.FromI64(diff.months),
        weeks: num.I128.FromI64(diff.weeks),
        days: num.I128.FromI64(diff.days).Add(bal.days) else { return runtime.InternalIn(env) },
        hours: bal.hours,
        minutes: bal.minutes,
        seconds: bal.seconds,
        milliseconds: bal.milliseconds,
        microseconds: bal.microseconds,
        nanoseconds: bal.nanoseconds,
    )
    if smallest != TemporalUnit.Nanosecond || inc != 1 {
        eff_mode := if is_since { NegateRoundingMode(mode) } else { mode }
        dur = RoundRelativeDuration(&dur, some(dt1.dt), largest, smallest, inc, eff_mode) else {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "PlainDateTime difference rounding out of range")
        }
    }
    if is_since {
        dur = DurationRecord(
            years: dur.years.Neg() else { return runtime.InternalIn(env) },
            months: dur.months.Neg() else { return runtime.InternalIn(env) },
            weeks: dur.weeks.Neg() else { return runtime.InternalIn(env) },
            days: dur.days.Neg() else { return runtime.InternalIn(env) },
            hours: dur.hours.Neg() else { return runtime.InternalIn(env) },
            minutes: dur.minutes.Neg() else { return runtime.InternalIn(env) },
            seconds: dur.seconds.Neg() else { return runtime.InternalIn(env) },
            milliseconds: dur.milliseconds.Neg() else { return runtime.InternalIn(env) },
            microseconds: dur.microseconds.Neg() else { return runtime.InternalIn(env) },
            nanoseconds: dur.nanoseconds.Neg() else { return runtime.InternalIn(env) },
        )
    }
    return CreateTemporalDuration(env, t, &dur, word.Undefined, PdtProtoSlot)
}

PlainDateTimeUntilIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return DifferencePlainDateTimeIn(env, fp, t, false) }
PlainDateTimeSinceIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return DifferencePlainDateTimeIn(env, fp, t, true) }

// Temporal 5.3.30 Temporal.PlainDateTime.prototype.until (sec-temporal.plaindatetime.prototype.until)
/// `plainDateTime.until(other, options?)`.
export TemporalPlainDateTimeProtoUntil(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, PdtCells, PlainDateTimeUntilIn)
}

// Temporal 5.3.31 Temporal.PlainDateTime.prototype.since (sec-temporal.plaindatetime.prototype.since)
/// `plainDateTime.since(other, options?)`.
export TemporalPlainDateTimeProtoSince(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, PdtCells, PlainDateTimeSinceIn)
}

// Temporal 5.3.32 Temporal.PlainDateTime.prototype.round (sec-temporal.plaindatetime.prototype.round)
/// `plainDateTime.round(roundTo)`.
export TemporalPlainDateTimeProtoRound(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, PdtCells, PlainDateTimeRoundIn)
}

PlainDateTimeRoundIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, PdtThisSlot, runtime.ThisArg(&*env, fp))
    pdt := RequireRootedPlainDateTime(env, t, PdtThisSlot) else { return word.Exc }
    arg := runtime.Arg(&*env, fp, 0)
    if word.IsUndefined(arg) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "PlainDateTime.prototype.round requires an argument")
    }
    t.Store(mut *env.vs, PdtArgSlot, arg)
    var inc: u64 = 1
    var mode := RoundingMode.HalfExpand
    var smallest := TemporalUnit.Unset
    if word.IsString(arg) {
        b := StringWordBytes(env, arg) else { return runtime.InternalIn(env) }
        u := ParseTemporalUnit(b) else {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid Temporal unit")
        }
        if u != TemporalUnit.Day && !IsTimeUnit(u) {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Unit is not valid for PlainDateTime.prototype.round")
        }
        smallest = u
    } else {
        if !GetOptionsObject(env, t, t.Load(&*env.vs, PdtArgSlot), PdtOptsSlot) {
            return word.Exc
        }
        // Alphabetical: roundingIncrement, roundingMode, smallestUnit.
        inc = GetRoundingIncrementOption(env, t, PdtOptsSlot) else { return word.Exc }
        mode = GetRoundingModeOption(env, t, PdtOptsSlot, RoundingMode.HalfExpand) else { return word.Exc }
        smallest = GetTemporalUnitOption(env, t, PdtOptsSlot, "smallestUnit", true, true, false, true) else { return word.Exc }
        if smallest != TemporalUnit.Day && !IsTimeUnit(smallest) {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Unit is not valid for PlainDateTime.prototype.round")
        }
    }
    if smallest == TemporalUnit.Day {
        if !ValidateTemporalRoundingIncrement(env, inc, some(1), true) {
            return word.Exc
        }
    } else {
        if !ValidateTemporalRoundingIncrement(env, inc, TimeUnitDividend(smallest), false) {
            return word.Exc
        }
    }
    rounded := RoundISODateTimeRecord(pdt.dt, inc, smallest, mode) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "PlainDateTime rounding overflow")
    }
    return CreateTemporalPlainDateTime(env, t, rounded, pdt.calendar, word.Undefined, PdtProtoSlot, PdtAuxSlot)
}

// Temporal 5.3.33 Temporal.PlainDateTime.prototype.equals (sec-temporal.plaindatetime.prototype.equals)
/// `plainDateTime.equals(other)`.
export TemporalPlainDateTimeProtoEquals(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, PdtCells, PlainDateTimeEqualsIn)
}

PlainDateTimeEqualsIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, PdtThisSlot, runtime.ThisArg(&*env, fp))
    d1 := RequireRootedPlainDateTime(env, t, PdtThisSlot) else { return word.Exc }
    t.Store(mut *env.vs, PdtArgSlot, runtime.Arg(&*env, fp, 0))
    d2 := ToTemporalDateTime(env, t, PdtArgSlot, PdtOptsSlot, false) else { return word.Exc }
    return if CompareISODateTime(d1.dt, d2.dt) == 0 && d1.calendar == d2.calendar { word.True } else { word.False }
}

// Temporal 5.3.34 Temporal.PlainDateTime.prototype.toString (sec-temporal.plaindatetime.prototype.tostring)
/// `plainDateTime.toString(options?)`.
export TemporalPlainDateTimeProtoToString(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, PdtCells, PlainDateTimeToStringIn)
}

PlainDateTimeToStringIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, PdtThisSlot, runtime.ThisArg(&*env, fp))
    pdt := RequireRootedPlainDateTime(env, t, PdtThisSlot) else { return word.Exc }
    if !GetOptionsObject(env, t, runtime.Arg(&*env, fp, 0), PdtOptsSlot) {
        return word.Exc
    }
    // Alphabetical: calendarName, fractionalSecondDigits, roundingMode, smallestUnit.
    cal_mode := GetTemporalCalendarNameOption(env, t, PdtOptsSlot) else { return word.Exc }
    frac := GetFractionalSecondDigitsOption(env, t, PdtOptsSlot) else { return word.Exc }
    mode := GetRoundingModeOption(env, t, PdtOptsSlot, RoundingMode.Trunc) else { return word.Exc }
    smallest := GetTimeUnitOption(env, t, PdtOptsSlot, "smallestUnit", false, false) else { return word.Exc }
    if smallest == TemporalUnit.Hour {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "smallestUnit 'hour' is invalid in PlainDateTime.prototype.toString")
    }
    sp := ResolveSecondsStringPrecision(smallest, frac)
    rounded := RoundISODateTimeRecord(pdt.dt, sp.increment, sp.unit, mode) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "PlainDateTime rounding overflow")
    }
    return FormatPlainDateTimeWord(env, rounded, sp.precision, cal_mode)
}

// Temporal 5.3.35 Temporal.PlainDateTime.prototype.toLocaleString (sec-temporal.plaindatetime.prototype.tolocalestring)
/// `plainDateTime.toLocaleString()`: falls back to ISO string formatting without `Intl.DateTimeFormat`.
// OCT: no Intl.DateTimeFormat yet; falls back to auto-precision ISO string matching Instant.prototype.toLocaleString.
export TemporalPlainDateTimeProtoToLocaleString(env: mut runtime.Env, fp: u64): word.Value {
    pdt := RequireTemporalPlainDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return FormatPlainDateTimeWord(env, pdt.dt, FractionalPrecision.Auto, TemporalCalendarName.Auto)
}

// Temporal 5.3.36 Temporal.PlainDateTime.prototype.toJSON (sec-temporal.plaindatetime.prototype.tojson)
/// `plainDateTime.toJSON()`.
export TemporalPlainDateTimeProtoToJSON(env: mut runtime.Env, fp: u64): word.Value {
    pdt := RequireTemporalPlainDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return FormatPlainDateTimeWord(env, pdt.dt, FractionalPrecision.Auto, TemporalCalendarName.Auto)
}

// Temporal 5.3.37 Temporal.PlainDateTime.prototype.valueOf (sec-temporal.plaindatetime.prototype.valueof)
/// `plainDateTime.valueOf()`: always throws `TypeError`.
export TemporalPlainDateTimeProtoValueOf(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Cannot convert Temporal.PlainDateTime to a primitive value")
}

// Temporal 5.3.38 Temporal.PlainDateTime.prototype.toZonedDateTime (sec-temporal.plaindatetime.prototype.tozoneddatetime)
/// `plainDateTime.toZonedDateTime(timeZone, options?)`.
export TemporalPlainDateTimeProtoToZonedDateTime(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, PdtCells, PlainDateTimeToZonedDateTimeIn)
}

PlainDateTimeToZonedDateTimeIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, PdtThisSlot, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, PdtAuxSlot, runtime.Arg(&*env, fp, 0))
    pdt := RequireRootedPlainDateTime(env, t, PdtThisSlot) else { return word.Exc }
    tz_w := t.Load(&*env.vs, PdtAuxSlot)
    tz := ToTemporalTimeZoneIdentifier(env, tz_w) else { return word.Exc }
    if !GetOptionsObject(env, t, runtime.Arg(&*env, fp, 1), PdtOptsSlot) {
        return word.Exc
    }
    disambig := GetTemporalDisambiguationOption(env, t, PdtOptsSlot) else { return word.Exc }
    ns := GetEpochNanosecondsFor(&tz, pdt.dt, disambig) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "ZonedDateTime disambiguation or range error")
    }
    return CreateTemporalZonedDateTime(env, t, ns, &tz, pdt.calendar, word.Undefined, PdtProtoSlot, PdtAuxSlot, PdtBiSlot)
}

// Temporal 5.3.39 Temporal.PlainDateTime.prototype.toPlainDate (sec-temporal.plaindatetime.prototype.toplaindate)
/// `plainDateTime.toPlainDate()`.
export TemporalPlainDateTimeProtoToPlainDate(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 0, PdtCells, PlainDateTimeToPlainDateIn)
}

PlainDateTimeToPlainDateIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, PdtThisSlot, runtime.ThisArg(&*env, fp))
    pdt := RequireRootedPlainDateTime(env, t, PdtThisSlot) else { return word.Exc }
    return CreateTemporalPlainDate(env, t, pdt.dt.date, pdt.calendar, word.Undefined, PdtProtoSlot, PdtAuxSlot)
}

// Temporal 5.3.40 Temporal.PlainDateTime.prototype.toPlainTime (sec-temporal.plaindatetime.prototype.toplaintime)
/// `plainDateTime.toPlainTime()`.
export TemporalPlainDateTimeProtoToPlainTime(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 0, PdtCells, PlainDateTimeToPlainTimeIn)
}

PlainDateTimeToPlainTimeIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, PdtThisSlot, runtime.ThisArg(&*env, fp))
    pdt := RequireRootedPlainDateTime(env, t, PdtThisSlot) else { return word.Exc }
    return CreateTemporalPlainTime(env, t, pdt.dt.time, word.Undefined, PdtProtoSlot)
}
