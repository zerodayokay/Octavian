// Why: Temporal.PlainYearMonth represents a calendar year and month without a day, preserving an ISO reference day.
//
// What: TemporalPlainYearMonthConstructor, TemporalPlainYearMonthFrom, TemporalPlainYearMonthCompare, and all Temporal.PlainYearMonth.prototype getters and methods.
//
// How: Validates ISO year-month bounds, regulates fields with constrain/reject overflow, and computes month-precision differences.

import builtins.string
import oct_base.num
import oct_heap.word
import runtime

const PymThisSlot: u64 = 0
const PymProtoSlot: u64 = 1
const PymAuxSlot: u64 = 2
const PymArgSlot: u64 = 3
const PymArg2Slot: u64 = 4
const PymOptsSlot: u64 = 5
const PymCells: u64 = 6

RequireRootedPlainYearMonth(env: mut runtime.Env, t: &runtime.Temps, slot: u64): ?(date: ISODate, calendar: TemporalCalendarId) {
    return RequireTemporalPlainYearMonth(env, t.Load(&*env.vs, slot))
}

FormatPlainYearMonthWord(env: mut runtime.Env, d: ISODate, cal_mode: TemporalCalendarName): word.Value {
    var buf: [40]u8 = [0; 40]
    n := FormatPlainYearMonthISO(mut buf[..], d, cal_mode)
    return string.NewString(env, buf[0..n])
}

// Temporal 9.2.1 Temporal.PlainYearMonth (sec-temporal.plainyearmonth)
/// `new Temporal.PlainYearMonth(isoYear, isoMonth, calendar?, referenceISODay?)`.
export TemporalPlainYearMonthConstructor(env: mut runtime.Env, fp: u64): word.Value {
    if word.IsUndefined(runtime.NewTargetArg(&*env, fp)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Constructor Temporal.PlainYearMonth requires 'new'")
    }
    return runtime.WithTemps(env, fp, 4, PymCells, PlainYearMonthConstructorIn)
}

PlainYearMonthConstructorIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    y_iv := ToIntegerWithTruncation(env, runtime.Arg(&*env, fp, 0)) else { return word.Exc }
    y := y_iv.ToI64() else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "PlainYearMonth year out of range")
    }
    m_iv := ToIntegerWithTruncation(env, runtime.Arg(&*env, fp, 1)) else { return word.Exc }
    m := m_iv.ToI64() else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "PlainYearMonth month out of range")
    }
    cal_arg := runtime.Arg(&*env, fp, 2)
    var cal := TemporalCalendarId.Iso8601
    if !word.IsUndefined(cal_arg) {
        if !word.IsString(cal_arg) {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Temporal.PlainYearMonth calendar must be a string")
        }
        cal = CanonicalizeCalendarString(env, cal_arg) else { return word.Exc }
    }
    var ref_day: i64 = 1
    ref_arg := runtime.Arg(&*env, fp, 3)
    if !word.IsUndefined(ref_arg) {
        d_iv := ToIntegerWithTruncation(env, ref_arg) else { return word.Exc }
        ref_day = d_iv.ToI64() else {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "PlainYearMonth referenceISODay out of range")
        }
    }
    iso := RegulateISODate(y, m, ref_day, TemporalOverflow.Reject) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid Temporal.PlainYearMonth date")
    }
    return CreateTemporalPlainYearMonth(env, t, iso, cal, runtime.NewTargetArg(&*env, fp), PymProtoSlot, PymAuxSlot)
}

// Temporal 9.2.2 Temporal.PlainYearMonth.from (sec-temporal.plainyearmonth.from)
/// `Temporal.PlainYearMonth.from(item, options?)`.
export TemporalPlainYearMonthFrom(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, PymCells, PlainYearMonthFromIn)
}

PlainYearMonthFromIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, PymArgSlot, runtime.Arg(&*env, fp, 0))
    if !GetOptionsObject(env, t, runtime.Arg(&*env, fp, 1), PymOptsSlot) {
        return word.Exc
    }
    res := ToTemporalYearMonth(env, t, PymArgSlot, PymOptsSlot, true) else { return word.Exc }
    return CreateTemporalPlainYearMonth(env, t, res.date, res.calendar, word.Undefined, PymProtoSlot, PymAuxSlot)
}

// Temporal 9.2.3 Temporal.PlainYearMonth.compare (sec-temporal.plainyearmonth.compare)
/// `Temporal.PlainYearMonth.compare(one, two)`: returns `-1`, `0`, or `1`.
export TemporalPlainYearMonthCompare(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, PymCells, PlainYearMonthCompareIn)
}

PlainYearMonthCompareIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, PymArgSlot, runtime.Arg(&*env, fp, 0))
    t.Store(mut *env.vs, PymArg2Slot, runtime.Arg(&*env, fp, 1))
    y1 := ToTemporalYearMonth(env, t, PymArgSlot, PymOptsSlot, false) else { return word.Exc }
    y2 := ToTemporalYearMonth(env, t, PymArg2Slot, PymOptsSlot, false) else { return word.Exc }
    return word.BoxInt32(Cast[i32](CompareISODate(y1.date, y2.date)))
}

// Temporal 9.3.3..9.3.12 getters
/// Returns `[[Calendar]]` (`"iso8601"`).
export TemporalPlainYearMonthProtoCalendarIdGet(env: mut runtime.Env, fp: u64): word.Value {
    ym := RequireTemporalPlainYearMonth(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    _ = ym.calendar
    return string.NamedString(env, CalendarIdIso8601)
}
/// Returns `undefined` for `iso8601`.
export TemporalPlainYearMonthProtoEraGet(env: mut runtime.Env, fp: u64): word.Value {
    _ = RequireTemporalPlainYearMonth(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return word.Undefined
}
/// Returns `undefined` for `iso8601`.
export TemporalPlainYearMonthProtoEraYearGet(env: mut runtime.Env, fp: u64): word.Value {
    _ = RequireTemporalPlainYearMonth(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return word.Undefined
}
/// Returns ISO year.
export TemporalPlainYearMonthProtoYearGet(env: mut runtime.Env, fp: u64): word.Value {
    ym := RequireTemporalPlainYearMonth(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return word.BoxInt32(Trunc[i32](ym.date.year))
}
/// Returns ISO month `1..12`.
export TemporalPlainYearMonthProtoMonthGet(env: mut runtime.Env, fp: u64): word.Value {
    ym := RequireTemporalPlainYearMonth(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return word.BoxInt32(ym.date.month)
}
/// Returns ISO monthCode `"M01".."M12"`.
export TemporalPlainYearMonthProtoMonthCodeGet(env: mut runtime.Env, fp: u64): word.Value {
    ym := RequireTemporalPlainYearMonth(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    var buf: [3]u8 = [0; 3]
    _ = FormatMonthCode(mut buf[..], ym.date.month)
    return string.NewString(env, buf[..])
}
/// Returns `365` or `366`.
export TemporalPlainYearMonthProtoDaysInYearGet(env: mut runtime.Env, fp: u64): word.Value {
    ym := RequireTemporalPlainYearMonth(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return word.BoxInt32(MathematicalDaysInYear(ym.date.year))
}
/// Returns days in this month (`28..31`).
export TemporalPlainYearMonthProtoDaysInMonthGet(env: mut runtime.Env, fp: u64): word.Value {
    ym := RequireTemporalPlainYearMonth(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return word.BoxInt32(ISODaysInMonth(ym.date.year, ym.date.month))
}
/// Returns `12`.
export TemporalPlainYearMonthProtoMonthsInYearGet(env: mut runtime.Env, fp: u64): word.Value {
    _ = RequireTemporalPlainYearMonth(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return word.BoxInt32(12)
}
/// Returns `true` iff `year` is an ISO leap year.
export TemporalPlainYearMonthProtoInLeapYearGet(env: mut runtime.Env, fp: u64): word.Value {
    ym := RequireTemporalPlainYearMonth(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return if MathematicalInLeapYear(ym.date.year) == 1 { word.True } else { word.False }
}

// Temporal 9.3.13 Temporal.PlainYearMonth.prototype.with (sec-temporal.plainyearmonth.prototype.with)
/// `plainYearMonth.with(temporalYearMonthLike, options?)`.
export TemporalPlainYearMonthProtoWith(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, PymCells, PlainYearMonthWithIn)
}

PlainYearMonthWithIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, PymThisSlot, runtime.ThisArg(&*env, fp))
    ym := RequireRootedPlainYearMonth(env, t, PymThisSlot) else { return word.Exc }
    arg := runtime.Arg(&*env, fp, 0)
    if !word.IsObject(arg) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "PlainYearMonth.prototype.with requires an object")
    }
    t.Store(mut *env.vs, PymArgSlot, arg)
    if !RejectObjectWithCalendarOrTimeZone(env, t, PymArgSlot) {
        return word.Exc
    }
    // Alphabetical: month, monthCode, year.
    var month_def := false
    month_raw := ReadOptIntTruncField(env, t, PymArgSlot, "month", 0, mut month_def) else { return word.Exc }
    mc_opt := ReadMonthCodeProp(env, t, PymArgSlot) else { return word.Exc }
    var year_def := false
    year := ReadOptIntTruncField(env, t, PymArgSlot, "year", ym.date.year, mut year_def) else { return word.Exc }

    if !month_def && mc_opt.IsNone() && !year_def {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "PlainYearMonth.prototype.with requires at least one defined property")
    }
    if month_def && month_raw <= 0 {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal 'month' must be > 0")
    }
    var month := Cast[i64](ym.date.month)
    if month_def || mc_opt.IsSome() {
        month_opt: ?i64 = if month_def { some(month_raw) } else { none }
        month = ResolveMonthAndMonthCode(env, month_opt, mc_opt) else { return word.Exc }
    }
    if !GetOptionsObject(env, t, runtime.Arg(&*env, fp, 1), PymOptsSlot) {
        return word.Exc
    }
    overflow := GetTemporalOverflowOption(env, t, PymOptsSlot) else { return word.Exc }
    iso := RegulateISODate(year, month, 1, overflow) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal.PlainYearMonth field out of range")
    }
    return CreateTemporalPlainYearMonth(env, t, iso, ym.calendar, word.Undefined, PymProtoSlot, PymAuxSlot)
}

AddOrSubPlainYearMonthIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps, is_sub: bool): word.Value {
    t.Store(mut *env.vs, PymThisSlot, runtime.ThisArg(&*env, fp))
    ym := RequireRootedPlainYearMonth(env, t, PymThisSlot) else { return word.Exc }
    t.Store(mut *env.vs, PymArgSlot, runtime.Arg(&*env, fp, 0))
    dur := ToTemporalDurationRecordFull(env, t, PymArgSlot) else { return word.Exc }
    if !GetOptionsObject(env, t, runtime.Arg(&*env, fp, 1), PymOptsSlot) {
        return word.Exc
    }
    overflow := GetTemporalOverflowOption(env, t, PymOptsSlot) else { return word.Exc }

    total_ns := DurationToTotalTimeNs(&dur) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "PlainYearMonth duration out of range")
    }
    div_days := total_ns.DivI64(NsPerDay) else {
        return runtime.InternalIn(env)
    }
    bal_days := div_days.ToI64() else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "PlainYearMonth duration out of range")
    }
    var years := dur.years.ToI64() else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "PlainYearMonth duration out of range")
    }
    var months := dur.months.ToI64() else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "PlainYearMonth duration out of range")
    }
    var weeks := dur.weeks.ToI64() else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "PlainYearMonth duration out of range")
    }
    var days := bal_days
    raw_sign := DurationSign(&dur)
    eff_sign := if is_sub { -raw_sign } else { raw_sign }
    if is_sub {
        years = -years
        months = -months
        weeks = -weeks
        days = -days
    }
    inter_day: i32 = if eff_sign < 0 { ISODaysInMonth(ym.date.year, ym.date.month) } else { 1 }
    inter_date := ISODate(year: ym.date.year, month: ym.date.month, day: inter_day)
    if !ISODateWithinLimits(inter_date) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "PlainYearMonth intermediate date out of range")
    }
    next_date := ISODateAddRaw(inter_date, years, months, weeks, days, overflow) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "PlainYearMonth arithmetic out of range")
    }
    if !ISODateWithinLimits(next_date) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "PlainYearMonth arithmetic out of range")
    }
    res := ISODate(year: next_date.year, month: next_date.month, day: 1)
    return CreateTemporalPlainYearMonth(env, t, res, ym.calendar, word.Undefined, PymProtoSlot, PymAuxSlot)
}

PlainYearMonthAddIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return AddOrSubPlainYearMonthIn(env, fp, t, false) }
PlainYearMonthSubIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return AddOrSubPlainYearMonthIn(env, fp, t, true) }

// Temporal 9.3.14 Temporal.PlainYearMonth.prototype.add (sec-temporal.plainyearmonth.prototype.add)
/// `plainYearMonth.add(durationLike, options?)`.
export TemporalPlainYearMonthProtoAdd(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, PymCells, PlainYearMonthAddIn)
}

// Temporal 9.3.15 Temporal.PlainYearMonth.prototype.subtract (sec-temporal.plainyearmonth.prototype.subtract)
/// `plainYearMonth.subtract(durationLike, options?)`.
export TemporalPlainYearMonthProtoSubtract(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, PymCells, PlainYearMonthSubIn)
}

DifferencePlainYearMonthIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps, is_since: bool): word.Value {
    t.Store(mut *env.vs, PymThisSlot, runtime.ThisArg(&*env, fp))
    ym1 := RequireRootedPlainYearMonth(env, t, PymThisSlot) else { return word.Exc }
    t.Store(mut *env.vs, PymArgSlot, runtime.Arg(&*env, fp, 0))
    ym2 := ToTemporalYearMonth(env, t, PymArgSlot, PymOptsSlot, false) else { return word.Exc }
    if !GetOptionsObject(env, t, runtime.Arg(&*env, fp, 1), PymOptsSlot) {
        return word.Exc
    }
    // Alphabetical: largestUnit, roundingIncrement, roundingMode, smallestUnit.
    var largest := GetTemporalUnitOption(env, t, PymOptsSlot, "largestUnit", true, false, true, false) else { return word.Exc }
    if largest == TemporalUnit.Week || largest == TemporalUnit.Day {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "largestUnit cannot be week or day for PlainYearMonth")
    }
    inc := GetRoundingIncrementOption(env, t, PymOptsSlot) else { return word.Exc }
    mode := GetRoundingModeOption(env, t, PymOptsSlot, RoundingMode.Trunc) else { return word.Exc }
    var smallest := GetTemporalUnitOption(env, t, PymOptsSlot, "smallestUnit", true, false, false, false) else { return word.Exc }
    if smallest == TemporalUnit.Week || smallest == TemporalUnit.Day {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "smallestUnit cannot be week or day for PlainYearMonth")
    }
    if smallest == TemporalUnit.Unset {
        smallest = TemporalUnit.Month
    }
    if largest == TemporalUnit.Unset || largest == TemporalUnit.Auto {
        largest = LargerOfTwoTemporalUnits(TemporalUnit.Year, smallest)
    }
    if u8(largest) > u8(smallest) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "smallestUnit cannot be larger than largestUnit")
    }
    eff_mode := if is_since { NegateRoundingMode(mode) } else { mode }
    var dur := RoundYearMonthDifference(ym1.date, ym2.date, largest, smallest, inc, eff_mode) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "PlainYearMonth difference rounding out of range")
    }
    if is_since {
        dur = DurationRecord(
            years: dur.years.Neg() else { return runtime.InternalIn(env) },
            months: dur.months.Neg() else { return runtime.InternalIn(env) },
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
    return CreateTemporalDuration(env, t, &dur, word.Undefined, PymProtoSlot)
}

PlainYearMonthUntilIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return DifferencePlainYearMonthIn(env, fp, t, false) }
PlainYearMonthSinceIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return DifferencePlainYearMonthIn(env, fp, t, true) }

// Temporal 9.3.16 Temporal.PlainYearMonth.prototype.until (sec-temporal.plainyearmonth.prototype.until)
/// `plainYearMonth.until(other, options?)`.
export TemporalPlainYearMonthProtoUntil(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, PymCells, PlainYearMonthUntilIn)
}

// Temporal 9.3.17 Temporal.PlainYearMonth.prototype.since (sec-temporal.plainyearmonth.prototype.since)
/// `plainYearMonth.since(other, options?)`.
export TemporalPlainYearMonthProtoSince(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, PymCells, PlainYearMonthSinceIn)
}

// Temporal 9.3.18 Temporal.PlainYearMonth.prototype.equals (sec-temporal.plainyearmonth.prototype.equals)
/// `plainYearMonth.equals(other)`.
export TemporalPlainYearMonthProtoEquals(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, PymCells, PlainYearMonthEqualsIn)
}

PlainYearMonthEqualsIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, PymThisSlot, runtime.ThisArg(&*env, fp))
    y1 := RequireRootedPlainYearMonth(env, t, PymThisSlot) else { return word.Exc }
    t.Store(mut *env.vs, PymArgSlot, runtime.Arg(&*env, fp, 0))
    y2 := ToTemporalYearMonth(env, t, PymArgSlot, PymOptsSlot, false) else { return word.Exc }
    return if CompareISODate(y1.date, y2.date) == 0 && y1.calendar == y2.calendar { word.True } else { word.False }
}

// Temporal 9.3.19 Temporal.PlainYearMonth.prototype.toString (sec-temporal.plainyearmonth.prototype.tostring)
/// `plainYearMonth.toString(options?)`.
export TemporalPlainYearMonthProtoToString(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, PymCells, PlainYearMonthToStringIn)
}

PlainYearMonthToStringIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, PymThisSlot, runtime.ThisArg(&*env, fp))
    ym := RequireRootedPlainYearMonth(env, t, PymThisSlot) else { return word.Exc }
    if !GetOptionsObject(env, t, runtime.Arg(&*env, fp, 0), PymOptsSlot) {
        return word.Exc
    }
    cal_mode := GetTemporalCalendarNameOption(env, t, PymOptsSlot) else { return word.Exc }
    return FormatPlainYearMonthWord(env, ym.date, cal_mode)
}

// Temporal 9.3.20 Temporal.PlainYearMonth.prototype.toLocaleString (sec-temporal.plainyearmonth.prototype.tolocalestring)
/// `plainYearMonth.toLocaleString()`: falls back to ISO string formatting without `Intl.DateTimeFormat`.
// OCT: no Intl.DateTimeFormat yet; falls back to auto-precision ISO string matching PlainDate.prototype.toLocaleString.
export TemporalPlainYearMonthProtoToLocaleString(env: mut runtime.Env, fp: u64): word.Value {
    ym := RequireTemporalPlainYearMonth(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return FormatPlainYearMonthWord(env, ym.date, TemporalCalendarName.Auto)
}

// Temporal 9.3.21 Temporal.PlainYearMonth.prototype.toJSON (sec-temporal.plainyearmonth.prototype.tojson)
/// `plainYearMonth.toJSON()`.
export TemporalPlainYearMonthProtoToJSON(env: mut runtime.Env, fp: u64): word.Value {
    ym := RequireTemporalPlainYearMonth(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return FormatPlainYearMonthWord(env, ym.date, TemporalCalendarName.Auto)
}

// Temporal 9.3.22 Temporal.PlainYearMonth.prototype.valueOf (sec-temporal.plainyearmonth.prototype.valueof)
/// `plainYearMonth.valueOf()`: always throws `TypeError`.
export TemporalPlainYearMonthProtoValueOf(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Cannot convert Temporal.PlainYearMonth to a primitive value")
}

// Temporal 9.3.23 Temporal.PlainYearMonth.prototype.toPlainDate (sec-temporal.plainyearmonth.prototype.toplaindate)
/// `plainYearMonth.toPlainDate(item)`: combines `this` year/month with `item.day` using `"constrain"`.
export TemporalPlainYearMonthProtoToPlainDate(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, PymCells, PlainYearMonthToPlainDateIn)
}

PlainYearMonthToPlainDateIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, PymThisSlot, runtime.ThisArg(&*env, fp))
    ym := RequireRootedPlainYearMonth(env, t, PymThisSlot) else { return word.Exc }
    arg := runtime.Arg(&*env, fp, 0)
    if !word.IsObject(arg) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "PlainYearMonth.prototype.toPlainDate requires an object")
    }
    t.Store(mut *env.vs, PymArgSlot, arg)
    var day_def := false
    day := ReadOptIntTruncField(env, t, PymArgSlot, "day", 0, mut day_def) else { return word.Exc }
    if !day_def {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Missing required 'day' property")
    }
    if day <= 0 {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal 'day' must be > 0")
    }
    iso := RegulateISODate(ym.date.year, Cast[i64](ym.date.month), day, TemporalOverflow.Constrain) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "PlainYearMonth.toPlainDate out of range")
    }
    return CreateTemporalPlainDate(env, t, iso, ym.calendar, word.Undefined, PymProtoSlot, PymAuxSlot)
}
