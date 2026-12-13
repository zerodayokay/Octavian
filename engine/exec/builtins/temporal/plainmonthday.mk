// Why: Temporal.PlainMonthDay represents a calendar month and day without a year, preserving an ISO reference year.
//
// What: TemporalPlainMonthDayConstructor, TemporalPlainMonthDayFrom, and all Temporal.PlainMonthDay.prototype getters and methods.
//
// How: Constrains and parses month-day inputs in the ISO 8601 calendar and stores the regulated ISODate in a Temporal cell.

import builtins.string
import oct_heap.word
import runtime

const PmdThisSlot: u64 = 0
const PmdProtoSlot: u64 = 1
const PmdAuxSlot: u64 = 2
const PmdArgSlot: u64 = 3
const PmdOptsSlot: u64 = 4
const PmdCells: u64 = 5

RequireRootedPlainMonthDay(env: mut runtime.Env, t: &runtime.Temps, slot: u64): ?(date: ISODate, calendar: TemporalCalendarId) {
    return RequireTemporalPlainMonthDay(env, t.Load(&*env.vs, slot))
}

FormatPlainMonthDayWord(env: mut runtime.Env, d: ISODate, cal_mode: TemporalCalendarName): word.Value {
    var buf: [40]u8 = [0; 40]
    n := FormatPlainMonthDayISO(mut buf, d, cal_mode)
    return string.NewString(env, buf[0..n])
}

// Temporal 10.2.1 Temporal.PlainMonthDay (sec-temporal.plainmonthday)
/// `new Temporal.PlainMonthDay(isoMonth, isoDay, calendar?, referenceISOYear?)`.
export TemporalPlainMonthDayConstructor(env: mut runtime.Env, fp: u64): word.Value {
    if word.IsUndefined(runtime.NewTargetArg(&*env, fp)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Constructor Temporal.PlainMonthDay requires 'new'")
    }
    return runtime.WithTemps(env, fp, 4, PmdCells, PlainMonthDayConstructorIn)
}

PlainMonthDayConstructorIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    m_iv := ToIntegerWithTruncation(env, runtime.Arg(&*env, fp, 0)) else { return word.Exc }
    m := m_iv.ToI64() else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "PlainMonthDay month out of range")
    }
    d_iv := ToIntegerWithTruncation(env, runtime.Arg(&*env, fp, 1)) else { return word.Exc }
    d := d_iv.ToI64() else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "PlainMonthDay day out of range")
    }
    cal_arg := runtime.Arg(&*env, fp, 2)
    var cal := TemporalCalendarId.Iso8601
    if !word.IsUndefined(cal_arg) {
        if !word.IsString(cal_arg) {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Temporal.PlainMonthDay calendar must be a string")
        }
        cal = CanonicalizeCalendarString(env, cal_arg) else { return word.Exc }
    }
    var ref_year: i64 = 1972
    ref_arg := runtime.Arg(&*env, fp, 3)
    if !word.IsUndefined(ref_arg) {
        y_iv := ToIntegerWithTruncation(env, ref_arg) else { return word.Exc }
        ref_year = y_iv.ToI64() else {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "PlainMonthDay referenceISOYear out of range")
        }
    }
    iso := RegulateISODate(ref_year, m, d, TemporalOverflow.Reject) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid Temporal.PlainMonthDay date")
    }
    return CreateTemporalPlainMonthDay(env, t, iso, cal, runtime.NewTargetArg(&*env, fp), PmdProtoSlot, PmdAuxSlot)
}

// Temporal 10.2.2 Temporal.PlainMonthDay.from (sec-temporal.plainmonthday.from)
/// `Temporal.PlainMonthDay.from(item, options?)`.
export TemporalPlainMonthDayFrom(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, PmdCells, PlainMonthDayFromIn)
}

PlainMonthDayFromIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, PmdArgSlot, runtime.Arg(&*env, fp, 0))
    // Coerce the input before inspecting options, including their type.
    t.Store(mut *env.vs, PmdOptsSlot, runtime.Arg(&*env, fp, 1))
    res := ToTemporalMonthDay(env, t, PmdArgSlot, PmdOptsSlot, true) else { return word.Exc }
    return CreateTemporalPlainMonthDay(env, t, res.date, res.calendar, word.Undefined, PmdProtoSlot, PmdAuxSlot)
}

// Temporal 10.3.3..10.3.5 getters
/// Returns `[[Calendar]]` (`"iso8601"`).
export TemporalPlainMonthDayProtoCalendarIdGet(env: mut runtime.Env, fp: u64): word.Value {
    md := RequireTemporalPlainMonthDay(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    _ = md.calendar
    return string.NamedString(env, CalendarIdIso8601)
}
/// Returns ISO monthCode `"M01".."M12"`.
export TemporalPlainMonthDayProtoMonthCodeGet(env: mut runtime.Env, fp: u64): word.Value {
    md := RequireTemporalPlainMonthDay(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    var buf: [3]u8 = [0; 3]
    _ = FormatMonthCode(mut buf, md.date.month)
    return string.NewString(env, &buf)
}
/// Returns ISO day `1..31`.
export TemporalPlainMonthDayProtoDayGet(env: mut runtime.Env, fp: u64): word.Value {
    md := RequireTemporalPlainMonthDay(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return word.BoxInt32(md.date.day)
}

// Temporal 10.3.6 Temporal.PlainMonthDay.prototype.with (sec-temporal.plainmonthday.prototype.with)
/// `plainMonthDay.with(temporalMonthDayLike, options?)`.
export TemporalPlainMonthDayProtoWith(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, PmdCells, PlainMonthDayWithIn)
}

PlainMonthDayWithIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, PmdThisSlot, runtime.ThisArg(&*env, fp))
    pmd := RequireRootedPlainMonthDay(env, t, PmdThisSlot) else { return word.Exc }
    arg := runtime.Arg(&*env, fp, 0)
    if !word.IsObject(arg) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "PlainMonthDay.prototype.with requires an object")
    }
    t.Store(mut *env.vs, PmdArgSlot, arg)
    if !RejectObjectWithCalendarOrTimeZone(env, t, PmdArgSlot) {
        return word.Exc
    }
    // Alphabetical: day, month, monthCode, year.
    var day_def := false
    day := ReadOptIntTruncField(env, t, PmdArgSlot, "day", Cast[i64](pmd.date.day), mut day_def) else { return word.Exc }
    var month_def := false
    month_raw := ReadOptIntTruncField(env, t, PmdArgSlot, "month", 0, mut month_def) else { return word.Exc }
    mc_opt := ReadMonthCodeProp(env, t, PmdArgSlot) else { return word.Exc }
    var year_def := false
    year := ReadOptIntTruncField(env, t, PmdArgSlot, "year", pmd.date.year, mut year_def) else { return word.Exc }

    if !day_def && !month_def && mc_opt.IsNone() && !year_def {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "PlainMonthDay.prototype.with requires at least one defined property")
    }
    if day_def && day <= 0 {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal 'day' must be > 0")
    }
    if month_def && month_raw <= 0 {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal 'month' must be > 0")
    }
    if !GetOptionsObject(env, t, runtime.Arg(&*env, fp, 1), PmdOptsSlot) {
        return word.Exc
    }
    overflow := GetTemporalOverflowOption(env, t, PmdOptsSlot) else { return word.Exc }
    var month := Cast[i64](pmd.date.month)
    if month_def || mc_opt.IsSome() {
        month_opt: ?i64 = if month_def { some(month_raw) } else { none }
        month = ResolveMonthAndMonthCode(env, month_opt, mc_opt) else { return word.Exc }
    }
    reg := RegulateISODate(year, month, day, overflow) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal.PlainMonthDay field out of range")
    }
    res := ISODate(year: 1972, month: reg.month, day: reg.day)
    return CreateTemporalPlainMonthDay(env, t, res, pmd.calendar, word.Undefined, PmdProtoSlot, PmdAuxSlot)
}

// Temporal 10.3.7 Temporal.PlainMonthDay.prototype.equals (sec-temporal.plainmonthday.prototype.equals)
/// `plainMonthDay.equals(other)`.
export TemporalPlainMonthDayProtoEquals(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, PmdCells, PlainMonthDayEqualsIn)
}

PlainMonthDayEqualsIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, PmdThisSlot, runtime.ThisArg(&*env, fp))
    d1 := RequireRootedPlainMonthDay(env, t, PmdThisSlot) else { return word.Exc }
    t.Store(mut *env.vs, PmdArgSlot, runtime.Arg(&*env, fp, 0))
    d2 := ToTemporalMonthDay(env, t, PmdArgSlot, PmdOptsSlot, false) else { return word.Exc }
    return if CompareISODate(d1.date, d2.date) == 0 && d1.calendar == d2.calendar { word.True } else { word.False }
}

// Temporal 10.3.8 Temporal.PlainMonthDay.prototype.toString (sec-temporal.plainmonthday.prototype.tostring)
/// `plainMonthDay.toString(options?)`.
export TemporalPlainMonthDayProtoToString(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, PmdCells, PlainMonthDayToStringIn)
}

PlainMonthDayToStringIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, PmdThisSlot, runtime.ThisArg(&*env, fp))
    pmd := RequireRootedPlainMonthDay(env, t, PmdThisSlot) else { return word.Exc }
    if !GetOptionsObject(env, t, runtime.Arg(&*env, fp, 0), PmdOptsSlot) {
        return word.Exc
    }
    cal_mode := GetTemporalCalendarNameOption(env, t, PmdOptsSlot) else { return word.Exc }
    return FormatPlainMonthDayWord(env, pmd.date, cal_mode)
}

// Temporal 10.3.9 Temporal.PlainMonthDay.prototype.toLocaleString (sec-temporal.plainmonthday.prototype.tolocalestring)
/// `plainMonthDay.toLocaleString()`: falls back to ISO string formatting without `Intl.DateTimeFormat`.
// OCT: no Intl.DateTimeFormat yet; falls back to auto-precision ISO string matching PlainDate.prototype.toLocaleString.
export TemporalPlainMonthDayProtoToLocaleString(env: mut runtime.Env, fp: u64): word.Value {
    pmd := RequireTemporalPlainMonthDay(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return FormatPlainMonthDayWord(env, pmd.date, TemporalCalendarName.Auto)
}

// Temporal 10.3.10 Temporal.PlainMonthDay.prototype.toJSON (sec-temporal.plainmonthday.prototype.tojson)
/// `plainMonthDay.toJSON()`.
export TemporalPlainMonthDayProtoToJSON(env: mut runtime.Env, fp: u64): word.Value {
    pmd := RequireTemporalPlainMonthDay(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return FormatPlainMonthDayWord(env, pmd.date, TemporalCalendarName.Auto)
}

// Temporal 10.3.11 Temporal.PlainMonthDay.prototype.valueOf (sec-temporal.plainmonthday.prototype.valueof)
/// `plainMonthDay.valueOf()`: always throws `TypeError`.
export TemporalPlainMonthDayProtoValueOf(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Cannot convert Temporal.PlainMonthDay to a primitive value")
}

// Temporal 10.3.12 Temporal.PlainMonthDay.prototype.toPlainDate (sec-temporal.plainmonthday.prototype.toplaindate)
/// `plainMonthDay.toPlainDate(item)`: combines `item.year` with `this` month/day using `"constrain"`.
export TemporalPlainMonthDayProtoToPlainDate(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, PmdCells, PlainMonthDayToPlainDateIn)
}

PlainMonthDayToPlainDateIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, PmdThisSlot, runtime.ThisArg(&*env, fp))
    pmd := RequireRootedPlainMonthDay(env, t, PmdThisSlot) else { return word.Exc }
    arg := runtime.Arg(&*env, fp, 0)
    if !word.IsObject(arg) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "PlainMonthDay.prototype.toPlainDate requires an object")
    }
    t.Store(mut *env.vs, PmdArgSlot, arg)
    var year_def := false
    year := ReadOptIntTruncField(env, t, PmdArgSlot, "year", 0, mut year_def) else { return word.Exc }
    if !year_def {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Missing required 'year' property")
    }
    iso := RegulateISODate(year, Cast[i64](pmd.date.month), Cast[i64](pmd.date.day), TemporalOverflow.Constrain) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "PlainMonthDay.toPlainDate out of range")
    }
    return CreateTemporalPlainDate(env, t, iso, pmd.calendar, word.Undefined, PmdProtoSlot, PmdAuxSlot)
}
