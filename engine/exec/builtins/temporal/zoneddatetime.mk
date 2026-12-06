// Why: Temporal.ZonedDateTime combines an exact instant, an IANA or offset time zone, and an ISO calendar.
//
// What: TemporalZonedDateTimeConstructor, TemporalZonedDateTimeFrom, TemporalZonedDateTimeCompare, and all Temporal.ZonedDateTime.prototype getters and methods.
//
// How: Resolves ambiguous and skipped wall-clock times via timezone.mk disambiguation, tracks day lengths across DST transitions, and performs zoned arithmetic in exact I128.

import builtins.bigint
import builtins.string
import oct_base.num
import oct_heap.word
import oct_object.value
import runtime

const ZdtThisSlot: u64 = 0
const ZdtProtoSlot: u64 = 1
const ZdtAuxSlot: u64 = 2
const ZdtBiSlot: u64 = 3
const ZdtArgSlot: u64 = 4
const ZdtArg2Slot: u64 = 5
const ZdtOptsSlot: u64 = 6
const ZdtCells: u64 = 7

RequireRootedZonedDateTime(env: mut runtime.Env, t: &runtime.Temps, slot: u64): ?(epoch_ns: num.I128, tz: TimeZoneInfo, calendar: TemporalCalendarId) {
    return RequireTemporalZonedDateTime(env, t.Load(&*env.vs, slot))
}

ZonedDateTimeLocalDT(env: mut runtime.Env, epoch_ns: num.I128, tz: &TimeZoneInfo): ?ISODateTime {
    off_ns := GetTimeZoneOffsetNanoseconds(tz, epoch_ns) else {
        _ = runtime.InternalIn(env)
        return none
    }
    dt := GetISODateTimeFor(epoch_ns, off_ns) else {
        _ = runtime.InternalIn(env)
        return none
    }
    return some(dt)
}

FormatZonedDateTimeWord(
    env: mut runtime.Env,
    epoch_ns: num.I128,
    tz: &TimeZoneInfo,
    precision: FractionalPrecision,
    offset_display: ZonedOffsetDisplay,
    tz_display: ZonedTimeZoneNameDisplay,
    cal_mode: TemporalCalendarName,
): word.Value {
    var buf: [160]u8 = [0; 160]
    n := FormatZonedDateTimeISO(mut buf[..], epoch_ns, tz, precision, offset_display, tz_display, cal_mode) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "ZonedDateTime outside formattable range")
    }
    return string.NewString(env, buf[0..n])
}

// Temporal 6.2.1 Temporal.ZonedDateTime (sec-temporal.zoneddatetime)
/// `new Temporal.ZonedDateTime(epochNanoseconds, timeZone, calendar?)`.
export TemporalZonedDateTimeConstructor(env: mut runtime.Env, fp: u64): word.Value {
    if word.IsUndefined(runtime.NewTargetArg(&*env, fp)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Constructor Temporal.ZonedDateTime requires 'new'")
    }
    return runtime.WithTemps(env, fp, 3, ZdtCells, ZonedDateTimeConstructorIn)
}

ZonedDateTimeConstructorIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    bi := bigint.ToBigInt(env, runtime.Arg(&*env, fp, 0))
    if word.IsSentinel(bi) {
        return bi
    }
    ns := BigIntWordToI128(&*env, bi) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "ZonedDateTime epochNanoseconds out of range")
    }
    if !IsValidEpochNanoseconds(ns) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "ZonedDateTime epochNanoseconds out of range")
    }
    tz_arg := runtime.Arg(&*env, fp, 1)
    tz := ParseTimeZoneIdentifierArg(env, tz_arg) else { return word.Exc }

    cal_arg := runtime.Arg(&*env, fp, 2)
    var cal := TemporalCalendarId.Iso8601
    if !word.IsUndefined(cal_arg) {
        if !word.IsString(cal_arg) {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Temporal.ZonedDateTime calendar must be a string")
        }
        cal = CanonicalizeCalendarString(env, cal_arg) else { return word.Exc }
    }
    return CreateTemporalZonedDateTime(env, t, ns, &tz, cal, runtime.NewTargetArg(&*env, fp), ZdtProtoSlot, ZdtAuxSlot, ZdtBiSlot)
}

// Temporal 6.2.2 Temporal.ZonedDateTime.from (sec-temporal.zoneddatetime.from)
/// `Temporal.ZonedDateTime.from(item, options?)`.
export TemporalZonedDateTimeFrom(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, ZdtCells, ZonedDateTimeFromIn)
}

ZonedDateTimeFromIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, ZdtArgSlot, runtime.Arg(&*env, fp, 0))
    if !GetOptionsObject(env, t, runtime.Arg(&*env, fp, 1), ZdtOptsSlot) {
        return word.Exc
    }
    res := ToTemporalZonedDateTime(env, t, ZdtArgSlot, ZdtOptsSlot, true) else { return word.Exc }
    return CreateTemporalZonedDateTime(env, t, res.epoch_ns, &res.tz, res.calendar, word.Undefined, ZdtProtoSlot, ZdtAuxSlot, ZdtBiSlot)
}

// Temporal 6.2.3 Temporal.ZonedDateTime.compare (sec-temporal.zoneddatetime.compare)
/// `Temporal.ZonedDateTime.compare(one, two)`: returns `-1`, `0`, or `1`.
export TemporalZonedDateTimeCompare(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, ZdtCells, ZonedDateTimeCompareIn)
}

ZonedDateTimeCompareIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, ZdtArgSlot, runtime.Arg(&*env, fp, 0))
    t.Store(mut *env.vs, ZdtArg2Slot, runtime.Arg(&*env, fp, 1))
    z1 := ToTemporalZonedDateTime(env, t, ZdtArgSlot, ZdtOptsSlot, false) else { return word.Exc }
    z2 := ToTemporalZonedDateTime(env, t, ZdtArg2Slot, ZdtOptsSlot, false) else { return word.Exc }
    return word.BoxInt32(Cast[i32](z1.epoch_ns.Cmp(z2.epoch_ns)))
}

// Temporal 6.3.3..6.3.30 getters
/// Returns `[[Calendar]]` (`"iso8601"`).
export TemporalZonedDateTimeProtoCalendarIdGet(env: mut runtime.Env, fp: u64): word.Value {
    z := RequireTemporalZonedDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    _ = z.calendar
    return string.NamedString(env, CalendarIdIso8601)
}
/// Returns canonical `[[TimeZone]]` identifier string.
export TemporalZonedDateTimeProtoTimeZoneIdGet(env: mut runtime.Env, fp: u64): word.Value {
    z := RequireTemporalZonedDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return TimeZoneStringWord(env, &z.tz)
}
/// Returns `undefined` for `iso8601`.
export TemporalZonedDateTimeProtoEraGet(env: mut runtime.Env, fp: u64): word.Value {
    _ = RequireTemporalZonedDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return word.Undefined
}
/// Returns `undefined` for `iso8601`.
export TemporalZonedDateTimeProtoEraYearGet(env: mut runtime.Env, fp: u64): word.Value {
    _ = RequireTemporalZonedDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return word.Undefined
}
/// Returns local ISO year.
export TemporalZonedDateTimeProtoYearGet(env: mut runtime.Env, fp: u64): word.Value {
    z := RequireTemporalZonedDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    dt := ZonedDateTimeLocalDT(env, z.epoch_ns, &z.tz) else { return word.Exc }
    return word.BoxInt32(Trunc[i32](dt.date.year))
}
/// Returns local ISO month `1..12`.
export TemporalZonedDateTimeProtoMonthGet(env: mut runtime.Env, fp: u64): word.Value {
    z := RequireTemporalZonedDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    dt := ZonedDateTimeLocalDT(env, z.epoch_ns, &z.tz) else { return word.Exc }
    return word.BoxInt32(dt.date.month)
}
/// Returns local ISO monthCode `"M01".."M12"`.
export TemporalZonedDateTimeProtoMonthCodeGet(env: mut runtime.Env, fp: u64): word.Value {
    z := RequireTemporalZonedDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    dt := ZonedDateTimeLocalDT(env, z.epoch_ns, &z.tz) else { return word.Exc }
    var buf: [3]u8 = [0; 3]
    _ = FormatMonthCode(mut buf[..], dt.date.month)
    return string.NewString(env, buf[..])
}
/// Returns local ISO day `1..31`.
export TemporalZonedDateTimeProtoDayGet(env: mut runtime.Env, fp: u64): word.Value {
    z := RequireTemporalZonedDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    dt := ZonedDateTimeLocalDT(env, z.epoch_ns, &z.tz) else { return word.Exc }
    return word.BoxInt32(dt.date.day)
}
/// Returns local hour `0..23`.
export TemporalZonedDateTimeProtoHourGet(env: mut runtime.Env, fp: u64): word.Value {
    z := RequireTemporalZonedDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    dt := ZonedDateTimeLocalDT(env, z.epoch_ns, &z.tz) else { return word.Exc }
    return word.BoxInt32(dt.time.hour)
}
/// Returns local minute `0..59`.
export TemporalZonedDateTimeProtoMinuteGet(env: mut runtime.Env, fp: u64): word.Value {
    z := RequireTemporalZonedDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    dt := ZonedDateTimeLocalDT(env, z.epoch_ns, &z.tz) else { return word.Exc }
    return word.BoxInt32(dt.time.minute)
}
/// Returns local second `0..59`.
export TemporalZonedDateTimeProtoSecondGet(env: mut runtime.Env, fp: u64): word.Value {
    z := RequireTemporalZonedDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    dt := ZonedDateTimeLocalDT(env, z.epoch_ns, &z.tz) else { return word.Exc }
    return word.BoxInt32(dt.time.second)
}
/// Returns local millisecond `0..999`.
export TemporalZonedDateTimeProtoMillisecondGet(env: mut runtime.Env, fp: u64): word.Value {
    z := RequireTemporalZonedDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    dt := ZonedDateTimeLocalDT(env, z.epoch_ns, &z.tz) else { return word.Exc }
    return word.BoxInt32(dt.time.millisecond)
}
/// Returns local microsecond `0..999`.
export TemporalZonedDateTimeProtoMicrosecondGet(env: mut runtime.Env, fp: u64): word.Value {
    z := RequireTemporalZonedDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    dt := ZonedDateTimeLocalDT(env, z.epoch_ns, &z.tz) else { return word.Exc }
    return word.BoxInt32(dt.time.microsecond)
}
/// Returns local nanosecond `0..999`.
export TemporalZonedDateTimeProtoNanosecondGet(env: mut runtime.Env, fp: u64): word.Value {
    z := RequireTemporalZonedDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    dt := ZonedDateTimeLocalDT(env, z.epoch_ns, &z.tz) else { return word.Exc }
    return word.BoxInt32(dt.time.nanosecond)
}
/// Returns `floor(epochNanoseconds / 10^6)` as JS Number.
export TemporalZonedDateTimeProtoEpochMillisecondsGet(env: mut runtime.Env, fp: u64): word.Value {
    z := RequireTemporalZonedDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    ms128 := z.epoch_ns.DivFloorI64(NsPerMs) else { return runtime.InternalIn(env) }
    ms := ms128.ToI64() else { return runtime.InternalIn(env) }
    return MsI64ToNumberWord(ms)
}
/// Returns `[[EpochNanoseconds]]` BigInt.
export TemporalZonedDateTimeProtoEpochNanosecondsGet(env: mut runtime.Env, fp: u64): word.Value {
    z := RequireTemporalZonedDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return I128ToBigIntWord(env, z.epoch_ns)
}
/// Returns local ISO day of week `1..7`.
export TemporalZonedDateTimeProtoDayOfWeekGet(env: mut runtime.Env, fp: u64): word.Value {
    z := RequireTemporalZonedDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    dt := ZonedDateTimeLocalDT(env, z.epoch_ns, &z.tz) else { return word.Exc }
    return word.BoxInt32(ISODayOfWeek(dt.date))
}
/// Returns local ISO day of year `1..366`.
export TemporalZonedDateTimeProtoDayOfYearGet(env: mut runtime.Env, fp: u64): word.Value {
    z := RequireTemporalZonedDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    dt := ZonedDateTimeLocalDT(env, z.epoch_ns, &z.tz) else { return word.Exc }
    return word.BoxInt32(ISODayOfYear(dt.date))
}
/// Returns local ISO week of year `1..53`.
export TemporalZonedDateTimeProtoWeekOfYearGet(env: mut runtime.Env, fp: u64): word.Value {
    z := RequireTemporalZonedDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    dt := ZonedDateTimeLocalDT(env, z.epoch_ns, &z.tz) else { return word.Exc }
    return word.BoxInt32(ISOWeekOfYear(dt.date).week)
}
/// Returns local ISO week-numbering year.
export TemporalZonedDateTimeProtoYearOfWeekGet(env: mut runtime.Env, fp: u64): word.Value {
    z := RequireTemporalZonedDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    dt := ZonedDateTimeLocalDT(env, z.epoch_ns, &z.tz) else { return word.Exc }
    return word.BoxInt32(Trunc[i32](ISOWeekOfYear(dt.date).year))
}
/// Returns exact length of the current local day in hours (exact rational to `f64`).
export TemporalZonedDateTimeProtoHoursInDayGet(env: mut runtime.Env, fp: u64): word.Value {
    this_w := runtime.ThisArg(&*env, fp)
    z := RequireTemporalZonedDateTime(env, this_w) else { return word.Exc }
    dt := ZonedDateTimeLocalDT(env, z.epoch_ns, &z.tz) else { return word.Exc }
    today_ns := GetStartOfDay(&z.tz, dt.date) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Start of day out of range")
    }
    tomorrow_date := BalanceISODate(dt.date.year, Cast[i64](dt.date.month), Cast[i64](dt.date.day) + 1)
    tomorrow_ns := GetStartOfDay(&z.tz, tomorrow_date) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Next day boundary out of range")
    }
    diff := tomorrow_ns.Sub(today_ns) else { return runtime.InternalIn(env) }
    return value.FromNumber(RationalI128ToF64(diff, num.I128.FromI64(NsPerHour)))
}
/// Returns `7`.
export TemporalZonedDateTimeProtoDaysInWeekGet(env: mut runtime.Env, fp: u64): word.Value {
    _ = RequireTemporalZonedDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return word.BoxInt32(7)
}
/// Returns days in local month `28..31`.
export TemporalZonedDateTimeProtoDaysInMonthGet(env: mut runtime.Env, fp: u64): word.Value {
    z := RequireTemporalZonedDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    dt := ZonedDateTimeLocalDT(env, z.epoch_ns, &z.tz) else { return word.Exc }
    return word.BoxInt32(ISODaysInMonth(dt.date.year, dt.date.month))
}
/// Returns `365` or `366`.
export TemporalZonedDateTimeProtoDaysInYearGet(env: mut runtime.Env, fp: u64): word.Value {
    z := RequireTemporalZonedDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    dt := ZonedDateTimeLocalDT(env, z.epoch_ns, &z.tz) else { return word.Exc }
    return word.BoxInt32(MathematicalDaysInYear(dt.date.year))
}
/// Returns `12`.
export TemporalZonedDateTimeProtoMonthsInYearGet(env: mut runtime.Env, fp: u64): word.Value {
    _ = RequireTemporalZonedDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return word.BoxInt32(12)
}
/// Returns `true` iff local year is an ISO leap year.
export TemporalZonedDateTimeProtoInLeapYearGet(env: mut runtime.Env, fp: u64): word.Value {
    z := RequireTemporalZonedDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    dt := ZonedDateTimeLocalDT(env, z.epoch_ns, &z.tz) else { return word.Exc }
    return if MathematicalInLeapYear(dt.date.year) == 1 { word.True } else { word.False }
}
/// Returns exact UTC offset in nanoseconds at this instant (`I128ToNumberWord`).
export TemporalZonedDateTimeProtoOffsetNanosecondsGet(env: mut runtime.Env, fp: u64): word.Value {
    z := RequireTemporalZonedDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    off_ns := GetTimeZoneOffsetNanoseconds(&z.tz, z.epoch_ns) else { return runtime.InternalIn(env) }
    return I128ToNumberWord(num.I128.FromI64(off_ns))
}
/// Returns formatted UTC offset string `[+-]HH:MM(:SS...)` at this instant.
export TemporalZonedDateTimeProtoOffsetGet(env: mut runtime.Env, fp: u64): word.Value {
    z := RequireTemporalZonedDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    off_ns := GetTimeZoneOffsetNanoseconds(&z.tz, z.epoch_ns) else { return runtime.InternalIn(env) }
    var buf: [24]u8 = [0; 24]
    n := FormatUTCOffsetNanoseconds(mut buf[..], off_ns)
    return string.NewString(env, buf[0..n])
}

// Temporal 6.3.31 Temporal.ZonedDateTime.prototype.with (sec-temporal.zoneddatetime.prototype.with)
/// `zonedDateTime.with(zonedDateTimeLike, options?)`.
export TemporalZonedDateTimeProtoWith(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, ZdtCells, ZonedDateTimeWithIn)
}

ZonedDateTimeWithIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, ZdtThisSlot, runtime.ThisArg(&*env, fp))
    z := RequireRootedZonedDateTime(env, t, ZdtThisSlot) else { return word.Exc }
    arg := runtime.Arg(&*env, fp, 0)
    if !word.IsObject(arg) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "ZonedDateTime.prototype.with requires an object")
    }
    t.Store(mut *env.vs, ZdtArgSlot, arg)
    if !RejectObjectWithCalendarOrTimeZone(env, t, ZdtArgSlot) {
        return word.Exc
    }
    cur_off := GetTimeZoneOffsetNanoseconds(&z.tz, z.epoch_ns) else {
        return runtime.InternalIn(env)
    }
    cur_dt := GetISODateTimeFor(z.epoch_ns, cur_off) else {
        return runtime.InternalIn(env)
    }

    // Alphabetical: day, hour, microsecond, millisecond, minute, month, monthCode, nanosecond, offset, second, year.
    var day_def := false
    day := ReadOptIntTruncField(env, t, ZdtArgSlot, "day", Cast[i64](cur_dt.date.day), mut day_def) else { return word.Exc }
    var time_def := false
    hour := ReadOptIntTruncField(env, t, ZdtArgSlot, "hour", Cast[i64](cur_dt.time.hour), mut time_def) else { return word.Exc }
    us := ReadOptIntTruncField(env, t, ZdtArgSlot, "microsecond", Cast[i64](cur_dt.time.microsecond), mut time_def) else { return word.Exc }
    ms := ReadOptIntTruncField(env, t, ZdtArgSlot, "millisecond", Cast[i64](cur_dt.time.millisecond), mut time_def) else { return word.Exc }
    minute := ReadOptIntTruncField(env, t, ZdtArgSlot, "minute", Cast[i64](cur_dt.time.minute), mut time_def) else { return word.Exc }
    var month_def := false
    month_raw := ReadOptIntTruncField(env, t, ZdtArgSlot, "month", 0, mut month_def) else { return word.Exc }
    mc_opt := ReadMonthCodeProp(env, t, ZdtArgSlot) else { return word.Exc }
    ns := ReadOptIntTruncField(env, t, ZdtArgSlot, "nanosecond", Cast[i64](cur_dt.time.nanosecond), mut time_def) else { return word.Exc }
    off_raw := GetOptionProperty(env, t, ZdtArgSlot, "offset")
    if word.IsSentinel(off_raw) {
        return word.Exc
    }
    var off_def := false
    var off_ns := cur_off
    var match_beh := OffsetMatchBehavior.Exact
    if !word.IsUndefined(off_raw) {
        off_def = true
        parsed_off := ToOffsetString(env, off_raw) else { return word.Exc }
        off_ns = parsed_off.ns
        if !parsed_off.subminute {
            match_beh = OffsetMatchBehavior.Minutes
        }
    }
    second := ReadOptIntTruncField(env, t, ZdtArgSlot, "second", Cast[i64](cur_dt.time.second), mut time_def) else { return word.Exc }
    var year_def := false
    year := ReadOptIntTruncField(env, t, ZdtArgSlot, "year", cur_dt.date.year, mut year_def) else { return word.Exc }

    if !day_def && !time_def && !month_def && mc_opt.IsNone() && !off_def && !year_def {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "ZonedDateTime.prototype.with requires at least one defined property")
    }
    if day_def && day <= 0 {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal 'day' must be > 0")
    }
    if month_def && month_raw <= 0 {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal 'month' must be > 0")
    }
    var month := Cast[i64](cur_dt.date.month)
    if month_def || mc_opt.IsSome() {
        month_opt: ?i64 = if month_def { some(month_raw) } else { none }
        month = ResolveMonthAndMonthCode(env, month_opt, mc_opt) else { return word.Exc }
    }
    if !GetOptionsObject(env, t, runtime.Arg(&*env, fp, 1), ZdtOptsSlot) {
        return word.Exc
    }
    disambig := GetTemporalDisambiguationOption(env, t, ZdtOptsSlot) else { return word.Exc }
    off_opt := GetTemporalOffsetOption(env, t, ZdtOptsSlot, TemporalOffsetOption.Prefer) else { return word.Exc }
    overflow := GetTemporalOverflowOption(env, t, ZdtOptsSlot) else { return word.Exc }

    iso_d := RegulateISODate(year, month, day, overflow) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal.ZonedDateTime date field out of range")
    }
    iso_t := RegulateTime(hour, minute, second, ms, us, ns, overflow) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal.ZonedDateTime time field out of range")
    }
    next_dt := ISODateTime(date: iso_d, time: iso_t)
    next_ns := InterpretISODateTimeOffset(next_dt, OffsetBehavior.Option, off_ns, match_beh, &z.tz, disambig, off_opt) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal.ZonedDateTime offset, disambiguation, or epoch nanoseconds invalid")
    }
    return CreateTemporalZonedDateTime(env, t, next_ns, &z.tz, z.calendar, word.Undefined, ZdtProtoSlot, ZdtAuxSlot, ZdtBiSlot)
}

// Temporal 6.3.32 Temporal.ZonedDateTime.prototype.withPlainTime (sec-temporal.zoneddatetime.prototype.withplaintime)
/// `zonedDateTime.withPlainTime(plainTimeLike?)`.
export TemporalZonedDateTimeProtoWithPlainTime(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, ZdtCells, ZonedDateTimeWithPlainTimeIn)
}

ZonedDateTimeWithPlainTimeIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, ZdtThisSlot, runtime.ThisArg(&*env, fp))
    z := RequireRootedZonedDateTime(env, t, ZdtThisSlot) else { return word.Exc }
    dt := ZonedDateTimeLocalDT(env, z.epoch_ns, &z.tz) else { return word.Exc }
    arg := runtime.Arg(&*env, fp, 0)
    if word.IsUndefined(arg) {
        ns := GetStartOfDay(&z.tz, dt.date) else {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "ZonedDateTime startOfDay out of range")
        }
        return CreateTemporalZonedDateTime(env, t, ns, &z.tz, z.calendar, word.Undefined, ZdtProtoSlot, ZdtAuxSlot, ZdtBiSlot)
    }
    t.Store(mut *env.vs, ZdtArgSlot, arg)
    tr := ToTemporalTime(env, t, ZdtArgSlot, ZdtOptsSlot, false) else { return word.Exc }
    ns := GetEpochNanosecondsFor(&z.tz, ISODateTime(date: dt.date, time: tr), TemporalDisambiguation.Compatible) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "ZonedDateTime out of range")
    }
    return CreateTemporalZonedDateTime(env, t, ns, &z.tz, z.calendar, word.Undefined, ZdtProtoSlot, ZdtAuxSlot, ZdtBiSlot)
}

// Temporal 6.3.33 Temporal.ZonedDateTime.prototype.withTimeZone (sec-temporal.zoneddatetime.prototype.withtimezone)
/// `zonedDateTime.withTimeZone(timeZoneLike)`.
export TemporalZonedDateTimeProtoWithTimeZone(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, ZdtCells, ZonedDateTimeWithTimeZoneIn)
}

ZonedDateTimeWithTimeZoneIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, ZdtThisSlot, runtime.ThisArg(&*env, fp))
    z := RequireRootedZonedDateTime(env, t, ZdtThisSlot) else { return word.Exc }
    tz := ToTemporalTimeZoneIdentifier(env, runtime.Arg(&*env, fp, 0)) else { return word.Exc }
    return CreateTemporalZonedDateTime(env, t, z.epoch_ns, &tz, z.calendar, word.Undefined, ZdtProtoSlot, ZdtAuxSlot, ZdtBiSlot)
}

// Temporal 6.3.34 Temporal.ZonedDateTime.prototype.withCalendar (sec-temporal.zoneddatetime.prototype.withcalendar)
/// `zonedDateTime.withCalendar(calendarLike)`.
export TemporalZonedDateTimeProtoWithCalendar(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, ZdtCells, ZonedDateTimeWithCalendarIn)
}

ZonedDateTimeWithCalendarIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, ZdtThisSlot, runtime.ThisArg(&*env, fp))
    z := RequireRootedZonedDateTime(env, t, ZdtThisSlot) else { return word.Exc }
    cal := ToTemporalCalendarIdentifier(env, runtime.Arg(&*env, fp, 0)) else { return word.Exc }
    return CreateTemporalZonedDateTime(env, t, z.epoch_ns, &z.tz, cal, word.Undefined, ZdtProtoSlot, ZdtAuxSlot, ZdtBiSlot)
}

AddOrSubZonedDateTimeIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps, is_sub: bool): word.Value {
    t.Store(mut *env.vs, ZdtThisSlot, runtime.ThisArg(&*env, fp))
    z := RequireRootedZonedDateTime(env, t, ZdtThisSlot) else { return word.Exc }
    t.Store(mut *env.vs, ZdtArgSlot, runtime.Arg(&*env, fp, 0))
    dur := ToTemporalDurationRecordFull(env, t, ZdtArgSlot) else { return word.Exc }
    if !GetOptionsObject(env, t, runtime.Arg(&*env, fp, 1), ZdtOptsSlot) {
        return word.Exc
    }
    overflow := GetTemporalOverflowOption(env, t, ZdtOptsSlot) else { return word.Exc }
    next_ns := AddZonedDateTime(z.epoch_ns, &z.tz, &dur, overflow, is_sub) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "ZonedDateTime arithmetic out of range")
    }
    return CreateTemporalZonedDateTime(env, t, next_ns, &z.tz, z.calendar, word.Undefined, ZdtProtoSlot, ZdtAuxSlot, ZdtBiSlot)
}

ZonedDateTimeAddIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return AddOrSubZonedDateTimeIn(env, fp, t, false) }
ZonedDateTimeSubIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return AddOrSubZonedDateTimeIn(env, fp, t, true) }

// Temporal 6.3.35 Temporal.ZonedDateTime.prototype.add (sec-temporal.zoneddatetime.prototype.add)
/// `zonedDateTime.add(durationLike, options?)`.
export TemporalZonedDateTimeProtoAdd(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, ZdtCells, ZonedDateTimeAddIn)
}

// Temporal 6.3.36 Temporal.ZonedDateTime.prototype.subtract (sec-temporal.zoneddatetime.prototype.subtract)
/// `zonedDateTime.subtract(durationLike, options?)`.
export TemporalZonedDateTimeProtoSubtract(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, ZdtCells, ZonedDateTimeSubIn)
}

DifferenceZonedDateTimeIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps, is_since: bool): word.Value {
    t.Store(mut *env.vs, ZdtThisSlot, runtime.ThisArg(&*env, fp))
    z1 := RequireRootedZonedDateTime(env, t, ZdtThisSlot) else { return word.Exc }
    t.Store(mut *env.vs, ZdtArgSlot, runtime.Arg(&*env, fp, 0))
    z2 := ToTemporalZonedDateTime(env, t, ZdtArgSlot, ZdtOptsSlot, false) else { return word.Exc }
    if !GetOptionsObject(env, t, runtime.Arg(&*env, fp, 1), ZdtOptsSlot) {
        return word.Exc
    }
    // Alphabetical: largestUnit, roundingIncrement, roundingMode, smallestUnit.
    var largest := GetTemporalUnitOption(env, t, ZdtOptsSlot, "largestUnit", true, true, true, false) else { return word.Exc }
    inc := GetRoundingIncrementOption(env, t, ZdtOptsSlot) else { return word.Exc }
    mode := GetRoundingModeOption(env, t, ZdtOptsSlot, RoundingMode.Trunc) else { return word.Exc }
    var smallest := GetTemporalUnitOption(env, t, ZdtOptsSlot, "smallestUnit", true, true, false, false) else { return word.Exc }
    if smallest == TemporalUnit.Unset {
        smallest = TemporalUnit.Nanosecond
    }
    if largest == TemporalUnit.Unset || largest == TemporalUnit.Auto {
        largest = LargerOfTwoTemporalUnits(TemporalUnit.Hour, smallest)
    }
    if u8(largest) > u8(smallest) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "smallestUnit cannot be larger than largestUnit")
    }
    if IsTimeUnit(smallest) {
        if !ValidateTemporalRoundingIncrement(env, inc, TimeUnitDividend(smallest), false) {
            return word.Exc
        }
    }
    if !IsTimeUnit(largest) && !TimeZoneEquals(&z1.tz, &z2.tz) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Cannot compute calendar/day difference between ZonedDateTimes with different time zones")
    }
    raw := DifferenceZonedDateTimeRaw(z1.epoch_ns, z2.epoch_ns, &z1.tz, largest) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "ZonedDateTime difference overflow")
    }
    bal_unit := if IsTimeUnit(largest) { largest } else { TemporalUnit.Hour }
    var dur := ZonedDiffToDuration(&raw, bal_unit) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "ZonedDateTime difference balance overflow")
    }
    if smallest != TemporalUnit.Nanosecond || inc != 1 {
        eff_mode := if is_since { NegateRoundingMode(mode) } else { mode }
        dur = RoundZonedRelativeDuration(&dur, z1.epoch_ns, &z1.tz, largest, smallest, inc, eff_mode) else {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "ZonedDateTime difference rounding out of range")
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
    return CreateTemporalDuration(env, t, &dur, word.Undefined, ZdtProtoSlot)
}

ZonedDateTimeUntilIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return DifferenceZonedDateTimeIn(env, fp, t, false) }
ZonedDateTimeSinceIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return DifferenceZonedDateTimeIn(env, fp, t, true) }

// Temporal 6.3.37 Temporal.ZonedDateTime.prototype.until (sec-temporal.zoneddatetime.prototype.until)
/// `zonedDateTime.until(other, options?)`.
export TemporalZonedDateTimeProtoUntil(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, ZdtCells, ZonedDateTimeUntilIn)
}

// Temporal 6.3.38 Temporal.ZonedDateTime.prototype.since (sec-temporal.zoneddatetime.prototype.since)
/// `zonedDateTime.since(other, options?)`.
export TemporalZonedDateTimeProtoSince(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, ZdtCells, ZonedDateTimeSinceIn)
}

// Temporal 6.3.39 Temporal.ZonedDateTime.prototype.round (sec-temporal.zoneddatetime.prototype.round)
/// `zonedDateTime.round(roundTo)`.
export TemporalZonedDateTimeProtoRound(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, ZdtCells, ZonedDateTimeRoundIn)
}

ZonedDateTimeRoundIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, ZdtThisSlot, runtime.ThisArg(&*env, fp))
    z := RequireRootedZonedDateTime(env, t, ZdtThisSlot) else { return word.Exc }
    arg := runtime.Arg(&*env, fp, 0)
    if word.IsUndefined(arg) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "ZonedDateTime.prototype.round requires an argument")
    }
    t.Store(mut *env.vs, ZdtArgSlot, arg)
    var inc: u64 = 1
    var mode := RoundingMode.HalfExpand
    var smallest := TemporalUnit.Unset
    if word.IsString(arg) {
        b := StringWordBytes(env, arg) else { return runtime.InternalIn(env) }
        u := ParseTemporalUnit(b) else {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid Temporal unit")
        }
        if u != TemporalUnit.Day && !IsTimeUnit(u) {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Unit is not valid for ZonedDateTime.prototype.round")
        }
        smallest = u
    } else {
        if !GetOptionsObject(env, t, t.Load(&*env.vs, ZdtArgSlot), ZdtOptsSlot) {
            return word.Exc
        }
        // Alphabetical: roundingIncrement, roundingMode, smallestUnit.
        inc = GetRoundingIncrementOption(env, t, ZdtOptsSlot) else { return word.Exc }
        mode = GetRoundingModeOption(env, t, ZdtOptsSlot, RoundingMode.HalfExpand) else { return word.Exc }
        smallest = GetTemporalUnitOption(env, t, ZdtOptsSlot, "smallestUnit", true, true, false, true) else { return word.Exc }
        if smallest != TemporalUnit.Day && !IsTimeUnit(smallest) {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Unit is not valid for ZonedDateTime.prototype.round")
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
    off_ns := GetTimeZoneOffsetNanoseconds(&z.tz, z.epoch_ns) else {
        return runtime.InternalIn(env)
    }
    iso_dt := GetISODateTimeFor(z.epoch_ns, off_ns) else {
        return runtime.InternalIn(env)
    }
    var rounded_ns := num.I128Zero
    if smallest == TemporalUnit.Day {
        start_ns := GetStartOfDay(&z.tz, iso_dt.date) else {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "ZonedDateTime day start out of range")
        }
        end_date := BalanceISODate(iso_dt.date.year, Cast[i64](iso_dt.date.month), Cast[i64](iso_dt.date.day) + 1)
        end_ns := GetStartOfDay(&z.tz, end_date) else {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "ZonedDateTime day end out of range")
        }
        day_len := end_ns.Sub(start_ns) else {
            return runtime.InternalIn(env)
        }
        progress := z.epoch_ns.Sub(start_ns) else {
            return runtime.InternalIn(env)
        }
        rounded_off := RoundNumberToIncrementAsIfPositive(progress, day_len, mode) else {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "ZonedDateTime rounding overflow")
        }
        rounded_ns = if rounded_off.IsZero() { start_ns } else { end_ns }
    } else {
        rounded_dt := RoundISODateTimeRecord(iso_dt, inc, smallest, mode) else {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "ZonedDateTime rounding overflow")
        }
        rounded_ns = InterpretISODateTimeOffset(rounded_dt, OffsetBehavior.Option, off_ns, OffsetMatchBehavior.Exact, &z.tz, TemporalDisambiguation.Compatible, TemporalOffsetOption.Prefer) else {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "ZonedDateTime rounding out of range")
        }
    }
    return CreateTemporalZonedDateTime(env, t, rounded_ns, &z.tz, z.calendar, word.Undefined, ZdtProtoSlot, ZdtAuxSlot, ZdtBiSlot)
}

// Temporal 6.3.40 Temporal.ZonedDateTime.prototype.equals (sec-temporal.zoneddatetime.prototype.equals)
/// `zonedDateTime.equals(other)`.
export TemporalZonedDateTimeProtoEquals(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, ZdtCells, ZonedDateTimeEqualsIn)
}

ZonedDateTimeEqualsIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, ZdtThisSlot, runtime.ThisArg(&*env, fp))
    z1 := RequireRootedZonedDateTime(env, t, ZdtThisSlot) else { return word.Exc }
    t.Store(mut *env.vs, ZdtArgSlot, runtime.Arg(&*env, fp, 0))
    z2 := ToTemporalZonedDateTime(env, t, ZdtArgSlot, ZdtOptsSlot, false) else { return word.Exc }
    eq := z1.epoch_ns.Eq(&z2.epoch_ns) && TimeZoneEquals(&z1.tz, &z2.tz) && z1.calendar == z2.calendar
    return if eq { word.True } else { word.False }
}

// Temporal 6.3.41 Temporal.ZonedDateTime.prototype.toString (sec-temporal.zoneddatetime.prototype.tostring)
/// `zonedDateTime.toString(options?)`.
export TemporalZonedDateTimeProtoToString(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, ZdtCells, ZonedDateTimeToStringIn)
}

ZonedDateTimeToStringIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, ZdtThisSlot, runtime.ThisArg(&*env, fp))
    z := RequireRootedZonedDateTime(env, t, ZdtThisSlot) else { return word.Exc }
    if !GetOptionsObject(env, t, runtime.Arg(&*env, fp, 0), ZdtOptsSlot) {
        return word.Exc
    }
    // Alphabetical: calendarName, fractionalSecondDigits, offset, roundingMode, smallestUnit, timeZoneName.
    cal_mode := GetTemporalCalendarNameOption(env, t, ZdtOptsSlot) else { return word.Exc }
    frac := GetFractionalSecondDigitsOption(env, t, ZdtOptsSlot) else { return word.Exc }
    off_disp := GetZonedOffsetDisplayOption(env, t, ZdtOptsSlot) else { return word.Exc }
    mode := GetRoundingModeOption(env, t, ZdtOptsSlot, RoundingMode.Trunc) else { return word.Exc }
    smallest := GetTimeUnitOption(env, t, ZdtOptsSlot, "smallestUnit", false, false) else { return word.Exc }
    if smallest == TemporalUnit.Hour {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "smallestUnit 'hour' is invalid in ZonedDateTime.prototype.toString")
    }
    tz_disp := GetZonedTimeZoneNameOption(env, t, ZdtOptsSlot) else { return word.Exc }
    sp := ResolveSecondsStringPrecision(smallest, frac)
    rounded_ns := RoundTemporalInstant(z.epoch_ns, sp.increment, sp.unit, mode) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "ZonedDateTime rounding overflow")
    }
    if !IsValidEpochNanoseconds(rounded_ns) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "ZonedDateTime rounding out of range")
    }
    return FormatZonedDateTimeWord(env, rounded_ns, &z.tz, sp.precision, off_disp, tz_disp, cal_mode)
}

// Temporal 6.3.42 Temporal.ZonedDateTime.prototype.toLocaleString (sec-temporal.zoneddatetime.prototype.tolocalestring)
/// `zonedDateTime.toLocaleString()`: falls back to ISO string formatting without `Intl.DateTimeFormat`.
// OCT: no Intl.DateTimeFormat yet; falls back to auto-precision ISO string matching Instant.prototype.toLocaleString.
export TemporalZonedDateTimeProtoToLocaleString(env: mut runtime.Env, fp: u64): word.Value {
    z := RequireTemporalZonedDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return FormatZonedDateTimeWord(env, z.epoch_ns, &z.tz, FractionalPrecision.Auto, ZonedOffsetDisplay.Auto, ZonedTimeZoneNameDisplay.Auto, TemporalCalendarName.Auto)
}

// Temporal 6.3.43 Temporal.ZonedDateTime.prototype.toJSON (sec-temporal.zoneddatetime.prototype.tojson)
/// `zonedDateTime.toJSON()`.
export TemporalZonedDateTimeProtoToJSON(env: mut runtime.Env, fp: u64): word.Value {
    z := RequireTemporalZonedDateTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return FormatZonedDateTimeWord(env, z.epoch_ns, &z.tz, FractionalPrecision.Auto, ZonedOffsetDisplay.Auto, ZonedTimeZoneNameDisplay.Auto, TemporalCalendarName.Auto)
}

// Temporal 6.3.44 Temporal.ZonedDateTime.prototype.valueOf (sec-temporal.zoneddatetime.prototype.valueof)
/// `zonedDateTime.valueOf()`: always throws `TypeError`.
export TemporalZonedDateTimeProtoValueOf(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Cannot convert Temporal.ZonedDateTime to a primitive value")
}

// Temporal 6.3.45 Temporal.ZonedDateTime.prototype.startOfDay (sec-temporal.zoneddatetime.prototype.startofday)
/// `zonedDateTime.startOfDay()`.
export TemporalZonedDateTimeProtoStartOfDay(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 0, ZdtCells, ZonedDateTimeStartOfDayIn)
}

ZonedDateTimeStartOfDayIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, ZdtThisSlot, runtime.ThisArg(&*env, fp))
    z := RequireRootedZonedDateTime(env, t, ZdtThisSlot) else { return word.Exc }
    dt := ZonedDateTimeLocalDT(env, z.epoch_ns, &z.tz) else { return word.Exc }
    ns := GetStartOfDay(&z.tz, dt.date) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "ZonedDateTime startOfDay out of range")
    }
    return CreateTemporalZonedDateTime(env, t, ns, &z.tz, z.calendar, word.Undefined, ZdtProtoSlot, ZdtAuxSlot, ZdtBiSlot)
}

// Temporal 6.3.46 Temporal.ZonedDateTime.prototype.getTimeZoneTransition (sec-temporal.zoneddatetime.prototype.gettimezonetransition)
/// `zonedDateTime.getTimeZoneTransition(directionParam)`.
export TemporalZonedDateTimeProtoGetTimeZoneTransition(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, ZdtCells, ZonedDateTimeGetTimeZoneTransitionIn)
}

ZonedDateTimeGetTimeZoneTransitionIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, ZdtThisSlot, runtime.ThisArg(&*env, fp))
    z := RequireRootedZonedDateTime(env, t, ZdtThisSlot) else { return word.Exc }
    t.Store(mut *env.vs, ZdtArgSlot, runtime.Arg(&*env, fp, 0))
    if word.IsUndefined(t.Load(&*env.vs, ZdtArgSlot)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "getTimeZoneTransition requires a direction argument")
    }
    var dir := TransitionDirection.Next
    if word.IsString(t.Load(&*env.vs, ZdtArgSlot)) {
        b := StringWordBytes(env, t.Load(&*env.vs, ZdtArgSlot)) else { return runtime.InternalIn(env) }
        if BytesEq(b, b"next") {
            dir = TransitionDirection.Next
        } else if BytesEq(b, b"previous") {
            dir = TransitionDirection.Previous
        } else {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid getTimeZoneTransition direction")
        }
    } else {
        if !GetOptionsObject(env, t, t.Load(&*env.vs, ZdtArgSlot), ZdtOptsSlot) {
            return word.Exc
        }
        dir = GetDirectionOption(env, t, ZdtOptsSlot) else { return word.Exc }
    }
    trans_opt: ?num.I128 = if dir == TransitionDirection.Next {
        GetNamedTimeZoneNextTransition(&z.tz, z.epoch_ns)
    } else {
        GetNamedTimeZonePreviousTransition(&z.tz, z.epoch_ns)
    }
    trans_ns := trans_opt else { return word.Null }
    return CreateTemporalZonedDateTime(env, t, trans_ns, &z.tz, z.calendar, word.Undefined, ZdtProtoSlot, ZdtAuxSlot, ZdtBiSlot)
}

// Temporal 6.3.47 Temporal.ZonedDateTime.prototype.toInstant (sec-temporal.zoneddatetime.prototype.toinstant)
/// `zonedDateTime.toInstant()`.
export TemporalZonedDateTimeProtoToInstant(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 0, ZdtCells, ZonedDateTimeToInstantIn)
}

ZonedDateTimeToInstantIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, ZdtThisSlot, runtime.ThisArg(&*env, fp))
    z := RequireRootedZonedDateTime(env, t, ZdtThisSlot) else { return word.Exc }
    return CreateTemporalInstant(env, t, z.epoch_ns, word.Undefined, ZdtProtoSlot, ZdtBiSlot)
}

// Temporal 6.3.48 Temporal.ZonedDateTime.prototype.toPlainDate (sec-temporal.zoneddatetime.prototype.toplaindate)
/// `zonedDateTime.toPlainDate()`.
export TemporalZonedDateTimeProtoToPlainDate(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 0, ZdtCells, ZonedDateTimeToPlainDateIn)
}

ZonedDateTimeToPlainDateIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, ZdtThisSlot, runtime.ThisArg(&*env, fp))
    z := RequireRootedZonedDateTime(env, t, ZdtThisSlot) else { return word.Exc }
    dt := ZonedDateTimeLocalDT(env, z.epoch_ns, &z.tz) else { return word.Exc }
    return CreateTemporalPlainDate(env, t, dt.date, z.calendar, word.Undefined, ZdtProtoSlot, ZdtAuxSlot)
}

// Temporal 6.3.49 Temporal.ZonedDateTime.prototype.toPlainTime (sec-temporal.zoneddatetime.prototype.toplaintime)
/// `zonedDateTime.toPlainTime()`.
export TemporalZonedDateTimeProtoToPlainTime(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 0, ZdtCells, ZonedDateTimeToPlainTimeIn)
}

ZonedDateTimeToPlainTimeIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, ZdtThisSlot, runtime.ThisArg(&*env, fp))
    z := RequireRootedZonedDateTime(env, t, ZdtThisSlot) else { return word.Exc }
    dt := ZonedDateTimeLocalDT(env, z.epoch_ns, &z.tz) else { return word.Exc }
    return CreateTemporalPlainTime(env, t, dt.time, word.Undefined, ZdtProtoSlot)
}

// Temporal 6.3.50 Temporal.ZonedDateTime.prototype.toPlainDateTime (sec-temporal.zoneddatetime.prototype.toplaindatetime)
/// `zonedDateTime.toPlainDateTime()`.
export TemporalZonedDateTimeProtoToPlainDateTime(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 0, ZdtCells, ZonedDateTimeToPlainDateTimeIn)
}

ZonedDateTimeToPlainDateTimeIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, ZdtThisSlot, runtime.ThisArg(&*env, fp))
    z := RequireRootedZonedDateTime(env, t, ZdtThisSlot) else { return word.Exc }
    dt := ZonedDateTimeLocalDT(env, z.epoch_ns, &z.tz) else { return word.Exc }
    return CreateTemporalPlainDateTime(env, t, dt, z.calendar, word.Undefined, ZdtProtoSlot, ZdtAuxSlot)
}
