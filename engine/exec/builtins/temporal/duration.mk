// Why: Temporal.Duration represents signed calendar and time durations with exact validation, balancing, rounding, and totaling.
//
// What: TemporalDurationConstructor, TemporalDurationFrom, TemporalDurationCompare, and all Temporal.Duration.prototype getters and methods.
//
// How: Stores validated 10-field exact I128 components in GC-safe cells and avoids f64 arithmetic in all duration math and rounding.

import builtins.string
import oct_base.num
import oct_heap.word
import oct_object.value
import runtime

const DurThisSlot: u64 = 0
const DurProtoSlot: u64 = 1
const DurArgSlot: u64 = 2
const DurArg2Slot: u64 = 3
const DurOptsSlot: u64 = 4
const DurRelSlot: u64 = 5
const DurCells: u64 = 6

RequireRootedDuration(env: mut runtime.Env, t: &runtime.Temps, slot: u64): ?DurationRecord {
    return RequireTemporalDuration(env, t.Load(&*env.vs, slot))
}

FormatDurationWord(env: mut runtime.Env, d: &DurationRecord, precision: FractionalPrecision): word.Value {
    var buf: [256]u8 = [0; 256]
    n := FormatTemporalDurationISO(mut buf, d, precision) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Duration outside formattable range")
    }
    return string.NewString(env, buf[0..n])
}

// Temporal 7.2.1 Temporal.Duration (sec-temporal.duration)
/// `new Temporal.Duration(years?, ..., nanoseconds?)`: constructs a `Temporal.Duration` in exact `I128` arithmetic.
export TemporalDurationConstructor(env: mut runtime.Env, fp: u64): word.Value {
    if word.IsUndefined(runtime.NewTargetArg(&*env, fp)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Constructor Temporal.Duration requires 'new'")
    }
    return runtime.WithTemps(env, fp, 10, DurCells, DurationConstructorIn)
}

DurationConstructorIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    var vals: [10]num.I128 = [num.I128Zero; 10]
    for i in 0..10 {
        arg := runtime.Arg(&*env, fp, Trunc[u32](Cast[u64](i)))
        if !word.IsUndefined(arg) {
            vals[i] = ToIntegerIfIntegral(env, arg) else { return word.Exc }
        }
    }
    dur := DurationRecord(
        years: vals[0],
        months: vals[1],
        weeks: vals[2],
        days: vals[3],
        hours: vals[4],
        minutes: vals[5],
        seconds: vals[6],
        milliseconds: vals[7],
        microseconds: vals[8],
        nanoseconds: vals[9],
    )
    return CreateTemporalDuration(env, t, &dur, runtime.NewTargetArg(&*env, fp), DurProtoSlot)
}

// Temporal 7.2.2 Temporal.Duration.from (sec-temporal.duration.from)
/// `Temporal.Duration.from(item)`: constructs a new `Temporal.Duration` from a Duration, object bag, or ISO string.
export TemporalDurationFrom(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, DurCells, DurationFromIn)
}

DurationFromIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, DurArgSlot, runtime.Arg(&*env, fp, 0))
    dur := ToTemporalDurationRecordFull(env, t, DurArgSlot) else {
        return word.Exc
    }
    return CreateTemporalDuration(env, t, &dur, word.Undefined, DurProtoSlot)
}

// Temporal 7.2.3 Temporal.Duration.compare (sec-temporal.duration.compare)
/// `Temporal.Duration.compare(one, two, options?)`: returns `-1`, `0`, or `1` comparing two durations.
export TemporalDurationCompare(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 3, DurCells, DurationCompareIn)
}

DurationCompareIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, DurArgSlot, runtime.Arg(&*env, fp, 0))
    t.Store(mut *env.vs, DurArg2Slot, runtime.Arg(&*env, fp, 1))
    d1 := ToTemporalDurationRecordFull(env, t, DurArgSlot) else { return word.Exc }
    d2 := ToTemporalDurationRecordFull(env, t, DurArg2Slot) else { return word.Exc }
    if !GetOptionsObject(env, t, runtime.Arg(&*env, fp, 2), DurOptsSlot) {
        return word.Exc
    }
    rel := ToRelativeTemporalObject(env, t, DurOptsSlot, DurRelSlot) else {
        return word.Exc
    }
    if d1.years.Eq(&d2.years) && d1.months.Eq(&d2.months) && d1.weeks.Eq(&d2.weeks) && d1.days.Eq(&d2.days) && d1.hours.Eq(&d2.hours) && d1.minutes.Eq(&d2.minutes) && d1.seconds.Eq(&d2.seconds) && d1.milliseconds.Eq(&d2.milliseconds) && d1.microseconds.Eq(&d2.microseconds) && d1.nanoseconds.Eq(&d2.nanoseconds) {
        return word.BoxInt32(0)
    }
    if rel.kind == RelativeToKind.Zoned {
        end1_ns := AddZonedDateTime(rel.epoch_ns, &rel.tz, &d1, TemporalOverflow.Constrain, false) else {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Duration comparison out of range")
        }
        end2_ns := AddZonedDateTime(rel.epoch_ns, &rel.tz, &d2, TemporalOverflow.Constrain, false) else {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Duration comparison out of range")
        }
        return word.BoxInt32(Cast[i32](end1_ns.Cmp(end2_ns)))
    }
    if rel.kind == RelativeToKind.None {
        if !d1.years.IsZero() || !d1.months.IsZero() || !d1.weeks.IsZero() || !d2.years.IsZero() || !d2.months.IsZero() || !d2.weeks.IsZero() {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Cannot compare calendar durations without relativeTo")
        }
        t1 := DurationToTotalTimeNs(&d1) else {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Duration out of range")
        }
        t2 := DurationToTotalTimeNs(&d2) else {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Duration out of range")
        }
        return word.BoxInt32(Cast[i32](t1.Cmp(t2)))
    }
    end1 := AddISODateTimeAndDuration(rel.dt, &d1) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Duration comparison out of range")
    }
    end2 := AddISODateTimeAndDuration(rel.dt, &d2) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Duration comparison out of range")
    }
    cmp_res := CompareISODateTimeNs(end1, end2) else { return runtime.InternalIn(env) }
    return word.BoxInt32(cmp_res)
}

DurationGetField(env: mut runtime.Env, fp: u64, idx: int): word.Value {
    d := RequireTemporalDuration(env, runtime.ThisArg(&*env, fp)) else {
        return word.Exc
    }
    v := match idx {
        0 { d.years }
        1 { d.months }
        2 { d.weeks }
        3 { d.days }
        4 { d.hours }
        5 { d.minutes }
        6 { d.seconds }
        7 { d.milliseconds }
        8 { d.microseconds }
        _ { d.nanoseconds }
    }
    return I128ToNumberWord(v)
}

// Temporal 7.3.3 get Temporal.Duration.prototype.years
/// Returns `[[Years]]`.
export TemporalDurationProtoYearsGet(env: mut runtime.Env, fp: u64): word.Value { return DurationGetField(env, fp, 0) }
// Temporal 7.3.4 get Temporal.Duration.prototype.months
/// Returns `[[Months]]`.
export TemporalDurationProtoMonthsGet(env: mut runtime.Env, fp: u64): word.Value { return DurationGetField(env, fp, 1) }
// Temporal 7.3.5 get Temporal.Duration.prototype.weeks
/// Returns `[[Weeks]]`.
export TemporalDurationProtoWeeksGet(env: mut runtime.Env, fp: u64): word.Value { return DurationGetField(env, fp, 2) }
// Temporal 7.3.6 get Temporal.Duration.prototype.days
/// Returns `[[Days]]`.
export TemporalDurationProtoDaysGet(env: mut runtime.Env, fp: u64): word.Value { return DurationGetField(env, fp, 3) }
// Temporal 7.3.7 get Temporal.Duration.prototype.hours
/// Returns `[[Hours]]`.
export TemporalDurationProtoHoursGet(env: mut runtime.Env, fp: u64): word.Value { return DurationGetField(env, fp, 4) }
// Temporal 7.3.8 get Temporal.Duration.prototype.minutes
/// Returns `[[Minutes]]`.
export TemporalDurationProtoMinutesGet(env: mut runtime.Env, fp: u64): word.Value { return DurationGetField(env, fp, 5) }
// Temporal 7.3.9 get Temporal.Duration.prototype.seconds
/// Returns `[[Seconds]]`.
export TemporalDurationProtoSecondsGet(env: mut runtime.Env, fp: u64): word.Value { return DurationGetField(env, fp, 6) }
// Temporal 7.3.10 get Temporal.Duration.prototype.milliseconds
/// Returns `[[Milliseconds]]`.
export TemporalDurationProtoMillisecondsGet(env: mut runtime.Env, fp: u64): word.Value { return DurationGetField(env, fp, 7) }
// Temporal 7.3.11 get Temporal.Duration.prototype.microseconds
/// Returns `[[Microseconds]]`.
export TemporalDurationProtoMicrosecondsGet(env: mut runtime.Env, fp: u64): word.Value { return DurationGetField(env, fp, 8) }
// Temporal 7.3.12 get Temporal.Duration.prototype.nanoseconds
/// Returns `[[Nanoseconds]]`.
export TemporalDurationProtoNanosecondsGet(env: mut runtime.Env, fp: u64): word.Value { return DurationGetField(env, fp, 9) }

// Temporal 7.3.13 get Temporal.Duration.prototype.sign
/// Returns `-1`, `0`, or `1` indicating the sign of this duration.
export TemporalDurationProtoSignGet(env: mut runtime.Env, fp: u64): word.Value {
    d := RequireTemporalDuration(env, runtime.ThisArg(&*env, fp)) else {
        return word.Exc
    }
    return word.BoxInt32(Cast[i32](DurationSign(&d)))
}

// Temporal 7.3.14 get Temporal.Duration.prototype.blank
/// Returns `true` iff all 10 duration components are zero.
export TemporalDurationProtoBlankGet(env: mut runtime.Env, fp: u64): word.Value {
    d := RequireTemporalDuration(env, runtime.ThisArg(&*env, fp)) else {
        return word.Exc
    }
    return if DurationSign(&d) == 0 { word.True } else { word.False }
}

ReadDurationWithField(env: mut runtime.Env, t: &runtime.Temps, obj_slot: u64, name: str, fallback: num.I128, any_def: mut bool): ?num.I128 {
    raw := GetOptionProperty(env, t, obj_slot, name)
    if word.IsSentinel(raw) {
        return none
    }
    if word.IsUndefined(raw) {
        return some(fallback)
    }
    *any_def = true
    return ToIntegerIfIntegral(env, raw)
}

// Temporal 7.3.15 Temporal.Duration.prototype.with (sec-temporal.duration.prototype.with)
/// `duration.with(temporalDurationLike)`: returns a new `Temporal.Duration` with overridden fields.
export TemporalDurationProtoWith(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, DurCells, DurationWithIn)
}

DurationWithIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, DurThisSlot, runtime.ThisArg(&*env, fp))
    d := RequireRootedDuration(env, t, DurThisSlot) else { return word.Exc }
    arg := runtime.Arg(&*env, fp, 0)
    if !word.IsObject(arg) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Duration.prototype.with requires an object")
    }
    t.Store(mut *env.vs, DurArgSlot, arg)
    var any_def := false
    days := ReadDurationWithField(env, t, DurArgSlot, "days", d.days, mut any_def) else { return word.Exc }
    hours := ReadDurationWithField(env, t, DurArgSlot, "hours", d.hours, mut any_def) else { return word.Exc }
    us := ReadDurationWithField(env, t, DurArgSlot, "microseconds", d.microseconds, mut any_def) else { return word.Exc }
    ms := ReadDurationWithField(env, t, DurArgSlot, "milliseconds", d.milliseconds, mut any_def) else { return word.Exc }
    minutes := ReadDurationWithField(env, t, DurArgSlot, "minutes", d.minutes, mut any_def) else { return word.Exc }
    months := ReadDurationWithField(env, t, DurArgSlot, "months", d.months, mut any_def) else { return word.Exc }
    ns := ReadDurationWithField(env, t, DurArgSlot, "nanoseconds", d.nanoseconds, mut any_def) else { return word.Exc }
    seconds := ReadDurationWithField(env, t, DurArgSlot, "seconds", d.seconds, mut any_def) else { return word.Exc }
    weeks := ReadDurationWithField(env, t, DurArgSlot, "weeks", d.weeks, mut any_def) else { return word.Exc }
    years := ReadDurationWithField(env, t, DurArgSlot, "years", d.years, mut any_def) else { return word.Exc }
    if !any_def {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Duration.prototype.with requires at least one defined duration property")
    }
    next := DurationRecord(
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
    return CreateTemporalDuration(env, t, &next, word.Undefined, DurProtoSlot)
}

// Temporal 7.3.16 Temporal.Duration.prototype.negated (sec-temporal.duration.prototype.negated)
/// `duration.negated()`: returns a new `Temporal.Duration` with all fields negated.
export TemporalDurationProtoNegated(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 0, DurCells, DurationNegatedIn)
}

DurationNegatedIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, DurThisSlot, runtime.ThisArg(&*env, fp))
    d := RequireRootedDuration(env, t, DurThisSlot) else { return word.Exc }
    next := DurationRecord(
        years: d.years.Neg() else { return runtime.InternalIn(env) },
        months: d.months.Neg() else { return runtime.InternalIn(env) },
        weeks: d.weeks.Neg() else { return runtime.InternalIn(env) },
        days: d.days.Neg() else { return runtime.InternalIn(env) },
        hours: d.hours.Neg() else { return runtime.InternalIn(env) },
        minutes: d.minutes.Neg() else { return runtime.InternalIn(env) },
        seconds: d.seconds.Neg() else { return runtime.InternalIn(env) },
        milliseconds: d.milliseconds.Neg() else { return runtime.InternalIn(env) },
        microseconds: d.microseconds.Neg() else { return runtime.InternalIn(env) },
        nanoseconds: d.nanoseconds.Neg() else { return runtime.InternalIn(env) },
    )
    return CreateTemporalDuration(env, t, &next, word.Undefined, DurProtoSlot)
}

// Temporal 7.3.17 Temporal.Duration.prototype.abs (sec-temporal.duration.prototype.abs)
/// `duration.abs()`: returns a new `Temporal.Duration` with absolute values of all fields.
export TemporalDurationProtoAbs(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 0, DurCells, DurationAbsIn)
}

DurationAbsIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, DurThisSlot, runtime.ThisArg(&*env, fp))
    d := RequireRootedDuration(env, t, DurThisSlot) else { return word.Exc }
    next := DurationRecord(
        years: d.years.Abs() else { return runtime.InternalIn(env) },
        months: d.months.Abs() else { return runtime.InternalIn(env) },
        weeks: d.weeks.Abs() else { return runtime.InternalIn(env) },
        days: d.days.Abs() else { return runtime.InternalIn(env) },
        hours: d.hours.Abs() else { return runtime.InternalIn(env) },
        minutes: d.minutes.Abs() else { return runtime.InternalIn(env) },
        seconds: d.seconds.Abs() else { return runtime.InternalIn(env) },
        milliseconds: d.milliseconds.Abs() else { return runtime.InternalIn(env) },
        microseconds: d.microseconds.Abs() else { return runtime.InternalIn(env) },
        nanoseconds: d.nanoseconds.Abs() else { return runtime.InternalIn(env) },
    )
    return CreateTemporalDuration(env, t, &next, word.Undefined, DurProtoSlot)
}

AddOrSubDurationIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps, is_sub: bool): word.Value {
    t.Store(mut *env.vs, DurThisSlot, runtime.ThisArg(&*env, fp))
    d1 := RequireRootedDuration(env, t, DurThisSlot) else { return word.Exc }
    t.Store(mut *env.vs, DurArgSlot, runtime.Arg(&*env, fp, 0))
    d2 := ToTemporalDurationRecordFull(env, t, DurArgSlot) else { return word.Exc }
    if !d1.years.IsZero() || !d1.months.IsZero() || !d1.weeks.IsZero() || !d2.years.IsZero() || !d2.months.IsZero() || !d2.weeks.IsZero() {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Calendar units (years, months, weeks) are not supported in Duration add/subtract")
    }
    largest := LargerOfTwoTemporalUnits(DefaultTemporalLargestUnit(&d1), DefaultTemporalLargestUnit(&d2))
    t1 := DurationToTotalTimeNs(&d1) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Duration out of range")
    }
    t2 := DurationToTotalTimeNs(&d2) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Duration out of range")
    }
    sum := if is_sub {
        t1.Sub(t2) else { return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Duration subtraction overflow") }
    } else {
        t1.Add(t2) else { return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Duration addition overflow") }
    }
    if !IsValidTimeDuration(sum) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Duration result out of range")
    }
    bal := BalanceTimeDuration(sum, largest) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Duration balance out of range")
    }
    out := DurationFromBalanced(0, 0, 0, &bal)
    return CreateTemporalDuration(env, t, &out, word.Undefined, DurProtoSlot)
}

DurationAddIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return AddOrSubDurationIn(env, fp, t, false) }
DurationSubIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return AddOrSubDurationIn(env, fp, t, true) }

// Temporal 7.3.18 Temporal.Duration.prototype.add (sec-temporal.duration.prototype.add)
/// `duration.add(other)`: adds non-calendar duration `other` in exact `I128`.
export TemporalDurationProtoAdd(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, DurCells, DurationAddIn)
}

// Temporal 7.3.19 Temporal.Duration.prototype.subtract (sec-temporal.duration.prototype.subtract)
/// `duration.subtract(other)`: subtracts non-calendar duration `other` in exact `I128`.
export TemporalDurationProtoSubtract(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, DurCells, DurationSubIn)
}

// Temporal 7.3.20 Temporal.Duration.prototype.round (sec-temporal.duration.prototype.round)
/// `duration.round(roundTo)`: rounds and balances this duration in exact `I128` arithmetic.
export TemporalDurationProtoRound(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, DurCells, DurationRoundIn)
}

DurationRoundIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, DurThisSlot, runtime.ThisArg(&*env, fp))
    d := RequireRootedDuration(env, t, DurThisSlot) else { return word.Exc }
    arg := runtime.Arg(&*env, fp, 0)
    if word.IsUndefined(arg) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Duration.prototype.round requires an argument")
    }
    t.Store(mut *env.vs, DurArgSlot, arg)
    var largest := TemporalUnit.Unset
    var smallest := TemporalUnit.Unset
    var inc: u64 = 1
    var mode := RoundingMode.HalfExpand
    var rel_kind := RelativeToKind.None
    var rel_dt := ISODateTime(date: ISODate(year: 1970, month: 1, day: 1), time: MidnightTimeRecord())
    var rel_ep := num.I128Zero
    var rel_tz := MakeUtcTimeZoneInfo()

    if word.IsString(arg) {
        b := StringWordBytes(env, arg) else { return runtime.InternalIn(env) }
        u := ParseTemporalUnit(b) else {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid Temporal unit")
        }
        if u == TemporalUnit.Auto || u == TemporalUnit.Unset {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid smallestUnit for Duration.prototype.round")
        }
        smallest = u
    } else {
        if !GetOptionsObject(env, t, t.Load(&*env.vs, DurArgSlot), DurOptsSlot) {
            return word.Exc
        }
        // Alphabetical: largestUnit, relativeTo, roundingIncrement, roundingMode, smallestUnit.
        largest = GetTemporalUnitOption(env, t, DurOptsSlot, "largestUnit", false) else { return word.Exc }
        rel := ToRelativeTemporalObject(env, t, DurOptsSlot, DurRelSlot) else { return word.Exc }
        rel_kind = rel.kind
        rel_dt = rel.dt
        rel_ep = rel.epoch_ns
        rel_tz = rel.tz
        inc = GetRoundingIncrementOption(env, t, DurOptsSlot) else { return word.Exc }
        mode = GetRoundingModeOption(env, t, DurOptsSlot, RoundingMode.HalfExpand) else { return word.Exc }
        smallest = GetTemporalUnitOption(env, t, DurOptsSlot, "smallestUnit", false) else { return word.Exc }
    }

    if smallest == TemporalUnit.Auto {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid smallestUnit for Duration.prototype.round")
    }
    if smallest == TemporalUnit.Unset && largest == TemporalUnit.Unset {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "At least one of largestUnit or smallestUnit is required")
    }
    if smallest == TemporalUnit.Unset {
        smallest = TemporalUnit.Nanosecond
    }
    default_largest := DefaultTemporalLargestUnit(&d)
    if largest == TemporalUnit.Unset || largest == TemporalUnit.Auto {
        largest = LargerOfTwoTemporalUnits(default_largest, smallest)
    }
    if u8(largest) > u8(smallest) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "smallestUnit cannot be larger than largestUnit")
    }
    if IsDateUnit(smallest) && inc > 1 && largest != smallest {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "A calendar rounding increment cannot be balanced to a larger unit")
    }
    if !ValidateTemporalRoundingIncrement(env, inc, TimeUnitDividend(smallest), false) {
        return word.Exc
    }
    if rel_kind == RelativeToKind.Zoned {
        rounded_z := RoundZonedRelativeDuration(&d, rel_ep, &rel_tz, largest, smallest, inc, mode) else {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Duration rounding invalid or out of range")
        }
        return CreateTemporalDuration(env, t, &rounded_z, word.Undefined, DurProtoSlot)
    }
    rel_opt: ?ISODateTime = if rel_kind == RelativeToKind.Plain { some(rel_dt) } else { none }
    rounded := RoundRelativeDuration(&d, rel_opt, largest, smallest, inc, mode) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Duration rounding invalid or out of range")
    }
    return CreateTemporalDuration(env, t, &rounded, word.Undefined, DurProtoSlot)
}

// Temporal 7.3.21 Temporal.Duration.prototype.total (sec-temporal.duration.prototype.total)
/// `duration.total(totalOf)`: computes exact total in `unit` (exact I128/rational math, zero `f64` arithmetic).
export TemporalDurationProtoTotal(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, DurCells, DurationTotalIn)
}

DurationTotalIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, DurThisSlot, runtime.ThisArg(&*env, fp))
    d := RequireRootedDuration(env, t, DurThisSlot) else { return word.Exc }
    arg := runtime.Arg(&*env, fp, 0)
    if word.IsUndefined(arg) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Duration.prototype.total requires an argument")
    }
    t.Store(mut *env.vs, DurArgSlot, arg)
    var unit := TemporalUnit.Unset
    var rel_kind := RelativeToKind.None
    var rel_dt := ISODateTime(date: ISODate(year: 1970, month: 1, day: 1), time: MidnightTimeRecord())
    var rel_ep := num.I128Zero
    var rel_tz := MakeUtcTimeZoneInfo()

    if word.IsString(arg) {
        b := StringWordBytes(env, arg) else { return runtime.InternalIn(env) }
        u := ParseTemporalUnit(b) else {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid Temporal unit")
        }
        if u == TemporalUnit.Auto || u == TemporalUnit.Unset {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid unit for Duration.prototype.total")
        }
        unit = u
    } else {
        if !GetOptionsObject(env, t, t.Load(&*env.vs, DurArgSlot), DurOptsSlot) {
            return word.Exc
        }
        // Alphabetical: relativeTo, unit.
        rel := ToRelativeTemporalObject(env, t, DurOptsSlot, DurRelSlot) else { return word.Exc }
        rel_kind = rel.kind
        rel_dt = rel.dt
        rel_ep = rel.epoch_ns
        rel_tz = rel.tz
        unit = GetTemporalUnitOption(env, t, DurOptsSlot, "unit", true) else { return word.Exc }
        if unit == TemporalUnit.Auto {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid unit for Duration.prototype.total")
        }
    }
    if rel_kind == RelativeToKind.Zoned {
        res_z := TotalZonedRelativeDuration(&d, rel_ep, &rel_tz, unit) else {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Duration total invalid or out of range")
        }
        return value.FromNumber(res_z)
    }
    rel_opt: ?ISODateTime = if rel_kind == RelativeToKind.Plain { some(rel_dt) } else { none }
    res := TotalRelativeDuration(&d, rel_opt, unit) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Duration total invalid or out of range")
    }
    return value.FromNumber(res)
}

// Temporal 7.3.22 Temporal.Duration.prototype.toString (sec-temporal.duration.prototype.tostring)
/// `duration.toString(options?)`: formats this duration as an ISO 8601 duration string.
export TemporalDurationProtoToString(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, DurCells, DurationToStringIn)
}

DurationToStringIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, DurThisSlot, runtime.ThisArg(&*env, fp))
    d := RequireRootedDuration(env, t, DurThisSlot) else { return word.Exc }
    if !GetOptionsObject(env, t, runtime.Arg(&*env, fp, 0), DurOptsSlot) {
        return word.Exc
    }
    // Alphabetical: fractionalSecondDigits, roundingMode, smallestUnit.
    frac := GetFractionalSecondDigitsOption(env, t, DurOptsSlot) else { return word.Exc }
    mode := GetRoundingModeOption(env, t, DurOptsSlot, RoundingMode.Trunc) else { return word.Exc }
    smallest := GetTemporalUnitOption(env, t, DurOptsSlot, "smallestUnit", false) else { return word.Exc }
    if smallest != TemporalUnit.Unset && u8(smallest) < u8(TemporalUnit.Second) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid smallestUnit for Temporal string precision")
    }
    sp := ResolveSecondsStringPrecision(smallest, frac)
    var out := d
    if sp.unit != TemporalUnit.Nanosecond || sp.increment != 1 {
        total_ns := DurationToTotalTimeNs(&d) else {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Duration time units out of range")
        }
        rounded := RoundTimeDurationToIncrement(total_ns, sp.increment, sp.unit, mode) else {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Duration rounding overflow")
        }
        if !IsValidTimeDuration(rounded) {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Duration rounding out of range")
        }
        largest := DefaultTemporalLargestUnit(&d)
        bal_unit := if u8(largest) <= u8(TemporalUnit.Day) {
            TemporalUnit.Day
        } else if u8(largest) <= u8(TemporalUnit.Minute) {
            largest
        } else {
            TemporalUnit.Second
        }
        bal := BalanceTimeDuration(rounded, bal_unit) else {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Duration balance out of range")
        }
        out = DurationRecord(
            years: d.years,
            months: d.months,
            weeks: d.weeks,
            days: bal.days,
            hours: bal.hours,
            minutes: bal.minutes,
            seconds: bal.seconds,
            milliseconds: bal.milliseconds,
            microseconds: bal.microseconds,
            nanoseconds: bal.nanoseconds,
        )
    }
    return FormatDurationWord(env, &out, sp.precision)
}

// Temporal 7.3.23 Temporal.Duration.prototype.toJSON (sec-temporal.duration.prototype.tojson)
/// `duration.toJSON()`: formats this duration as an ISO 8601 duration string.
export TemporalDurationProtoToJSON(env: mut runtime.Env, fp: u64): word.Value {
    d := RequireTemporalDuration(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return FormatDurationWord(env, &d, FractionalPrecision.Auto)
}

// Temporal 7.3.24 Temporal.Duration.prototype.toLocaleString (sec-temporal.duration.prototype.tolocalestring)
/// `duration.toLocaleString()`: falls back to ISO string formatting without `Intl.DurationFormat`.
// OCT: no Intl.DurationFormat yet; falls back to auto-precision ISO string matching Instant.prototype.toLocaleString.
export TemporalDurationProtoToLocaleString(env: mut runtime.Env, fp: u64): word.Value {
    d := RequireTemporalDuration(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return FormatDurationWord(env, &d, FractionalPrecision.Auto)
}

// Temporal 7.3.25 Temporal.Duration.prototype.valueOf (sec-temporal.duration.prototype.valueof)
/// `duration.valueOf()`: always throws `TypeError`.
export TemporalDurationProtoValueOf(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Cannot convert Temporal.Duration to a primitive value")
}
