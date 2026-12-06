// Why: Temporal.PlainTime represents a wall-clock time of day independent of date or time zone.
//
// What: TemporalPlainTimeConstructor, TemporalPlainTimeFrom, TemporalPlainTimeCompare, and all Temporal.PlainTime.prototype getters and methods.
//
// How: Packs HMS fields in cell aux32 with sub-second nanoseconds and performs rounding, wrapping arithmetic, and differences in exact I128.

import builtins.string
import oct_base.num
import oct_heap.word
import runtime

const PtThisSlot: u64 = 0
const PtProtoSlot: u64 = 1
const PtArgSlot: u64 = 2
const PtArg2Slot: u64 = 3
const PtOptsSlot: u64 = 4
const PtCells: u64 = 5

RequireRootedPlainTime(env: mut runtime.Env, t: &runtime.Temps, slot: u64): ?TimeRecord {
    return RequireTemporalPlainTime(env, t.Load(&*env.vs, slot))
}

FormatPlainTimeWord(env: mut runtime.Env, tr: TimeRecord, precision: FractionalPrecision): word.Value {
    var buf: [24]u8 = [0; 24]
    n := FormatPlainTimeISO(mut buf[..], tr, precision)
    return string.NewString(env, buf[0..n])
}

// Temporal 4.2.1 Temporal.PlainTime (sec-temporal.plaintime)
/// `new Temporal.PlainTime(hour?, minute?, second?, millisecond?, microsecond?, nanosecond?)`.
export TemporalPlainTimeConstructor(env: mut runtime.Env, fp: u64): word.Value {
    if word.IsUndefined(runtime.NewTargetArg(&*env, fp)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Constructor Temporal.PlainTime requires 'new'")
    }
    return runtime.WithTemps(env, fp, 6, PtCells, PlainTimeConstructorIn)
}

PlainTimeConstructorIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    var vals: [6]i64 = [0; 6]
    for i in 0..6 {
        arg := runtime.Arg(&*env, fp, Trunc[u32](Cast[u64](i)))
        if !word.IsUndefined(arg) {
            iv := ToIntegerWithTruncation(env, arg) else { return word.Exc }
            vals[i] = iv.ToI64() else {
                return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal.PlainTime argument out of range")
            }
        }
    }
    tr := RegulateTime(vals[0], vals[1], vals[2], vals[3], vals[4], vals[5], TemporalOverflow.Reject) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal.PlainTime field out of range")
    }
    return CreateTemporalPlainTime(env, t, tr, runtime.NewTargetArg(&*env, fp), PtProtoSlot)
}

// Temporal 4.2.2 Temporal.PlainTime.from (sec-temporal.plaintime.from)
/// `Temporal.PlainTime.from(item, options?)`.
export TemporalPlainTimeFrom(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, PtCells, PlainTimeFromIn)
}

PlainTimeFromIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, PtArgSlot, runtime.Arg(&*env, fp, 0))
    if !GetOptionsObject(env, t, runtime.Arg(&*env, fp, 1), PtOptsSlot) {
        return word.Exc
    }
    tr := ToTemporalTime(env, t, PtArgSlot, PtOptsSlot, true) else {
        return word.Exc
    }
    return CreateTemporalPlainTime(env, t, tr, word.Undefined, PtProtoSlot)
}

// Temporal 4.2.3 Temporal.PlainTime.compare (sec-temporal.plaintime.compare)
/// `Temporal.PlainTime.compare(one, two)`: returns `-1`, `0`, or `1`.
export TemporalPlainTimeCompare(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, PtCells, PlainTimeCompareIn)
}

PlainTimeCompareIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, PtArgSlot, runtime.Arg(&*env, fp, 0))
    t.Store(mut *env.vs, PtArg2Slot, runtime.Arg(&*env, fp, 1))
    t1 := ToTemporalTime(env, t, PtArgSlot, PtOptsSlot, false) else { return word.Exc }
    t2 := ToTemporalTime(env, t, PtArg2Slot, PtOptsSlot, false) else { return word.Exc }
    return word.BoxInt32(Cast[i32](CompareTimeRecord(t1, t2)))
}

PlainTimeGetField(env: mut runtime.Env, fp: u64, idx: int): word.Value {
    tr := RequireTemporalPlainTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    v := match idx {
        0 { tr.hour }
        1 { tr.minute }
        2 { tr.second }
        3 { tr.millisecond }
        4 { tr.microsecond }
        _ { tr.nanosecond }
    }
    return word.BoxInt32(v)
}

// Temporal 4.3.3..4.3.8 getters
/// Returns `[[Hour]]`.
export TemporalPlainTimeProtoHourGet(env: mut runtime.Env, fp: u64): word.Value { return PlainTimeGetField(env, fp, 0) }
/// Returns `[[Minute]]`.
export TemporalPlainTimeProtoMinuteGet(env: mut runtime.Env, fp: u64): word.Value { return PlainTimeGetField(env, fp, 1) }
/// Returns `[[Second]]`.
export TemporalPlainTimeProtoSecondGet(env: mut runtime.Env, fp: u64): word.Value { return PlainTimeGetField(env, fp, 2) }
/// Returns `[[Millisecond]]`.
export TemporalPlainTimeProtoMillisecondGet(env: mut runtime.Env, fp: u64): word.Value { return PlainTimeGetField(env, fp, 3) }
/// Returns `[[Microsecond]]`.
export TemporalPlainTimeProtoMicrosecondGet(env: mut runtime.Env, fp: u64): word.Value { return PlainTimeGetField(env, fp, 4) }
/// Returns `[[Nanosecond]]`.
export TemporalPlainTimeProtoNanosecondGet(env: mut runtime.Env, fp: u64): word.Value { return PlainTimeGetField(env, fp, 5) }

AddOrSubPlainTimeIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps, is_sub: bool): word.Value {
    t.Store(mut *env.vs, PtThisSlot, runtime.ThisArg(&*env, fp))
    tr := RequireRootedPlainTime(env, t, PtThisSlot) else { return word.Exc }
    t.Store(mut *env.vs, PtArgSlot, runtime.Arg(&*env, fp, 0))
    dur := ToTemporalDurationRecordFull(env, t, PtArgSlot) else { return word.Exc }
    time_ns := DurationToTimeNs(&dur) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal duration out of range")
    }
    delta := if is_sub {
        time_ns.Neg() else { return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal duration out of range") }
    } else {
        time_ns
    }
    sum := num.I128.FromI64(TimeRecordToNs(tr)).Add(delta) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "PlainTime arithmetic overflow")
    }
    rem := sum.ModFloorI64(NsPerDay) else { return runtime.InternalIn(env) }
    next := NsToTimeRecord(rem)
    return CreateTemporalPlainTime(env, t, next, word.Undefined, PtProtoSlot)
}

PlainTimeAddIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return AddOrSubPlainTimeIn(env, fp, t, false) }
PlainTimeSubIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return AddOrSubPlainTimeIn(env, fp, t, true) }

// Temporal 4.3.9 Temporal.PlainTime.prototype.add (sec-temporal.plaintime.prototype.add)
/// `plainTime.add(durationLike)`: adds time duration modulo 24 hours.
export TemporalPlainTimeProtoAdd(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, PtCells, PlainTimeAddIn)
}

// Temporal 4.3.10 Temporal.PlainTime.prototype.subtract (sec-temporal.plaintime.prototype.subtract)
/// `plainTime.subtract(durationLike)`: subtracts time duration modulo 24 hours.
export TemporalPlainTimeProtoSubtract(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, PtCells, PlainTimeSubIn)
}

// Temporal 4.3.11 Temporal.PlainTime.prototype.with (sec-temporal.plaintime.prototype.with)
/// `plainTime.with(temporalTimeLike, options?)`: returns a new `Temporal.PlainTime` with overridden fields.
export TemporalPlainTimeProtoWith(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, PtCells, PlainTimeWithIn)
}

PlainTimeWithIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, PtThisSlot, runtime.ThisArg(&*env, fp))
    tr := RequireRootedPlainTime(env, t, PtThisSlot) else { return word.Exc }
    arg := runtime.Arg(&*env, fp, 0)
    if !word.IsObject(arg) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "PlainTime.prototype.with requires an object")
    }
    t.Store(mut *env.vs, PtArgSlot, arg)
    if !RejectObjectWithCalendarOrTimeZone(env, t, PtArgSlot) {
        return word.Exc
    }
    var any_def := false
    hour := ReadOptIntTruncField(env, t, PtArgSlot, "hour", Cast[i64](tr.hour), mut any_def) else { return word.Exc }
    us := ReadOptIntTruncField(env, t, PtArgSlot, "microsecond", Cast[i64](tr.microsecond), mut any_def) else { return word.Exc }
    ms := ReadOptIntTruncField(env, t, PtArgSlot, "millisecond", Cast[i64](tr.millisecond), mut any_def) else { return word.Exc }
    minute := ReadOptIntTruncField(env, t, PtArgSlot, "minute", Cast[i64](tr.minute), mut any_def) else { return word.Exc }
    ns := ReadOptIntTruncField(env, t, PtArgSlot, "nanosecond", Cast[i64](tr.nanosecond), mut any_def) else { return word.Exc }
    second := ReadOptIntTruncField(env, t, PtArgSlot, "second", Cast[i64](tr.second), mut any_def) else { return word.Exc }
    if !any_def {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "PlainTime.prototype.with requires at least one defined time property")
    }
    if !GetOptionsObject(env, t, runtime.Arg(&*env, fp, 1), PtOptsSlot) {
        return word.Exc
    }
    overflow := GetTemporalOverflowOption(env, t, PtOptsSlot) else { return word.Exc }
    next := RegulateTime(hour, minute, second, ms, us, ns, overflow) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal.PlainTime field out of range")
    }
    return CreateTemporalPlainTime(env, t, next, word.Undefined, PtProtoSlot)
}

DifferencePlainTimeIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps, is_since: bool): word.Value {
    t.Store(mut *env.vs, PtThisSlot, runtime.ThisArg(&*env, fp))
    t1 := RequireRootedPlainTime(env, t, PtThisSlot) else { return word.Exc }
    t.Store(mut *env.vs, PtArgSlot, runtime.Arg(&*env, fp, 0))
    t2 := ToTemporalTime(env, t, PtArgSlot, PtOptsSlot, false) else { return word.Exc }
    if !GetOptionsObject(env, t, runtime.Arg(&*env, fp, 1), PtOptsSlot) {
        return word.Exc
    }
    // Alphabetical: largestUnit, roundingIncrement, roundingMode, smallestUnit.
    var largest := GetTimeUnitOption(env, t, PtOptsSlot, "largestUnit", true, false) else { return word.Exc }
    inc := GetRoundingIncrementOption(env, t, PtOptsSlot) else { return word.Exc }
    mode := GetRoundingModeOption(env, t, PtOptsSlot, RoundingMode.Trunc) else { return word.Exc }
    var smallest := GetTimeUnitOption(env, t, PtOptsSlot, "smallestUnit", false, false) else { return word.Exc }
    if smallest == TemporalUnit.Unset {
        smallest = TemporalUnit.Nanosecond
    }
    if largest == TemporalUnit.Unset || largest == TemporalUnit.Auto {
        largest = LargerOfTwoTemporalUnits(TemporalUnit.Hour, smallest)
    }
    if u8(largest) > u8(smallest) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "smallestUnit cannot be larger than largestUnit")
    }
    if !ValidateTemporalRoundingIncrement(env, inc, TimeUnitDividend(smallest), false) {
        return word.Exc
    }
    eff_mode := if is_since { NegateRoundingMode(mode) } else { mode }
    raw_diff := num.I128.FromI64(TimeRecordToNs(t2) - TimeRecordToNs(t1))
    rounded := RoundTimeDurationToIncrement(raw_diff, inc, smallest, eff_mode) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Duration rounding out of range")
    }
    actual_diff := if is_since {
        rounded.Neg() else { return runtime.InternalIn(env) }
    } else {
        rounded
    }
    bal := BalanceTimeDuration(actual_diff, largest) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Duration balance out of range")
    }
    dur := DurationFromBalanced(0, 0, 0, &bal)
    return CreateTemporalDuration(env, t, &dur, word.Undefined, PtProtoSlot)
}

PlainTimeUntilIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return DifferencePlainTimeIn(env, fp, t, false) }
PlainTimeSinceIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value { return DifferencePlainTimeIn(env, fp, t, true) }

// Temporal 4.3.12 Temporal.PlainTime.prototype.until (sec-temporal.plaintime.prototype.until)
/// `plainTime.until(other, options?)`.
export TemporalPlainTimeProtoUntil(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, PtCells, PlainTimeUntilIn)
}

// Temporal 4.3.13 Temporal.PlainTime.prototype.since (sec-temporal.plaintime.prototype.since)
/// `plainTime.since(other, options?)`.
export TemporalPlainTimeProtoSince(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, PtCells, PlainTimeSinceIn)
}

// Temporal 4.3.14 Temporal.PlainTime.prototype.round (sec-temporal.plaintime.prototype.round)
/// `plainTime.round(roundTo)`: rounds time-of-day modulo 24 hours.
export TemporalPlainTimeProtoRound(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, PtCells, PlainTimeRoundIn)
}

PlainTimeRoundIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, PtThisSlot, runtime.ThisArg(&*env, fp))
    tr := RequireRootedPlainTime(env, t, PtThisSlot) else { return word.Exc }
    arg := runtime.Arg(&*env, fp, 0)
    if word.IsUndefined(arg) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "PlainTime.prototype.round requires an argument")
    }
    t.Store(mut *env.vs, PtArgSlot, arg)
    var inc: u64 = 1
    var mode := RoundingMode.HalfExpand
    var smallest := TemporalUnit.Unset
    if word.IsString(arg) {
        b := StringWordBytes(env, arg) else { return runtime.InternalIn(env) }
        u := ParseTemporalUnit(b) else {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid Temporal unit")
        }
        if !IsTimeUnit(u) {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Unit is not valid for PlainTime.prototype.round")
        }
        smallest = u
    } else {
        if !GetOptionsObject(env, t, t.Load(&*env.vs, PtArgSlot), PtOptsSlot) {
            return word.Exc
        }
        // Alphabetical: roundingIncrement, roundingMode, smallestUnit.
        inc = GetRoundingIncrementOption(env, t, PtOptsSlot) else { return word.Exc }
        mode = GetRoundingModeOption(env, t, PtOptsSlot, RoundingMode.HalfExpand) else { return word.Exc }
        smallest = GetTimeUnitOption(env, t, PtOptsSlot, "smallestUnit", false, true) else { return word.Exc }
    }
    if !ValidateTemporalRoundingIncrement(env, inc, TimeUnitDividend(smallest), false) {
        return word.Exc
    }
    rt := RoundPlainTimeRecord(tr, inc, smallest, mode) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "PlainTime rounding overflow")
    }
    return CreateTemporalPlainTime(env, t, rt.time, word.Undefined, PtProtoSlot)
}

// Temporal 4.3.15 Temporal.PlainTime.prototype.equals (sec-temporal.plaintime.prototype.equals)
/// `plainTime.equals(other)`.
export TemporalPlainTimeProtoEquals(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, PtCells, PlainTimeEqualsIn)
}

PlainTimeEqualsIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, PtThisSlot, runtime.ThisArg(&*env, fp))
    t1 := RequireRootedPlainTime(env, t, PtThisSlot) else { return word.Exc }
    t.Store(mut *env.vs, PtArgSlot, runtime.Arg(&*env, fp, 0))
    t2 := ToTemporalTime(env, t, PtArgSlot, PtOptsSlot, false) else { return word.Exc }
    return if CompareTimeRecord(t1, t2) == 0 { word.True } else { word.False }
}

// Temporal 4.3.16 Temporal.PlainTime.prototype.toString (sec-temporal.plaintime.prototype.tostring)
/// `plainTime.toString(options?)`.
export TemporalPlainTimeProtoToString(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, PtCells, PlainTimeToStringIn)
}

PlainTimeToStringIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, PtThisSlot, runtime.ThisArg(&*env, fp))
    tr := RequireRootedPlainTime(env, t, PtThisSlot) else { return word.Exc }
    if !GetOptionsObject(env, t, runtime.Arg(&*env, fp, 0), PtOptsSlot) {
        return word.Exc
    }
    // Alphabetical: fractionalSecondDigits, roundingMode, smallestUnit.
    frac := GetFractionalSecondDigitsOption(env, t, PtOptsSlot) else { return word.Exc }
    mode := GetRoundingModeOption(env, t, PtOptsSlot, RoundingMode.Trunc) else { return word.Exc }
    smallest := GetTimeUnitOption(env, t, PtOptsSlot, "smallestUnit", false, false) else { return word.Exc }
    if smallest == TemporalUnit.Hour {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "smallestUnit 'hour' is invalid in PlainTime.prototype.toString")
    }
    sp := ResolveSecondsStringPrecision(smallest, frac)
    rt := RoundPlainTimeRecord(tr, sp.increment, sp.unit, mode) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "PlainTime rounding overflow")
    }
    return FormatPlainTimeWord(env, rt.time, sp.precision)
}

// Temporal 4.3.17 Temporal.PlainTime.prototype.toLocaleString (sec-temporal.plaintime.prototype.tolocalestring)
/// `plainTime.toLocaleString()`: falls back to ISO string formatting without `Intl.DateTimeFormat`.
// OCT: no Intl.DateTimeFormat yet; falls back to auto-precision ISO string matching Instant.prototype.toLocaleString.
export TemporalPlainTimeProtoToLocaleString(env: mut runtime.Env, fp: u64): word.Value {
    tr := RequireTemporalPlainTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return FormatPlainTimeWord(env, tr, FractionalPrecision.Auto)
}

// Temporal 4.3.18 Temporal.PlainTime.prototype.toJSON (sec-temporal.plaintime.prototype.tojson)
/// `plainTime.toJSON()`.
export TemporalPlainTimeProtoToJSON(env: mut runtime.Env, fp: u64): word.Value {
    tr := RequireTemporalPlainTime(env, runtime.ThisArg(&*env, fp)) else { return word.Exc }
    return FormatPlainTimeWord(env, tr, FractionalPrecision.Auto)
}

// Temporal 4.3.19 Temporal.PlainTime.prototype.valueOf (sec-temporal.plaintime.prototype.valueof)
/// `plainTime.valueOf()`: always throws `TypeError`.
export TemporalPlainTimeProtoValueOf(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Cannot convert Temporal.PlainTime to a primitive value")
}
