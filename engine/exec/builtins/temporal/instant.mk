// Why: Temporal.Instant represents an exact epoch nanosecond timestamp independent of calendar or time zone.
//
// What: TemporalInstantConstructor, TemporalInstantFrom, TemporalInstantFromEpochMilliseconds, TemporalInstantFromEpochNanoseconds, TemporalInstantCompare, and all Temporal.Instant.prototype getters and methods.
//
// How: Roots cells and BigInt values in runtime.Temps across coercions and allocations and performs all epoch-nanosecond math in exact I128 arithmetic.

import builtins.bigint
import builtins.string
import oct_base.num
import oct_heap.word
import oct_object.value
import runtime

// Temp frame layouts (GC-rooting).
const InstThisSlot: u64 = 0
const InstProtoSlot: u64 = 1
const InstBiSlot: u64 = 2
const InstArgSlot: u64 = 3
const InstArg2Slot: u64 = 4
const InstOptsSlot: u64 = 5
const InstCells: u64 = 6

/// Reads `[[EpochNanoseconds]]` from rooted `t[slot]` without holding `ThisArg` on the call RHS.
RequireRootedInstantNs(env: mut runtime.Env, t: &runtime.Temps, slot: u64): ?num.I128 {
    return RequireTemporalInstantNs(env, t.Load(&*env.vs, slot))
}

/// Converts `i64` in `[-8.64e15, +8.64e15]` cleanly into a JS Number word (`Int32` if in range, else exact IEEE-754 `Double`).
MsI64ToNumberWord(ms: i64): word.Value {
    if ms >= -2_147_483_648 && ms <= 2_147_483_647 {
        return word.BoxInt32(Trunc[i32](ms))
    }
    return value.FromNumber(Cast[f64](ms))
}

/// Formats `epoch_ns` with optional `off_opt` and `precision` into a freshly allocated JS String word.
FormatInstantStringWord(
    env: mut runtime.Env,
    epoch_ns: num.I128,
    off_opt: ?i64,
    precision: FractionalPrecision,
): word.Value {
    var buf: [64]u8 = [0; 64]
    n := FormatTemporalInstantISO(mut buf[..], epoch_ns, off_opt, precision) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Instant outside formattable range")
    }
    return string.NewString(env, buf[0..n])
}

// Temporal 8.2.1 Temporal.Instant (sec-temporal.instant)
/// `new Temporal.Instant(epochNanoseconds)`: creates a `Temporal.Instant` from a BigInt in `[-8.64e21, +8.64e21]`.
export TemporalInstantConstructor(env: mut runtime.Env, fp: u64): word.Value {
    if word.IsUndefined(runtime.NewTargetArg(&*env, fp)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Constructor Temporal.Instant requires 'new'")
    }
    return runtime.WithTemps(env, fp, 1, InstCells, InstantConstructorIn)
}

InstantConstructorIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 2. Let epochNanoseconds be ? ToBigInt(epochNanoseconds).
    bi := bigint.ToBigInt(env, runtime.Arg(&*env, fp, 0))
    if word.IsSentinel(bi) {
        return bi
    }
    ns := BigIntWordToI128(&*env, bi) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Instant epochNanoseconds out of range")
    }
    // 3-4. Check IsValidEpochNanoseconds and create Temporal.Instant.
    return CreateTemporalInstant(env, t, ns, runtime.NewTargetArg(&*env, fp), InstProtoSlot, InstBiSlot)
}

// Temporal 8.2.2 Temporal.Instant.from (sec-temporal.instant.from)
/// `Temporal.Instant.from(item)`: parses an ISO string or clones an existing `Temporal.Instant`.
export TemporalInstantFrom(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, InstCells, InstantFromIn)
}

InstantFromIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, InstArgSlot, runtime.Arg(&*env, fp, 0))
    ns := ToTemporalInstant(env, t, InstArgSlot) else {
        return word.Exc
    }
    return CreateTemporalInstant(env, t, ns, word.Undefined, InstProtoSlot, InstBiSlot)
}

// Temporal 8.2.3 Temporal.Instant.fromEpochMilliseconds (sec-temporal.instant.fromepochmilliseconds)
/// `Temporal.Instant.fromEpochMilliseconds(ms)`: creates a `Temporal.Instant` from an integral millisecond count (exact I128 math, zero `f64` math).
export TemporalInstantFromEpochMilliseconds(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, InstCells, InstantFromEpochMsIn)
}

InstantFromEpochMsIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Set epochMilliseconds to ? ToNumber(epochMilliseconds).
    nw := runtime.ToNumber(env, runtime.Arg(&*env, fp, 0))
    if word.IsSentinel(nw) {
        return nw
    }
    // 2. If Number.isInteger(epochMilliseconds) is false, throw RangeError.
    ms := NumberWordToExactIntegralI128(nw) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "epochMilliseconds must be a finite integer")
    }
    // 3. Let epochNanoseconds be ℝ(epochMilliseconds) * 10^6.
    ns := ms.MulI64(NsPerMs) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "epochMilliseconds out of Instant range")
    }
    // 4-5. Check range and allocate.
    return CreateTemporalInstant(env, t, ns, word.Undefined, InstProtoSlot, InstBiSlot)
}

// Temporal 8.2.4 Temporal.Instant.fromEpochNanoseconds (sec-temporal.instant.fromepochnanoseconds)
/// `Temporal.Instant.fromEpochNanoseconds(ns)`: creates a `Temporal.Instant` from a BigInt nanosecond timestamp.
export TemporalInstantFromEpochNanoseconds(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, InstCells, InstantFromEpochNsIn)
}

InstantFromEpochNsIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Set epochNanoseconds to ? ToBigInt(epochNanoseconds).
    bi := bigint.ToBigInt(env, runtime.Arg(&*env, fp, 0))
    if word.IsSentinel(bi) {
        return bi
    }
    ns := BigIntWordToI128(&*env, bi) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "epochNanoseconds out of Instant range")
    }
    return CreateTemporalInstant(env, t, ns, word.Undefined, InstProtoSlot, InstBiSlot)
}

// Temporal 8.2.5 Temporal.Instant.compare (sec-temporal.instant.compare)
/// `Temporal.Instant.compare(one, two)`: returns `-1`, `0`, or `1` comparing two instants.
export TemporalInstantCompare(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, InstCells, InstantCompareIn)
}

InstantCompareIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, InstArgSlot, runtime.Arg(&*env, fp, 0))
    t.Store(mut *env.vs, InstArg2Slot, runtime.Arg(&*env, fp, 1))
    ns1 := ToTemporalInstant(env, t, InstArgSlot) else {
        return word.Exc
    }
    ns2 := ToTemporalInstant(env, t, InstArg2Slot) else {
        return word.Exc
    }
    return word.BoxInt32(Cast[i32](ns1.Cmp(ns2)))
}

// Temporal 8.3.3 get Temporal.Instant.prototype.epochMilliseconds
/// Returns `floor(epochNanoseconds / 10^6)` as a JS Number (exact `I128` floor division).
export TemporalInstantProtoEpochMillisecondsGet(env: mut runtime.Env, fp: u64): word.Value {
    ns := RequireTemporalInstantNs(env, runtime.ThisArg(&*env, fp)) else {
        return word.Exc
    }
    ms128 := ns.DivFloorI64(NsPerMs) else {
        return runtime.InternalIn(env)
    }
    ms := ms128.ToI64() else {
        return runtime.InternalIn(env)
    }
    return MsI64ToNumberWord(ms)
}

// Temporal 8.3.4 get Temporal.Instant.prototype.epochNanoseconds
/// Returns `this.[[EpochNanoseconds]]` BigInt.
export TemporalInstantProtoEpochNanosecondsGet(env: mut runtime.Env, fp: u64): word.Value {
    bi := LoadTemporalInstantWord(env, runtime.ThisArg(&*env, fp)) else {
        return word.Exc
    }
    return bi
}

// Temporal 8.3.5 / 8.3.6 AddDurationToInstant (add / subtract)
AddOrSubtractInstant(env: mut runtime.Env, fp: u64, subtract: bool): word.Value {
    return runtime.WithTemps(env, fp, 1, InstCells, if subtract { InstantSubtractIn } else { InstantAddIn })
}

InstantAddIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    return AddDurationToInstantIn(env, fp, t, false)
}

InstantSubtractIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    return AddDurationToInstantIn(env, fp, t, true)
}

AddDurationToInstantIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps, subtract: bool): word.Value {
    // 1-2. Require [[InitializedTemporalInstant]].
    t.Store(mut *env.vs, InstThisSlot, runtime.ThisArg(&*env, fp))
    ns := RequireRootedInstantNs(env, t, InstThisSlot) else {
        return word.Exc
    }
    // 3. Let duration be ? ToTemporalDuration(temporalDurationLike).
    t.Store(mut *env.vs, InstArgSlot, runtime.Arg(&*env, fp, 0))
    dur := ToTemporalDurationRecord(env, t, InstArgSlot) else {
        return word.Exc
    }
    // 4. Date/calendar fields (years, months, weeks, days) must all be 0 for Temporal.Instant.
    if !dur.years.IsZero() || !dur.months.IsZero() || !dur.weeks.IsZero() || !dur.days.IsZero() {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Calendar/day duration units are invalid for Temporal.Instant")
    }
    // 5. Compute signed time delta and new epochNanoseconds in exact I128.
    delta := if subtract {
        dur.time_ns.Neg() else {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal duration out of range")
        }
    } else {
        dur.time_ns
    }
    next_ns := ns.Add(delta) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Instant arithmetic overflow")
    }
    return CreateTemporalInstant(env, t, next_ns, word.Undefined, InstProtoSlot, InstBiSlot)
}

// Temporal 8.3.5 Temporal.Instant.prototype.add (sec-temporal.instant.prototype.add)
/// `instant.add(durationLike)`: returns a new `Temporal.Instant` advanced by `durationLike`.
export TemporalInstantProtoAdd(env: mut runtime.Env, fp: u64): word.Value {
    return AddOrSubtractInstant(env, fp, false)
}

// Temporal 8.3.6 Temporal.Instant.prototype.subtract (sec-temporal.instant.prototype.subtract)
/// `instant.subtract(durationLike)`: returns a new `Temporal.Instant` moved backward by `durationLike`.
export TemporalInstantProtoSubtract(env: mut runtime.Env, fp: u64): word.Value {
    return AddOrSubtractInstant(env, fp, true)
}

/// Shared `until` / `since` settings reader & rounding core (`DifferenceTemporalInstant`).
DifferenceInstantIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps, is_since: bool): word.Value {
    // 1-2. Require receiver [[InitializedTemporalInstant]].
    t.Store(mut *env.vs, InstThisSlot, runtime.ThisArg(&*env, fp))
    ns1 := RequireRootedInstantNs(env, t, InstThisSlot) else {
        return word.Exc
    }
    // 3. Set other to ? ToTemporalInstant(other).
    t.Store(mut *env.vs, InstArgSlot, runtime.Arg(&*env, fp, 0))
    ns2 := ToTemporalInstant(env, t, InstArgSlot) else {
        return word.Exc
    }
    // 4. Let resolvedOptions be ? GetOptionsObject(options).
    if !GetOptionsObject(env, t, runtime.Arg(&*env, fp, 1), InstOptsSlot) {
        return word.Exc
    }
    // 5-8. Read difference settings strictly alphabetically: largestUnit, roundingIncrement, roundingMode, smallestUnit.
    var largest := GetTimeUnitOption(env, t, InstOptsSlot, "largestUnit", true, false) else {
        return word.Exc
    }
    inc := GetRoundingIncrementOption(env, t, InstOptsSlot) else {
        return word.Exc
    }
    mode := GetRoundingModeOption(env, t, InstOptsSlot, RoundingMode.Trunc) else {
        return word.Exc
    }
    var smallest := GetTimeUnitOption(env, t, InstOptsSlot, "smallestUnit", false, false) else {
        return word.Exc
    }
    if smallest == TemporalUnit.Unset {
        smallest = TemporalUnit.Nanosecond
    }
    if largest == TemporalUnit.Unset || largest == TemporalUnit.Auto {
        // LargerOfTwoTemporalUnits(smallestUnit, "second") -> smaller enum ordinal.
        largest = if u8(smallest) < u8(TemporalUnit.Second) { smallest } else { TemporalUnit.Second }
    }
    if u8(largest) > u8(smallest) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "smallestUnit cannot be larger than largestUnit")
    }
    max_inc: ?i64 = match smallest {
        .Hour { some(24) }
        .Minute { some(60) }
        .Second { some(60) }
        _ { some(1_000) }
    }
    if !ValidateTemporalRoundingIncrement(env, inc, max_inc, false) {
        return word.Exc
    }
    // Compute exact signed difference and round/balance without f64 math.
    raw_diff := if is_since {
        ns1.Sub(ns2) else { return runtime.InternalIn(env) }
    } else {
        ns2.Sub(ns1) else { return runtime.InternalIn(env) }
    }
    rounded := RoundTimeDurationToIncrement(raw_diff, inc, smallest, mode) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Duration rounding out of range")
    }
    bal := BalanceTimeDuration(rounded, largest) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Duration balance out of range")
    }
    dur := DurationRecord(
        years: num.I128Zero,
        months: num.I128Zero,
        weeks: num.I128Zero,
        days: bal.days,
        hours: bal.hours,
        minutes: bal.minutes,
        seconds: bal.seconds,
        milliseconds: bal.milliseconds,
        microseconds: bal.microseconds,
        nanoseconds: bal.nanoseconds,
    )
    return CreateTemporalDuration(env, t, &dur, word.Undefined, InstProtoSlot)
}

InstantUntilIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    return DifferenceInstantIn(env, fp, t, false)
}

InstantSinceIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    return DifferenceInstantIn(env, fp, t, true)
}

// Temporal 8.3.7 Temporal.Instant.prototype.until (sec-temporal.instant.prototype.until)
/// `instant.until(other, options?)`: validates arguments/options and computes exact duration.
export TemporalInstantProtoUntil(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, InstCells, InstantUntilIn)
}

// Temporal 8.3.8 Temporal.Instant.prototype.since (sec-temporal.instant.prototype.since)
/// `instant.since(other, options?)`: validates arguments/options and computes exact duration.
export TemporalInstantProtoSince(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, InstCells, InstantSinceIn)
}

// Temporal 8.3.9 Temporal.Instant.prototype.round (sec-temporal.instant.prototype.round)
/// `instant.round(roundTo)`: rounds this instant to `roundTo` (unit string or options object).
export TemporalInstantProtoRound(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, InstCells, InstantRoundIn)
}

InstantRoundIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1-2. Require [[InitializedTemporalInstant]].
    t.Store(mut *env.vs, InstThisSlot, runtime.ThisArg(&*env, fp))
    ns := RequireRootedInstantNs(env, t, InstThisSlot) else {
        return word.Exc
    }
    // 3-4. If roundTo is undefined throw TypeError; if String treat as smallestUnit shorthand.
    t.Store(mut *env.vs, InstArgSlot, runtime.Arg(&*env, fp, 0))
    if word.IsUndefined(t.Load(&*env.vs, InstArgSlot)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "roundTo argument is required")
    }
    var inc: u64 = 1
    var mode := RoundingMode.HalfExpand
    var smallest := TemporalUnit.Unset
    if word.IsString(t.Load(&*env.vs, InstArgSlot)) {
        b := StringWordBytes(env, t.Load(&*env.vs, InstArgSlot)) else {
            return runtime.InternalIn(env)
        }
        u := ParseTemporalUnit(b) else {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid Temporal rounding unit")
        }
        if !IsTimeUnit(u) {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Unit is not valid for Temporal.Instant.prototype.round")
        }
        smallest = u
    } else {
        if !GetOptionsObject(env, t, t.Load(&*env.vs, InstArgSlot), InstOptsSlot) {
            return word.Exc
        }
        inc = GetRoundingIncrementOption(env, t, InstOptsSlot) else {
            return word.Exc
        }
        mode = GetRoundingModeOption(env, t, InstOptsSlot, RoundingMode.HalfExpand) else {
            return word.Exc
        }
        smallest = GetTimeUnitOption(env, t, InstOptsSlot, "smallestUnit", false, true) else {
            return word.Exc
        }
    }
    // 10. Validate increment divides NsPerDay / unitNs (`inclusive: true`).
    unit_ns := UnitNanoseconds(smallest) else {
        return runtime.InternalIn(env)
    }
    maximum := NsPerDay / unit_ns
    if !ValidateTemporalRoundingIncrement(env, inc, some(maximum), true) {
        return word.Exc
    }
    // 11. RoundTemporalInstant & check instant limits via CreateTemporalInstant.
    rounded := RoundTemporalInstant(ns, inc, smallest, mode) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Instant rounding overflow")
    }
    return CreateTemporalInstant(env, t, rounded, word.Undefined, InstProtoSlot, InstBiSlot)
}

// Temporal 8.3.10 Temporal.Instant.prototype.equals (sec-temporal.instant.prototype.equals)
/// `instant.equals(other)`: returns `true` iff both instants have equal `[[EpochNanoseconds]]`.
export TemporalInstantProtoEquals(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, InstCells, InstantEqualsIn)
}

InstantEqualsIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, InstThisSlot, runtime.ThisArg(&*env, fp))
    ns1 := RequireRootedInstantNs(env, t, InstThisSlot) else {
        return word.Exc
    }
    t.Store(mut *env.vs, InstArgSlot, runtime.Arg(&*env, fp, 0))
    ns2 := ToTemporalInstant(env, t, InstArgSlot) else {
        return word.Exc
    }
    return if ns1.Eq(&ns2) { word.True } else { word.False }
}

// Temporal 8.3.11 Temporal.Instant.prototype.toString (sec-temporal.instant.prototype.tostring)
/// `instant.toString(options?)`: formats this instant as an RFC 9557 / ISO 8601 string.
export TemporalInstantProtoToString(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, InstCells, InstantToStringIn)
}

InstantToStringIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1-2. Require [[InitializedTemporalInstant]].
    t.Store(mut *env.vs, InstThisSlot, runtime.ThisArg(&*env, fp))
    ns := RequireRootedInstantNs(env, t, InstThisSlot) else {
        return word.Exc
    }
    // 3. Let resolvedOptions be ? GetOptionsObject(options).
    if !GetOptionsObject(env, t, runtime.Arg(&*env, fp, 0), InstOptsSlot) {
        return word.Exc
    }
    // 4-7. Read options alphabetically: fractionalSecondDigits, roundingMode, smallestUnit, timeZone.
    frac := GetFractionalSecondDigitsOption(env, t, InstOptsSlot) else {
        return word.Exc
    }
    mode := GetRoundingModeOption(env, t, InstOptsSlot, RoundingMode.Trunc) else {
        return word.Exc
    }
    smallest := GetTimeUnitOption(env, t, InstOptsSlot, "smallestUnit", false, false) else {
        return word.Exc
    }
    if smallest == TemporalUnit.Hour {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "smallestUnit 'hour' is not valid in Temporal.Instant.prototype.toString")
    }
    tz_raw := GetOptionProperty(env, t, InstOptsSlot, "timeZone")
    if word.IsSentinel(tz_raw) {
        return tz_raw
    }
    var tz_opt: ?TimeZoneInfo = none
    if !word.IsUndefined(tz_raw) {
        tz := ToTemporalTimeZoneIdentifier(env, tz_raw) else {
            return word.Exc
        }
        tz_opt = some(tz)
    }

    sp := ResolveSecondsStringPrecision(smallest, frac)
    rounded := RoundTemporalInstant(ns, sp.increment, sp.unit, mode) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Instant rounding overflow")
    }
    var off_opt: ?i64 = none
    if tz := tz_opt {
        off_ns := GetTimeZoneOffsetNanoseconds(&tz, rounded) else {
            return runtime.InternalIn(env)
        }
        off_opt = some(off_ns)
    }
    return FormatInstantStringWord(env, rounded, off_opt, sp.precision)
}

// Temporal 8.3.12 Temporal.Instant.prototype.toLocaleString (sec-temporal.instant.prototype.tolocalestring)
/// `instant.toLocaleString()`: falls back to ISO formatting without `Intl.DateTimeFormat`.
// OCT: no Intl.DateTimeFormat yet; falls back to auto-precision UTC ISO string matching Date.prototype.toLocaleString.
export TemporalInstantProtoToLocaleString(env: mut runtime.Env, fp: u64): word.Value {
    ns := RequireTemporalInstantNs(env, runtime.ThisArg(&*env, fp)) else {
        return word.Exc
    }
    return FormatInstantStringWord(env, ns, none, FractionalPrecision.Auto)
}

// Temporal 8.3.13 Temporal.Instant.prototype.toJSON (sec-temporal.instant.prototype.tojson)
/// `instant.toJSON()`: formats this instant as a UTC ISO 8601 string with `auto` fractional digits.
export TemporalInstantProtoToJSON(env: mut runtime.Env, fp: u64): word.Value {
    ns := RequireTemporalInstantNs(env, runtime.ThisArg(&*env, fp)) else {
        return word.Exc
    }
    return FormatInstantStringWord(env, ns, none, FractionalPrecision.Auto)
}

// Temporal 8.3.14 Temporal.Instant.prototype.valueOf (sec-temporal.instant.prototype.valueof)
/// `instant.valueOf()`: always throws `TypeError` per ECMA-Temporal.
export TemporalInstantProtoValueOf(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Cannot convert Temporal.Instant to a primitive value")
}

// Temporal 8.3.15 Temporal.Instant.prototype.toZonedDateTimeISO (sec-temporal.instant.prototype.tozoneddatetimeiso)
/// `instant.toZonedDateTimeISO(timeZone)`.
export TemporalInstantProtoToZonedDateTimeISO(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, InstCells, InstantToZonedDateTimeISOIn)
}

InstantToZonedDateTimeISOIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, InstThisSlot, runtime.ThisArg(&*env, fp))
    ns := RequireRootedInstantNs(env, t, InstThisSlot) else {
        return word.Exc
    }
    tz := ToTemporalTimeZoneIdentifier(env, runtime.Arg(&*env, fp, 0)) else {
        return word.Exc
    }
    return CreateTemporalZonedDateTime(env, t, ns, &tz, TemporalCalendarId.Iso8601, word.Undefined, InstProtoSlot, InstArg2Slot, InstBiSlot)
}
