// Why: Temporal constructors and methods parse options objects, validate units/increments/rounding modes, and coerce numbers without precision loss.
//
// What: SecondsPrecision, FiniteIntegralDoubleToI128, NumberWordToExactIntegralI128, FiniteDoubleTruncToI128, I128ToNumberWord, option readers, calendar/time-zone coercions, and ToTemporalDurationRecord helpers.
//
// How: Decodes IEEE-754 f64 bit patterns directly into I128 for exact truncation/integrality checks and reads string bytes from WTF-8 spans.

import oct_base.num
import oct_heap.word
import runtime

/// Result of `ToSecondsStringPrecisionRecord` for `Temporal.Instant.prototype.toString`.
export struct SecondsPrecision {
    /// Formatting precision (`Minute`, `Auto`, or `Digits0..Digits9`).
    export precision: FractionalPrecision
    /// Rounding unit (`Minute`, `Second`, `Millisecond`, `Microsecond`, or `Nanosecond`).
    export unit: TemporalUnit
    /// Rounding increment (`1`, `10`, or `100`).
    export increment: u64
}

/// Converts IEEE-754 `f64` `x` (without `f64` math) to exact `I128` iff `x` is a finite integral number within `I128` range.
export FiniteIntegralDoubleToI128(x: f64): ?num.I128 {
    raw := x.Bits()
    neg := (raw >> 63) != 0
    be := Cast[int]((raw >> 52) & 0x7FF)
    frac := raw & 0x000F_FFFF_FFFF_FFFF
    if be == 0x7FF {
        return none
    }
    if be == 0 {
        return if frac == 0 { some(num.I128Zero) } else { none }
    }
    exp := be - 1023
    if exp < 0 || exp >= 127 {
        return none
    }
    mant := (u64(1) << 52) | frac
    if exp <= 52 {
        shift := 52 - exp
        mask := (u64(1) << shift) - 1
        if (mant & mask) != 0 {
            return none
        }
        mag := mant >> shift
        v := num.I128.FromU64(mag)
        if neg {
            nv := v.Neg() else { return none }
            return some(nv)
        }
        return some(v)
    }
    shift := exp - 52
    var hi: u64 = 0
    var lo: u64 = 0
    if shift < 64 {
        lo = mant << shift
        hi = mant >> (64 - shift)
    } else {
        hi = mant << (shift - 64)
    }
    if hi > 0x7FFF_FFFF_FFFF_FFFF {
        return none
    }
    mag := num.I128.FromWords(Trunc[i64](hi), lo)
    if neg {
        nmag := mag.Neg() else { return none }
        return some(nmag)
    }
    return some(mag)
}

/// Converts Number word `v` (`Int32` or `Double`) to exact `I128` iff finite and integral (zero `f64` math).
export NumberWordToExactIntegralI128(v: word.Value): ?num.I128 {
    if word.IsInt32(v) {
        return some(num.I128.FromI64(i64(word.UnboxInt32(v))))
    }
    return FiniteIntegralDoubleToI128(word.UnboxDouble(v))
}

/// Truncates finite IEEE-754 `f64` `x` toward zero (`trunc(x)`) into exact `I128` (zero `f64` math), or `none` if non-finite or outside `I128`.
export FiniteDoubleTruncToI128(x: f64): ?num.I128 {
    raw := x.Bits()
    neg := (raw >> 63) != 0
    be := Cast[int]((raw >> 52) & 0x7FF)
    frac := raw & 0x000F_FFFF_FFFF_FFFF
    if be == 0x7FF {
        return none
    }
    if be == 0 {
        return some(num.I128Zero)
    }
    exp := be - 1023
    if exp < 0 {
        return some(num.I128Zero)
    }
    if exp >= 127 {
        return none
    }
    mant := (u64(1) << 52) | frac
    var hi: u64 = 0
    var lo: u64 = 0
    if exp <= 52 {
        lo = mant >> (52 - exp)
    } else {
        shift := exp - 52
        if shift < 64 {
            lo = mant << shift
            hi = mant >> (64 - shift)
        } else {
            hi = mant << (shift - 64)
        }
    }
    if hi > 0x7FFF_FFFF_FFFF_FFFF {
        return none
    }
    mag := num.I128.FromWords(Trunc[i64](hi), lo)
    if neg {
        nmag := mag.Neg() else { return none }
        return some(nmag)
    }
    return some(mag)
}

/// Converts exact `num.I128` into a JS Number word (`Int32` when in `i32` range, else bit-exact `Double`, zero `f64` math).
export I128ToNumberWord(v: num.I128): word.Value {
    i := v.ToI64() else { return word.Box(I128ToF64(v)) }
    if i >= -2_147_483_648 && i <= 2_147_483_647 {
        return word.BoxInt32(Trunc[i32](i))
    }
    return word.Box(I128ToF64(v))
}

// Temporal 13.3 ToIntegerWithTruncation (sec-tointegerwithtruncation)
/// Converts `arg` via `ToNumber` and truncates toward zero in exact `I128`, throwing `RangeError` if non-finite.
export ToIntegerWithTruncation(env: mut runtime.Env, arg: word.Value): ?num.I128 {
    nw := runtime.ToNumber(env, arg)
    if word.IsSentinel(nw) {
        return none
    }
    if word.IsInt32(nw) {
        return some(num.I128.FromI64(i64(word.UnboxInt32(nw))))
    }
    iv := FiniteDoubleTruncToI128(word.UnboxDouble(nw)) else {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal integer argument must be finite")
        return none
    }
    return some(iv)
}

// Temporal 13.4 ToPositiveIntegerWithTruncation (sec-topositiveintegerwithtruncation)
/// Converts `arg` via `ToIntegerWithTruncation`, throwing `RangeError` if `<= 0`.
export ToPositiveIntegerWithTruncation(env: mut runtime.Env, arg: word.Value): ?num.I128 {
    iv := ToIntegerWithTruncation(env, arg) else { return none }
    if iv.Sign() <= 0 {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal positive integer argument must be > 0")
        return none
    }
    return some(iv)
}

// Temporal 13.5 ToIntegerIfIntegral (sec-tointegerifintegral)
/// Converts `arg` via `ToNumber`, throwing `RangeError` if non-finite or fractional.
export ToIntegerIfIntegral(env: mut runtime.Env, arg: word.Value): ?num.I128 {
    nw := runtime.ToNumber(env, arg)
    if word.IsSentinel(nw) {
        return none
    }
    iv := NumberWordToExactIntegralI128(nw) else {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal integer argument must be a finite integer")
        return none
    }
    return some(iv)
}

/// Truncates finite IEEE-754 `f64` `x` toward zero (`trunc(x)`) into `i64` iff `|x| <= i64.Max` (for `GetRoundingIncrementOption`).
FiniteDoubleTruncToI64(x: f64): ?i64 {
    raw := x.Bits()
    neg := (raw >> 63) != 0
    be := Cast[int]((raw >> 52) & 0x7FF)
    frac := raw & 0x000F_FFFF_FFFF_FFFF
    if be == 0x7FF {
        return none
    }
    if be == 0 {
        return some(0)
    }
    exp := be - 1023
    if exp < 0 {
        return some(0)
    }
    if exp >= 63 {
        return none
    }
    mant := (u64(1) << 52) | frac
    mag: u64 = if exp <= 52 { mant >> (52 - exp) } else { mant << (exp - 52) }
    sm := Trunc[i64](mag)
    return some(if neg { -sm } else { sm })
}

/// Floors finite IEEE-754 `f64` `x` toward `-inf` (`floor(x)`) into `i64` iff in `[0, 9]`-sized bounds (`|x| < 2^62`).
FiniteDoubleFloorSmall(x: f64): ?i64 {
    raw := x.Bits()
    neg := (raw >> 63) != 0
    be := Cast[int]((raw >> 52) & 0x7FF)
    frac := raw & 0x000F_FFFF_FFFF_FFFF
    if be == 0x7FF {
        return none
    }
    if be == 0 {
        return some(if neg && frac != 0 { -1 } else { 0 })
    }
    exp := be - 1023
    if exp < 0 {
        return some(if neg { -1 } else { 0 })
    }
    if exp >= 52 {
        return FiniteDoubleTruncToI64(x)
    }
    shift := 52 - exp
    mask := (u64(1) << shift) - 1
    has_frac := (frac & mask) != 0
    mant := (u64(1) << 52) | frac
    t := Trunc[i64](mant >> shift)
    if neg {
        return some(if has_frac { -t - 1 } else { -t })
    }
    return some(t)
}

/// Converts JS String cell in `str_word` (`word.IsString(str_word)`) to flat byte slice via `env.s.Flattened`.
export StringWordBytes(env: mut runtime.Env, str_word: word.Value): ?[]u8 {
    r := env.s.Flattened(word.RefIndex(str_word)) else {
        return none
    }
    cl := env.s.Cells()
    span := cl.SpanIn(r) else {
        return none
    }
    return cl.SpanBytes(span)
}

// ECMA-262 7.3.36 GetOptionsObject (sec-getoptionsobject)
/// Validates `arg` (`undefined` or Object) and roots normalized options (`undefined` stays `undefined`) into `t[out_slot]`.
export GetOptionsObject(env: mut runtime.Env, t: &runtime.Temps, arg: word.Value, out_slot: u64): bool {
    if word.IsUndefined(arg) {
        t.Store(mut *env.vs, out_slot, word.Undefined)
        return true
    }
    if word.IsObject(arg) {
        t.Store(mut *env.vs, out_slot, arg)
        return true
    }
    _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Options must be an object or undefined")
    return false
}

/// Reads named property `prop_name` on `t[opts_slot]` (returns `word.Undefined` when `t[opts_slot]` is `undefined`).
export GetOptionProperty(env: mut runtime.Env, t: &runtime.Temps, opts_slot: u64, prop_name: str): word.Value {
    opts := t.Load(&*env.vs, opts_slot)
    if word.IsUndefined(opts) {
        return word.Undefined
    }
    if !word.IsObject(opts) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Options must be an object or undefined")
    }
    atom := env.s.InternBytes(env.atoms, prop_name.AsBytes()) else {
        return runtime.InternalIn(env)
    }
    return runtime.GenericGetNamed(env, t.Load(&*env.vs, opts_slot), atom)
}

// Temporal 13.18 / 13.21 GetTemporalUnitValuedOption (sec-gettemporalunitvaluedoption)
/// Convert a unit name here. Validate its applicability only after reading the other options.
GetTemporalUnitOption(
    env: mut runtime.Env,
    t: &runtime.Temps,
    opts_slot: u64,
    prop_name: str,
    required: bool,
): ?TemporalUnit {
    raw := GetOptionProperty(env, t, opts_slot, prop_name)
    if word.IsSentinel(raw) {
        return none
    }
    if word.IsUndefined(raw) {
        if required {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Missing required Temporal unit option")
            return none
        }
        return some(TemporalUnit.Unset)
    }
    sv := runtime.ToString(env, raw)
    if word.IsSentinel(sv) {
        return none
    }
    b := StringWordBytes(env, sv) else {
        _ = runtime.InternalIn(env)
        return none
    }
    u := ParseTemporalUnit(b) else {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid Temporal unit")
        return none
    }
    return some(u)
}

// Temporal 13.43 GetDifferenceSettings (sec-temporal-getdifferencesettings)
// All six since/until pairs use a contiguous interval of units. Its
// finest unit is also the default smallestUnit. A known but inapplicable
// unit must not hide an abrupt completion from a later getter.
GetDifferenceSettings(
    env: mut runtime.Env, t: &runtime.Temps, opts: u64,
    coarsest: TemporalUnit, finest: TemporalUnit, default_largest: TemporalUnit,
): ?(largest: TemporalUnit, smallest: TemporalUnit, inc: u64, mode: RoundingMode) {
    // 2-5. Get and coerce each option in alphabetical order.
    var largest := GetTemporalUnitOption(env, t, opts, "largestUnit", false) else { return none }
    inc := GetRoundingIncrementOption(env, t, opts) else { return none }
    mode := GetRoundingModeOption(env, t, opts, RoundingMode.Trunc) else { return none }
    var smallest := GetTemporalUnitOption(env, t, opts, "smallestUnit", false) else { return none }

    // 6-14. Resolve the defaults, then require coarsest..largest..smallest..finest.
    if smallest == TemporalUnit.Unset {
        smallest = finest
    }
    if largest == TemporalUnit.Unset || largest == TemporalUnit.Auto {
        largest = LargerOfTwoTemporalUnits(default_largest, smallest)
    }
    if u8(largest) < u8(coarsest) || u8(smallest) > u8(finest) || u8(largest) > u8(smallest) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid units for Temporal difference")
        return none
    }
    // 15-18. The caller applies the sign for since when computing its difference.
    if !ValidateTemporalRoundingIncrement(env, inc, TimeUnitDividend(smallest), false) {
        return none
    }
    return some((largest: largest, smallest: smallest, inc: inc, mode: mode))
}

// Temporal 13.25 GetTemporalOverflowOption (sec-temporal-gettemporaloverflowoption)
/// Reads `"overflow"` option (`"constrain"` or `"reject"`), defaulting to `Constrain`.
export GetTemporalOverflowOption(env: mut runtime.Env, t: &runtime.Temps, opts_slot: u64): ?TemporalOverflow {
    raw := GetOptionProperty(env, t, opts_slot, "overflow")
    if word.IsSentinel(raw) {
        return none
    }
    if word.IsUndefined(raw) {
        return some(TemporalOverflow.Constrain)
    }
    sv := runtime.ToString(env, raw)
    if word.IsSentinel(sv) {
        return none
    }
    b := StringWordBytes(env, sv) else {
        _ = runtime.InternalIn(env)
        return none
    }
    if BytesEq(b, b"constrain") {
        return some(TemporalOverflow.Constrain)
    }
    if BytesEq(b, b"reject") {
        return some(TemporalOverflow.Reject)
    }
    _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid Temporal overflow option")
    return none
}

// Temporal 13.27 GetTemporalShowCalendarNameOption (sec-temporal-gettemporalshowcalendarnameoption)
/// Reads `"calendarName"` option (`"auto"`, `"always"`, `"never"`, or `"critical"`), defaulting to `Auto`.
export GetTemporalCalendarNameOption(env: mut runtime.Env, t: &runtime.Temps, opts_slot: u64): ?TemporalCalendarName {
    raw := GetOptionProperty(env, t, opts_slot, "calendarName")
    if word.IsSentinel(raw) {
        return none
    }
    if word.IsUndefined(raw) {
        return some(TemporalCalendarName.Auto)
    }
    sv := runtime.ToString(env, raw)
    if word.IsSentinel(sv) {
        return none
    }
    b := StringWordBytes(env, sv) else {
        _ = runtime.InternalIn(env)
        return none
    }
    if BytesEq(b, b"auto") {
        return some(TemporalCalendarName.Auto)
    }
    if BytesEq(b, b"always") {
        return some(TemporalCalendarName.Always)
    }
    if BytesEq(b, b"never") {
        return some(TemporalCalendarName.Never)
    }
    if BytesEq(b, b"critical") {
        return some(TemporalCalendarName.Critical)
    }
    _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid Temporal calendarName option")
    return none
}

// Temporal 13.26 GetTemporalDisambiguationOption (sec-temporal-gettemporaldisambiguationoption)
/// Reads `"disambiguation"` option (`"compatible"`, `"earlier"`, `"later"`, `"reject"`), defaulting to `Compatible`.
export GetTemporalDisambiguationOption(env: mut runtime.Env, t: &runtime.Temps, opts_slot: u64): ?TemporalDisambiguation {
    raw := GetOptionProperty(env, t, opts_slot, "disambiguation")
    if word.IsSentinel(raw) {
        return none
    }
    if word.IsUndefined(raw) {
        return some(TemporalDisambiguation.Compatible)
    }
    sv := runtime.ToString(env, raw)
    if word.IsSentinel(sv) {
        return none
    }
    b := StringWordBytes(env, sv) else {
        _ = runtime.InternalIn(env)
        return none
    }
    if BytesEq(b, b"compatible") {
        return some(TemporalDisambiguation.Compatible)
    }
    if BytesEq(b, b"earlier") {
        return some(TemporalDisambiguation.Earlier)
    }
    if BytesEq(b, b"later") {
        return some(TemporalDisambiguation.Later)
    }
    if BytesEq(b, b"reject") {
        return some(TemporalDisambiguation.Reject)
    }
    _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid Temporal disambiguation option")
    return none
}

// Temporal 13.28 GetTemporalOffsetOption (sec-temporal-gettemporaloffsetoption)
/// Reads `"offset"` option (`"prefer"`, `"use"`, `"ignore"`, `"reject"`), defaulting to `fallback`.
export GetTemporalOffsetOption(env: mut runtime.Env, t: &runtime.Temps, opts_slot: u64, fallback: TemporalOffsetOption): ?TemporalOffsetOption {
    raw := GetOptionProperty(env, t, opts_slot, "offset")
    if word.IsSentinel(raw) {
        return none
    }
    if word.IsUndefined(raw) {
        return some(fallback)
    }
    sv := runtime.ToString(env, raw)
    if word.IsSentinel(sv) {
        return none
    }
    b := StringWordBytes(env, sv) else {
        _ = runtime.InternalIn(env)
        return none
    }
    if BytesEq(b, b"prefer") {
        return some(TemporalOffsetOption.Prefer)
    }
    if BytesEq(b, b"use") {
        return some(TemporalOffsetOption.Use)
    }
    if BytesEq(b, b"ignore") {
        return some(TemporalOffsetOption.Ignore)
    }
    if BytesEq(b, b"reject") {
        return some(TemporalOffsetOption.Reject)
    }
    _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid Temporal offset option")
    return none
}

// Temporal 13.29 GetTemporalShowOffsetOption (sec-temporal-gettemporalshowoffsetoption)
/// Reads `"offset"` display option (`"auto"` or `"never"`), defaulting to `Auto`.
export GetZonedOffsetDisplayOption(env: mut runtime.Env, t: &runtime.Temps, opts_slot: u64): ?ZonedOffsetDisplay {
    raw := GetOptionProperty(env, t, opts_slot, "offset")
    if word.IsSentinel(raw) {
        return none
    }
    if word.IsUndefined(raw) {
        return some(ZonedOffsetDisplay.Auto)
    }
    sv := runtime.ToString(env, raw)
    if word.IsSentinel(sv) {
        return none
    }
    b := StringWordBytes(env, sv) else {
        _ = runtime.InternalIn(env)
        return none
    }
    if BytesEq(b, b"auto") {
        return some(ZonedOffsetDisplay.Auto)
    }
    if BytesEq(b, b"never") {
        return some(ZonedOffsetDisplay.Never)
    }
    _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid Temporal offset display option")
    return none
}

// Temporal 13.30 GetTemporalShowTimeZoneNameOption (sec-temporal-gettemporalshowtimezonenameoption)
/// Reads `"timeZoneName"` option (`"auto"`, `"never"`, `"critical"`), defaulting to `Auto`.
export GetZonedTimeZoneNameOption(env: mut runtime.Env, t: &runtime.Temps, opts_slot: u64): ?ZonedTimeZoneNameDisplay {
    raw := GetOptionProperty(env, t, opts_slot, "timeZoneName")
    if word.IsSentinel(raw) {
        return none
    }
    if word.IsUndefined(raw) {
        return some(ZonedTimeZoneNameDisplay.Auto)
    }
    sv := runtime.ToString(env, raw)
    if word.IsSentinel(sv) {
        return none
    }
    b := StringWordBytes(env, sv) else {
        _ = runtime.InternalIn(env)
        return none
    }
    if BytesEq(b, b"auto") {
        return some(ZonedTimeZoneNameDisplay.Auto)
    }
    if BytesEq(b, b"never") {
        return some(ZonedTimeZoneNameDisplay.Never)
    }
    if BytesEq(b, b"critical") {
        return some(ZonedTimeZoneNameDisplay.Critical)
    }
    _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid Temporal timeZoneName option")
    return none
}

// Temporal 13.32 GetDirectionOption (sec-temporal-getdirectionoption)
/// Reads required `"direction"` option (`"next"` or `"previous"`), throwing `RangeError` if `undefined` or unrecognized.
export GetDirectionOption(env: mut runtime.Env, t: &runtime.Temps, opts_slot: u64): ?TransitionDirection {
    raw := GetOptionProperty(env, t, opts_slot, "direction")
    if word.IsSentinel(raw) {
        return none
    }
    if word.IsUndefined(raw) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Missing required 'direction' option")
        return none
    }
    sv := runtime.ToString(env, raw)
    if word.IsSentinel(sv) {
        return none
    }
    b := StringWordBytes(env, sv) else {
        _ = runtime.InternalIn(env)
        return none
    }
    if BytesEq(b, b"next") {
        return some(TransitionDirection.Next)
    }
    if BytesEq(b, b"previous") {
        return some(TransitionDirection.Previous)
    }
    _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid Temporal direction option")
    return none
}

// Temporal 12.1.2 CanonicalizeCalendar (sec-temporal-canonicalizecalendar)
/// Validates `str_w` (`word.IsString`) as `"iso8601"` (ASCII case-insensitive), throwing `RangeError` otherwise.
export CanonicalizeCalendarString(env: mut runtime.Env, str_w: word.Value): ?TemporalCalendarId {
    b := StringWordBytes(env, str_w) else {
        _ = runtime.InternalIn(env)
        return none
    }
    if BytesAsciiLowerEq(b, b"iso8601") {
        return some(TemporalCalendarId.Iso8601)
    }
    _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Unsupported or invalid Temporal calendar")
    return none
}

// Temporal 12.3.2 ToTemporalCalendarIdentifier (sec-temporal-totemporalcalendaridentifier)
/// Resolves `cal_arg` (Temporal object with `[[Calendar]]`, calendar ID, or ISO string) into `TemporalCalendarId`, or throws `TypeError`/`RangeError`.
export ToTemporalCalendarIdentifier(env: mut runtime.Env, cal_arg: word.Value): ?TemporalCalendarId {
    if word.IsString(cal_arg) {
        b := StringWordBytes(env, cal_arg) else {
            _ = runtime.InternalIn(env)
            return none
        }
        _ = ParseTemporalCalendarString(b) else {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Unsupported or invalid Temporal calendar")
            return none
        }
        return some(TemporalCalendarId.Iso8601)
    }
    if !word.IsObject(cal_arg) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Temporal calendar must be a string or calendar-bearing Temporal object")
        return none
    }
    idx := word.RefIndex(cal_arg)
    var h := runtime.HeapOf(mut *env.s)
    if env.ss.GetShape(h.ShapeId(idx)).instance_type == InstantInstanceType {
        tag := h.LoadValue(idx, InstantCellBytes, OffInstantTag)
        if tag == MagicTemporalPlainDate || tag == MagicTemporalPlainDateTime || tag == MagicTemporalPlainYearMonth || tag == MagicTemporalPlainMonthDay || tag == MagicTemporalZonedDateTime {
            return some(TemporalCalendarId.Iso8601)
        }
    }
    _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Temporal calendar must be a string or calendar-bearing Temporal object")
    return none
}

// Temporal 13.19 GetRoundingModeOption (sec-getroundingmodeoption)
/// Reads the `"roundingMode"` option, defaulting to `fallback` when absent/`undefined`.
export GetRoundingModeOption(env: mut runtime.Env, t: &runtime.Temps, opts_slot: u64, fallback: RoundingMode): ?RoundingMode {
    raw := GetOptionProperty(env, t, opts_slot, "roundingMode")
    if word.IsSentinel(raw) {
        return none
    }
    if word.IsUndefined(raw) {
        return some(fallback)
    }
    sv := runtime.ToString(env, raw)
    if word.IsSentinel(sv) {
        return none
    }
    b := StringWordBytes(env, sv) else {
        _ = runtime.InternalIn(env)
        return none
    }
    mode := ParseRoundingMode(b) else {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid Temporal roundingMode")
        return none
    }
    return some(mode)
}

// Temporal 13.20 GetRoundingIncrementOption (sec-getroundingincrementoption)
/// Reads the `"roundingIncrement"` option (`1..10^9`), defaulting to `1` when absent/`undefined`.
export GetRoundingIncrementOption(env: mut runtime.Env, t: &runtime.Temps, opts_slot: u64): ?u64 {
    raw := GetOptionProperty(env, t, opts_slot, "roundingIncrement")
    if word.IsSentinel(raw) {
        return none
    }
    if word.IsUndefined(raw) {
        return some(1)
    }
    num_w := runtime.ToNumber(env, raw)
    if word.IsSentinel(num_w) {
        return none
    }
    var inc: i64 = 0
    if word.IsInt32(num_w) {
        inc = i64(word.UnboxInt32(num_w))
    } else {
        inc = FiniteDoubleTruncToI64(word.UnboxDouble(num_w)) else {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid roundingIncrement")
            return none
        }
    }
    if inc < 1 || inc > 1_000_000_000 {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "roundingIncrement out of range")
        return none
    }
    return some(Trunc[u64](inc))
}

// Temporal 13.22 ValidateTemporalRoundingIncrement (sec-validatetemporalroundingincrement)
/// Validates `increment` divides `dividend` (when `some`), strictly `< dividend` iff `!inclusive`.
export ValidateTemporalRoundingIncrement(env: mut runtime.Env, increment: u64, dividend_opt: ?i64, inclusive: bool): bool {
    if d_raw := dividend_opt {
        d := Trunc[u64](d_raw)
        ok := if inclusive { increment <= d && (d % increment) == 0 } else { increment < d && (d % increment) == 0 }
        if !ok {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "roundingIncrement must divide unit maximum")
            return false
        }
    }
    return true
}

// Temporal 13.38 ToSecondsStringPrecisionRecord (sec-tosecondsstringprecisionrecord)
/// Reads `"fractionalSecondDigits"` option (`"auto"` or `0..9`), returning `FractionalPrecision` (`Minute` not allowed here).
export GetFractionalSecondDigitsOption(env: mut runtime.Env, t: &runtime.Temps, opts_slot: u64): ?FractionalPrecision {
    raw := GetOptionProperty(env, t, opts_slot, "fractionalSecondDigits")
    if word.IsSentinel(raw) {
        return none
    }
    if word.IsUndefined(raw) {
        return some(FractionalPrecision.Auto)
    }
    if word.IsNumber(raw) {
        var digits: i64 = -1
        if word.IsInt32(raw) {
            digits = i64(word.UnboxInt32(raw))
        } else {
            digits = FiniteDoubleFloorSmall(word.UnboxDouble(raw)) else {
                _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid fractionalSecondDigits")
                return none
            }
        }
        return match digits {
            0 { some(FractionalPrecision.Digits0) }
            1 { some(FractionalPrecision.Digits1) }
            2 { some(FractionalPrecision.Digits2) }
            3 { some(FractionalPrecision.Digits3) }
            4 { some(FractionalPrecision.Digits4) }
            5 { some(FractionalPrecision.Digits5) }
            6 { some(FractionalPrecision.Digits6) }
            7 { some(FractionalPrecision.Digits7) }
            8 { some(FractionalPrecision.Digits8) }
            9 { some(FractionalPrecision.Digits9) }
            _ {
                _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "fractionalSecondDigits must be 0..9 or 'auto'")
                none
            }
        }
    }
    sv := runtime.ToString(env, raw)
    if word.IsSentinel(sv) {
        return none
    }
    b := StringWordBytes(env, sv) else {
        _ = runtime.InternalIn(env)
        return none
    }
    if BytesEq(b, b"auto") {
        return some(FractionalPrecision.Auto)
    }
    _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "fractionalSecondDigits string must be 'auto'")
    return none
}

/// Resolves `ToSecondsStringPrecisionRecord(smallestUnit, fractionalPrecision)`.
export ResolveSecondsStringPrecision(smallest: TemporalUnit, frac: FractionalPrecision): SecondsPrecision {
    if smallest != TemporalUnit.Unset {
        return match smallest {
            .Minute { SecondsPrecision(precision: FractionalPrecision.Minute, unit: TemporalUnit.Minute, increment: 1) }
            .Second { SecondsPrecision(precision: FractionalPrecision.Digits0, unit: TemporalUnit.Second, increment: 1) }
            .Millisecond { SecondsPrecision(precision: FractionalPrecision.Digits3, unit: TemporalUnit.Millisecond, increment: 1) }
            .Microsecond { SecondsPrecision(precision: FractionalPrecision.Digits6, unit: TemporalUnit.Microsecond, increment: 1) }
            _ { SecondsPrecision(precision: FractionalPrecision.Digits9, unit: TemporalUnit.Nanosecond, increment: 1) }
        }
    }
    return match frac {
        .Auto { SecondsPrecision(precision: FractionalPrecision.Auto, unit: TemporalUnit.Nanosecond, increment: 1) }
        .Digits0 { SecondsPrecision(precision: FractionalPrecision.Digits0, unit: TemporalUnit.Second, increment: 1) }
        .Digits1 { SecondsPrecision(precision: FractionalPrecision.Digits1, unit: TemporalUnit.Millisecond, increment: 100) }
        .Digits2 { SecondsPrecision(precision: FractionalPrecision.Digits2, unit: TemporalUnit.Millisecond, increment: 10) }
        .Digits3 { SecondsPrecision(precision: FractionalPrecision.Digits3, unit: TemporalUnit.Millisecond, increment: 1) }
        .Digits4 { SecondsPrecision(precision: FractionalPrecision.Digits4, unit: TemporalUnit.Microsecond, increment: 100) }
        .Digits5 { SecondsPrecision(precision: FractionalPrecision.Digits5, unit: TemporalUnit.Microsecond, increment: 10) }
        .Digits6 { SecondsPrecision(precision: FractionalPrecision.Digits6, unit: TemporalUnit.Microsecond, increment: 1) }
        .Digits7 { SecondsPrecision(precision: FractionalPrecision.Digits7, unit: TemporalUnit.Nanosecond, increment: 100) }
        .Digits8 { SecondsPrecision(precision: FractionalPrecision.Digits8, unit: TemporalUnit.Nanosecond, increment: 10) }
        _ { SecondsPrecision(precision: FractionalPrecision.Digits9, unit: TemporalUnit.Nanosecond, increment: 1) }
    }
}

/// Reads an optional duration property field (returning `0` when `undefined`), verifying finite integer (`I128`, no `f64` math).
ReadDurationField(env: mut runtime.Env, t: &runtime.Temps, obj_slot: u64, name: str, any_defined: mut bool): ?num.I128 {
    atom := env.s.InternBytes(env.atoms, name.AsBytes()) else {
        _ = runtime.InternalIn(env)
        return none
    }
    raw := runtime.GenericGetNamed(env, t.Load(&*env.vs, obj_slot), atom)
    if word.IsSentinel(raw) {
        return none
    }
    if word.IsUndefined(raw) {
        return some(num.I128Zero)
    }
    *any_defined = true
    num_w := runtime.ToNumber(env, raw)
    if word.IsSentinel(num_w) {
        return none
    }
    iv := NumberWordToExactIntegralI128(num_w) else {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Duration field must be a finite integer")
        return none
    }
    return some(iv)
}

// Temporal 7.5.17 ToTemporalDuration (sec-temporal-totemporalduration)
/// Converts `t[arg_slot]` (`Temporal.Duration`, Duration-like Object, or ISO Duration String) into a validated `DurationRecord`.
/// Reads Object properties strictly alphabetically: `days, hours, microseconds, milliseconds, minutes, months, nanoseconds, seconds, weeks, years`.
export ToTemporalDurationRecordFull(env: mut runtime.Env, t: &runtime.Temps, arg_slot: u64): ?DurationRecord {
    item := t.Load(&*env.vs, arg_slot)
    if word.IsObject(item) {
        if IsTemporalDuration(env, t.Load(&*env.vs, arg_slot)) {
            return RequireTemporalDuration(env, t.Load(&*env.vs, arg_slot))
        }
        var any_def := false
        days := ReadDurationField(env, t, arg_slot, "days", mut any_def) else { return none }
        hours := ReadDurationField(env, t, arg_slot, "hours", mut any_def) else { return none }
        us := ReadDurationField(env, t, arg_slot, "microseconds", mut any_def) else { return none }
        ms := ReadDurationField(env, t, arg_slot, "milliseconds", mut any_def) else { return none }
        minutes := ReadDurationField(env, t, arg_slot, "minutes", mut any_def) else { return none }
        months := ReadDurationField(env, t, arg_slot, "months", mut any_def) else { return none }
        ns := ReadDurationField(env, t, arg_slot, "nanoseconds", mut any_def) else { return none }
        seconds := ReadDurationField(env, t, arg_slot, "seconds", mut any_def) else { return none }
        weeks := ReadDurationField(env, t, arg_slot, "weeks", mut any_def) else { return none }
        years := ReadDurationField(env, t, arg_slot, "years", mut any_def) else { return none }
        if !any_def {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Duration-like object must define at least one duration property")
            return none
        }
        rec := DurationRecord(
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
        if !IsValidDuration(&rec) {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal duration is invalid or out of range")
            return none
        }
        return some(rec)
    }
    if word.IsString(item) {
        b := StringWordBytes(env, item) else {
            _ = runtime.InternalIn(env)
            return none
        }
        d := ParseTemporalDurationRecord(b) else {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid Temporal duration string")
            return none
        }
        return some(d)
    }
    _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Duration must be an object or string")
    return none
}

// Temporal 7.5.17 ToTemporalDuration (sec-temporal-totemporalduration)
/// Converts `item` (`Temporal.Duration`, Duration-like Object, or ISO Duration String) into a validated `ParsedDuration`.
export ToTemporalDurationRecord(env: mut runtime.Env, t: &runtime.Temps, arg_slot: u64): ?ParsedDuration {
    rec := ToTemporalDurationRecordFull(env, t, arg_slot) else { return none }
    time_ns := DurationToTimeNs(&rec) else {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Temporal duration out of range")
        return none
    }
    return some(ParsedDuration(years: rec.years, months: rec.months, weeks: rec.weeks, days: rec.days, time_ns: time_ns))
}

// Temporal 11.6.12 ToTemporalTimeZoneIdentifier (sec-temporal-totemporaltimezoneidentifier)
/// Resolves `tz_arg` (String identifier, ISO string, or `Temporal.ZonedDateTime`) into `TimeZoneInfo`.
export ToTemporalTimeZoneIdentifier(env: mut runtime.Env, tz_arg: word.Value): ?TimeZoneInfo {
    if word.IsObject(tz_arg) {
        if tz := TryGetZonedDateTimeTimeZone(env, tz_arg) {
            return some(tz)
        }
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Temporal time zone must be a string or Temporal.ZonedDateTime")
        return none
    }
    if !word.IsString(tz_arg) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Temporal time zone must be a string")
        return none
    }
    b := StringWordBytes(env, tz_arg) else {
        _ = runtime.InternalIn(env)
        return none
    }
    tz := ParseTemporalTimeZoneString(b) else {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid Temporal time zone")
        return none
    }
    return some(tz)
}

/// Parses a strict String-only time zone identifier (`ParseTimeZoneIdentifier`) for `new Temporal.ZonedDateTime(ns, tz, cal?)`.
export ParseTimeZoneIdentifierArg(env: mut runtime.Env, tz_arg: word.Value): ?TimeZoneInfo {
    if !word.IsString(tz_arg) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Temporal.ZonedDateTime timeZone must be a string")
        return none
    }
    b := StringWordBytes(env, tz_arg) else {
        _ = runtime.InternalIn(env)
        return none
    }
    tz := ParseTimeZoneIdentifier(b) else {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid Temporal time zone identifier")
        return none
    }
    return some(tz)
}
