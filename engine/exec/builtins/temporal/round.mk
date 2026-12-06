// Why: Temporal rounding, balancing, totaling, and zoned date-time arithmetic require exact rational and I128 math without f64 drift.
//
// What: BalancedTimeDuration, NegateRoundingMode, RoundNumberToIncrement, RoundNumberToIncrementAsIfPositive, RoundTemporalInstant, BalanceTimeDuration, RationalPartsToF64, RoundRelativeDuration, TotalRelativeDuration, AddZonedDateTime, ZonedDiffRaw, RoundZonedRelativeDuration, TotalZonedRelativeDuration, and RoundYearMonthDifference.
//
// How: Implements all 9 ECMA-Temporal rounding modes in I128 and converts final exact rationals to correctly rounded IEEE-754 f64 using bit-exact integer arithmetic.

import oct_base.num

/// Balanced non-calendar time-duration components returned by `BalanceTimeDuration`.
export struct BalancedTimeDuration {
    /// Whole 24-hour days (non-zero only when balancing to `Day`).
    export days: num.I128
    /// Whole hours.
    export hours: num.I128
    /// Whole minutes.
    export minutes: num.I128
    /// Whole seconds.
    export seconds: num.I128
    /// Whole milliseconds.
    export milliseconds: num.I128
    /// Whole microseconds.
    export microseconds: num.I128
    /// Whole nanoseconds.
    export nanoseconds: num.I128
}

// Temporal 13.10 NegateRoundingMode (sec-temporal-negateroundingmode)
/// Negates directional rounding modes (`ceil` <-> `floor`, `halfCeil` <-> `halfFloor`) for `since`/`subtract`.
export NegateRoundingMode(mode: RoundingMode): RoundingMode {
    return match mode {
        .Ceil { RoundingMode.Floor }
        .Floor { RoundingMode.Ceil }
        .HalfCeil { RoundingMode.HalfFloor }
        .HalfFloor { RoundingMode.HalfCeil }
        _ { mode }
    }
}

// Temporal 13.15 ApplyUnsignedRoundingMode (sec-temporal-applyunsignedroundingmode)
/// Returns `true` iff magnitude should step away from zero (when `as_if_positive == false`) or toward `+inf` (when `as_if_positive == true`).
ShouldStepUp(cmp_half: int, q_is_odd: bool, sign: int, mode: RoundingMode, as_if_positive: bool): bool {
    // When as_if_positive is true, q = floor(x / inc) and r >= 0; "away" means q + 1 (toward +inf),
    // and trunc/expand/halfTrunc/halfExpand behave like floor/ceil/halfFloor/halfCeil.
    if as_if_positive {
        return match mode {
            .Floor | .Trunc { false }
            .Ceil | .Expand { true }
            .HalfFloor | .HalfTrunc { cmp_half > 0 }
            .HalfCeil | .HalfExpand { cmp_half >= 0 }
            .HalfEven { cmp_half > 0 || (cmp_half == 0 && q_is_odd) }
        }
    }
    return match mode {
        .Trunc { false }
        .Expand { true }
        .Floor { sign < 0 }
        .Ceil { sign > 0 }
        .HalfTrunc { cmp_half > 0 }
        .HalfExpand { cmp_half >= 0 }
        .HalfFloor { cmp_half > 0 || (cmp_half == 0 && sign < 0) }
        .HalfCeil { cmp_half > 0 || (cmp_half == 0 && sign > 0) }
        .HalfEven { cmp_half > 0 || (cmp_half == 0 && q_is_odd) }
    }
}

// Temporal 13.13 RoundNumberToIncrement (sec-temporal-roundnumbertoincrement)
/// Rounds exact `I128` mathematical value `x` to a multiple of `increment` (> 0) using `mode` in exact `I128` arithmetic.
export RoundNumberToIncrement(x: num.I128, increment: num.I128, mode: RoundingMode): num.I128DivError!num.I128 {
    if increment.Cmp(num.I128Zero) <= 0 {
        fail num.I128DivByZero
    }
    if increment.Eq(&num.I128One) {
        return x
    }
    // 1. Let quotient be x / increment; Let r1 be abs(trunc(quotient)); Let r2 be abs(quotient - trunc(quotient)).
    tr := try x.DivRem(increment)
    if tr.r.IsZero() {
        return x
    }
    sign := x.Sign()
    abs_r := try tr.r.Abs()
    two_abs_r := try abs_r.Add(abs_r)
    cmp_half := two_abs_r.Cmp(increment)
    q_is_odd := (try tr.q.ModFloorI64(2)) != 0
    if !ShouldStepUp(cmp_half, q_is_odd, sign, mode, false) {
        return try tr.q.Mul(increment)
    }
    q_next := if sign < 0 { try tr.q.Sub(num.I128One) } else { try tr.q.Add(num.I128One) }
    return try q_next.Mul(increment)
}

// Temporal 13.14 RoundNumberToIncrementAsIfPositive (sec-temporal-roundnumbertoincrementasifpositive)
/// Rounds `x` to a multiple of `increment` (> 0) treating `x` as if positive (for epoch instants: `trunc` = `floor`).
export RoundNumberToIncrementAsIfPositive(x: num.I128, increment: num.I128, mode: RoundingMode): num.I128DivError!num.I128 {
    if increment.Cmp(num.I128Zero) <= 0 {
        fail num.I128DivByZero
    }
    if increment.Eq(&num.I128One) {
        return x
    }
    // 1. Let quotient be x / increment; Let r1 be floor(quotient); Let r2 be quotient - r1.
    fl := try x.DivRemFloor(increment)
    if fl.r.IsZero() {
        return x
    }
    two_r := try fl.r.Add(fl.r)
    cmp_half := two_r.Cmp(increment)
    q_is_odd := (try fl.q.ModFloorI64(2)) != 0
    if !ShouldStepUp(cmp_half, q_is_odd, 1, mode, true) {
        return try fl.q.Mul(increment)
    }
    q_next := try fl.q.Add(num.I128One)
    return try q_next.Mul(increment)
}

// Temporal 8.5.7 RoundTemporalInstant (sec-temporal-roundtemporalinstant)
/// Rounds epoch nanoseconds `ns` to `increment` * `unit` using `RoundNumberToIncrementAsIfPositive`.
export RoundTemporalInstant(ns: num.I128, increment: u64, unit: TemporalUnit, mode: RoundingMode): num.I128DivError!num.I128 {
    // 1. Let incrementNs be increment * UnitNanoseconds(unit).
    unit_ns := UnitNanoseconds(unit) else {
        fail num.I128DivByZero
    }
    inc_ns := try num.I128.FromU64(increment).MulI64(unit_ns)
    // 2. Return RoundNumberToIncrementAsIfPositive(ns, incrementNs, roundingMode).
    return try RoundNumberToIncrementAsIfPositive(ns, inc_ns, mode)
}

// Temporal 7.5.14 RoundTimeDurationToIncrement (sec-temporal-roundtimedurationtoincrement)
/// Rounds signed `TimeDuration` `ns` to `increment` * `unit` using `RoundNumberToIncrement`.
export RoundTimeDurationToIncrement(ns: num.I128, increment: u64, unit: TemporalUnit, mode: RoundingMode): num.I128DivError!num.I128 {
    unit_ns := UnitNanoseconds(unit) else {
        fail num.I128DivByZero
    }
    inc_ns := try num.I128.FromU64(increment).MulI64(unit_ns)
    return try RoundNumberToIncrement(ns, inc_ns, mode)
}

// Temporal 7.5.8 TimeDurationFromComponents (sec-temporal-timedurationfromcomponents)
/// Combines exact time duration components into an `I128` nanosecond total, returning `none` if out of `TimeDuration` range.
export TimeDurationFromComponents(
    hours: num.I128,
    minutes: num.I128,
    seconds: num.I128,
    ms: num.I128,
    us: num.I128,
    ns: num.I128,
): ?num.I128 {
    // 1-6. Accumulate in I128 with overflow checking.
    var total := ns
    total = total.Add(us.MulI64(NsPerUs) else { return none }) else { return none }
    total = total.Add(ms.MulI64(NsPerMs) else { return none }) else { return none }
    total = total.Add(seconds.MulI64(NsPerSecond) else { return none }) else { return none }
    total = total.Add(minutes.MulI64(NsPerMinute) else { return none }) else { return none }
    total = total.Add(hours.MulI64(NsPerHour) else { return none }) else { return none }
    if !IsValidTimeDuration(total) {
        return none
    }
    return some(total)
}

// Temporal 7.5.12 BalanceTimeDuration (sec-temporal-balancetimeduration)
/// Balances a signed `TimeDuration` `total_ns` into components up to `largest_unit`, using exact `I128` division.
export BalanceTimeDuration(total_ns: num.I128, largest_unit: TemporalUnit): ?BalancedTimeDuration {
    var rem := total_ns
    var days := num.I128Zero
    var hours := num.I128Zero
    var minutes := num.I128Zero
    var seconds := num.I128Zero
    var ms := num.I128Zero
    var us := num.I128Zero
    if largest_unit == TemporalUnit.Day {
        d := rem.DivRemI64(NsPerDay) else { return none }
        days = d.q
        rem = num.I128.FromI64(d.r)
    }
    if largest_unit == TemporalUnit.Day || largest_unit == TemporalUnit.Hour {
        d := rem.DivRemI64(NsPerHour) else { return none }
        hours = d.q
        rem = num.I128.FromI64(d.r)
    }
    if largest_unit == TemporalUnit.Day || largest_unit == TemporalUnit.Hour || largest_unit == TemporalUnit.Minute {
        d := rem.DivRemI64(NsPerMinute) else { return none }
        minutes = d.q
        rem = num.I128.FromI64(d.r)
    }
    if largest_unit == TemporalUnit.Day || largest_unit == TemporalUnit.Hour || largest_unit == TemporalUnit.Minute || largest_unit == TemporalUnit.Second {
        d := rem.DivRemI64(NsPerSecond) else { return none }
        seconds = d.q
        rem = num.I128.FromI64(d.r)
    }
    if largest_unit == TemporalUnit.Day || largest_unit == TemporalUnit.Hour || largest_unit == TemporalUnit.Minute || largest_unit == TemporalUnit.Second || largest_unit == TemporalUnit.Millisecond {
        d := rem.DivRemI64(NsPerMs) else { return none }
        ms = d.q
        rem = num.I128.FromI64(d.r)
    }
    if largest_unit != TemporalUnit.Nanosecond {
        d := rem.DivRemI64(NsPerUs) else { return none }
        us = d.q
        rem = num.I128.FromI64(d.r)
    }
    return some(BalancedTimeDuration(
        days: days,
        hours: hours,
        minutes: minutes,
        seconds: seconds,
        milliseconds: ms,
        microseconds: us,
        nanoseconds: rem,
    ))
}

/// Converts `BalancedTimeDuration` + calendar fields `(years, months, weeks)` into a `DurationRecord`.
export DurationFromBalanced(years: i64, months: i64, weeks: i64, b: &BalancedTimeDuration): DurationRecord {
    return DurationRecord(
        years: num.I128.FromI64(years),
        months: num.I128.FromI64(months),
        weeks: num.I128.FromI64(weeks),
        days: b.days,
        hours: b.hours,
        minutes: b.minutes,
        seconds: b.seconds,
        milliseconds: b.milliseconds,
        microseconds: b.microseconds,
        nanoseconds: b.nanoseconds,
    )
}

/// Rounds `TimeRecord` to `inc * unit` (`Hour..Nanosecond`), returning `(carry_days, TimeRecord)` in `[0, NsPerDay)`.
export RoundPlainTimeRecord(t: TimeRecord, inc: u64, unit: TemporalUnit, mode: RoundingMode): ?(days: i64, time: TimeRecord) {
    ns := num.I128.FromI64(TimeRecordToNs(t))
    rounded := RoundTimeDurationToIncrement(ns, inc, unit, mode) else { return none }
    dr := rounded.DivRemFloorI64(NsPerDay) else { return none }
    days := dr.q.ToI64() else { return none }
    return some((days: days, time: NsToTimeRecord(dr.r)))
}

/// Rounds `ISODateTime` to `inc * unit` (`Day..Nanosecond`), checking `ISODateTimeWithinLimits`.
export RoundISODateTimeRecord(dt: ISODateTime, inc: u64, unit: TemporalUnit, mode: RoundingMode): ?ISODateTime {
    var carry_days: i64 = 0
    var out_time := MidnightTimeRecord()
    if unit == TemporalUnit.Day {
        ns := num.I128.FromI64(TimeRecordToNs(dt.time))
        rounded := RoundNumberToIncrementAsIfPositive(ns, num.I128.FromI64(NsPerDay), mode) else { return none }
        carry_days = (rounded.DivI64(NsPerDay) else { return none }).ToI64() else { return none }
    } else {
        rt := RoundPlainTimeRecord(dt.time, inc, unit, mode) else { return none }
        carry_days = rt.days
        out_time = rt.time
    }
    next_date := BalanceISODate(dt.date.year, Cast[i64](dt.date.month), Cast[i64](dt.date.day) + carry_days)
    res := ISODateTime(date: next_date, time: out_time)
    if !ISODateTimeWithinLimits(res) {
        return none
    }
    return some(res)
}

// --- Exact integer/I128 rational to IEEE-754 f64 conversion (zero f64 math) ---

CompareU128(ahi: u64, alo: u64, bhi: u64, blo: u64): int {
    if ahi < bhi { return -1 }
    if ahi > bhi { return 1 }
    if alo < blo { return -1 }
    if alo > blo { return 1 }
    return 0
}

Compare2RVsDen(rhi: u64, rlo: u64, dhi: u64, dlo: u64): int {
    carry := (rhi >> 63) != 0
    if carry {
        return 1
    }
    hi2 := (rhi << 1) | (rlo >> 63)
    lo2 := rlo << 1
    return CompareU128(hi2, lo2, dhi, dlo)
}

DoubleAndSub(rhi: u64, rlo: u64, dhi: u64, dlo: u64): (bit: u64, rhi: u64, rlo: u64) {
    carry := (rhi >> 63) != 0
    hi2 := (rhi << 1) | (rlo >> 63)
    lo2 := rlo << 1
    if carry || CompareU128(hi2, lo2, dhi, dlo) >= 0 {
        borrow: u64 = if lo2 < dlo { 1 } else { 0 }
        nlo := lo2 -% dlo
        nhi := hi2 -% dhi -% borrow
        return (bit: 1, rhi: nhi, rlo: nlo)
    }
    return (bit: 0, rhi: hi2, rlo: lo2)
}

HighestBitU64(x: u64): int {
    var v := x
    var bit := -1
    for v != 0 {
        v >>= 1
        bit += 1
    }
    return bit
}

/// Converts exact rational `(-1)^neg * (q + r / den)` (`q >= 0`, `0 <= r < den`, `den > 0`) to correctly rounded IEEE-754 `f64`.
export RationalPartsToF64(neg: bool, q: num.I128, r: num.I128, den: num.I128): f64 {
    sign_bit: u64 = if neg { u64(1) << 63 } else { 0 }
    if q.IsZero() && r.IsZero() {
        return 0.0
    }
    var rhi := Trunc[u64](r.hi)
    var rlo := r.lo
    dhi := Trunc[u64](den.hi)
    dlo := den.lo

    if !q.IsZero() {
        qhi := Trunc[u64](q.hi)
        qlo := q.lo
        var k := if qhi != 0 { 64 + HighestBitU64(qhi) } else { HighestBitU64(qlo) }
        var sig: u64 = 0
        var round_up := false
        if k >= 52 {
            shift := k - 52
            if shift == 0 {
                sig = qlo
                cmp := Compare2RVsDen(rhi, rlo, dhi, dlo)
                round_up = cmp > 0 || (cmp == 0 && (sig & 1) != 0)
            } else {
                if shift < 64 {
                    sig = (qhi << (64 - shift)) | (qlo >> shift)
                } else {
                    sig = qhi >> (shift - 64)
                }
                // Low `shift` bits of (qhi, qlo) vs 2^(shift - 1).
                var rem_hi: u64 = 0
                var rem_lo: u64 = 0
                if shift <= 64 {
                    mask: u64 = if shift == 64 { 0xFFFF_FFFF_FFFF_FFFF } else { (u64(1) << shift) - 1 }
                    rem_lo = qlo & mask
                } else {
                    rem_lo = qlo
                    rem_hi = qhi & ((u64(1) << (shift - 64)) - 1)
                }
                half_bit := shift - 1
                var half_hi: u64 = 0
                var half_lo: u64 = 0
                if half_bit < 64 {
                    half_lo = u64(1) << half_bit
                } else {
                    half_hi = u64(1) << (half_bit - 64)
                }
                cmp_q := CompareU128(rem_hi, rem_lo, half_hi, half_lo)
                if cmp_q > 0 {
                    round_up = true
                } else if cmp_q < 0 {
                    round_up = false
                } else if rhi != 0 || rlo != 0 {
                    round_up = true
                } else {
                    round_up = (sig & 1) != 0
                }
            }
        } else {
            need := 52 - k
            sig = qlo << need
            for i in 0..need {
                step := DoubleAndSub(rhi, rlo, dhi, dlo)
                rhi = step.rhi
                rlo = step.rlo
                if step.bit != 0 {
                    sig |= u64(1) << (need - 1 - i)
                }
            }
            cmp := Compare2RVsDen(rhi, rlo, dhi, dlo)
            round_up = cmp > 0 || (cmp == 0 && (sig & 1) != 0)
        }
        if round_up {
            sig += 1
            if sig == (u64(1) << 53) {
                sig >>= 1
                k += 1
            }
        }
        if k >= 1024 {
            return f64.FromBits(sign_bit | 0x7FF0_0000_0000_0000)
        }
        exp_bits := Trunc[u64](1023 + k) << 52
        return f64.FromBits(sign_bit | exp_bits | (sig & 0x000F_FFFF_FFFF_FFFF))
    }

    // q == 0, 0 < r < den.
    var exp := 0
    for s in 1..1076 {
        step := DoubleAndSub(rhi, rlo, dhi, dlo)
        rhi = step.rhi
        rlo = step.rlo
        if step.bit != 0 {
            exp = -s
            break
        }
    }
    if exp == 0 {
        return 0.0
    }
    if exp >= -1022 {
        var sig := u64(1) << 52
        for i in 0..52 {
            step := DoubleAndSub(rhi, rlo, dhi, dlo)
            rhi = step.rhi
            rlo = step.rlo
            if step.bit != 0 {
                sig |= u64(1) << (51 - i)
            }
        }
        cmp := Compare2RVsDen(rhi, rlo, dhi, dlo)
        if cmp > 0 || (cmp == 0 && (sig & 1) != 0) {
            sig += 1
            if sig == (u64(1) << 53) {
                sig >>= 1
                exp += 1
            }
        }
        exp_bits := Trunc[u64](1023 + exp) << 52
        return f64.FromBits(sign_bit | exp_bits | (sig & 0x000F_FFFF_FFFF_FFFF))
    }
    if exp < -1075 {
        return 0.0
    }
    if exp == -1075 {
        return f64.FromBits(sign_bit | (if rhi != 0 || rlo != 0 { u64(1) } else { 0 }))
    }
    rem_bits := 1074 + exp
    var sig := u64(1) << rem_bits
    for i in 0..rem_bits {
        step := DoubleAndSub(rhi, rlo, dhi, dlo)
        rhi = step.rhi
        rlo = step.rlo
        if step.bit != 0 {
            sig |= u64(1) << (rem_bits - 1 - i)
        }
    }
    cmp := Compare2RVsDen(rhi, rlo, dhi, dlo)
    if cmp > 0 || (cmp == 0 && (sig & 1) != 0) {
        sig += 1
    }
    return f64.FromBits(sign_bit | sig)
}

/// Converts exact `num.I128` to IEEE-754 `f64` with zero `f64` math.
export I128ToF64(x: num.I128): f64 {
    if x.IsZero() {
        return 0.0
    }
    mag := x.Abs() else {
        // -2^127
        return f64.FromBits(0xC7E0_0000_0000_0000)
    }
    return RationalPartsToF64(x.IsNeg(), mag, num.I128Zero, num.I128One)
}

/// Converts exact rational `num_v / den_v` (`den_v > 0`) to IEEE-754 `f64` with zero `f64` math.
export RationalI128ToF64(num_v: num.I128, den_v: num.I128): f64 {
    if num_v.IsZero() {
        return 0.0
    }
    neg := num_v.IsNeg() != den_v.IsNeg()
    a := num_v.Abs() else { return 0.0 }
    b := den_v.Abs() else { return 0.0 }
    dr := a.DivRem(b) else { return 0.0 }
    return RationalPartsToF64(neg, dr.q, dr.r, b)
}

/// Computes `ISODateTime` after adding `(years, months, weeks, days)` and `time_ns` (relative to `iso_dt`), checking `ISODateTimeWithinLimits`.
export AddISODateTimeAndDuration(iso_dt: ISODateTime, d: &DurationRecord): ?ISODateTime {
    if DurationSign(d) == 0 {
        return some(iso_dt)
    }
    years := d.years.ToI64() else { return none }
    months := d.months.ToI64() else { return none }
    weeks := d.weeks.ToI64() else { return none }
    days := d.days.ToI64() else { return none }
    time_ns := DurationToTimeNs(d) else { return none }

    tod_total := num.I128.FromI64(TimeRecordToNs(iso_dt.time)).Add(time_ns) else { return none }
    dr := tod_total.DivRemFloorI64(NsPerDay) else { return none }
    carry_days := dr.q.ToI64() else { return none }
    total_days := days + carry_days
    end_date := ISODateAddRaw(iso_dt.date, years, months, weeks, total_days, TemporalOverflow.Constrain) else {
        return none
    }
    res := ISODateTime(date: end_date, time: NsToTimeRecord(dr.r))
    if !ISODateTimeWithinLimits(res) {
        return none
    }
    return some(res)
}

/// Computes exact `I128` epoch nanoseconds for `ISODateTime` after adding `d` (`AddISODateTimeAndDuration`), or `none` on overflow.
AddDurationEpochNs(iso_dt: ISODateTime, d: &DurationRecord): ?num.I128 {
    end_dt := AddISODateTimeAndDuration(iso_dt, d) else { return none }
    ns := GetUTCEpochNanoseconds(end_dt) else { return none }
    return some(ns)
}

/// Adds `n` units of `unit` (`Year`, `Month`, or `Week`) to `d` in `iso8601` and verifies `ISODateWithinLimits`.
AddSingleCalendarUnit(d: ISODate, unit: TemporalUnit, n: i64): ?ISODate {
    return match unit {
        .Year { ISODateAdd(d, n, 0, 0, 0, TemporalOverflow.Constrain) }
        .Month { ISODateAdd(d, 0, n, 0, 0, TemporalOverflow.Constrain) }
        .Week { ISODateAdd(d, 0, 0, n, 0, TemporalOverflow.Constrain) }
        _ { none }
    }
}

// Temporal 7.5.24 RoundRelativeDuration (sec-temporal-roundrelativeduration)
/// Rounds `d` (with optional Plain `rel_opt` `ISODateTime`) to `inc * smallest_unit` under `mode`, balancing up to `largest_unit`.
export RoundRelativeDuration(
    d: &DurationRecord,
    rel_opt: ?ISODateTime,
    largest_unit: TemporalUnit,
    smallest_unit: TemporalUnit,
    inc: u64,
    mode: RoundingMode,
): ?DurationRecord {
    // 1. Fast path: no calendar units (years, months, weeks == 0) and largest/smallest <= Day.
    no_cal := d.years.IsZero() && d.months.IsZero() && d.weeks.IsZero()
    if no_cal && u8(largest_unit) >= u8(TemporalUnit.Day) && u8(smallest_unit) >= u8(TemporalUnit.Day) {
        total_ns := DurationToTotalTimeNs(d) else { return none }
        var rounded := total_ns
        if smallest_unit == TemporalUnit.Day {
            inc_ns := num.I128.FromU64(inc).MulI64(NsPerDay) else { return none }
            rounded = RoundNumberToIncrement(total_ns, inc_ns, mode) else { return none }
        } else {
            rounded = RoundTimeDurationToIncrement(total_ns, inc, smallest_unit, mode) else { return none }
        }
        if !IsValidTimeDuration(rounded) {
            return none
        }
        bal := BalanceTimeDuration(rounded, largest_unit) else { return none }
        out := DurationFromBalanced(0, 0, 0, &bal)
        if !IsValidDuration(&out) {
            return none
        }
        return some(out)
    }

    // 2. Without relativeTo: disallowed whenever calendar units exist or smallestUnit/largestUnit is a calendar unit.
    iso_dt := rel_opt else {
        if !no_cal || IsDateUnit(smallest_unit) || u8(largest_unit) <= u8(TemporalUnit.Week) {
            return none
        }
        time_ns := DurationToTimeNs(d) else { return none }
        rounded := RoundTimeDurationToIncrement(time_ns, inc, smallest_unit, mode) else { return none }
        if !IsValidTimeDuration(rounded) {
            return none
        }
        bal_unit := if IsTimeUnit(largest_unit) { largest_unit } else { TemporalUnit.Hour }
        bal := BalanceTimeDuration(rounded, bal_unit) else { return none }
        out := DurationRecord(
            years: d.years,
            months: d.months,
            weeks: d.weeks,
            days: d.days.Add(bal.days) else { return none },
            hours: bal.hours,
            minutes: bal.minutes,
            seconds: bal.seconds,
            milliseconds: bal.milliseconds,
            microseconds: bal.microseconds,
            nanoseconds: bal.nanoseconds,
        )
        if !IsValidDuration(&out) {
            return none
        }
        return some(out)
    }

    // 3. Relative to a PlainDate / PlainDateTime (`iso_dt`).
    start_ns := GetUTCEpochNanoseconds(iso_dt) else { return none }
    end_dt := AddISODateTimeAndDuration(iso_dt, d) else { return none }
    end_ns := GetUTCEpochNanoseconds(end_dt) else { return none }
    diff_ns := end_ns.Sub(start_ns) else { return none }
    sign := diff_ns.Sign()

    // 3a. Target unit <= Day (`largest_unit >= Day` and `smallest_unit >= Day`): purely day/time difference.
    if u8(largest_unit) >= u8(TemporalUnit.Day) && u8(smallest_unit) >= u8(TemporalUnit.Day) {
        if !IsValidTimeDuration(diff_ns) {
            return none
        }
        var rounded := diff_ns
        if smallest_unit == TemporalUnit.Day {
            inc_ns := num.I128.FromU64(inc).MulI64(NsPerDay) else { return none }
            rounded = RoundNumberToIncrement(diff_ns, inc_ns, mode) else { return none }
        } else {
            rounded = RoundTimeDurationToIncrement(diff_ns, inc, smallest_unit, mode) else { return none }
        }
        if !IsValidTimeDuration(rounded) {
            return none
        }
        bal := BalanceTimeDuration(rounded, largest_unit) else { return none }
        out := DurationFromBalanced(0, 0, 0, &bal)
        if !IsValidDuration(&out) {
            return none
        }
        return some(out)
    }

    // 3b. Calendar smallestUnit (`Year`, `Month`, or `Week`): NudgeToCalendarUnit.
    if smallest_unit == TemporalUnit.Year || smallest_unit == TemporalUnit.Month || smallest_unit == TemporalUnit.Week {
        if sign == 0 {
            return some(ZeroDurationRecord())
        }
        diff := DifferenceISODateTime(iso_dt, end_dt, smallest_unit) else { return none }
        whole: i64 = match smallest_unit {
            .Year { diff.years }
            .Month { diff.months }
            _ { diff.weeks }
        }
        inc_i64 := Trunc[i64](inc)
        r1 := (whole / inc_i64) * inc_i64
        r2 := r1 + Cast[i64](sign) * inc_i64
        d1 := AddSingleCalendarUnit(iso_dt.date, smallest_unit, r1) else { return none }
        d2 := AddSingleCalendarUnit(iso_dt.date, smallest_unit, r2) else { return none }
        ns1 := GetUTCEpochNanoseconds(ISODateTime(date: d1, time: iso_dt.time)) else { return none }
        ns2 := GetUTCEpochNanoseconds(ISODateTime(date: d2, time: iso_dt.time)) else { return none }
        span := (ns2.Sub(ns1) else { return none }).Abs() else { return none }
        if span.IsZero() {
            return none
        }
        rem := (end_ns.Sub(ns1) else { return none }).Abs() else { return none }
        two_rem := rem.Add(rem) else { return none }
        cmp_half := two_rem.Cmp(span)
        q_abs := r1 / inc_i64
        q_is_odd := (q_abs % 2) != 0
        chosen_date := if ShouldStepUp(cmp_half, q_is_odd, sign, mode, false) { d2 } else { d1 }
        if !ISODateTimeWithinLimits(ISODateTime(date: chosen_date, time: iso_dt.time)) {
            return none
        }
        final_cal := CalendarISODateUntil(iso_dt.date, chosen_date, largest_unit)
        bal0 := BalancedTimeDuration(days: num.I128.FromI64(final_cal.days), hours: num.I128Zero, minutes: num.I128Zero, seconds: num.I128Zero, milliseconds: num.I128Zero, microseconds: num.I128Zero, nanoseconds: num.I128Zero)
        out := DurationFromBalanced(final_cal.years, final_cal.months, final_cal.weeks, &bal0)
        if !IsValidDuration(&out) {
            return none
        }
        return some(out)
    }

    // 3c. Calendar largestUnit (`Year`, `Month`, or `Week`) with `Day` or time smallestUnit.
    // Round the remainder days+time after calendar units, then re-difference from iso_dt to capture month/week rollovers.
    diff_cal := DifferenceISODateTime(iso_dt, end_dt, largest_unit) else { return none }
    cal_base_date := ISODateAddRaw(iso_dt.date, diff_cal.years, diff_cal.months, diff_cal.weeks, 0, TemporalOverflow.Constrain) else {
        return none
    }
    rem_total := (num.I128.FromI64(diff_cal.days).MulI64(NsPerDay) else { return none }).Add(diff_cal.time_ns) else { return none }
    var rounded_rem := rem_total
    if smallest_unit == TemporalUnit.Day {
        inc_ns := num.I128.FromU64(inc).MulI64(NsPerDay) else { return none }
        rounded_rem = RoundNumberToIncrement(rem_total, inc_ns, mode) else { return none }
    } else {
        rounded_rem = RoundTimeDurationToIncrement(rem_total, inc, smallest_unit, mode) else { return none }
    }
    cal_base_ns := GetUTCEpochNanoseconds(ISODateTime(date: cal_base_date, time: iso_dt.time)) else { return none }
    target_ns := cal_base_ns.Add(rounded_rem) else { return none }
    target_dt := GetISODateTimeFor(target_ns, 0) else { return none }
    if !ISODateTimeWithinLimits(target_dt) {
        return none
    }
    re_diff := DifferenceISODateTime(iso_dt, target_dt, largest_unit) else { return none }
    bal := BalanceTimeDuration(re_diff.time_ns, TemporalUnit.Hour) else { return none }
    out := DurationRecord(
        years: num.I128.FromI64(re_diff.years),
        months: num.I128.FromI64(re_diff.months),
        weeks: num.I128.FromI64(re_diff.weeks),
        days: num.I128.FromI64(re_diff.days),
        hours: bal.hours,
        minutes: bal.minutes,
        seconds: bal.seconds,
        milliseconds: bal.milliseconds,
        microseconds: bal.microseconds,
        nanoseconds: bal.nanoseconds,
    )
    if !IsValidDuration(&out) {
        return none
    }
    return some(out)
}

// Temporal 7.5.25 TotalRelativeDuration (sec-temporal-totalrelativeduration)
/// Computes exact `Duration.prototype.total` result as correctly rounded IEEE-754 `f64` (zero `f64` math).
export TotalRelativeDuration(d: &DurationRecord, rel_opt: ?ISODateTime, unit: TemporalUnit): ?f64 {
    no_cal := d.years.IsZero() && d.months.IsZero() && d.weeks.IsZero()
    iso_dt := rel_opt else {
        if !no_cal || unit == TemporalUnit.Year || unit == TemporalUnit.Month || unit == TemporalUnit.Week {
            return none
        }
        total_ns := DurationToTotalTimeNs(d) else { return none }
        unit_ns: i64 = if unit == TemporalUnit.Day { NsPerDay } else { UnitNanoseconds(unit) else { return none } }
        return some(RationalI128ToF64(total_ns, num.I128.FromI64(unit_ns)))
    }

    start_ns := GetUTCEpochNanoseconds(iso_dt) else { return none }
    end_dt := AddISODateTimeAndDuration(iso_dt, d) else { return none }
    end_ns := GetUTCEpochNanoseconds(end_dt) else { return none }
    diff_ns := end_ns.Sub(start_ns) else { return none }
    if unit == TemporalUnit.Day || IsTimeUnit(unit) {
        unit_ns: i64 = if unit == TemporalUnit.Day { NsPerDay } else { UnitNanoseconds(unit) else { return none } }
        return some(RationalI128ToF64(diff_ns, num.I128.FromI64(unit_ns)))
    }
    sign := diff_ns.Sign()
    if sign == 0 {
        return some(0.0)
    }
    diff := DifferenceISODateTime(iso_dt, end_dt, unit) else { return none }
    whole: i64 = match unit {
        .Year { diff.years }
        .Month { diff.months }
        _ { diff.weeks }
    }
    d1 := AddSingleCalendarUnit(iso_dt.date, unit, whole) else { return none }
    d2 := AddSingleCalendarUnit(iso_dt.date, unit, whole + Cast[i64](sign)) else { return none }
    ns1 := GetUTCEpochNanoseconds(ISODateTime(date: d1, time: iso_dt.time)) else { return none }
    ns2 := GetUTCEpochNanoseconds(ISODateTime(date: d2, time: iso_dt.time)) else { return none }
    span := (ns2.Sub(ns1) else { return none }).Abs() else { return none }
    if span.IsZero() {
        return none
    }
    rem := (end_ns.Sub(ns1) else { return none }).Abs() else { return none }
    whole_abs := if whole < 0 { -whole } else { whole }
    return some(RationalPartsToF64(sign < 0, num.I128.FromI64(whole_abs), rem, span))
}

// --- ZonedDateTime & PlainYearMonth Exact Arithmetic (`Temporal` 6.5, 7.5, 9.5) ---

// Temporal 6.5.5 AddZonedDateTime (sec-temporal-addzoneddatetime)
/// Adds (or subtracts when `is_sub == true`) `d` to `(epoch_ns, tz)` in exact `I128` + TZif arithmetic.
export AddZonedDateTime(
    epoch_ns: num.I128,
    tz: &TimeZoneInfo,
    d: &DurationRecord,
    overflow: TemporalOverflow,
    is_sub: bool,
): ?num.I128 {
    var years := d.years.ToI64() else { return none }
    var months := d.months.ToI64() else { return none }
    var weeks := d.weeks.ToI64() else { return none }
    var days := d.days.ToI64() else { return none }
    var time_ns := DurationToTimeNs(d) else { return none }
    if is_sub {
        years = -years
        months = -months
        weeks = -weeks
        days = -days
        time_ns = time_ns.Neg() else { return none }
    }
    if years == 0 && months == 0 && weeks == 0 && days == 0 {
        res := epoch_ns.Add(time_ns) else { return none }
        if !IsValidEpochNanoseconds(res) {
            return none
        }
        return some(res)
    }
    off_ns := GetTimeZoneOffsetNanoseconds(tz, epoch_ns) else { return none }
    iso_dt := GetISODateTimeFor(epoch_ns, off_ns) else { return none }
    added_date := ISODateAdd(iso_dt.date, years, months, weeks, days, overflow) else { return none }
    inter_dt := ISODateTime(date: added_date, time: iso_dt.time)
    inter_ns := GetEpochNanosecondsFor(tz, inter_dt, TemporalDisambiguation.Compatible) else { return none }
    res := inter_ns.Add(time_ns) else { return none }
    if !IsValidEpochNanoseconds(res) {
        return none
    }
    return some(res)
}

/// Raw result of `DifferenceZonedDateTimeRaw`.
export struct ZonedDiffRaw {
    export years: i64
    export months: i64
    export weeks: i64
    export days: i64
    export time_ns: num.I128
}

// Temporal 6.5.6 DifferenceZonedDateTime (sec-temporal-differencezoneddatetime)
/// Computes exact `Duration` components from `ns1` to `ns2` in `tz` up to `largest_unit` without overshooting.
export DifferenceZonedDateTimeRaw(
    ns1: num.I128,
    ns2: num.I128,
    tz: &TimeZoneInfo,
    largest_unit: TemporalUnit,
): ?ZonedDiffRaw {
    if ns1.Eq(&ns2) {
        return some(ZonedDiffRaw(years: 0, months: 0, weeks: 0, days: 0, time_ns: num.I128Zero))
    }
    if IsTimeUnit(largest_unit) {
        diff_ns := ns2.Sub(ns1) else { return none }
        return some(ZonedDiffRaw(years: 0, months: 0, weeks: 0, days: 0, time_ns: diff_ns))
    }
    sign := ns2.Cmp(ns1)
    off1 := GetTimeZoneOffsetNanoseconds(tz, ns1) else { return none }
    off2 := GetTimeZoneOffsetNanoseconds(tz, ns2) else { return none }
    dt1 := GetISODateTimeFor(ns1, off1) else { return none }
    dt2 := GetISODateTimeFor(ns2, off2) else { return none }

    for adj in 0..5 {
        target_date := BalanceISODate(dt2.date.year, Cast[i64](dt2.date.month), Cast[i64](dt2.date.day) - Cast[i64](sign) * Cast[i64](adj))
        dd := CalendarISODateUntil(dt1.date, target_date, largest_unit)
        if (sign > 0 && (dd.years < 0 || dd.months < 0 || dd.weeks < 0 || dd.days < 0)) || (sign < 0 && (dd.years > 0 || dd.months > 0 || dd.weeks > 0 || dd.days > 0)) {
            return some(ZonedDiffRaw(years: 0, months: 0, weeks: 0, days: 0, time_ns: ns2.Sub(ns1) else { return none }))
        }
        var mid_ns := ns1
        if dd.years != 0 || dd.months != 0 || dd.weeks != 0 || dd.days != 0 {
            cand_date := ISODateAddRaw(dt1.date, dd.years, dd.months, dd.weeks, dd.days, TemporalOverflow.Constrain) else { return none }
            mid_ns = GetEpochNanosecondsFor(tz, ISODateTime(date: cand_date, time: dt1.time), TemporalDisambiguation.Compatible) else { return none }
        }
        if (sign > 0 && mid_ns.Cmp(ns2) <= 0) || (sign < 0 && mid_ns.Cmp(ns2) >= 0) {
            t_ns := ns2.Sub(mid_ns) else { return none }
            return some(ZonedDiffRaw(years: dd.years, months: dd.months, weeks: dd.weeks, days: dd.days, time_ns: t_ns))
        }
    }
    return some(ZonedDiffRaw(years: 0, months: 0, weeks: 0, days: 0, time_ns: ns2.Sub(ns1) else { return none }))
}

AddUnitOrDays(d: ISODate, unit: TemporalUnit, n: i64): ?ISODate {
    if unit == TemporalUnit.Day {
        return ISODateAdd(d, 0, 0, 0, n, TemporalOverflow.Constrain)
    }
    return AddSingleCalendarUnit(d, unit, n)
}

ZonedDiffToDuration(raw: &ZonedDiffRaw, bal_unit: TemporalUnit): ?DurationRecord {
    bal := BalanceTimeDuration(raw.time_ns, bal_unit) else { return none }
    out := DurationRecord(
        years: num.I128.FromI64(raw.years),
        months: num.I128.FromI64(raw.months),
        weeks: num.I128.FromI64(raw.weeks),
        days: num.I128.FromI64(raw.days).Add(bal.days) else { return none },
        hours: bal.hours,
        minutes: bal.minutes,
        seconds: bal.seconds,
        milliseconds: bal.milliseconds,
        microseconds: bal.microseconds,
        nanoseconds: bal.nanoseconds,
    )
    if !IsValidDuration(&out) {
        return none
    }
    return some(out)
}

// Temporal 7.5.24 RoundRelativeDuration (ZonedDateTime branch)
/// Rounds `d` relative to `ZonedDateTime(epoch_ns, tz)` to `inc * smallest_unit` under `mode`, balancing up to `largest_unit`.
export RoundZonedRelativeDuration(
    d: &DurationRecord,
    epoch_ns: num.I128,
    tz: &TimeZoneInfo,
    largest_unit: TemporalUnit,
    smallest_unit: TemporalUnit,
    inc: u64,
    mode: RoundingMode,
): ?DurationRecord {
    end_ns := AddZonedDateTime(epoch_ns, tz, d, TemporalOverflow.Constrain, false) else { return none }
    diff_ns := end_ns.Sub(epoch_ns) else { return none }
    sign := diff_ns.Sign()

    // 1. Both largest and smallest are time units -> exact instant arithmetic.
    if IsTimeUnit(largest_unit) && IsTimeUnit(smallest_unit) {
        if !IsValidTimeDuration(diff_ns) {
            return none
        }
        rounded := RoundTimeDurationToIncrement(diff_ns, inc, smallest_unit, mode) else { return none }
        if !IsValidTimeDuration(rounded) {
            return none
        }
        bal := BalanceTimeDuration(rounded, largest_unit) else { return none }
        out := DurationFromBalanced(0, 0, 0, &bal)
        if !IsValidDuration(&out) {
            return none
        }
        return some(out)
    }

    off0 := GetTimeZoneOffsetNanoseconds(tz, epoch_ns) else { return none }
    dt0 := GetISODateTimeFor(epoch_ns, off0) else { return none }

    // 2. smallestUnit is Year, Month, or Week -> NudgeToCalendarUnit.
    if smallest_unit == TemporalUnit.Year || smallest_unit == TemporalUnit.Month || smallest_unit == TemporalUnit.Week {
        if sign == 0 {
            return some(ZeroDurationRecord())
        }
        diff := DifferenceZonedDateTimeRaw(epoch_ns, end_ns, tz, smallest_unit) else { return none }
        whole: i64 = match smallest_unit {
            .Year { diff.years }
            .Month { diff.months }
            _ { diff.weeks }
        }
        inc_i64 := Trunc[i64](inc)
        r1 := (whole / inc_i64) * inc_i64
        r2 := r1 + Cast[i64](sign) * inc_i64
        d1 := AddSingleCalendarUnit(dt0.date, smallest_unit, r1) else { return none }
        d2 := AddSingleCalendarUnit(dt0.date, smallest_unit, r2) else { return none }
        ns1 := if r1 == 0 {
            epoch_ns
        } else {
            GetEpochNanosecondsFor(tz, ISODateTime(date: d1, time: dt0.time), TemporalDisambiguation.Compatible) else { return none }
        }
        ns2 := GetEpochNanosecondsFor(tz, ISODateTime(date: d2, time: dt0.time), TemporalDisambiguation.Compatible) else { return none }
        span := (ns2.Sub(ns1) else { return none }).Abs() else { return none }
        if span.IsZero() {
            return none
        }
        rem := (end_ns.Sub(ns1) else { return none }).Abs() else { return none }
        two_rem := rem.Add(rem) else { return none }
        cmp_half := two_rem.Cmp(span)
        q_abs := r1 / inc_i64
        q_is_odd := (q_abs % 2) != 0
        chosen_ns := if ShouldStepUp(cmp_half, q_is_odd, sign, mode, false) { ns2 } else { ns1 }
        re := DifferenceZonedDateTimeRaw(epoch_ns, chosen_ns, tz, largest_unit) else { return none }
        return ZonedDiffToDuration(&re, TemporalUnit.Hour)
    }

    // 3. smallestUnit is Day -> NudgeToDayOrTime on days.
    if smallest_unit == TemporalUnit.Day {
        if sign == 0 {
            return some(ZeroDurationRecord())
        }
        diff := DifferenceZonedDateTimeRaw(epoch_ns, end_ns, tz, largest_unit) else { return none }
        inc_i64 := Trunc[i64](inc)
        r1 := (diff.days / inc_i64) * inc_i64
        r2 := r1 + Cast[i64](sign) * inc_i64
        d1 := ISODateAdd(dt0.date, diff.years, diff.months, diff.weeks, r1, TemporalOverflow.Constrain) else { return none }
        d2 := ISODateAdd(dt0.date, diff.years, diff.months, diff.weeks, r2, TemporalOverflow.Constrain) else { return none }
        ns1 := if diff.years == 0 && diff.months == 0 && diff.weeks == 0 && r1 == 0 {
            epoch_ns
        } else {
            GetEpochNanosecondsFor(tz, ISODateTime(date: d1, time: dt0.time), TemporalDisambiguation.Compatible) else { return none }
        }
        ns2 := GetEpochNanosecondsFor(tz, ISODateTime(date: d2, time: dt0.time), TemporalDisambiguation.Compatible) else { return none }
        span := (ns2.Sub(ns1) else { return none }).Abs() else { return none }
        if span.IsZero() {
            return none
        }
        rem := (end_ns.Sub(ns1) else { return none }).Abs() else { return none }
        two_rem := rem.Add(rem) else { return none }
        cmp_half := two_rem.Cmp(span)
        q_abs := r1 / inc_i64
        q_is_odd := (q_abs % 2) != 0
        chosen_ns := if ShouldStepUp(cmp_half, q_is_odd, sign, mode, false) { ns2 } else { ns1 }
        re := DifferenceZonedDateTimeRaw(epoch_ns, chosen_ns, tz, largest_unit) else { return none }
        return ZonedDiffToDuration(&re, TemporalUnit.Hour)
    }

    // 4. largestUnit <= Day and smallestUnit is a time unit.
    diff := DifferenceZonedDateTimeRaw(epoch_ns, end_ns, tz, largest_unit) else { return none }
    if diff.time_ns.IsZero() {
        return ZonedDiffToDuration(&diff, TemporalUnit.Hour)
    }
    rounded_t := RoundTimeDurationToIncrement(diff.time_ns, inc, smallest_unit, mode) else { return none }
    cal_date := ISODateAdd(dt0.date, diff.years, diff.months, diff.weeks, diff.days, TemporalOverflow.Constrain) else { return none }
    mid_ns := if diff.years == 0 && diff.months == 0 && diff.weeks == 0 && diff.days == 0 {
        epoch_ns
    } else {
        GetEpochNanosecondsFor(tz, ISODateTime(date: cal_date, time: dt0.time), TemporalDisambiguation.Compatible) else { return none }
    }
    next_date := BalanceISODate(cal_date.year, Cast[i64](cal_date.month), Cast[i64](cal_date.day) + Cast[i64](sign))
    next_ns := GetEpochNanosecondsFor(tz, ISODateTime(date: next_date, time: dt0.time), TemporalDisambiguation.Compatible) else { return none }
    day_span := (next_ns.Sub(mid_ns) else { return none }).Abs() else { return none }
    abs_rt := rounded_t.Abs() else { return none }
    if abs_rt.Cmp(day_span) >= 0 {
        re := DifferenceZonedDateTimeRaw(epoch_ns, next_ns, tz, largest_unit) else { return none }
        return ZonedDiffToDuration(&re, TemporalUnit.Hour)
    }
    adj_diff := ZonedDiffRaw(years: diff.years, months: diff.months, weeks: diff.weeks, days: diff.days, time_ns: rounded_t)
    return ZonedDiffToDuration(&adj_diff, TemporalUnit.Hour)
}

// Temporal 7.5.25 TotalRelativeDuration (ZonedDateTime branch)
/// Computes exact `Duration.prototype.total` relative to `ZonedDateTime(epoch_ns, tz)` (zero `f64` math).
export TotalZonedRelativeDuration(
    d: &DurationRecord,
    epoch_ns: num.I128,
    tz: &TimeZoneInfo,
    unit: TemporalUnit,
): ?f64 {
    end_ns := AddZonedDateTime(epoch_ns, tz, d, TemporalOverflow.Constrain, false) else { return none }
    diff_ns := end_ns.Sub(epoch_ns) else { return none }
    if IsTimeUnit(unit) {
        unit_ns := UnitNanoseconds(unit) else { return none }
        return some(RationalI128ToF64(diff_ns, num.I128.FromI64(unit_ns)))
    }
    sign := diff_ns.Sign()
    off0 := GetTimeZoneOffsetNanoseconds(tz, epoch_ns) else { return none }
    dt0 := GetISODateTimeFor(epoch_ns, off0) else { return none }
    if sign == 0 {
        // ECMA-Temporal checks 1-unit reachability from relativeTo even for zero durations.
        d2 := AddUnitOrDays(dt0.date, unit, 1) else { return none }
        _ = GetEpochNanosecondsFor(tz, ISODateTime(date: d2, time: dt0.time), TemporalDisambiguation.Compatible) else { return none }
        return some(0.0)
    }
    diff := DifferenceZonedDateTimeRaw(epoch_ns, end_ns, tz, unit) else { return none }
    whole: i64 = match unit {
        .Year { diff.years }
        .Month { diff.months }
        .Week { diff.weeks }
        _ { diff.days }
    }
    d1 := AddUnitOrDays(dt0.date, unit, whole) else { return none }
    d2 := AddUnitOrDays(dt0.date, unit, whole + Cast[i64](sign)) else { return none }
    ns1 := if whole == 0 {
        epoch_ns
    } else {
        GetEpochNanosecondsFor(tz, ISODateTime(date: d1, time: dt0.time), TemporalDisambiguation.Compatible) else { return none }
    }
    ns2 := GetEpochNanosecondsFor(tz, ISODateTime(date: d2, time: dt0.time), TemporalDisambiguation.Compatible) else { return none }
    span := (ns2.Sub(ns1) else { return none }).Abs() else { return none }
    if span.IsZero() {
        return none
    }
    rem := (end_ns.Sub(ns1) else { return none }).Abs() else { return none }
    whole_abs := if whole < 0 { -whole } else { whole }
    return some(RationalPartsToF64(sign < 0, num.I128.FromI64(whole_abs), rem, span))
}

/// Computes `PlainYearMonth.until` / `since` difference with exact `Year`/`Month` rounding (`ISOYearMonthWithinLimits`).
export RoundYearMonthDifference(
    ym1: ISODate,
    ym2: ISODate,
    largest_unit: TemporalUnit,
    smallest_unit: TemporalUnit,
    inc: u64,
    mode: RoundingMode,
): ?DurationRecord {
    d1 := ISODate(year: ym1.year, month: ym1.month, day: 1)
    d2 := ISODate(year: ym2.year, month: ym2.month, day: 1)
    dd := CalendarISODateUntil(d1, d2, largest_unit)
    if smallest_unit == TemporalUnit.Month && inc == 1 {
        return some(DurationRecord(
            years: num.I128.FromI64(dd.years),
            months: num.I128.FromI64(dd.months),
            weeks: num.I128Zero,
            days: num.I128Zero,
            hours: num.I128Zero,
            minutes: num.I128Zero,
            seconds: num.I128Zero,
            milliseconds: num.I128Zero,
            microseconds: num.I128Zero,
            nanoseconds: num.I128Zero,
        ))
    }
    sign := CompareISODate(d2, d1)
    if sign == 0 {
        return some(ZeroDurationRecord())
    }
    diff := CalendarISODateUntil(d1, d2, smallest_unit)
    whole: i64 = if smallest_unit == TemporalUnit.Year { diff.years } else { diff.months }
    inc_i64 := Trunc[i64](inc)
    r1 := (whole / inc_i64) * inc_i64
    r2 := r1 + Cast[i64](sign) * inc_i64
    b1 := if smallest_unit == TemporalUnit.Year {
        ISODateAddRaw(d1, r1, 0, 0, 0, TemporalOverflow.Constrain) else { return none }
    } else {
        ISODateAddRaw(d1, 0, r1, 0, 0, TemporalOverflow.Constrain) else { return none }
    }
    b2 := if smallest_unit == TemporalUnit.Year {
        ISODateAddRaw(d1, r2, 0, 0, 0, TemporalOverflow.Constrain) else { return none }
    } else {
        ISODateAddRaw(d1, 0, r2, 0, 0, TemporalOverflow.Constrain) else { return none }
    }
    if !ISOYearMonthWithinLimits(b1.year, b1.month) || !ISOYearMonthWithinLimits(b2.year, b2.month) {
        return none
    }
    ns1 := GetUTCEpochNanoseconds(ISODateTime(date: b1, time: MidnightTimeRecord())) else { return none }
    ns2 := GetUTCEpochNanoseconds(ISODateTime(date: b2, time: MidnightTimeRecord())) else { return none }
    end_ns := GetUTCEpochNanoseconds(ISODateTime(date: d2, time: MidnightTimeRecord())) else { return none }
    span := (ns2.Sub(ns1) else { return none }).Abs() else { return none }
    if span.IsZero() {
        return none
    }
    rem := (end_ns.Sub(ns1) else { return none }).Abs() else { return none }
    two_rem := rem.Add(rem) else { return none }
    cmp_half := two_rem.Cmp(span)
    q_abs := r1 / inc_i64
    q_is_odd := (q_abs % 2) != 0
    chosen := if ShouldStepUp(cmp_half, q_is_odd, sign, mode, false) { b2 } else { b1 }
    if !ISOYearMonthWithinLimits(chosen.year, chosen.month) {
        return none
    }
    final_cal := CalendarISODateUntil(d1, chosen, largest_unit)
    return some(DurationRecord(
        years: num.I128.FromI64(final_cal.years),
        months: num.I128.FromI64(final_cal.months),
        weeks: num.I128Zero,
        days: num.I128Zero,
        hours: num.I128Zero,
        minutes: num.I128Zero,
        seconds: num.I128Zero,
        milliseconds: num.I128Zero,
        microseconds: num.I128Zero,
        nanoseconds: num.I128Zero,
    ))
}
