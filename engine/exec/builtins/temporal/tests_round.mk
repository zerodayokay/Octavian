// Why: I128 rounding and duration balancing must match all 9 ECMA-Temporal rounding modes on positive, negative, and tie inputs.
//
// What: Unit tests for RoundNumberToIncrement, RoundNumberToIncrementAsIfPositive, NegateRoundingMode, and BalanceTimeDuration.
//
// How: Covers every rounding mode across positive and negative half-ties and negative-epoch truncation.

import oct_base.num

IsRoundMatch(x: i64, inc: i64, mode: RoundingMode, expected: i64): bool {
    // INVARIANT temporal-test-round-1: unit test helper only runs on valid positive increments
    got := RoundNumberToIncrement(num.I128.FromI64(x), num.I128.FromI64(inc), mode).Must()
    return got.Eq(&num.I128.FromI64(expected))
}

IsRoundPosMatch(x: i64, inc: i64, mode: RoundingMode, expected: i64): bool {
    // INVARIANT temporal-test-round-2: unit test helper only runs on valid positive increments
    got := RoundNumberToIncrementAsIfPositive(num.I128.FromI64(x), num.I128.FromI64(inc), mode).Must()
    return got.Eq(&num.I128.FromI64(expected))
}

test "temporal: RoundNumberToIncrement covers all 9 modes on positive and negative ties" {
    // Positive half-tie: +15 rounded to increment 10
    Assert(IsRoundMatch(15, 10, RoundingMode.Ceil, 20))
    Assert(IsRoundMatch(15, 10, RoundingMode.Floor, 10))
    Assert(IsRoundMatch(15, 10, RoundingMode.Expand, 20))
    Assert(IsRoundMatch(15, 10, RoundingMode.Trunc, 10))
    Assert(IsRoundMatch(15, 10, RoundingMode.HalfCeil, 20))
    Assert(IsRoundMatch(15, 10, RoundingMode.HalfFloor, 10))
    Assert(IsRoundMatch(15, 10, RoundingMode.HalfExpand, 20))
    Assert(IsRoundMatch(15, 10, RoundingMode.HalfTrunc, 10))
    Assert(IsRoundMatch(15, 10, RoundingMode.HalfEven, 20)) // quotient 1 is odd -> 2

    // Even quotient positive half-tie: +25 rounded to increment 10
    Assert(IsRoundMatch(25, 10, RoundingMode.HalfEven, 20)) // quotient 2 is even -> 2

    // Negative half-tie: -15 rounded to increment 10
    Assert(IsRoundMatch(-15, 10, RoundingMode.Ceil, -10))
    Assert(IsRoundMatch(-15, 10, RoundingMode.Floor, -20))
    Assert(IsRoundMatch(-15, 10, RoundingMode.Expand, -20))
    Assert(IsRoundMatch(-15, 10, RoundingMode.Trunc, -10))
    Assert(IsRoundMatch(-15, 10, RoundingMode.HalfCeil, -10))
    Assert(IsRoundMatch(-15, 10, RoundingMode.HalfFloor, -20))
    Assert(IsRoundMatch(-15, 10, RoundingMode.HalfExpand, -20))
    Assert(IsRoundMatch(-15, 10, RoundingMode.HalfTrunc, -10))
    Assert(IsRoundMatch(-15, 10, RoundingMode.HalfEven, -20)) // quotient -1 is odd -> -2

    // Negative even quotient: -25 -> -20
    Assert(IsRoundMatch(-25, 10, RoundingMode.HalfEven, -20))

    // Asymmetric non-ties: -11 and +11 rounded to increment 10
    Assert(IsRoundMatch(-11, 10, RoundingMode.Ceil, -10))
    Assert(IsRoundMatch(-11, 10, RoundingMode.Floor, -20))
    Assert(IsRoundMatch(-11, 10, RoundingMode.Expand, -20))
    Assert(IsRoundMatch(-11, 10, RoundingMode.Trunc, -10))
    Assert(IsRoundMatch(-11, 10, RoundingMode.HalfCeil, -10))
    Assert(IsRoundMatch(-11, 10, RoundingMode.HalfExpand, -10))
    Assert(IsRoundMatch(19, 10, RoundingMode.Trunc, 10))
    Assert(IsRoundMatch(19, 10, RoundingMode.Expand, 20))
}

test "temporal: RoundNumberToIncrementAsIfPositive semantics for negative epochs (trunc == floor)" {
    // At -11 ns with increment 10 ns: AsIfPositive uses floor(-11/10) = -20, remainder = +9
    Assert(IsRoundPosMatch(-11, 10, RoundingMode.Trunc, -20))
    Assert(IsRoundPosMatch(-11, 10, RoundingMode.Floor, -20))
    Assert(IsRoundPosMatch(-11, 10, RoundingMode.Expand, -10))
    Assert(IsRoundPosMatch(-11, 10, RoundingMode.Ceil, -10))

    // Negative half-tie: -15 ns with increment 10 -> floor = -2 (-20), ceil = -1 (-10)
    Assert(IsRoundPosMatch(-15, 10, RoundingMode.HalfFloor, -20))
    Assert(IsRoundPosMatch(-15, 10, RoundingMode.HalfTrunc, -20))
    Assert(IsRoundPosMatch(-15, 10, RoundingMode.HalfCeil, -10))
    Assert(IsRoundPosMatch(-15, 10, RoundingMode.HalfExpand, -10))
    // -20..0: q = floor(-15/10) = -2 (even!) -> HalfEven picks -20
    Assert(IsRoundPosMatch(-15, 10, RoundingMode.HalfEven, -20))
    // -5 ns: q = floor(-5/10) = -1 (odd!) -> HalfEven picks q+1 = 0
    Assert(IsRoundPosMatch(-5, 10, RoundingMode.HalfEven, 0))

    // Large I128 precision preservation near 8.64e21
    inc := num.I128.FromI64(NsPerMs)
    near := MaxEpochNs.SubI64(499_999).Must()
    rounded_half := RoundTemporalInstant(near, 1, TemporalUnit.Millisecond, RoundingMode.HalfExpand).Must()
    Assert(rounded_half.Eq(&MaxEpochNs))
    rounded_trunc := RoundTemporalInstant(near, 1, TemporalUnit.Millisecond, RoundingMode.Trunc).Must()
    Assert(rounded_trunc.Eq(&MaxEpochNs.SubI64(NsPerMs).Must()))
    _ = inc
}

test "temporal: NegateRoundingMode and BalanceTimeDuration" {
    Assert(NegateRoundingMode(RoundingMode.Ceil) == RoundingMode.Floor)
    Assert(NegateRoundingMode(RoundingMode.Floor) == RoundingMode.Ceil)
    Assert(NegateRoundingMode(RoundingMode.HalfCeil) == RoundingMode.HalfFloor)
    Assert(NegateRoundingMode(RoundingMode.HalfFloor) == RoundingMode.HalfCeil)
    Assert(NegateRoundingMode(RoundingMode.Trunc) == RoundingMode.Trunc)
    Assert(NegateRoundingMode(RoundingMode.HalfEven) == RoundingMode.HalfEven)

    total := TimeDurationFromComponents(
        num.I128.FromI64(25),
        num.I128.FromI64(61),
        num.I128.FromI64(61),
        num.I128.FromI64(1),
        num.I128.FromI64(2),
        num.I128.FromI64(3),
    ).Must()
    b_day := BalanceTimeDuration(total, TemporalUnit.Day).Must()
    Assert(b_day.days.Eq(&num.I128.FromI64(1)))
    Assert(b_day.hours.Eq(&num.I128.FromI64(2)))
    Assert(b_day.minutes.Eq(&num.I128.FromI64(2)))
    Assert(b_day.seconds.Eq(&num.I128.FromI64(1)))
    Assert(b_day.milliseconds.Eq(&num.I128.FromI64(1)))
    Assert(b_day.microseconds.Eq(&num.I128.FromI64(2)))
    Assert(b_day.nanoseconds.Eq(&num.I128.FromI64(3)))

    b_hour := BalanceTimeDuration(total, TemporalUnit.Hour).Must()
    Assert(b_hour.days.IsZero())
    Assert(b_hour.hours.Eq(&num.I128.FromI64(26)))
}
