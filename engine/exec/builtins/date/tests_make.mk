// Why: Verifies `MakeTime`, `MakeDay`, `MakeDate`, `TimeClip`, `MakeFullYear`, `LocalTime`, and `UTC` against IEEE-754 order and Test262 edge cases.
// What: `MNan`, `MInf`, and five `test` blocks covering month overflow, large month counts (`>= 2^53`, `>= 2^63`), FP evaluation order, `TimeClip` boundaries, and `MakeFullYear` two-digit mapping.
// How: Tests direct calls with NaN, Infinity, and boundary inputs against expected IEEE results.

const MNan: f64 = 0.0 / 0.0
const MInf: f64 = 1.0 / 0.0

IsNan(x: f64): bool {
    return x != x
}

// DateUTC is Date.UTC's composition for given numbers (21.4.3.4 step 9).
TestUtc(y: f64, m: f64, d: f64, h: f64, min: f64, s: f64, ms: f64): f64 {
    return TimeClip(MakeDate(MakeDay(y, m, d), MakeTime(h, min, s, ms)))
}

test "MakeDay balances month overflow and negative days (overflow-make-day.js)" {
    Assert(MakeDay(2016.0, 12.0, 1.0) == 17167.0)
    Assert(MakeDay(2016.0, 13.0, 1.0) == 17198.0)
    Assert(MakeDay(2016.0, 144.0, 1.0) * 86400000.0 == 1830297600000.0)
    Assert(MakeDay(2016.0, 0.0, 33.0) == 16833.0)
    Assert(MakeDay(2016.0, 2.0, -27.0) == 16833.0)
    Assert(MakeDay(2016.0, -1.0, 1.0) == 16770.0)
    Assert(MakeDay(2016.0, -13.0, 1.0) == 16405.0)
    Assert(MakeDay(1970.0, 0.0, 1.0) == 0.0)
    Assert(MakeDay(0.0, 0.0, 1.0) == -719528.0)
    Assert(MakeDay(-1.0, 12.0, 1.0) == -719528.0)
    Assert(MakeDay(1970.9, 0.9, 1.9) == 0.0)
    // NaN for a non-finite argument, an infinite or out-of-range balanced year.
    Assert(IsNan(MakeDay(MNan, 0.0, 1.0)))
    Assert(IsNan(MakeDay(2016.0, MInf, 1.0)))
    Assert(IsNan(MakeDay(2016.0, 0.0, -MInf)))
    Assert(IsNan(MakeDay(1.7976931348623157e308, 1.7976931348623157e308, 1.0)))
    Assert(IsNan(MakeDay(1000001.0, 0.0, 1.0)))
    Assert(IsNan(MakeDay(0.0, 12000012.0, 1.0)))
    Assert(MakeDay(1000000.0, 0.0, 1.0) == Cast[f64](DayFromYear(1000000)))
}

test "MakeDay splits month counts past 2^53 exactly, and none of 2^63 or more (steps 5, 7, 8)" {
    // monthMV = 12 x 2^52 + 8: floor(monthMV / 12) is 2^52 and monthMV modulo 12 is 8, so with
    // yearMV = 2000 - 2^52 the balanced year is exactly 2000 and the month September. A
    // quotient rounded before its floor would be 2^52 + 1, giving September 2001.
    Assert(MakeDay(-4503599627368496.0, 54043195528445960.0, 1.0) == MakeDay(2000.0, 8.0, 1.0))
    // monthMV = 2^63 - 1024: floor is 768614336404564565, whose F() is 768614336404564608, and
    // the month is 4; the year 2048 - 768614336404564608 balances to 2048 exactly.
    Assert(MakeDay(-768614336404562560.0, 9223372036854774784.0, 1.0) == MakeDay(2048.0, 4.0, 1.0))
    // Negative month counts floor toward -inf: -1 is December of the year before.
    Assert(MakeDay(2001.0, -1.0, 1.0) == MakeDay(2000.0, 11.0, 1.0))
    Assert(MakeDay(2001.0, -12.0, 1.0) == MakeDay(2000.0, 0.0, 1.0))
    // A month count of 2^63 or more is out of range (MakeDay's OCTAVIAN mark).
    Assert(IsNan(MakeDay(-768614336404564608.0, 9223372036854775808.0, 1.0)))
    Assert(IsNan(MakeDay(768614336404564608.0, -9223372036854775808.0, 1.0)))
}

test "MakeTime and MakeDate are double arithmetic in the specification's order (fp-evaluation-order.js)" {
    Assert(TestUtc(1970.0, 0.0, 1.0, 80063993375.0, 29.0, 1.0, -288230376151711740.0) == 29312.0)
    Assert(TestUtc(1970.0, 0.0, 213503982336.0, 0.0, 0.0, 0.0, -18446744073709552000.0) == 34447360.0)
    Assert(MakeTime(1.0, 1.0, 1.0, 1.0) == 3661001.0)
    Assert(MakeTime(-1.5, 0.0, 0.0, 0.0) == -3600000.0)
    Assert(IsNan(MakeTime(MInf, 0.0, 0.0, 0.0)))
    Assert(IsNan(MakeTime(0.0, 0.0, 0.0, MNan)))
    Assert(IsNan(MakeDate(MNan, 0.0)))
    Assert(IsNan(MakeDate(0.0, MInf)))
    Assert(IsNan(MakeDate(1e306, 0.0)))
    Assert(MakeDate(1.0, -1.0) == 86399999.0)
}

test "TimeClip keeps +-8.64e15 and drops one past it (time-clip.js)" {
    Assert(TestUtc(275760.0, 8.0, 13.0, 0.0, 0.0, 0.0, 0.0) == 8.64e15)
    Assert(IsNan(TestUtc(275760.0, 8.0, 13.0, 0.0, 0.0, 0.0, 1.0)))
    Assert(TestUtc(-271821.0, 3.0, 20.0, 0.0, 0.0, 0.0, 0.0) == -8.64e15)
    Assert(IsNan(TestUtc(-271821.0, 3.0, 19.0, 23.0, 59.0, 59.0, 999.0)))
    Assert(TimeClip(8.64e15) == 8.64e15)
    Assert(TimeClip(-8.64e15) == -8.64e15)
    Assert(IsNan(TimeClip(8640000000000001.0)))
    Assert(IsNan(TimeClip(-8640000000000001.0)))
    Assert(IsNan(TimeClip(MNan)))
    Assert(IsNan(TimeClip(MInf)))
    Assert(TimeClip(-0.0).Bits() == 0)
    Assert(TimeClip(1.9) == 1.0)
    Assert(TimeClip(-1.9) == -1.0)
}

test "MakeFullYear maps 0 to 99 into the 1900s; LocalTime and UTC are the identity in UTC" {
    Assert(MakeFullYear(0.0) == 1900.0)
    Assert(MakeFullYear(99.0) == 1999.0)
    Assert(MakeFullYear(99.9) == 1999.0)
    Assert(MakeFullYear(-0.5) == 1900.0)
    Assert(MakeFullYear(100.0) == 100.0)
    Assert(MakeFullYear(-1.0) == -1.0)
    Assert(IsNan(MakeFullYear(MNan)))
    Assert(IsNan(MakeFullYear(MInf)))
    Assert(LocalTime(8.64e15) == 8.64e15)
    Assert(UTC(-8.64e15) == -8.64e15)
    Assert(UTC(8.64e15 + 3.6e6) == 8.64e15 + 3.6e6)
    Assert(IsNan(UTC(MNan)))
    Assert(IsNan(UTC(-MInf)))
    Assert(SystemTimeZoneIdentifier() == "UTC")
}
