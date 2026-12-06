// Why: ISO 8601 calendar math, epoch-day boundaries, and I128 nanosecond conversions must be exact across the full Temporal range.
//
// What: Unit tests for leap years, day/month bounds, +-10^8 epoch-day roundtrips, I128 precision beyond 53 bits, balancing, and ISO formatting.
//
// How: Exercises pure iso.mk functions directly without runtime heap setup.

import oct_base.num

test "temporal: leap year, days in year, days in month, validity" {
    Assert(MathematicalInLeapYear(2000) == 1)
    Assert(MathematicalInLeapYear(1900) == 0)
    Assert(MathematicalInLeapYear(2024) == 1)
    Assert(MathematicalInLeapYear(2025) == 0)
    Assert(MathematicalInLeapYear(0) == 1)
    Assert(MathematicalInLeapYear(-4) == 1)
    Assert(MathematicalInLeapYear(-100) == 0)
    Assert(MathematicalInLeapYear(-400) == 1)

    Assert(MathematicalDaysInYear(2024) == 366)
    Assert(MathematicalDaysInYear(2025) == 365)

    Assert(ISODaysInMonth(2024, 2) == 29)
    Assert(ISODaysInMonth(2025, 2) == 28)
    Assert(ISODaysInMonth(1900, 2) == 28)
    Assert(ISODaysInMonth(2000, 2) == 29)
    Assert(ISODaysInMonth(2025, 4) == 30)
    Assert(ISODaysInMonth(2025, 7) == 31)

    Assert(IsValidISODate(2024, 2, 29))
    Assert(!IsValidISODate(2025, 2, 29))
    Assert(!IsValidISODate(2025, 0, 1))
    Assert(!IsValidISODate(2025, 13, 1))
    Assert(!IsValidISODate(2025, 4, 31))
    Assert(!IsValidISODate(2025, 1, 0))

    Assert(IsValidTime(0, 0, 0, 0, 0, 0))
    Assert(IsValidTime(23, 59, 59, 999, 999, 999))
    Assert(!IsValidTime(24, 0, 0, 0, 0, 0))
    Assert(!IsValidTime(0, 60, 0, 0, 0, 0))
    Assert(!IsValidTime(0, 0, 60, 0, 0, 0))
    Assert(!IsValidTime(0, 0, 0, 1000, 0, 0))
    Assert(!IsValidTime(0, 0, 0, 0, 1000, 0))
    Assert(!IsValidTime(0, 0, 0, 0, 0, 1000))
}

test "temporal: epoch days and ECMA-Temporal +-10^8 day boundaries roundtrip exactly" {
    Assert(ISODateToEpochDays(1970, 0, 1) == 0)
    Assert(ISODateToEpochDays(1969, 11, 31) == -1)
    Assert(ISODateToEpochDays(2000, 0, 1) == 10_957)

    // ECMA-Temporal 8.5.3 exact boundaries: +-100_000_000 epoch days
    min_d := EpochDaysToISODate(MinEpochDays)
    Assert(min_d.year == -271821 && min_d.month == 4 && min_d.day == 20)
    Assert(EpochDaysFromISODate(min_d) == MinEpochDays)
    Assert(CheckISODaysRange(min_d))
    Assert(!CheckISODaysRange(ISODate(year: -271821, month: 4, day: 19)))

    max_d := EpochDaysToISODate(MaxEpochDays)
    Assert(max_d.year == 275760 && max_d.month == 9 && max_d.day == 13)
    Assert(EpochDaysFromISODate(max_d) == MaxEpochDays)
    Assert(CheckISODaysRange(max_d))
    Assert(!CheckISODaysRange(ISODate(year: 275760, month: 9, day: 14)))

    // Sweep day counts around year 0 and era boundaries
    sweep: [13]i64 = [-720_000, -719_469, -719_468, -719_163, -365, -1, 0, 1, 365, 19_000, 146_097, -100_000_000, 100_000_000]
    for d in sweep {
        iso := EpochDaysToISODate(d)
        Assert(IsValidISODate(iso.year, iso.month, iso.day))
        Assert(EpochDaysFromISODate(iso) == d)
    }
}

test "temporal: BI9 exact I128 epoch nanoseconds beyond 53-bit f64 precision" {
    // At +-8.64e21 ns, f64 ULP is ~1_048_576 ns; I128 preserves exact nanosecond + sub-nanosecond precision.
    zero_time := TimeRecord(hour: 0, minute: 0, second: 0, millisecond: 0, microsecond: 0, nanosecond: 0)
    min_dt := ISODateTime(date: ISODate(year: -271821, month: 4, day: 20), time: zero_time)
    max_dt := ISODateTime(date: ISODate(year: 275760, month: 9, day: 13), time: zero_time)

    min_ns := GetUTCEpochNanoseconds(min_dt).Must()
    max_ns := GetUTCEpochNanoseconds(max_dt).Must()
    Assert(min_ns.Eq(&MinEpochNs))
    Assert(max_ns.Eq(&MaxEpochNs))
    Assert(IsValidEpochNanoseconds(min_ns))
    Assert(IsValidEpochNanoseconds(max_ns))

    too_low := min_ns.Sub(num.I128One).Must()
    too_high := max_ns.Add(num.I128One).Must()
    Assert(!IsValidEpochNanoseconds(too_low))
    Assert(!IsValidEpochNanoseconds(too_high))

    // Exact +-1ns preservation near +8.64e21 (where f64 collapses thousands of nanoseconds into one ULP)
    near_max := max_ns.SubI64(1).Must()
    dt_near := GetISODateTimeFor(near_max, 0).Must()
    Assert(dt_near.date.year == 275760 && dt_near.date.month == 9 && dt_near.date.day == 12)
    Assert(dt_near.time.hour == 23 && dt_near.time.minute == 59 && dt_near.time.second == 59)
    Assert(dt_near.time.millisecond == 999 && dt_near.time.microsecond == 999 && dt_near.time.nanosecond == 999)
    Assert(GetUTCEpochNanoseconds(dt_near).Must().Eq(&near_max))

    // Sub-second negative epoch nanoseconds (`-1ns` -> 1969-12-31T23:59:59.999999999)
    dt_neg1 := GetISODateTimeFor(num.I128NegOne, 0).Must()
    Assert(dt_neg1.date.year == 1969 && dt_neg1.date.month == 12 && dt_neg1.date.day == 31)
    Assert(dt_neg1.time.hour == 23 && dt_neg1.time.minute == 59 && dt_neg1.time.second == 59)
    Assert(dt_neg1.time.millisecond == 999 && dt_neg1.time.microsecond == 999 && dt_neg1.time.nanosecond == 999)
    Assert(GetUTCEpochNanoseconds(dt_neg1).Must().Eq(&num.I128NegOne))
}

test "temporal: BalanceTime, BalanceISODate, BalanceISODateTime, FormatTemporalInstantISO" {
    bt := BalanceTime(0, 0, -1, 0, 0, -1).Must()
    Assert(bt.days == -1 && bt.time.hour == 23 && bt.time.minute == 59 && bt.time.second == 58)
    Assert(bt.time.millisecond == 999 && bt.time.microsecond == 999 && bt.time.nanosecond == 999)

    bdt := BalanceISODateTime(2024, 2, 29, 25, 61, 61, 0, 0, 0).Must()
    Assert(bdt.date.year == 2024 && bdt.date.month == 3 && bdt.date.day == 1)
    Assert(bdt.time.hour == 2 && bdt.time.minute == 2 && bdt.time.second == 1)

    var buf: [64]u8 = [0; 64]
    n_min := FormatTemporalInstantISO(mut buf[..], MinEpochNs, none, FractionalPrecision.Auto).Must()
    Assert(BytesEq(buf[0..n_min], b"-271821-04-20T00:00:00Z"))

    n_max := FormatTemporalInstantISO(mut buf[..], MaxEpochNs, none, FractionalPrecision.Digits3).Must()
    Assert(BytesEq(buf[0..n_max], b"+275760-09-13T00:00:00.000Z"))

    n_off := FormatTemporalInstantISO(mut buf[..], num.I128Zero, some(-18_000 * NsPerSecond), FractionalPrecision.Minute).Must()
    Assert(BytesEq(buf[0..n_off], b"1969-12-31T19:00-05:00"))
}
