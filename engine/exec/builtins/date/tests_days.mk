// Why: Verifies exact `i64` calendar arithmetic in `days.mk` across epoch, negative times, year 0, leap years, and `+-8.64e15` ms boundaries.
// What: `MaxTv` and six `test` blocks covering layer witness, negative-floor `Day`/`TimeWithinDay`/`WeekDay`, `DayFromYear`/`IsLeapYear`, `YearFromTime`, `MonthFromTime`/`DateFromTime`, and `DayFromCivil`/`DaysInMonth`.
// How: Compares O(1) civil calendar formulas directly against specification loops and boundary vectors.

// The greatest time value, 8.64e15 ms, as an i64: the range's end for every date test.
const MaxTv: i64 = 8640000000000000

test "date layer witness" {
    Assert(Layer() > 0)
}

test "Day, TimeWithinDay and WeekDay floor for negative time values" {
    Assert(Day(0) == 0)
    Assert(Day(-1) == -1)
    Assert(Day(86399999) == 0)
    Assert(Day(86400000) == 1)
    Assert(Day(-86400000) == -1)
    Assert(Day(-86400001) == -2)
    Assert(TimeWithinDay(-1) == 86399999)
    Assert(TimeWithinDay(-86400000) == 0)
    Assert(TimeWithinDay(86400001) == 1)
    Assert(WeekDay(0) == 4)
    Assert(WeekDay(-1) == 3)
    Assert(WeekDay(-86400000 * 4) == 0)
    Assert(WeekDay(MaxTv) == 6)
    Assert(WeekDay(-MaxTv) == 2)
    Assert(HourFromTime(-1) == 23)
    Assert(MinuteFromTime(-1) == 59)
    Assert(SecondFromTime(-1) == 59)
    Assert(MillisecondFromTime(-1) == 999)
    Assert(HourFromTime(3600000 * 25) == 1)
    Assert(MinuteFromTime(61 * 60000) == 1)
    Assert(SecondFromTime(61000) == 1)
    Assert(MillisecondFromTime(1001) == 1)
}

test "DayFromYear and IsLeapYear around year 0 and negative years" {
    Assert(DayFromYear(1970) == 0)
    Assert(DayFromYear(1971) == 365)
    Assert(DayFromYear(1969) == -365)
    Assert(DayFromYear(2000) == 10957)
    Assert(DayFromYear(0) == -719528)
    Assert(DayFromYear(1) == -719528 + 366)
    Assert(DayFromYear(-1) == -719528 - 365)
    Assert(DayFromYear(-4) == -719528 - 365 * 3 - 366)
    Assert(TimeFromYear(1971) == 365 * 86400000)
    Assert(IsLeapYear(2000))
    Assert(!IsLeapYear(1900))
    Assert(IsLeapYear(2024))
    Assert(!IsLeapYear(2023))
    Assert(IsLeapYear(0))
    Assert(!IsLeapYear(-1))
    Assert(IsLeapYear(-4))
    Assert(!IsLeapYear(-100))
    Assert(IsLeapYear(-400))
}

// CheckSearch verifies YearFromTime against the specification's definition at tv: the
// largest y with TimeFromYear(y) <= tv.
CheckSearch(tv: i64): bool {
    y := YearFromTime(tv)
    return TimeFromYear(y) <= tv && TimeFromYear(y + 1) > tv
}

test "YearFromTime is the specification's search at year starts and range ends" {
    Assert(YearFromTime(0) == 1970)
    Assert(YearFromTime(-1) == 1969)
    Assert(YearFromTime(MaxTv) == 275760)
    Assert(YearFromTime(-MaxTv) == -271821)
    Assert(YearFromTime(TimeFromYear(0)) == 0)
    Assert(YearFromTime(TimeFromYear(0) - 1) == -1)
    for yi in -271822..-271800 {
        y := i64(yi)
        Assert(YearFromTime(TimeFromYear(y)) == y)
        Assert(YearFromTime(TimeFromYear(y) - 1) == y - 1)
    }
    for yi in -500..2500 {
        y := i64(yi)
        start := TimeFromYear(y)
        Assert(YearFromTime(start) == y)
        Assert(CheckSearch(start - 1) && CheckSearch(start + 86400000 * 59))
    }
    for yi in 275700..275762 {
        Assert(YearFromTime(TimeFromYear(i64(yi))) == i64(yi))
    }
    Assert(CheckSearch(MaxTv) && CheckSearch(-MaxTv))
}

// SpecMonthDate is MonthFromTime and DateFromTime by the specification's table steps.
SpecMonthDate(tv: i64): CivilDate {
    y := YearFromTime(tv)
    leap: i64 = if IsLeapYear(y) { 1 } else { 0 }
    d := DayWithinYear(tv)
    starts: [12]i64 = [0, 31, 59 + leap, 90 + leap, 120 + leap, 151 + leap, 181 + leap, 212 + leap, 243 + leap, 273 + leap, 304 + leap, 334 + leap]
    var m: i64 = 11
    for i in 0..11 {
        if d < starts[i + 1] {
            m = Cast[i64](i)
            break
        }
    }
    return CivilDate(year: y, month: m, date: d - starts[m] + 1)
}

// MatchesSpec checks MonthFromTime and DateFromTime at tv against the specification's
// tables, whose year comes from YearFromTime, itself checked against the search here.
MatchesSpec(tv: i64): bool {
    spec := SpecMonthDate(tv)
    return CheckSearch(tv) && MonthFromTime(tv) == spec.month && DateFromTime(tv) == spec.date
}

test "MonthFromTime and DateFromTime match the specification's tables on every day" {
    // Every day of 1996 to 2002 (with the leap years 1996 and 2000), of years -2 to 1, and
    // the first and last 1,500 days of the time value range.
    for day in -1100..1200 {
        Assert(MatchesSpec((Cast[i64](day) + DayFromYear(1999)) * 86400000))
    }
    for day in 0..1461 {
        Assert(MatchesSpec((Cast[i64](day) + DayFromYear(-2)) * 86400000 + 43200000))
    }
    for day in 0..1500 {
        Assert(MatchesSpec(-MaxTv + Cast[i64](day) * 86400000))
        Assert(MatchesSpec(MaxTv - Cast[i64](day) * 86400000 - 1))
    }
    Assert(MonthFromTime(MaxTv) == 8 && DateFromTime(MaxTv) == 13)
    Assert(MonthFromTime(-MaxTv) == 3 && DateFromTime(-MaxTv) == 20)
    // 275760 is a leap year: 244 days before September, then the 13th.
    Assert(DayWithinYear(MaxTv) == 256)
    // Leap day and the day after.
    leap_day := (DayFromCivil(2000, 1) + 28) * 86400000
    Assert(MonthFromTime(leap_day) == 1 && DateFromTime(leap_day) == 29)
    Assert(MonthFromTime(leap_day + 86400000) == 2 && DateFromTime(leap_day + 86400000) == 1)
}

test "DayFromCivil inverts CivilFromDay and DaysInMonth counts leap Februaries" {
    for y in -401..401 {
        for m in 0..12 {
            first := DayFromCivil(Cast[i64](y), Cast[i64](m))
            civil := CivilFromDay(first)
            Assert(civil.year == Cast[i64](y) && civil.month == Cast[i64](m) && civil.date == 1)
            last := CivilFromDay(first + DaysInMonth(Cast[i64](y), Cast[i64](m)) - 1)
            Assert(last.month == Cast[i64](m))
        }
    }
    Assert(DaysInMonth(2000, 1) == 29)
    Assert(DaysInMonth(1900, 1) == 28)
    Assert(DaysInMonth(0, 1) == 29)
    Assert(DaysInMonth(2001, 11) == 31)
}
