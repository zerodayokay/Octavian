// Why: Provides exact, overflow-free `i64` millisecond and Gregorian calendar arithmetic for ECMA-262 Date abstract operations across the full time-value range.
// What: `HoursPerDay`, `MinutesPerHour`, `SecondsPerMinute`, `MillisecondsPerSecond`, `MillisecondsPerMinute`, `MillisecondsPerHour`, `MillisecondsPerDay`, `Day`, `TimeWithinDay`, `DayFromYear`, `TimeFromYear`, `CivilDate`, `CivilFromDay`, `DayFromCivil`, `DaysInMonth`, `YearFromTime`, `DayWithinYear`, `IsLeapYear`, `MonthFromTime`, `DateFromTime`, `WeekDay`, `HourFromTime`, `MinuteFromTime`, `SecondFromTime`, `MillisecondFromTime`.
// How: Computes civil year/month/day in O(1) using Howard Hinnant's proleptic 400-year March-based cycle (`CivilFromDay` / `DayFromCivil`) instead of looping over years, avoiding `std.time`'s 1677-2262 range limit.

/// HoursPerDay (ECMA-262 21.4.1.2).
export const HoursPerDay: i64 = 24
/// MinutesPerHour (ECMA-262 21.4.1.2).
export const MinutesPerHour: i64 = 60
/// SecondsPerMinute (ECMA-262 21.4.1.2).
export const SecondsPerMinute: i64 = 60
/// MillisecondsPerSecond (ECMA-262 21.4.1.2).
export const MillisecondsPerSecond: i64 = 1000
/// MillisecondsPerMinute (ECMA-262 21.4.1.2).
export const MillisecondsPerMinute: i64 = 60000
/// MillisecondsPerHour (ECMA-262 21.4.1.2).
export const MillisecondsPerHour: i64 = 3600000
/// MillisecondsPerDay (ECMA-262 21.4.1.2).
export const MillisecondsPerDay: i64 = 86400000

// The days before each month's first in a common year, January first.
const DaysBeforeMonth: [12]i64 = [0, 31, 59, 90, 120, 151, 181, 212, 243, 273, 304, 334]

// The days in each month of a common year.
const DaysInMonthCommon: [12]i64 = [31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]

// Days from 0000-03-01, the start of the proleptic 400-year cycle that CivilFromDay counts
// in, to 1970-01-01.
const DaysFromCycleStartToEpoch: i64 = 719468

// The days of a 400-year Gregorian cycle.
const DaysPer400Years: i64 = 146097

// The greatest year magnitude DayFromYear takes: 365 times it stays within i64.
const MaxDayYear: i64 = 25000000000000000

// The greatest year magnitude TimeFromYear takes: its time value stays within i64.
const MaxTimeYear: i64 = 290000000

// The greatest day magnitude CivilFromDay takes, far past Day of any i64 time value (1.1e11).
const MaxCivilDay: i64 = 1000000000000000

// FloorDiv is floor(a / b) for b > 0 (Mk's `/` truncates toward zero).
FloorDiv(a: i64, b: i64): i64
    // INVARIANT date-domain: every caller divides by a positive constant
    requires b > 0
{
    q := a / b
    return if a % b < 0 { q - 1 } else { q }
}

// FloorMod is a modulo b for b > 0, in [0, b): the specification's "modulo".
FloorMod(a: i64, b: i64): i64
    // INVARIANT date-domain: every caller divides by a positive constant
    requires b > 0
    // INVARIANT date-domain: a truncated remainder lies in (-b, b), and a negative one is lifted by b
    ensures result >= 0 && result < b
{
    r := a % b
    return if r < 0 { r + b } else { r }
}

/// Day is the day number of the day in which tv falls. O(1).
// ECMA-262 21.4.1.3 Day (sec-day)
export Day(tv: i64): i64 {
    // 1. Return floor(R(tv) / MillisecondsPerDay).
    return FloorDiv(tv, MillisecondsPerDay)
}

/// TimeWithinDay is the milliseconds since the start of tv's day, in [0, 86400000). O(1).
// ECMA-262 21.4.1.4 TimeWithinDay (sec-timewithinday)
export TimeWithinDay(tv: i64): i64 {
    // 1. Return R(tv) modulo MillisecondsPerDay.
    return FloorMod(tv, MillisecondsPerDay)
}

/// DayFromYear is the day number of the first day of year y. O(1). y must lie within
/// +-2.5e16, which every year this module computes does.
// ECMA-262 21.4.1.5 DayFromYear (sec-dayfromyear)
export DayFromYear(y: i64): i64
    // INVARIANT date-domain: callers' years come from MakeDay (+-1e6), parsing (+-3e5) or i64 days
    requires y >= -MaxDayYear && y <= MaxDayYear
{
    // 1. NOTE: the counts of years divisible by 1, 4, 100 and 400 since the epoch.
    // 2. Let numberYears1 be y - 1970.
    number_years1 := y - 1970
    // 3. Let numberYears4 be floor((y - 1969) / 4).
    number_years4 := FloorDiv(y - 1969, 4)
    // 4. Let numberYears100 be floor((y - 1901) / 100).
    number_years100 := FloorDiv(y - 1901, 100)
    // 5. Let numberYears400 be floor((y - 1601) / 400).
    number_years400 := FloorDiv(y - 1601, 400)
    // 6. Return 365 x numberYears1 + numberYears4 - numberYears100 + numberYears400.
    return 365 * number_years1 + number_years4 - number_years100 + number_years400
}

/// TimeFromYear is the time value of the start of year y. O(1). y must lie within
/// +-2.9e8, which keeps its time value within i64 (the years of i64 time values reach
/// +-2.92e8, so not every one of them is taken).
// ECMA-262 21.4.1.6 TimeFromYear (sec-timefromyear)
export TimeFromYear(y: i64): i64
    // INVARIANT date-domain: callers pass years of time values (+-275,760), far inside the bound
    requires y >= -MaxTimeYear && y <= MaxTimeYear
{
    // 1. Return F(MillisecondsPerDay x DayFromYear(y)).
    return MillisecondsPerDay * DayFromYear(y)
}

/// CivilDate is a day's proleptic Gregorian date: the year, the month 0 to 11 and the date
/// 1 to 31, as YearFromTime, MonthFromTime and DateFromTime give them.
export struct CivilDate {
    /// The year (YearFromTime).
    export year: i64
    /// The month, 0 for January (MonthFromTime).
    export month: i64
    /// The day of the month, from 1 (DateFromTime).
    export date: i64
}

/// CivilFromDay is the date of day number `day`, in O(1) without the specification's
/// searches: Hinnant's days-to-civil conversion over 400-year cycles starting on March 1,
/// so the leap day ends each cycle year. O(1). day must lie within +-1e15, which every
/// Day of an i64 time value does.
export CivilFromDay(day: i64): CivilDate
    // INVARIANT date-domain: callers pass Day of an i64 time value, within +-1.1e11
    requires day >= -MaxCivilDay && day <= MaxCivilDay
    // INVARIANT date-domain: the conversion yields a month 0 to 11 and a date of that month
    ensures result.month >= 0 && result.month <= 11 && result.date >= 1 && result.date <= DaysInMonth(result.year, result.month)
{
    z := day + DaysFromCycleStartToEpoch
    era := FloorDiv(z, DaysPer400Years)
    // The day of the era, in [0, 146096], and the year of the era, in [0, 399].
    day_of_era := z - era * DaysPer400Years
    year_of_era := (day_of_era - day_of_era / 1460 + day_of_era / 36524 - day_of_era / 146096) / 365
    // The day of the March-based year, in [0, 365], and its March-based month, in [0, 11].
    day_of_year := day_of_era - (365 * year_of_era + year_of_era / 4 - year_of_era / 100)
    march_month := (5 * day_of_year + 2) / 153
    date := day_of_year - (153 * march_month + 2) / 5 + 1
    month := if march_month < 10 { march_month + 2 } else { march_month - 10 }
    // January and February belong to the next civil year.
    next_year: i64 = if month <= 1 { 1 } else { 0 }
    year := year_of_era + era * 400 + next_year
    return CivilDate(year: year, month: month, date: date)
}

/// DayFromCivil is the day number of date 1 of the month `month` (0 to 11) of year y: the
/// inverse of CivilFromDay on first days. O(1). y must lie within +-2.5e16.
export DayFromCivil(y: i64, month: i64): i64
    // INVARIANT date-domain: callers check or construct the month, and bound the year
    requires month >= 0 && month <= 11 && y >= -MaxDayYear && y <= MaxDayYear
{
    leap: i64 = if month >= 2 && IsLeapYear(y) { 1 } else { 0 }
    return DayFromYear(y) + DaysBeforeMonth[month] + leap
}

/// DaysInMonth is the number of days of month `month` (0 to 11) of year y. O(1).
export DaysInMonth(y: i64, month: i64): i64
    // INVARIANT date-domain: callers check or construct the month
    requires month >= 0 && month <= 11
    // INVARIANT date-domain: the table and the leap February hold 28 to 31
    ensures result >= 28 && result <= 31
{
    return if month == 1 && IsLeapYear(y) { 29 } else { DaysInMonthCommon[month] }
}

/// YearFromTime is the year in which tv falls. O(1).
// ECMA-262 21.4.1.7 YearFromTime (sec-yearfromtime)
export YearFromTime(tv: i64): i64 {
    // 1. The largest y with TimeFromYear(y) <= tv. Fast path for the search: the civil
    // conversion of tv's day gives that year, since TimeFromYear is increasing and
    // CivilFromDay inverts DayFromYear on every day.
    return CivilFromDay(Day(tv)).year
}

/// DayWithinYear is the day of tv within its year, 0 to 365. O(1).
// ECMA-262 21.4.1.8 DayWithinYear (sec-daywithinyear)
export DayWithinYear(tv: i64): i64 {
    // 1. Return Day(tv) - DayFromYear(YearFromTime(tv)).
    return Day(tv) - DayFromYear(YearFromTime(tv))
}

/// IsLeapYear reports whether year y is a leap year. O(1).
// ECMA-262 21.4.1.9 IsLeapYear (sec-isleapyear)
export IsLeapYear(y: i64): bool {
    // A truncated remainder is zero exactly when the floored one is, so `%` serves for each
    // test. Fast path for steps 1 to 4: a year that is no multiple of 4 is a multiple of
    // neither 100 nor 400, so false, as step 4 says.
    if y % 4 != 0 {
        return false
    }
    // 1. If y modulo 400 = 0, return true.
    if y % 400 == 0 {
        return true
    }
    // 2. If y modulo 100 = 0, return false.
    // 3. Else y modulo 4 = 0 here: true.
    return y % 100 != 0
}

/// MonthFromTime is the month in which tv falls, 0 (January) to 11. O(1).
// ECMA-262 21.4.1.10 MonthFromTime (sec-monthfromtime)
export MonthFromTime(tv: i64): i64 {
    // 1 to 16. Fast path: the civil conversion gives the month the steps' table of month
    // lengths (with the leap-year offset from February on) gives.
    return CivilFromDay(Day(tv)).month
}

/// DateFromTime is the day of the month in which tv falls, 1 to 31. O(1).
// ECMA-262 21.4.1.11 DateFromTime (sec-datefromtime)
export DateFromTime(tv: i64): i64 {
    // 1 to 17. Fast path: the civil conversion gives the date the steps subtract out of
    // DayWithinYear.
    return CivilFromDay(Day(tv)).date
}

/// WeekDay is the day of the week of tv, 0 (Sunday) to 6. O(1).
// ECMA-262 21.4.1.12 WeekDay (sec-weekday)
export WeekDay(tv: i64): i64 {
    // 1. Return (Day(tv) + 4) modulo 7.
    return DayOfWeek(Day(tv))
}

// DayOfWeek is WeekDay for the day number day: day 0, 1970-01-01, was a Thursday (4).
DayOfWeek(day: i64): i64 {
    return FloorMod(day + 4, 7)
}

/// HourFromTime is the hour of the day of tv, 0 to 23. O(1).
// ECMA-262 21.4.1.13 HourFromTime (sec-hourfromtime)
export HourFromTime(tv: i64): i64 {
    // 1. Return floor(R(tv) / MillisecondsPerHour) modulo HoursPerDay.
    return FloorMod(FloorDiv(tv, MillisecondsPerHour), HoursPerDay)
}

/// MinuteFromTime is the minute of the hour of tv, 0 to 59. O(1).
// ECMA-262 21.4.1.14 MinuteFromTime (sec-minutefromtime)
export MinuteFromTime(tv: i64): i64 {
    // 1. Return floor(R(tv) / MillisecondsPerMinute) modulo MinutesPerHour.
    return FloorMod(FloorDiv(tv, MillisecondsPerMinute), MinutesPerHour)
}

/// SecondFromTime is the second of the minute of tv, 0 to 59. O(1).
// ECMA-262 21.4.1.15 SecondFromTime (sec-secondfromtime)
export SecondFromTime(tv: i64): i64 {
    // 1. Return floor(R(tv) / MillisecondsPerSecond) modulo SecondsPerMinute.
    return FloorMod(FloorDiv(tv, MillisecondsPerSecond), SecondsPerMinute)
}

/// MillisecondFromTime is the millisecond of the second of tv, 0 to 999. O(1).
// ECMA-262 21.4.1.16 MillisecondFromTime (sec-millisecondfromtime)
export MillisecondFromTime(tv: i64): i64 {
    // 1. Return R(tv) modulo MillisecondsPerSecond.
    return FloorMod(tv, MillisecondsPerSecond)
}
