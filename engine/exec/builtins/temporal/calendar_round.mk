// Why: Rounding a remainder of a calendar difference must retain its larger fields.
// What: Shared calendar boundaries for plain dates, year-months and zoned durations.
// How: Add components together to the original date, then compare exact elapsed
// nanoseconds at the two adjacent multiples. A week never bubbles into a month.

import oct_base.num

const IsoDaysPerWeek: i64 = 7

// Temporal 7.5.33 ComputeNudgeWindow (sec-temporal-computenudgewindow)
// Keep only fields larger than the requested unit. Include complete
// weeks in the remaining days after accounting for years and months.
CalendarMultiple(d: &InternalDuration, unit: TemporalUnit, n: i64): InternalDuration {
    return InternalDuration(
        years: if unit == TemporalUnit.Year { n } else { d.years },
        months: if unit == TemporalUnit.Year { 0 } else if unit == TemporalUnit.Month { n } else { d.months },
        weeks: if unit == TemporalUnit.Week { n } else if unit == TemporalUnit.Day { d.weeks } else { 0 },
        days: if unit == TemporalUnit.Day { n } else { 0 },
        time_ns: num.I128Zero,
    )
}

// A zero displacement preserves the chosen side of a repeated wall time.
CalendarBoundary(
    dt: ISODateTime, zone: ?&TimeZoneInfo, origin: num.I128, d: &InternalDuration,
): ?(date: ISODate, ns: num.I128) {
    if d.years == 0 && d.months == 0 && d.weeks == 0 && d.days == 0 {
        return some((date: dt.date, ns: origin))
    }
    date := ISODateAdd(dt.date, d.years, d.months, d.weeks, d.days, TemporalOverflow.Constrain) else { return none }
    target := ISODateTime(date: date, time: dt.time)
    ns := if tz := zone {
        GetEpochNanosecondsFor(tz, target, TemporalDisambiguation.Compatible) else { return none }
    } else {
        GetUTCEpochNanoseconds(target) else { return none }
    }
    return some((date: date, ns: ns))
}

// Temporal 7.5.34 NudgeToCalendarUnit (sec-temporal-nudgetocalendarunit)
NudgeToCalendarUnit(
    dt: ISODateTime, zone: ?&TimeZoneInfo, origin: num.I128, dest: num.I128,
    diff: &InternalDuration, largest: TemporalUnit, unit: TemporalUnit,
    increment: u64, mode: RoundingMode,
): ?DurationRecord {
    // 1-13. The endpoints are increments of the remaining field, not
    // increments of the total measured from the start in that unit.
    sign := dest.Cmp(origin)
    if sign == 0 {
        return some(ZeroDurationRecord())
    }
    whole := match unit {
        .Year { diff.years }
        .Month { diff.months }
        .Week { diff.weeks + diff.days / IsoDaysPerWeek }
        _ { diff.days }
    }
    inc := Trunc[i64](increment)
    q := whole / inc
    near := CalendarMultiple(diff, unit, q * inc)
    far := CalendarMultiple(diff, unit, (q + Cast[i64](sign)) * inc)
    start := CalendarBoundary(dt, zone, origin, &near) else { return none }
    // Both endpoints must be representable even for an exact result.
    end := CalendarBoundary(dt, zone, origin, &far) else { return none }
    if dest.Eq(&start.ns) {
        return DurationFromInternal(&near, TemporalUnit.Hour)
    }

    // 14-24. No floating-point conversion or rounding of exact endpoints.
    span := (end.ns.Sub(start.ns) else { return none }).Abs() else { return none }
    rem := (dest.Sub(start.ns) else { return none }).Abs() else { return none }
    if span.IsZero() || rem.Cmp(span) > 0 {
        return none
    }
    twice := rem.Add(rem) else { return none }
    if !dest.Eq(&end.ns) && !ShouldStepUp(twice.Cmp(span), q % 2 != 0, sign, mode, false) {
        return DurationFromInternal(&near, TemporalUnit.Hour)
    }
    // Temporal 7.5.37 BubbleRelativeDuration. In ISO, rebalancing from
    // the original date handles a constrained end of month in one step.
    if largest == unit || unit == TemporalUnit.Week {
        return DurationFromInternal(&far, TemporalUnit.Hour)
    }
    balanced := CalendarISODateUntil(dt.date, end.date, largest)
    result := InternalDuration(years: balanced.years, months: balanced.months,
        weeks: balanced.weeks, days: balanced.days, time_ns: num.I128Zero)
    return DurationFromInternal(&result, TemporalUnit.Hour)
}
