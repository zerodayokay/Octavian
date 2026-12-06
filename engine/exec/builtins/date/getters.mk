// Why: Implements all 19 `Date.prototype` getter methods (`getDate`..`getUTCSeconds`, `getTime`, `getTimezoneOffset`, and Annex B `getYear`).
// What: `DateProtoGetDate`, `DateProtoGetDay`, `DateProtoGetFullYear`, `DateProtoGetHours`, `DateProtoGetMilliseconds`, `DateProtoGetMinutes`, `DateProtoGetMonth`, `DateProtoGetSeconds`, `DateProtoGetTime`, `DateProtoGetTimezoneOffset`, `DateProtoGetUtcDate`, `DateProtoGetUtcDay`, `DateProtoGetUtcFullYear`, `DateProtoGetUtcHours`, `DateProtoGetUtcMilliseconds`, `DateProtoGetUtcMinutes`, `DateProtoGetUtcMonth`, `DateProtoGetUtcSeconds`, `DateProtoGetYear`.
// How: Shares one `Getter` helper that validates `[[DateValue]]`, adjusts finite values by `LocalTimeMsIn` for local fields, and extracts the requested field in exact `i64` arithmetic.

import oct_heap.word
import oct_object.value
import runtime
import std.math

/// A field of a time value that a getter returns.
enum Field {
    FullYear
    Month
    Date
    WeekDay
    Hours
    Minutes
    Seconds
    Milliseconds
}

/// The field `f` of the finite time value `t` (21.4.1.3 to 21.4.1.14), exact on i64 milliseconds.
FieldOf(t: i64, f: Field): i64 {
    return match f {
        Field.FullYear { YearFromTime(t) }
        Field.Month { MonthFromTime(t) }
        Field.Date { DateFromTime(t) }
        Field.WeekDay { WeekDay(t) }
        Field.Hours { HourFromTime(t) }
        Field.Minutes { MinuteFromTime(t) }
        Field.Seconds { SecondFromTime(t) }
        Field.Milliseconds { MillisecondFromTime(t) }
    }
}

/// A time value as i64 milliseconds: every finite [[DateValue]] is integral within ±8.64e15 (TimeClip), and so is
/// its LocalTime across any finite host timezone offset.
Ms(t: f64): i64 {
    // INVARIANT date-ms: t is finite and integral with |t| <= 8.64e15 + a day (TimeClip; LocalTime's offset), so the
    // conversion is exact and in range.
    return Cast[i64](t)
}

/// The steps every field getter shares; `local` reads the field of LocalTime(t), else of t (the getUTC forms).
Getter(env: mut runtime.Env, fp: u64, f: Field, local: bool): word.Value {
    // 1. Let dateObject be the this value. 2. Perform ? RequireInternalSlot(dateObject, [[DateValue]]).
    d := ThisDate(env, runtime.ThisArg(&*env, fp)) else {
        return NotADate(env)
    }
    // 3. Let t be dateObject.[[DateValue]].
    t := DateValue(env, d)
    // 4. If t is NaN, return NaN.
    if math.IsNan(t) {
        return word.Box(math.Nan)
    }
    // 5. Return the field of LocalTime(t) (or of t).
    tv := if local { LocalTimeIn(&*env, t) } else { t }
    return value.FromNumber(Cast[f64](FieldOf(Ms(tv), f)))
}

// ECMA-262 21.4.4.2 Date.prototype.getDate (sec-date.prototype.getdate)
/// Date.prototype.getDate as a native function: Getter's steps; 5. DateFromTime(LocalTime(t)).
export DateProtoGetDate(env: mut runtime.Env, fp: u64): word.Value {
    return Getter(env, fp, Field.Date, true)
}

// ECMA-262 21.4.4.3 Date.prototype.getDay (sec-date.prototype.getday)
/// Date.prototype.getDay as a native function: 5. WeekDay(LocalTime(t)).
export DateProtoGetDay(env: mut runtime.Env, fp: u64): word.Value {
    return Getter(env, fp, Field.WeekDay, true)
}

// ECMA-262 21.4.4.4 Date.prototype.getFullYear (sec-date.prototype.getfullyear)
/// Date.prototype.getFullYear as a native function: 5. YearFromTime(LocalTime(t)).
export DateProtoGetFullYear(env: mut runtime.Env, fp: u64): word.Value {
    return Getter(env, fp, Field.FullYear, true)
}

// ECMA-262 21.4.4.5 Date.prototype.getHours (sec-date.prototype.gethours)
/// Date.prototype.getHours as a native function: 5. HourFromTime(LocalTime(t)).
export DateProtoGetHours(env: mut runtime.Env, fp: u64): word.Value {
    return Getter(env, fp, Field.Hours, true)
}

// ECMA-262 21.4.4.6 Date.prototype.getMilliseconds (sec-date.prototype.getmilliseconds)
/// Date.prototype.getMilliseconds as a native function: 5. MsFromTime(LocalTime(t)).
export DateProtoGetMilliseconds(env: mut runtime.Env, fp: u64): word.Value {
    return Getter(env, fp, Field.Milliseconds, true)
}

// ECMA-262 21.4.4.7 Date.prototype.getMinutes (sec-date.prototype.getminutes)
/// Date.prototype.getMinutes as a native function: 5. MinFromTime(LocalTime(t)).
export DateProtoGetMinutes(env: mut runtime.Env, fp: u64): word.Value {
    return Getter(env, fp, Field.Minutes, true)
}

// ECMA-262 21.4.4.8 Date.prototype.getMonth (sec-date.prototype.getmonth)
/// Date.prototype.getMonth as a native function: 5. MonthFromTime(LocalTime(t)).
export DateProtoGetMonth(env: mut runtime.Env, fp: u64): word.Value {
    return Getter(env, fp, Field.Month, true)
}

// ECMA-262 21.4.4.9 Date.prototype.getSeconds (sec-date.prototype.getseconds)
/// Date.prototype.getSeconds as a native function: 5. SecFromTime(LocalTime(t)).
export DateProtoGetSeconds(env: mut runtime.Env, fp: u64): word.Value {
    return Getter(env, fp, Field.Seconds, true)
}

// ECMA-262 21.4.4.10 Date.prototype.getTime (sec-date.prototype.gettime)
/// Date.prototype.getTime as a native function over the frame at `fp`: its result, or a sentinel with `cx.pending`
/// set.
export DateProtoGetTime(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let dateObject be the this value. 2. Perform ? RequireInternalSlot(dateObject, [[DateValue]]).
    d := ThisDate(env, runtime.ThisArg(&*env, fp)) else {
        return NotADate(env)
    }
    // 3. Return dateObject.[[DateValue]].
    return value.FromNumber(DateValue(env, d))
}

// ECMA-262 21.4.4.11 Date.prototype.getTimezoneOffset (sec-date.prototype.gettimezoneoffset)
/// Date.prototype.getTimezoneOffset as a native function over the frame at `fp`: its result, or a sentinel with
/// `cx.pending` set.
export DateProtoGetTimezoneOffset(env: mut runtime.Env, fp: u64): word.Value {
    // 1-2. RequireInternalSlot(this, [[DateValue]]).
    d := ThisDate(env, runtime.ThisArg(&*env, fp)) else {
        return NotADate(env)
    }
    // 3. Let t be dateObject.[[DateValue]]. 4. If t is NaN, return NaN.
    t := DateValue(env, d)
    if math.IsNan(t) {
        return word.Box(math.Nan)
    }
    // 5. Return (t - LocalTime(t)) / msPerMinute.
    return value.FromNumber((t - LocalTimeIn(&*env, t)) / 60000.0)
}

// ECMA-262 21.4.4.12 Date.prototype.getUTCDate (sec-date.prototype.getutcdate)
/// Date.prototype.getUTCDate as a native function: 5. DateFromTime(t).
export DateProtoGetUtcDate(env: mut runtime.Env, fp: u64): word.Value {
    return Getter(env, fp, Field.Date, false)
}

// ECMA-262 21.4.4.13 Date.prototype.getUTCDay (sec-date.prototype.getutcday)
/// Date.prototype.getUTCDay as a native function: 5. WeekDay(t).
export DateProtoGetUtcDay(env: mut runtime.Env, fp: u64): word.Value {
    return Getter(env, fp, Field.WeekDay, false)
}

// ECMA-262 21.4.4.14 Date.prototype.getUTCFullYear (sec-date.prototype.getutcfullyear)
/// Date.prototype.getUTCFullYear as a native function: 5. YearFromTime(t).
export DateProtoGetUtcFullYear(env: mut runtime.Env, fp: u64): word.Value {
    return Getter(env, fp, Field.FullYear, false)
}

// ECMA-262 21.4.4.15 Date.prototype.getUTCHours (sec-date.prototype.getutchours)
/// Date.prototype.getUTCHours as a native function: 5. HourFromTime(t).
export DateProtoGetUtcHours(env: mut runtime.Env, fp: u64): word.Value {
    return Getter(env, fp, Field.Hours, false)
}

// ECMA-262 21.4.4.16 Date.prototype.getUTCMilliseconds (sec-date.prototype.getutcmilliseconds)
/// Date.prototype.getUTCMilliseconds as a native function: 5. MsFromTime(t).
export DateProtoGetUtcMilliseconds(env: mut runtime.Env, fp: u64): word.Value {
    return Getter(env, fp, Field.Milliseconds, false)
}

// ECMA-262 21.4.4.17 Date.prototype.getUTCMinutes (sec-date.prototype.getutcminutes)
/// Date.prototype.getUTCMinutes as a native function: 5. MinFromTime(t).
export DateProtoGetUtcMinutes(env: mut runtime.Env, fp: u64): word.Value {
    return Getter(env, fp, Field.Minutes, false)
}

// ECMA-262 21.4.4.18 Date.prototype.getUTCMonth (sec-date.prototype.getutcmonth)
/// Date.prototype.getUTCMonth as a native function: 5. MonthFromTime(t).
export DateProtoGetUtcMonth(env: mut runtime.Env, fp: u64): word.Value {
    return Getter(env, fp, Field.Month, false)
}

// ECMA-262 21.4.4.19 Date.prototype.getUTCSeconds (sec-date.prototype.getutcseconds)
/// Date.prototype.getUTCSeconds as a native function: 5. SecFromTime(t).
export DateProtoGetUtcSeconds(env: mut runtime.Env, fp: u64): word.Value {
    return Getter(env, fp, Field.Seconds, false)
}

// ECMA-262 B.2.3.1 Date.prototype.getYear (sec-date.prototype.getyear)
/// Date.prototype.getYear as a native function over the frame at `fp`: its result, or a sentinel with `cx.pending`
/// set.
export DateProtoGetYear(env: mut runtime.Env, fp: u64): word.Value {
    // 1-4. Getter's steps 1 to 4. 5. Return YearFromTime(LocalTime(t)) - 1900.
    y := Getter(env, fp, Field.FullYear, true)
    if word.IsSentinel(y) || !word.IsInt32(y) {
        return y
    }
    return value.FromNumber(value.NumberValue(y) - 1900.0)
}
