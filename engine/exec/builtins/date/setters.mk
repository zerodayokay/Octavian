// Why: Implements all 15 `Date.prototype` setter methods (`setDate`..`setUTCSeconds`, `setTime`, and Annex B `setYear`).
// What: `DateProtoSetDate`, `DateProtoSetFullYear`, `DateProtoSetHours`, `DateProtoSetMilliseconds`, `DateProtoSetMinutes`, `DateProtoSetMonth`, `DateProtoSetSeconds`, `DateProtoSetTime`, `DateProtoSetUtcDate`, `DateProtoSetUtcFullYear`, `DateProtoSetUtcHours`, `DateProtoSetUtcMilliseconds`, `DateProtoSetUtcMinutes`, `DateProtoSetUtcMonth`, `DateProtoSetUtcSeconds`, `DateProtoSetYear`.
// How: Shares a uniform `Setter` driver that coerces all present arguments in order before checking `NaN` time values, reloads `this` from the rooted frame after `ToNumber`, replaces the targeted fields, and stores `TimeClip` back into `[[DateValue]]`.

import oct_heap.word
import oct_object.value
import runtime
import stdmath = std.math

/// The fields a date splits into, in MakeDay and MakeTime's order.
const SlotYear: int = 0
const SlotMonth: int = 1
const SlotDate: int = 2
const SlotHours: int = 3
const SlotMinutes: int = 4
const SlotSeconds: int = 5
const SlotMs: int = 6
const SlotCount: int = 7

/// The most arguments a setter takes (setHours, setUTCHours).
const MaxSetterArgs: int = 4

/// The fields of the finite time value `t`.
SplitTime(t: i64): [SlotCount]f64 {
    return [
        Cast[f64](YearFromTime(t)),
        Cast[f64](MonthFromTime(t)),
        Cast[f64](DateFromTime(t)),
        Cast[f64](HourFromTime(t)),
        Cast[f64](MinuteFromTime(t)),
        Cast[f64](SecondFromTime(t)),
        Cast[f64](MillisecondFromTime(t)),
    ]
}

/// What a setter is: the first field its arguments replace, how many it may take, whether it works in local time,
/// and whether a NaN date starts from +0 (the year setters) rather than staying NaN.
struct SetterForm {
    first: int
    count: int
    local: bool
    from_zero: bool
}

/// The steps every field setter shares (the setters of 21.4.4.20 to 21.4.4.34 but setTime).
Setter(env: mut runtime.Env, fp: u64, form: SetterForm): word.Value {
    // 1. Let dateObject be the this value. 2. Perform ? RequireInternalSlot(dateObject, [[DateValue]]).
    d := ThisDate(env, runtime.ThisArg(&*env, fp)) else {
        return NotADate(env)
    }
    // 3. Let t be dateObject.[[DateValue]].
    var t := DateValue(env, d)
    // 4. The first argument's ? ToNumber, then each later one's when it is present, in order.
    var given: [MaxSetterArgs]f64 = [0.0; MaxSetterArgs]
    argc := runtime.ArgCount(&*env, fp)
    n: int = if argc == 0 { 1 } else if Cast[int](argc) > form.count { form.count } else { Cast[int](argc) }
    for i in 0..n {
        x := runtime.ToNumber(env, runtime.Arg(&*env, fp, Trunc[u32](i)))
        if word.IsSentinel(x) {
            return x
        }
        given[i] = value.NumberValue(x)
    }
    // 5. If t is NaN, return NaN; the year setters: set t to +0. 6. Otherwise set t to LocalTime(t) (local forms).
    if stdmath.IsNan(t) {
        if !form.from_zero {
            return word.Box(stdmath.Nan)
        }
        t = 0.0
    } else if form.local {
        t = LocalTimeIn(&*env, t)
    }
    // 7. The fields of t, the given ones replaced; newDate is MakeDate(MakeDay(..), MakeTime(..)) of them, which for
    // the fields left alone is Day(t) and TimeWithinDay(t) exactly (each is an integral field of t).
    var f := SplitTime(Ms(t))
    for i in 0..n {
        f[form.first + i] = given[i]
    }
    new_date := MakeDate(MakeDay(f[SlotYear], f[SlotMonth], f[SlotDate]), MakeTime(f[SlotHours], f[SlotMinutes], f[SlotSeconds], f[SlotMs]))
    // 8. Let u be TimeClip(UTC(newDate)) (TimeClip(newDate) for the UTC forms). 9. Set dateObject.[[DateValue]] to u.
    // 10. Return u.
    u := TimeClip(if form.local { UTCIn(&*env, new_date) } else { new_date })
    // Re-read `this` from the rooted VM frame after ToNumber coercions.
    d_live := ThisDate(env, runtime.ThisArg(&*env, fp)) else {
        return runtime.InternalIn(env)
    }
    return Store(env, d_live, u)
}

/// Sets Date `d`'s [[DateValue]] to `u` and returns it as a Number; an internal error when the cell refuses it.
Store(env: mut runtime.Env, d: DateRef, u: f64): word.Value {
    if !SetDateValue(env, d, u) {
        return runtime.InternalIn(env)
    }
    return value.FromNumber(u)
}

// ECMA-262 21.4.4.20 Date.prototype.setDate (sec-date.prototype.setdate)
/// Date.prototype.setDate as a native function: Setter's steps over the date, local.
export DateProtoSetDate(env: mut runtime.Env, fp: u64): word.Value {
    return Setter(env, fp, SetterForm(first: SlotDate, count: 1, local: true, from_zero: false))
}

// ECMA-262 21.4.4.21 Date.prototype.setFullYear (sec-date.prototype.setfullyear)
/// Date.prototype.setFullYear as a native function: year, month, date; a NaN t is +0.
export DateProtoSetFullYear(env: mut runtime.Env, fp: u64): word.Value {
    return Setter(env, fp, SetterForm(first: SlotYear, count: 3, local: true, from_zero: true))
}

// ECMA-262 21.4.4.22 Date.prototype.setHours (sec-date.prototype.sethours)
/// Date.prototype.setHours as a native function: hour, min, sec, ms.
export DateProtoSetHours(env: mut runtime.Env, fp: u64): word.Value {
    return Setter(env, fp, SetterForm(first: SlotHours, count: 4, local: true, from_zero: false))
}

// ECMA-262 21.4.4.23 Date.prototype.setMilliseconds (sec-date.prototype.setmilliseconds)
/// Date.prototype.setMilliseconds as a native function: ms.
export DateProtoSetMilliseconds(env: mut runtime.Env, fp: u64): word.Value {
    return Setter(env, fp, SetterForm(first: SlotMs, count: 1, local: true, from_zero: false))
}

// ECMA-262 21.4.4.24 Date.prototype.setMinutes (sec-date.prototype.setminutes)
/// Date.prototype.setMinutes as a native function: min, sec, ms.
export DateProtoSetMinutes(env: mut runtime.Env, fp: u64): word.Value {
    return Setter(env, fp, SetterForm(first: SlotMinutes, count: 3, local: true, from_zero: false))
}

// ECMA-262 21.4.4.25 Date.prototype.setMonth (sec-date.prototype.setmonth)
/// Date.prototype.setMonth as a native function: month, date.
export DateProtoSetMonth(env: mut runtime.Env, fp: u64): word.Value {
    return Setter(env, fp, SetterForm(first: SlotMonth, count: 2, local: true, from_zero: false))
}

// ECMA-262 21.4.4.26 Date.prototype.setSeconds (sec-date.prototype.setseconds)
/// Date.prototype.setSeconds as a native function: sec, ms.
export DateProtoSetSeconds(env: mut runtime.Env, fp: u64): word.Value {
    return Setter(env, fp, SetterForm(first: SlotSeconds, count: 2, local: true, from_zero: false))
}

// ECMA-262 21.4.4.27 Date.prototype.setTime (sec-date.prototype.settime)
/// Date.prototype.setTime as a native function over the frame at `fp`: its result, or a sentinel with `cx.pending`
/// set.
export DateProtoSetTime(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let dateObject be the this value. 2. Perform ? RequireInternalSlot(dateObject, [[DateValue]]).
    if ThisDate(env, runtime.ThisArg(&*env, fp)).IsNone() {
        return NotADate(env)
    }
    // 3. Let t be ? ToNumber(time).
    t := runtime.ToNumber(env, runtime.Arg(&*env, fp, 0))
    if word.IsSentinel(t) {
        return t
    }
    tv := value.NumberValue(t)
    // 4. Let v be TimeClip(t). 5. Set dateObject.[[DateValue]] to v. 6. Return v.
    d_live := ThisDate(env, runtime.ThisArg(&*env, fp)) else {
        return runtime.InternalIn(env)
    }
    return Store(env, d_live, TimeClip(tv))
}

// ECMA-262 21.4.4.28 Date.prototype.setUTCDate (sec-date.prototype.setutcdate)
/// Date.prototype.setUTCDate as a native function: the date, UTC.
export DateProtoSetUtcDate(env: mut runtime.Env, fp: u64): word.Value {
    return Setter(env, fp, SetterForm(first: SlotDate, count: 1, local: false, from_zero: false))
}

// ECMA-262 21.4.4.29 Date.prototype.setUTCFullYear (sec-date.prototype.setutcfullyear)
/// Date.prototype.setUTCFullYear as a native function: year, month, date, UTC.
export DateProtoSetUtcFullYear(env: mut runtime.Env, fp: u64): word.Value {
    return Setter(env, fp, SetterForm(first: SlotYear, count: 3, local: false, from_zero: true))
}

// ECMA-262 21.4.4.30 Date.prototype.setUTCHours (sec-date.prototype.setutchours)
/// Date.prototype.setUTCHours as a native function: hour, min, sec, ms, UTC.
export DateProtoSetUtcHours(env: mut runtime.Env, fp: u64): word.Value {
    return Setter(env, fp, SetterForm(first: SlotHours, count: 4, local: false, from_zero: false))
}

// ECMA-262 21.4.4.31 Date.prototype.setUTCMilliseconds (sec-date.prototype.setutcmilliseconds)
/// Date.prototype.setUTCMilliseconds as a native function: ms, UTC.
export DateProtoSetUtcMilliseconds(env: mut runtime.Env, fp: u64): word.Value {
    return Setter(env, fp, SetterForm(first: SlotMs, count: 1, local: false, from_zero: false))
}

// ECMA-262 21.4.4.32 Date.prototype.setUTCMinutes (sec-date.prototype.setutcminutes)
/// Date.prototype.setUTCMinutes as a native function: min, sec, ms, UTC.
export DateProtoSetUtcMinutes(env: mut runtime.Env, fp: u64): word.Value {
    return Setter(env, fp, SetterForm(first: SlotMinutes, count: 3, local: false, from_zero: false))
}

// ECMA-262 21.4.4.33 Date.prototype.setUTCMonth (sec-date.prototype.setutcmonth)
/// Date.prototype.setUTCMonth as a native function: month, date, UTC.
export DateProtoSetUtcMonth(env: mut runtime.Env, fp: u64): word.Value {
    return Setter(env, fp, SetterForm(first: SlotMonth, count: 2, local: false, from_zero: false))
}

// ECMA-262 21.4.4.34 Date.prototype.setUTCSeconds (sec-date.prototype.setutcseconds)
/// Date.prototype.setUTCSeconds as a native function: sec, ms, UTC.
export DateProtoSetUtcSeconds(env: mut runtime.Env, fp: u64): word.Value {
    return Setter(env, fp, SetterForm(first: SlotSeconds, count: 2, local: false, from_zero: false))
}

// ECMA-262 B.2.3.2 Date.prototype.setYear (sec-date.prototype.setyear)
/// Date.prototype.setYear as a native function over the frame at `fp`: its result, or a sentinel with `cx.pending`
/// set.
export DateProtoSetYear(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let dateObject be the this value. 2. Perform ? RequireInternalSlot(dateObject, [[DateValue]]).
    d := ThisDate(env, runtime.ThisArg(&*env, fp)) else {
        return NotADate(env)
    }
    // 3. Let t be dateObject.[[DateValue]]. 4. Let y be ? ToNumber(year).
    var t := DateValue(env, d)
    y := runtime.ToNumber(env, runtime.Arg(&*env, fp, 0))
    if word.IsSentinel(y) {
        return y
    }
    // 5. If t is NaN, set t to +0; otherwise, set t to LocalTime(t).
    t = if stdmath.IsNan(t) { 0.0 } else { LocalTimeIn(&*env, t) }
    // 6. Let yyyy be MakeFullYear(y). 7. Let d be MakeDay(yyyy, MonthFromTime(t), DateFromTime(t)). 8. Let date be
    // MakeDate(d, TimeWithinDay(t)).
    tm := Ms(t)
    day := MakeDay(MakeFullYear(value.NumberValue(y)), Cast[f64](MonthFromTime(tm)), Cast[f64](DateFromTime(tm)))
    date := MakeDate(day, Cast[f64](TimeWithinDay(tm)))
    // 9. Let u be TimeClip(UTC(date)). 10. Set dateObject.[[DateValue]] to u. 11. Return u.
    d_live := ThisDate(env, runtime.ThisArg(&*env, fp)) else {
        return runtime.InternalIn(env)
    }
    return Store(env, d_live, TimeClip(UTCIn(&*env, date)))
}
