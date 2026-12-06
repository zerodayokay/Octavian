// Why: Implements the `Date` constructor (`new Date(...)` and `Date()`), `Date.now`, `Date.parse`, and `Date.UTC`.
// What: `DateConstructor`, `DateNow`, `DateParse`, `DateUtc`.
// How: Dispatches by argument count (`0`, `1`, `2+`), converts multi-argument fields in order before `LocalTime`/`UTC` and `TimeClip`, and reloads `NewTarget` from the rooted frame after coercions.

import oct_heap.word
import oct_object.value
import runtime
import stdmath = std.math

/// The parts MakeDay and MakeTime take, in argument order: year, month, date, hours, minutes, seconds, ms.
const FieldCount: int = 7

/// Coerces the arguments of the multi-argument constructor and Date.UTC into `parts`: argument i, when present, is
/// ? ToNumber(values[i]) in order; an absent one keeps its default (month 0, date 1, the clock parts 0). The year is
/// always coerced (ToNumber(undefined) is NaN). Returns a sentinel when a conversion threw.
CoerceFields(env: mut runtime.Env, fp: u64, parts: mut [FieldCount]f64): ?word.Value {
    parts[0] = stdmath.Nan
    parts[1] = 0.0
    parts[2] = 1.0
    parts[3] = 0.0
    parts[4] = 0.0
    parts[5] = 0.0
    parts[6] = 0.0
    argc := runtime.ArgCount(&*env, fp)
    n: u32 = if argc == 0 { 1 } else if argc > u32(FieldCount) { u32(FieldCount) } else { argc }
    for i in 0..n {
        x := runtime.ToNumber(env, runtime.Arg(&*env, fp, i))
        if word.IsSentinel(x) {
            return some(x)
        }
        parts[Cast[int](i)] = value.NumberValue(x)
    }
    return none
}

/// MakeDate(MakeDay(MakeFullYear(y), m, dt), MakeTime(h, min, s, milli)) over coerced parts (21.4.2.1 step 5.k-l,
/// 21.4.3.4 steps 8-9).
DateOfFields(parts: &[FieldCount]f64): f64 {
    yr := MakeFullYear(parts[0])
    return MakeDate(MakeDay(yr, parts[1], parts[2]), MakeTime(parts[3], parts[4], parts[5], parts[6]))
}

// ECMA-262 21.4.2.1 Date (sec-date)
/// Date as a native function over the frame at `fp`: its result, or a sentinel with `cx.pending` set.
export DateConstructor(env: mut runtime.Env, fp: u64): word.Value {
    // 1. If NewTarget is undefined, then a. Let now be the time value (UTC) identifying the current time. b. Return
    // ToDateString(now).
    if word.IsUndefined(runtime.NewTargetArg(&*env, fp)) {
        now := NowIn(&*env) else {
            return runtime.InternalIn(env)
        }
        return DateLocalText(env, now, LocalFormatKind.ToString)
    }
    // 2. Let numberOfArgs be the number of elements in values.
    argc := runtime.ArgCount(&*env, fp)
    var dv := 0.0
    if argc == 0 {
        // 3. If numberOfArgs = 0, then a. Let dv be the time value (UTC) identifying the current time.
        dv = NowIn(&*env) else {
            return runtime.InternalIn(env)
        }
    } else if argc == 1 {
        // 4. Else if numberOfArgs = 1, then
        tv := OneArgTimeValue(env, runtime.Arg(&*env, fp, 0))
        if word.IsSentinel(tv) {
            return tv
        }
        // 4.d. Let dv be TimeClip(tv).
        dv = TimeClip(value.NumberValue(tv))
    } else {
        // 5. Else: a-g. Coerce year, month and the present others. h-l. finalDate. m. Let dv be TimeClip(UTC(finalDate)).
        var parts: [FieldCount]f64 = [0.0; FieldCount]
        if thrown := CoerceFields(env, fp, mut parts) {
            return thrown
        }
        dv = TimeClip(UTCIn(&*env, DateOfFields(&parts)))
    }
    // 6. Let O be ? OrdinaryCreateFromConstructor(NewTarget, "%Date.prototype%", « [[DateValue]] »). 7. Set
    // O.[[DateValue]] to dv. 8. Return O.
    // Reload `NewTargetArg` from the rooted VM frame after coercions.
    return NewDate(env, runtime.NewTargetArg(&*env, fp), dv)
}

/// The one-argument constructor's step 4.a to 4.c: the time value of `v` as a Number word, or a sentinel.
OneArgTimeValue(env: mut runtime.Env, value_arg: word.Value): word.Value {
    v_h := PushDateHandle(env.root_scope, value_arg)
    defer v_h.Pop()
    // 4.a. Let value be values[0]. 4.b. If value is an Object and value has a [[DateValue]] internal slot, then
    // i. Let tv be value.[[DateValue]].
    if d := ThisDate(env, v_h.Get()) {
        return value.FromNumber(DateValue(env, d))
    }
    // 4.c. Else, i. Let v be ? ToPrimitive(value).
    v := runtime.ToPrimitive(env, v_h.Get(), runtime.Hint.Default)
    if word.IsSentinel(v) {
        return v
    }
    // ii. If v is a String, then 1. Assert: the next step never returns an abrupt completion because v is a String.
    // 2. Let tv be the result of parsing v as a date, in exactly the same manner as for the parse method.
    if word.IsString(v) {
        return ParseStringWord(env, v)
    }
    // iii. Else, 1. Let tv be ? ToNumber(v).
    return runtime.ToNumber(env, v)
}

/// Date.parse's reading of String `s` (21.4.3.2) as a Number word: ParseDateIn of its bytes, flattened once.
ParseStringWord(env: mut runtime.Env, s: word.Value): word.Value {
    r := env.s.Flattened(word.RefIndex(s)) else {
        return runtime.InternalIn(env)
    }
    cl := env.s.Cells()
    span := cl.SpanIn(r) else {
        return runtime.InternalIn(env)
    }
    b := cl.SpanBytes(span) else {
        return runtime.InternalIn(env)
    }
    return value.FromNumber(ParseDateIn(&*env, b))
}

// ECMA-262 21.4.3.1 Date.now (sec-date.now)
/// Date.now as a native function over the frame at `fp`: its result, or a sentinel with `cx.pending` set.
export DateNow(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    // 1. Return the time value (UTC) identifying the current time.
    now := NowIn(&*env) else {
        return runtime.InternalIn(env)
    }
    return value.FromNumber(now)
}

// ECMA-262 21.4.3.2 Date.parse (sec-date.parse)
/// Date.parse as a native function over the frame at `fp`: its result, or a sentinel with `cx.pending` set.
export DateParse(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let string be ? ToString(string).
    s := runtime.ToString(env, runtime.Arg(&*env, fp, 0))
    if word.IsSentinel(s) {
        return s
    }
    // 2. Parse the result as a date (`ParseDate` forms); NaN when it matches none.
    return ParseStringWord(env, s)
}

// ECMA-262 21.4.3.4 Date.UTC (sec-date.utc)
/// Date.UTC as a native function over the frame at `fp`: its result, or a sentinel with `cx.pending` set.
export DateUtc(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let y be ? ToNumber(year). 2-7. Each present argument's ? ToNumber, the defaults for the absent ones.
    var parts: [FieldCount]f64 = [0.0; FieldCount]
    if thrown := CoerceFields(env, fp, mut parts) {
        return thrown
    }
    // 8. Let yr be MakeFullYear(y). 9. Return TimeClip(MakeDate(MakeDay(yr, m, dt), MakeTime(h, min, s, milli))).
    return value.FromNumber(TimeClip(DateOfFields(&parts)))
}
