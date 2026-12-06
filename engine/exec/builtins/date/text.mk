// Why: Implements `Date.prototype` string-conversion, JSON serialization, `valueOf`, and `[Symbol.toPrimitive]` natives.
// What: `DateProtoToDateString`, `DateProtoToIsoString`, `DateProtoToJson`, `DateProtoToLocaleDateString`, `DateProtoToLocaleString`, `DateProtoToLocaleTimeString`, `DateProtoToString`, `DateProtoToTimeString`, `DateProtoToUtcString`, `DateProtoValueOf`, `DateProtoToPrimitive`.
// How: Formats finite time values through `format.mk` stack buffers (or `ClockHooks` local zone strings) into single string allocations, roots `this` across `ToPrimitive`/`Get("toISOString")` in `toJSON`, and enforces hint checks in `@@toPrimitive`.

import builtins.string
import oct_heap.stack
import oct_heap.word
import oct_object.value
import runtime
import std.math

/// A formatter of format.mk: writes the form of a finite time value and returns its length.
type Formatter = fn(i64, mut [DateTextCap]u8): int

/// Which local-time string form `DateLocalText` formats.
enum LocalFormatKind: u8 {
    ToString
    ToDateString
    ToTimeString
}

/// The String of formatter `form` over time value `tv`, "Invalid Date" for NaN (ToDateString's step 1 and each
/// form's step 4).
DateText(env: mut runtime.Env, tv: f64, form: Formatter): word.Value {
    if math.IsNan(tv) {
        return string.NamedString(env, "Invalid Date")
    }
    var buf: [DateTextCap]u8 = [0; DateTextCap]
    n := form(Ms(tv), mut buf)
    return string.NewString(env, buf[0..n])
}

/// Formats `tv` in the active host time zone (or UTC with `"Coordinated Universal Time"` when `env.clock` is `none`).
DateLocalText(env: mut runtime.Env, tv: f64, kind: LocalFormatKind): word.Value {
    if math.IsNan(tv) {
        return string.NamedString(env, "Invalid Date")
    }
    if env.clock.IsNone() {
        return match kind {
            .ToString { DateText(env, tv, FormatToString) }
            .ToDateString { DateText(env, tv, FormatToDateString) }
            .ToTimeString { DateText(env, tv, FormatToTimeString) }
        }
    }
    tv_ms := Ms(tv)
    offset_ms := LocalOffsetMsIn(&*env, tv_ms)
    var tz_buf: [64]u8 = [0; 64]
    tz_len := WriteSystemTimeZoneIdIn(&*env, mut tz_buf[..])
    var buf: [DateLocalTextCap]u8 = [0; DateLocalTextCap]
    n := match kind {
        .ToString { FormatToStringWithZone(tv_ms, offset_ms, tz_buf[0..tz_len], mut buf[..]) }
        .ToDateString { FormatToDateStringWithZone(tv_ms, offset_ms, mut buf[..]) }
        .ToTimeString { FormatToTimeStringWithZone(tv_ms, offset_ms, tz_buf[0..tz_len], mut buf[..]) }
    }
    return string.NewString(env, buf[0..n])
}

/// The steps of the local forms that return "Invalid Date" for NaN.
ThisDateLocalText(env: mut runtime.Env, fp: u64, kind: LocalFormatKind): word.Value {
    d := ThisDate(env, runtime.ThisArg(&*env, fp)) else {
        return NotADate(env)
    }
    return DateLocalText(env, DateValue(env, d), kind)
}

/// The steps of the forms that return "Invalid Date" for NaN: 1. Let dateObject be the this value. 2. Perform ?
/// RequireInternalSlot(dateObject, [[DateValue]]). 3. Let tv be dateObject.[[DateValue]]. 4-6. `form` of tv.
ThisDateText(env: mut runtime.Env, fp: u64, form: Formatter): word.Value {
    d := ThisDate(env, runtime.ThisArg(&*env, fp)) else {
        return NotADate(env)
    }
    return DateText(env, DateValue(env, d), form)
}

// ECMA-262 21.4.4.35 Date.prototype.toDateString (sec-date.prototype.todatestring)
/// Date.prototype.toDateString as a native function: ThisDateText's steps; 5-6. DateString(LocalTime(tv)).
export DateProtoToDateString(env: mut runtime.Env, fp: u64): word.Value {
    return ThisDateLocalText(env, fp, LocalFormatKind.ToDateString)
}

// ECMA-262 21.4.4.36 Date.prototype.toISOString (sec-date.prototype.toisostring)
/// Date.prototype.toISOString as a native function over the frame at `fp`: its result, or a sentinel with
/// `cx.pending` set.
export DateProtoToIsoString(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let dateObject be the this value. 2. Perform ? RequireInternalSlot(dateObject, [[DateValue]]).
    d := ThisDate(env, runtime.ThisArg(&*env, fp)) else {
        return NotADate(env)
    }
    // 3. Let tv be dateObject.[[DateValue]]. 4. If tv is not finite, throw a RangeError exception.
    tv := DateValue(env, d)
    if !math.IsFinite(tv) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid time value")
    }
    // 5-7. The Date Time String Format on the UTC time scale; 6. a year it cannot represent throws a RangeError.
    var buf: [DateTextCap]u8 = [0; DateTextCap]
    n := FormatToISOString(Ms(tv), mut buf) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid time value")
    }
    return string.NewString(env, buf[0..n])
}

// ECMA-262 21.4.4.37 Date.prototype.toJSON (sec-date.prototype.tojson)
/// Date.prototype.toJSON as a native function over the frame at `fp`: its result, or a sentinel with `cx.pending`
/// set.
export DateProtoToJson(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let O be ? ToObject(this value).
    o := runtime.ToObject(env, runtime.ThisArg(&*env, fp))
    if word.IsSentinel(o) {
        return o
    }
    // O goes into this frame's `this` cell, a VM-stack root that nothing else reads, and every later step
    // reads it back from there, because ToPrimitive and Get may run script and collect.
    env.vs.WriteFrameCell(fp, stack.CellThis, o)
    // 2. Let tv be ? ToPrimitive(O, number).
    tv := runtime.ToPrimitive(env, o, runtime.Hint.Number)
    if word.IsSentinel(tv) {
        return tv
    }
    // 3. If tv is a Number and tv is not finite, return null.
    if word.IsNumber(tv) && !math.IsFinite(value.NumberValue(tv)) {
        return word.Null
    }
    // 4. Return ? Invoke(O, "toISOString"): 7.3.21 Invoke 1. Let func be ? GetV(V, P). 2. Return ? Call(func, V).
    name := env.s.InternBytes(env.atoms, "toISOString".AsBytes()) else {
        return runtime.InternalIn(env)
    }
    f := runtime.GenericGetNamed(env, runtime.ThisArg(&*env, fp), name)
    if word.IsSentinel(f) {
        return f
    }
    return runtime.Call(env, f, runtime.ThisArg(&*env, fp), NoArgs[..])
}

const NoArgs: [0]word.Value = []

// ECMA-262 21.4.4.38 Date.prototype.toLocaleDateString (sec-date.prototype.tolocaledatestring)
/// Date.prototype.toLocaleDateString as a native function over the frame at `fp`: its result, or a sentinel with
/// `cx.pending` set.
// OCT: without ECMA-402 / Intl, the implementation-defined form is toDateString's.
export DateProtoToLocaleDateString(env: mut runtime.Env, fp: u64): word.Value {
    return ThisDateLocalText(env, fp, LocalFormatKind.ToDateString)
}

// ECMA-262 21.4.4.39 Date.prototype.toLocaleString (sec-date.prototype.tolocalestring)
/// Date.prototype.toLocaleString as a native function over the frame at `fp`: its result, or a sentinel with
/// `cx.pending` set.
// OCT: without ECMA-402 / Intl, the implementation-defined form is toString's.
export DateProtoToLocaleString(env: mut runtime.Env, fp: u64): word.Value {
    return ThisDateLocalText(env, fp, LocalFormatKind.ToString)
}

// ECMA-262 21.4.4.40 Date.prototype.toLocaleTimeString (sec-date.prototype.tolocaletimestring)
/// Date.prototype.toLocaleTimeString as a native function over the frame at `fp`: its result, or a sentinel with
/// `cx.pending` set.
// OCT: without ECMA-402 / Intl, the implementation-defined form is toTimeString's.
export DateProtoToLocaleTimeString(env: mut runtime.Env, fp: u64): word.Value {
    return ThisDateLocalText(env, fp, LocalFormatKind.ToTimeString)
}

// ECMA-262 21.4.4.41 Date.prototype.toString (sec-date.prototype.tostring)
/// Date.prototype.toString as a native function: 1-3. ThisDateText's steps. 4. Return ToDateString(tv).
export DateProtoToString(env: mut runtime.Env, fp: u64): word.Value {
    return ThisDateLocalText(env, fp, LocalFormatKind.ToString)
}

// ECMA-262 21.4.4.42 Date.prototype.toTimeString (sec-date.prototype.totimestring)
/// Date.prototype.toTimeString as a native function: ThisDateText's steps; 5-6. TimeString(LocalTime(tv)) and
/// TimeZoneString(tv).
export DateProtoToTimeString(env: mut runtime.Env, fp: u64): word.Value {
    return ThisDateLocalText(env, fp, LocalFormatKind.ToTimeString)
}

// ECMA-262 21.4.4.43 Date.prototype.toUTCString (sec-date.prototype.toutcstring)
/// Date.prototype.toUTCString as a native function: ThisDateText's steps; 5-11. The weekday, day, month, year and
/// TimeString(tv) on the UTC time scale.
export DateProtoToUtcString(env: mut runtime.Env, fp: u64): word.Value {
    return ThisDateText(env, fp, FormatToUTCString)
}

// ECMA-262 21.4.4.44 Date.prototype.valueOf (sec-date.prototype.valueof)
/// Date.prototype.valueOf as a native function: 1-3. getTime's steps, which return dateObject.[[DateValue]] after
/// RequireInternalSlot.
export DateProtoValueOf(env: mut runtime.Env, fp: u64): word.Value {
    return DateProtoGetTime(env, fp)
}

// ECMA-262 21.4.4.45 Date.prototype [ %Symbol.toPrimitive% ] (sec-date.prototype-%symbol.toprimitive%)
/// Date.prototype [ %Symbol.toPrimitive% ] as a native function over the frame at `fp`: its result, or a sentinel
/// with `cx.pending` set.
export DateProtoToPrimitive(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let O be the this value. 2. If O is not an Object, throw a TypeError exception.
    if !word.IsObject(runtime.ThisArg(&*env, fp)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Date.prototype[Symbol.toPrimitive] called on a non-object")
    }
    // 3. If hint is either "string" or "default", let tryFirst be string. 4. Else if hint is "number", let tryFirst be
    // number. 5. Else, throw a TypeError exception.
    // Re-read `ThisArg` and `Arg(0)` from the rooted VM frame across `HintIs` (`SameValue` may flatten/GC).
    if HintIs(env, runtime.Arg(&*env, fp, 0), env.names.hint_string) || HintIs(env, runtime.Arg(&*env, fp, 0), env.names.hint_default) {
        // 6. Return ? OrdinaryToPrimitive(O, tryFirst).
        return runtime.OrdinaryToPrimitive(env, runtime.ThisArg(&*env, fp), false)
    }
    if HintIs(env, runtime.Arg(&*env, fp, 0), env.names.hint_number) {
        return runtime.OrdinaryToPrimitive(env, runtime.ThisArg(&*env, fp), true)
    }
    return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Invalid hint")
}

/// True when `hint` is a String equal to the atom `atom`: its own cell when it is that atom, else compared by value.
HintIs(env: mut runtime.Env, hint: word.Value, atom: u32): bool {
    if !word.IsString(hint) {
        return false
    }
    want := word.EncodeStringUnchecked(atom)
    return hint == want || (runtime.SameValue(mut *env.s, hint, want) else { false })
}
