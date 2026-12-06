// Why: String.prototype methods share receiver coercion, dual-argument rooting, and safe flat-string byte/unit access.
//
// What: Rooted, StrMethod, ThisStr, ArgStr, SpanOf, Units, IsAscii, IsUtf8, StrWord, and ThisStringValue.
//
// How: Fast-paths methods when receiver and argument are already Strings and no own temporaries are needed; otherwise reserves frame temporaries via runtime.Reserve.

import oct_heap.cage
import oct_heap.stack
import oct_heap.word
import oct_object.cell
import oct_object.string
import runtime

/// The temporaries of a String method: S, then the String of argument 0 (searchString, that, fillString), then the
/// body's own from RootOwn on.
const RootS: u64 = 0
const RootT: u64 = 1
const RootOwn: u64 = 2

/// A String method's rooted values over the native frame at `fp`: with no temporaries (`t` none), S is `this` and
/// the second String argument 0, both already Strings; else each is in its temporary.
struct Rooted {
    fp: u64
    t: ?runtime.Temps
}

/// S, from the VM stack `vs` (`&*env.vs`: a load is no collection point, and it leaves `env.s` free to borrow).
Rooted.S(&self, vs: &stack.VmStack): word.Value {
    return self.Load(vs, RootS)
}

/// The String of argument 0 (a method that converts it).
Rooted.Second(&self, vs: &stack.VmStack): word.Value {
    return self.Load(vs, RootT)
}

/// The UTF-16 length of S (Units; a load, no collection point). A count, not a word: a body keeps it across calls
/// that may collect without holding a raw String word across the call.
Rooted.Units(&self, env: &runtime.Env): u64 {
    return Units(env, self.S(&*env.vs))
}

/// Code unit `i` of S (UnitOf; it may build S's index, a collection point), or none past its end.
Rooted.UnitAt(&self, env: mut runtime.Env, i: u64): ?u16 {
    return UnitOf(env, self.S(&*env.vs), i)
}

/// The value in temporary `cell`; with no temporaries, RootS is `this` and RootT argument 0 (present: StrMethod saw
/// a String there), and an own cell, which no body that asked for own cells reaches, undefined.
Rooted.Load(&self, vs: &stack.VmStack, cell: u64): word.Value {
    if t := self.t {
        return t.Load(vs, cell)
    }
    if cell == RootS {
        return vs.ReadFrameCell(self.fp, stack.CellThis)
    }
    return if cell == RootT { vs.ReadFrameCell(self.fp, stack.CellArgsBase) } else { word.Undefined }
}

/// Stores `v` in temporary `cell` of the VM stack `vs` (`mut *env.vs`).
Rooted.Store(&self, vs: mut stack.VmStack, cell: u64, v: word.Value) {
    if t := self.t {
        t.Store(vs, cell, v)
    }
}

/// The steps of a String method after S (and, for a two-String method, the String of argument 0) is known.
type StrBody = fn(env: mut runtime.Env, r: &Rooted): word.Value

/// Runs a String.prototype method over the native frame at `fp`: steps 1 and 2 (S: ? RequireObjectCoercible(this),
/// ? ToString), then, when `two`, ? ToString(argument 0), then `body`. When `this` (and argument 0) already are
/// Strings and the body keeps nothing of its own (`own` 0), the frame's cells root them and nothing is reserved;
/// else S, the second String and `own` more cells are temporaries, reserved above the first `arity` arguments (the
/// ones the body reads) and released on every exit.
StrMethod(env: mut runtime.Env, fp: u64, arity: u32, two: bool, own: u64, body: StrBody): word.Value {
    if own == 0 && word.IsString(runtime.ThisArg(&*env, fp)) && (!two || word.IsString(runtime.Arg(&*env, fp, 0))) {
        return body(env, &Rooted(fp: fp, t: none))
    }
    t := runtime.Reserve(env, fp, arity, RootOwn + own) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return Converted(env, &Rooted(fp: fp, t: some(t)), two, body)
}

/// StrMethod's conversions into the temporaries of `r`, then `body`.
Converted(env: mut runtime.Env, r: &Rooted, two: bool, body: StrBody): word.Value {
    s := ThisStr(env, r.fp)
    if word.IsSentinel(s) {
        return s
    }
    r.Store(mut *env.vs, RootS, s)
    if two {
        a := ArgStr(env, r.fp, 0)
        if word.IsSentinel(a) {
            return a
        }
        r.Store(mut *env.vs, RootT, a)
    }
    return body(env, r)
}

/// The String a String.prototype method works on, its steps 1 and 2: "Let O be ? RequireObjectCoercible(this value).
/// Let S be ? ToString(O)." A String `this` is its own result, with no call; a sentinel when a step threw.
export ThisStr(env: mut runtime.Env, fp: u64): word.Value {
    this := runtime.ThisArg(&*env, fp)
    if word.IsString(this) {
        return this
    }
    // 7.2.1 RequireObjectCoercible: undefined and null throw a TypeError.
    if word.IsUndefinedOrNull(this) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "String.prototype method called on null or undefined")
    }
    return runtime.ToString(env, runtime.ThisArg(&*env, fp))
}

/// The String of argument `i` (? ToString(args[i])), or a sentinel.
export ArgStr(env: mut runtime.Env, fp: u64, i: u32): word.Value {
    return runtime.ToString(env, runtime.Arg(&*env, fp, i))
}

/// The span of String `s`'s bytes, a rope flattened once (in place: a later SpanNow of the same word allocates
/// nothing); none when the heap cannot flatten it. Flattening may collect: `s` must be read again after it.
export SpanOf(env: mut runtime.Env, s: word.Value): ?string.Span {
    r := env.s.Flattened(word.RefIndex(s)) else {
        return none
    }
    return env.s.Cells().SpanIn(r)
}

/// The span of String `s`, already flattened (SpanOf, Flatten), with no allocation: none for a rope.
SpanNow(env: &runtime.Env, s: word.Value): ?string.Span {
    return env.s.Cells().SpanOf(word.RefIndex(s))
}

/// Flattens String `s` in place so that SpanNow reads its bytes: false when the heap cannot (nothing pending;
/// the caller decides). May collect: `s` must be read again from its root after it.
Flatten(env: mut runtime.Env, s: word.Value): bool {
    _ = env.s.Flattened(word.RefIndex(s)) else {
        return false
    }
    return true
}

/// The UTF-16 length of String `s` (kept in its cell, any form).
export Units(env: &runtime.Env, s: word.Value): u64 {
    return u64(env.s.Cells().Units(word.RefIndex(s)))
}

/// True when String `s` is all ASCII (01 6.1's flag): then unit i is byte i.
export IsAscii(env: &runtime.Env, s: word.Value): bool {
    return (env.s.Cells().Flags(word.RefIndex(s)) & string.FlagAscii) != 0
}

/// True when String `s` is known to be valid UTF-8, no lone surrogate in it (01 6.1's flag). A rope's flag is both
/// sides', a slice's its parent's, so a false flag may still hold a well-formed string: callers scan then.
export IsUtf8(env: &runtime.Env, s: word.Value): bool {
    return (env.s.Cells().Flags(word.RefIndex(s)) & string.FlagUtf8) != 0
}

/// The String word of string cell `idx`.
export StrWord(idx: u32): word.Value {
    return word.EncodeStringUnchecked(idx)
}

// ECMA-262 22.1.3.35.1 ThisStringValue (sec-thisstringvalue)
/// The [[StringData]] of `v` when it is a String or a String wrapper object, else none (step 3's TypeError is the
/// caller's).
export ThisStringValue(env: mut runtime.Env, v: word.Value): ?word.Value {
    // 1. If value is a String, return value.
    if word.IsString(v) {
        return some(v)
    }
    // 2. If value is an Object and value has a [[StringData]] internal slot, then a. Let s be value.[[StringData]].
    // b. Assert: s is a String. c. Return s.
    if !word.IsObject(v) {
        return none
    }
    idx := word.RefIndex(v)
    var h := runtime.HeapOf(mut *env.s)
    rec := env.ss.GetShape(h.ShapeId(idx))
    if rec.instance_type != cell.InstanceStringWrapper {
        return none
    }
    s := h.LoadValue(idx, cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap)), cage.ObjectHeaderBytes)
    return if word.IsString(s) { some(s) } else { none }
}
