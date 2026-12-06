// Why: Provides the `builtins.regexp` package layer witness and shared RegExp builtin helpers.
// What: `Layer`, `IsRegExp`, and `HasRegExpSlot`.
// How: Delegates `IsRegExp` (ECMA-262 7.2.6) to `builtins.string`, checks `cell.InstanceRegExp` via `object.InstanceTypeOf`, and keeps internal helper values rooted across calls.

import builtins
import builtins.math
import builtins.object
import jsstr = builtins.string
import oct_front.prism.regexp
import oct_heap.word
import oct_object.cell
import oct_object.realm
import oct_object.string
import oct_object.value
import regex
import runtime
import stdmath = std.math
import stdrt = std.runtime

/// Optional GC root guard over `Env.root_scope` for RegExp helper values.
linear struct ReRoot {
    root: ?stdrt.Root[word.Value]
    fallback: word.Value
}

PushReRoot(rs: ?&stdrt.RootScope, v: word.Value): ReRoot {
    if s := rs {
        return ReRoot(root: some(s.Push(v)), fallback: v)
    }
    return ReRoot(root: none, fallback: v)
}

ReRoot.Get(&self): word.Value {
    if r := &self.root {
        return r.Get()
    }
    return self.fallback
}

ReRoot.Pop(self) {
    ReRoot(root: opt, fallback: _) := self
    if r := opt {
        r.Pop()
    }
}

// The RegExp family of builtins (ECMA-262 22.2): the constructor, RegExpBuiltinExec,
// RegExp.prototype's methods and getters (`@@match`, `@@matchAll`, `@@replace`, `@@search`, `@@split`),
// `%RegExpStringIteratorPrototype%`, `RegExp.escape`, `String.prototype.{match,matchAll,replace,replaceAll,search,split}`,
// and Annex B's `RegExp.prototype.compile`, over `oct_exec.regex` and `oct_front.prism/regexp`.
//
// Rooting: every native reserves its temporaries in its own frame (runtime.Reserve), and every
// exported helper reserves with runtime.ReserveTop, re-loading operands from temporaries after every call that may
// collect, allocate, or run script.

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + builtins.Layer() + math.Layer() + object.Layer() + jsstr.Layer() + regex.Layer() + runtime.Layer() + regexp.Layer() + word.Layer() + cell.Layer() + realm.Layer() + string.Layer()
}

// ECMA-262 7.2.6 IsRegExp (sec-isregexp)
/// True when `argument` is an Object that represents a regular expression (`@@match` check, falling back to
/// `[[RegExpMatcher]]`), False, or a sentinel if reading `@@match` threw.
export IsRegExp(env: mut runtime.Env, argument: word.Value): word.Value {
    return jsstr.IsRegExp(env, argument)
}

/// True when `v` is an Object of instance type `cell.InstanceRegExp` (has [[RegExpMatcher]]).
export HasRegExpSlot(env: mut runtime.Env, v: word.Value): bool {
    if !word.IsObject(v) {
        return false
    }
    return object.InstanceTypeOf(env, word.RefIndex(v)) == cell.InstanceRegExp
}

// ECMA-262 7.3.10 GetMethod (sec-getmethod) for a well-known symbol key `sym` (0 means absent).
/// Returns the callable method on `v` for symbol `sym`, `word.Undefined` if absent/null/undefined,
/// or a sentinel (`TypeError` if present and not callable, or if getter threw).
GetMethodSym(env: mut runtime.Env, v: word.Value, sym: u32): word.Value {
    if sym == 0 {
        return word.Undefined
    }
    func := runtime.GenericGetKeyed(env, v, word.EncodeSymbolUnchecked(sym))
    if word.IsSentinel(func) {
        return func
    }
    if word.IsUndefinedOrNull(func) {
        return word.Undefined
    }
    fn_r := PushReRoot(env.root_scope, func)
    defer fn_r.Pop()
    if !runtime.IsCallable(env, fn_r.Get()) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Property is not a function")
    }
    return fn_r.Get()
}

// ECMA-262 7.3.22 SpeciesConstructor (sec-speciesconstructor)
/// Returns the species constructor for rooted object `t[obj_slot]` (or `default_id`), or a sentinel.
SpeciesConstructor(env: mut runtime.Env, t: &runtime.Temps, obj_slot: u64, default_id: realm.IntrinsicId): word.Value {
    // 1. Let C be ? Get(O, "constructor").
    c := runtime.GenericGetNamed(env, t.Load(&*env.vs, obj_slot), env.names.constructor)
    if word.IsSentinel(c) {
        return c
    }
    // 2. If C is undefined, return defaultConstructor.
    if word.IsUndefined(c) {
        return env.realm.GetIntrinsic(default_id)
    }
    // 3. If C is not an Object, throw a TypeError exception.
    if !word.IsObject(c) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "RegExp constructor property is not an object")
    }
    // 4. Let S be ? Get(C, %Symbol.species%).
    if env.names.species == 0 {
        return env.realm.GetIntrinsic(default_id)
    }
    s := runtime.GenericGetKeyed(env, c, word.EncodeSymbolUnchecked(env.names.species))
    if word.IsSentinel(s) {
        return s
    }
    // 5. If S is either undefined or null, return defaultConstructor.
    if word.IsUndefinedOrNull(s) {
        return env.realm.GetIntrinsic(default_id)
    }
    // 6. If IsConstructor(S) is true, return S.
    s_r := PushReRoot(env.root_scope, s)
    defer s_r.Pop()
    if runtime.IsConstructor(env, s_r.Get()) {
        return s_r.Get()
    }
    // 7. Throw a TypeError exception.
    return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Species constructor is not a constructor")
}

// ECMA-262 7.1.7 ToUint32 (sec-touint32)
/// Exact IEEE-754 `ToUint32(argument)`: returns `none` when `? ToNumber(argument)` threw/terminated (`out_sent` set).
ToUint32Word(env: mut runtime.Env, arg: word.Value, out_sent: mut word.Value): ?u32 {
    nw := runtime.ToNumber(env, arg)
    if word.IsSentinel(nw) {
        *out_sent = nw
        return none
    }
    d := value.NumberValue(nw)
    if !stdmath.IsFinite(d) || d == 0.0 {
        return some(0)
    }
    bits := d.Bits()
    exp := Cast[int]((bits >> 52) & 0x7FF) - 1023
    if exp < 0 || exp >= 84 {
        return some(0)
    }
    mant := (bits & 0x000F_FFFF_FFFF_FFFF) | 0x0010_0000_0000_0000
    mag: u32 = if exp <= 52 {
        Trunc[u32](mant >> Cast[u64](52 - exp))
    } else {
        Trunc[u32](mant << Cast[u64](exp - 52))
    }
    if (bits >> 63) != 0 {
        return some(0 -% mag)
    }
    return some(mag)
}

/// Returns `true` when flattened String word `s` contains ASCII byte `ch` (e.g. `'g'`, `'u'`, `'v'`, `'y'`).
StringWordContainsByte(env: mut runtime.Env, s: word.Value, ch: u8): bool {
    if !word.IsString(s) {
        return false
    }
    r := env.s.Flattened(word.RefIndex(s)) else {
        return false
    }
    cl := env.s.Cells()
    span := cl.SpanIn(r) else {
        return false
    }
    b := cl.SpanBytes(span) else {
        return false
    }
    for c in b {
        if c == ch {
            return true
        }
    }
    return false
}

/// Returns `LengthOfArrayLike(t[obj_slot])` (`ToLength(? Get(obj, "length"))`), or `none` on sentinel (`out_sent` set).
LengthOfArrayLikeIn(env: mut runtime.Env, t: &runtime.Temps, obj_slot: u64, out_sent: mut word.Value): ?u64 {
    lv := runtime.GenericGetNamed(env, t.Load(&*env.vs, obj_slot), env.names.length)
    if word.IsSentinel(lv) {
        *out_sent = lv
        return none
    }
    ln := runtime.ToLength(env, lv)
    if word.IsSentinel(ln) {
        *out_sent = ln
        return none
    }
    return some(Cast[u64](value.NumberValue(ln)))
}

/// Creates `{ value: t[val_slot], done }` using `t[obj_slot]` as a GC root (ECMA-262 7.4.17).
CreateRegExpIterResult(env: mut runtime.Env, t: &runtime.Temps, val_slot: u64, obj_slot: u64, done: bool): word.Value {
    obj := runtime.OrdinaryCreateFromConstructor(env, word.Undefined, realm.IntrinsicId.ObjectProto)
    if word.IsSentinel(obj) {
        return obj
    }
    t.Store(mut *env.vs, obj_slot, obj)
    av := env.s.InternBytes(env.atoms, "value".AsBytes()) else {
        return runtime.InternalIn(env)
    }
    rv := runtime.GenericDefineNamed(env, t.Load(&*env.vs, obj_slot), av, t.Load(&*env.vs, val_slot))
    if word.IsSentinel(rv) {
        return rv
    }
    ad := env.s.InternBytes(env.atoms, "done".AsBytes()) else {
        return runtime.InternalIn(env)
    }
    rd := runtime.GenericDefineNamed(env, t.Load(&*env.vs, obj_slot), ad, word.BoxBool(done))
    if word.IsSentinel(rd) {
        return rd
    }
    return t.Load(&*env.vs, obj_slot)
}

/// Reads `? Get(obj, idx)` for array index `idx` on rooted object `t[obj_slot]`.
GetIndexOn(env: mut runtime.Env, t: &runtime.Temps, obj_slot: u64, idx: u64): word.Value {
    key := value.FromNumber(Cast[f64](idx))
    return runtime.GenericGetKeyed(env, t.Load(&*env.vs, obj_slot), key)
}
