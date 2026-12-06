// Why: The String constructor converts or wraps values and String.raw assembles raw template literals.
//
// What: StringConstructor and StringRaw.
//
// How: Handles Symbol descriptive strings when called without new, wraps via ToObject on [[Construct]], and reads raw template arrays with frame temporaries rooted.

import oct_heap.word
import oct_object.realm
import oct_object.symbol
import oct_object.value
import runtime

/// The String constructor's temporaries on its [[Construct]] path: s, then the wrapper O; the prototype.
const CtorS: u64 = 0
const CtorProto: u64 = 1
const CtorCells: u64 = 2

// ECMA-262 22.1.1.1 String (sec-string-constructor-string-value)
/// String as a native function over the frame at `fp`: its result, or a sentinel with `cx.pending` set.
export StringConstructor(env: mut runtime.Env, fp: u64): word.Value {
    argc := runtime.ArgCount(&*env, fp)
    if word.IsUndefined(runtime.NewTargetArg(&*env, fp)) {
        // 2.a. If NewTarget is undefined and value is a Symbol, return SymbolDescriptiveString(value).
        if argc > 0 && word.IsSymbol(runtime.Arg(&*env, fp, 0)) {
            return SymbolDescriptiveString(env, fp)
        }
        // 1-2. s. 3. If NewTarget is undefined, return s.
        return ValueString(env, fp, argc)
    }
    t := runtime.Reserve(env, fp, 1, CtorCells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return StringCreateSteps(env, &Rooted(fp: fp, t: some(t)), argc)
}

/// Steps 1 and 2.b: the empty String when no value is present (`argc` 0), else ? ToString(value).
ValueString(env: mut runtime.Env, fp: u64, argc: u32): word.Value {
    if argc == 0 {
        return NamedString(env, "")
    }
    return runtime.ToString(env, runtime.Arg(&*env, fp, 0))
}

/// String's steps 1, 2 and 4 with a NewTarget, over its temporaries `r`.
StringCreateSteps(env: mut runtime.Env, r: &Rooted, argc: u32): word.Value {
    // 1. If value is not present, let s be the empty String. 2.b. Else, let s be ? ToString(value).
    s := ValueString(env, r.fp, argc)
    if word.IsSentinel(s) {
        return s
    }
    r.Store(mut *env.vs, CtorS, s)
    // 4. Return StringCreate(s, ? GetPrototypeFromConstructor(NewTarget, "%String.prototype%")).
    proto := runtime.GenericGetNamed(env, runtime.NewTargetArg(&*env, r.fp), env.names.prototype)
    if word.IsSentinel(proto) {
        return proto
    }
    r.Store(mut *env.vs, CtorProto, proto)
    // StringCreate's object is ToObject's String wrapper (%String.prototype%, `length`, [[StringData]]); a
    // constructor whose `prototype` is another Object gives it that prototype.
    // OCT: GetFunctionRealm uses the current realm when functions do not carry a distinct realm.
    o := runtime.ToObject(env, r.Load(&*env.vs, CtorS))
    if word.IsSentinel(o) {
        return o
    }
    p := r.Load(&*env.vs, CtorProto)
    if !word.IsObject(p) || p == env.realm.GetIntrinsic(realm.IntrinsicId.StringProto) {
        return o
    }
    r.Store(mut *env.vs, CtorS, o)
    set := runtime.SetPrototypeOf(env, word.RefIndex(o), p)
    return if word.IsSentinel(set) { set } else { r.Load(&*env.vs, CtorS) }
}

/// SymbolDescriptiveString's one temporary: the description.
const DescCell: u64 = 0

// ECMA-262 20.4.3.3.1 SymbolDescriptiveString (sec-symboldescriptivestring)
/// SymbolDescriptiveString(argument 0 of the frame at `fp`, a Symbol).
SymbolDescriptiveString(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 1, 1) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    r := Rooted(fp: fp, t: some(t))
    // 1. Let desc be sym's [[Description]] value. 2. If desc is undefined, set desc to the empty String.
    desc := symbol.Description(env.s.Cells(), word.RefIndex(runtime.Arg(&*env, fp, 0)))
    r.Store(mut *env.vs, DescCell, desc)
    // 3. Assert: desc is a String. 4. Return the string-concatenation of "Symbol(", desc, and ")".
    var b := NewBuilder(fp)
    defer b.ReleaseTemps(env)
    done := DescriptiveInto(env, &r, mut b)
    return b.End(env, done)
}

/// "Symbol(", the description in DescCell of `r` when it is a String, and ")" into `b`: True, or a sentinel.
DescriptiveInto(env: mut runtime.Env, r: &Rooted, b: mut Builder): word.Value {
    open := b.Push(env, "Symbol(".AsBytes())
    if word.IsSentinel(open) {
        return open
    }
    if word.IsString(r.Load(&*env.vs, DescCell)) {
        d := b.PushString(env, r, DescCell)
        if word.IsSentinel(d) {
            return d
        }
    }
    return b.Push(env, ")".AsBytes())
}

/// String.raw's temporaries: cooked, then literals; the piece being appended.
const RawLiterals: u64 = 0
const RawPiece: u64 = 1
const RawCells: u64 = 2

// ECMA-262 22.1.2.4 String.raw (sec-string.raw)
/// String.raw as a native function over the frame at `fp`: its result, or a sentinel with `cx.pending` set.
export StringRaw(env: mut runtime.Env, fp: u64): word.Value {
    // The argument count, read before Reserve counts the temporaries in cell 3.
    argc := runtime.ArgCount(&*env, fp)
    t := runtime.Reserve(env, fp, argc, RawCells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return RawSteps(env, &Rooted(fp: fp, t: some(t)), argc)
}

/// String.raw's steps over its temporaries `r`, with `argc` arguments.
RawSteps(env: mut runtime.Env, r: &Rooted, argc: u32): word.Value {
    // 1. Let substitutionCount be the number of elements in substitutions.
    subs: u64 = if argc > 0 { u64(argc - 1) } else { 0 }
    // 2. Let cooked be ? ToObject(template).
    cooked := runtime.ToObject(env, runtime.Arg(&*env, r.fp, 0))
    if word.IsSentinel(cooked) {
        return cooked
    }
    r.Store(mut *env.vs, RawLiterals, cooked)
    // 3. Let literals be ? ToObject(? Get(cooked, "raw")): intern the key's atom just before its one use.
    raw_name := env.s.InternBytes(env.atoms, "raw".AsBytes()) else {
        return runtime.InternalIn(env)
    }
    raw := runtime.GenericGetNamed(env, r.Load(&*env.vs, RawLiterals), raw_name)
    if word.IsSentinel(raw) {
        return raw
    }
    literals := runtime.ToObject(env, raw)
    if word.IsSentinel(literals) {
        return literals
    }
    r.Store(mut *env.vs, RawLiterals, literals)
    // 4. Let literalCount be ? LengthOfArrayLike(literals).
    count_w := runtime.ToLength(env, runtime.GenericGetNamed(env, r.Load(&*env.vs, RawLiterals), env.names.length))
    if word.IsSentinel(count_w) {
        return count_w
    }
    count := Cast[u64](value.NumberValue(count_w))
    // 5. If literalCount <= 0, return the empty String.
    if count == 0 {
        return NamedString(env, "")
    }
    // 6. Let R be the empty String. 7. Let nextIndex be 0.
    var b := NewBuilder(r.fp)
    defer b.ReleaseTemps(env)
    done := RawInto(env, r, mut b, count, subs)
    return b.End(env, done)
}

/// String.raw's step 8 into `b`, over `count` literals and `subs` substitutions: True, or a sentinel.
RawInto(env: mut runtime.Env, r: &Rooted, b: mut Builder, count: u64, subs: u64): word.Value {
    var next: u64 = 0
    // 8. Repeat,
    for {
        // a. Let nextLiteralVal be ? Get(literals, ! ToString(F(nextIndex))). b. Let nextLiteral be ?
        // ToString(nextLiteralVal). c. Set R to the string-concatenation of R and nextLiteral.
        lit := runtime.GenericGetKeyed(env, r.Load(&*env.vs, RawLiterals), value.FromNumber(Cast[f64](next)))
        if word.IsSentinel(lit) {
            return lit
        }
        a := Append(env, r, b, lit)
        if word.IsSentinel(a) {
            return a
        }
        // d. If nextIndex + 1 = literalCount, return R.
        if next + 1 == count {
            return word.True
        }
        // e. If nextIndex < substitutionCount, then i. Let nextSubVal be substitutions[nextIndex]. ii. Let nextSub be ?
        // ToString(nextSubVal). iii. Set R to the string-concatenation of R and nextSub.
        if next < subs {
            sa := Append(env, r, b, runtime.Arg(&*env, r.fp, Trunc[u32](next + 1)))
            if word.IsSentinel(sa) {
                return sa
            }
        }
        // f. Set nextIndex to nextIndex + 1.
        next += 1
    }
}

/// Appends ? ToString(`v`) to `b` through RawPiece: True, or the sentinel a step returned.
Append(env: mut runtime.Env, r: &Rooted, b: mut Builder, v: word.Value): word.Value {
    s := runtime.ToString(env, v)
    if word.IsSentinel(s) {
        return s
    }
    r.Store(mut *env.vs, RawPiece, s)
    return b.PushString(env, r, RawPiece)
}
