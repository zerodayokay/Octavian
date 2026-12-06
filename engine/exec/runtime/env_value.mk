// Why: SetFunctionName and typeof depend on Env to allocate name strings, inspect
// Symbol descriptions, and check [[Call]] on objects.
// What: internal handlers SetFunctionNameIn, TypeOfIn, and TypeOfGlobalIn.
// How: formats Symbol and prefixed function names while rooting target and string words
// in Temps across string allocations.

import oct_front.lumen
import oct_heap.word
import oct_object.symbol

// ECMA-262 10.2.9 SetFunctionName (sec-setfunctionname)
/// SetFunctionName(F, name, prefix) for the SetFunctionName op: `f` the closure CreateClosure just made, `name` a
/// property key (a String, a Symbol, or a Number ToPropertyKey left as an index), `prefix` Lumen's immediate
/// (NamePrefixNone, NamePrefixGet, NamePrefixSet). Undefined, or a sentinel.
// OCT: CreateClosure already gave F its own `name` (the function's name atom or ""), so step 1's assertion does not
// hold and step 6 redefines that configurable property, which ends in the same state.
SetFunctionNameIn(env: mut Env, f: word.Value, name: word.Value, prefix: i32): word.Value {
    if !word.IsObject(f) {
        return InternalIn(env)
    }
    // F and the name being built wait in temporaries across each String's allocation.
    t := ReserveTopWith(env, [f, name][..]) else {
        return word.Exc
    }
    defer Release(env, t)
    return FunctionNameRooted(env, &t, prefix)
}

// SetFunctionName for F in temporary 0 of `t` and the name in temporary 1, which each step's String replaces.
FunctionNameRooted(env: mut Env, t: &Temps, prefix: i32): word.Value {
    name := t.Load(&*env.vs, 1)
    // 2. If name is a Symbol, then a. Let description be name's [[Description]] value. b. If description is
    // undefined, set name to the empty String. c. Else, set name to the string-concatenation of "[", description, "]".
    if word.IsSymbol(name) {
        if !word.IsString(symbol.Description(env.s.Cells(), word.RefIndex(name))) {
            t.Store(mut *env.vs, 1, AtomWord(env.names.empty))
        } else {
            // The symbol, in temporary 1, keeps its description alive and in place (SY2) while "[" is interned.
            open := EvalAtom(env, "[")
            d := symbol.Description(env.s.Cells(), word.RefIndex(t.Load(&*env.vs, 1)))
            if !NameStep(env, t, EvalJoin(env, open, d)) {
                return word.Exc
            }
            close := EvalAtom(env, "]")
            if !NameStep(env, t, EvalJoin(env, t.Load(&*env.vs, 1), close)) {
                return word.Exc
            }
        }
    } else if !NameStep(env, t, ToString(env, t.Load(&*env.vs, 1))) {
        // 3. Private Names are L3's (no class fields at L1). A Number key is its canonical String (7.1.21).
        return word.Exc
    }
    // 4. [[InitialName]] is a built-in function's only (CreateBuiltinFunction sets it).
    // 5. If prefix is present, set name to the string-concatenation of prefix, the code unit 0x0020 (SPACE), and name.
    if prefix == lumen.NamePrefixGet || prefix == lumen.NamePrefixSet {
        p := EvalAtom(env, if prefix == lumen.NamePrefixGet { "get " } else { "set " })
        if !NameStep(env, t, EvalJoin(env, p, t.Load(&*env.vs, 1))) {
            return word.Exc
        }
    }
    // 6. Perform ! DefinePropertyOrThrow(F, "name", PropertyDescriptor { [[Value]]: name, [[Writable]]: false,
    // [[Enumerable]]: false, [[Configurable]]: true }).
    d := DataDescriptor(t.Load(&*env.vs, 1), FnPropAttrs)
    r := DefineOwnProperty(env, word.RefIndex(t.Load(&*env.vs, 0)), NamedKey(env, env.names.name), &d)
    if word.IsSentinel(r) {
        return r
    }
    return word.Undefined
}

// Stores `n`, the next String of the name, in temporary 1 of `t`: false, its throw pending, for a sentinel, which a
// temporary never holds.
NameStep(env: mut Env, t: &Temps, n: word.Value): bool {
    if word.IsSentinel(n) {
        return false
    }
    t.Store(mut *env.vs, 1, n)
    return true
}

// ECMA-262 13.5.3.1 Runtime Semantics: Evaluation, UnaryExpression : typeof UnaryExpression (sec-typeof-operator)
/// The typeof operator over `v` (the operand's value; GetValue ran in the operand's own op): its String.
TypeOfIn(env: mut Env, v: word.Value): word.Value {
    // 4. If val is undefined, return "undefined". 5. If val is null, return "object". 6-10. "string", "symbol",
    // "boolean", "number", "bigint". 11. Assert: val is an Object. 12-13. "object" or "function" by [[Call]].
    name := if word.IsUndefined(v) {
        "undefined"
    } else if word.IsNull(v) {
        "object"
    } else if word.IsString(v) {
        "string"
    } else if word.IsSymbol(v) {
        "symbol"
    } else if v == word.True || v == word.False {
        "boolean"
    } else if word.IsNumber(v) {
        "number"
    } else if word.IsBigInt(v) {
        "bigint"
    } else if IsHtmlDdaObj(&*env, v) {
        "undefined"
    } else if IsCallable(env, v) {
        "function"
    } else {
        "object"
    }
    return EvalAtom(env, name)
}
// ECMA-262 13.5.3.1 (sec-typeof-operator) for an identifier that resolves to a global name (Lumen's TypeOfGlobal, whose
// destination is the operator's String).
TypeOfGlobalIn(env: mut Env, atom: u32): word.Value {
    // 1-2. Let val be the result of evaluating UnaryExpression; an unresolvable Reference gives "undefined".
    // 3. Set val to ? GetValue(val).
    v := GenericTypeOfGlobal(env, atom)
    if word.IsSentinel(v) {
        return v
    }
    // 4-13. Its type's String.
    return TypeOfIn(env, v)
}
