// Why: Promise combinator loops share setup, iterator/key error handling, element
// resolution, and empty-input completion logic.
// What: Comb* temporary slot constants, CombinatorStart, RejectAbrupt,
// CombinatorElement, CombinatorKey, CombinatorEnd, RaceElement, and InvokeThen.
// How: lays out combinator state at fixed Temps offsets so loop bodies preserve all
// capabilities, constructors, records, and keys across arbitrary user calls.

import oct_heap.word

/// The capability's first temporary (C on entry).
export const CombCap: u64 = 0
/// The constructor C.
export const CombC: u64 = 3
/// promiseResolve.
export const CombResolveFn: u64 = 4
/// The combinator record.
export const CombRecord: u64 = 5
/// The element's value, then its promise.
export const CombNext: u64 = 6
/// The element functions, then the captures they are made from.
export const CombOut: u64 = 7
/// The iterable, or the object of a keyed form.
export const CombArg: u64 = 11
/// A keyed form's rooted key names.
export const CombKeys: u64 = 12
/// A keyed form's current key.
export const CombKey: u64 = 13
/// The temporaries a combinator builtin reserves.
export const CombTemps: u64 = 14

// ECMA-262 27.5.4.1 Promise.all (sec-promise.all)
// Steps 1 to 4, and the other combinators' alike.
/// The combinator's capability of C (temporary CombCap of `t` on entry), promiseResolve (27.5.4.1.1
/// GetPromiseResolve) and record (none for race, `form` none). Undefined to go on; else what the builtin returns:
/// EXC or TERM from NewPromiseCapability, or, when GetPromiseResolve threw, the capability's promise already rejected
/// (IfAbruptRejectPromise).
export CombinatorStart(env: mut Env, t: &Temps, form: ?Combinator): word.Value {
    t.Store(mut *env.vs, CombC, t.Load(&*env.vs, CombCap))
    // 2. Let promiseCapability be ? NewPromiseCapability(C).
    made := NewPromiseCapability(env, t, CombCap, true)
    if word.IsSentinel(made) {
        return made
    }
    // 3. Let promiseResolve be Completion(GetPromiseResolve(C)). 4. IfAbruptRejectPromise(promiseResolve, cap).
    got := GetPromiseResolve(env, t)
    if word.IsSentinel(got) {
        return RejectAbrupt(env, t, got)
    }
    // The combinator record (race has none).
    if form.IsNone() {
        return word.Undefined
    }
    rec := NewCombinator(env, t, CombCap)
    if word.IsSentinel(rec) {
        return rec
    }
    t.Store(mut *env.vs, CombRecord, rec)
    return word.Undefined
}

// ECMA-262 27.5.4.1.1 GetPromiseResolve (sec-getpromiseresolve)
// Into temporary CombResolveFn of `t`, from C in CombC: undefined, or a sentinel.
GetPromiseResolve(env: mut Env, t: &Temps): word.Value {
    atom := PromiseAtom(env, "resolve") else {
        return InternalIn(env)
    }
    // 1. Let promiseResolve be ? Get(promiseConstructor, "resolve").
    pr := GenericGetNamed(env, t.Load(&*env.vs, CombC), atom)
    if word.IsSentinel(pr) {
        return pr
    }
    t.Store(mut *env.vs, CombResolveFn, pr)
    // 2. If IsCallable(promiseResolve) is false, throw a TypeError exception. 3. Return promiseResolve.
    if !IsCallable(env, t.Load(&*env.vs, CombResolveFn)) {
        return ThrowIn(env, ErrorKind.TypeError, "Promise resolve is not a function")
    }
    return word.Undefined
}

// ECMA-262 27.5.1.1.1 IfAbruptRejectPromise (sec-ifabruptrejectpromise)
/// For `thrown` (EXC with its value pending, or TERM): rejects the capability in temporaries CombCap to CombCap + 2 of
/// `t` with the pending value and returns its promise, or a sentinel; TERM stays TERM.
export RejectAbrupt(env: mut Env, t: &Temps, thrown: word.Value): word.Value {
    if thrown == word.Term {
        return thrown
    }
    // a. Perform ? Call(capability.[[Reject]], undefined, « value.[[Value]] »).
    done := CapReject(env, t, CombCap, TakePending(env))
    if word.IsSentinel(done) {
        return done
    }
    // b. Return capability.[[Promise]].
    return t.Load(&*env.vs, CombCap)
}

// Resolves one combinator input value, bypassing Promise.resolve when constructor and input are intrinsic.
ResolveCombinatorElement(env: mut Env, t: &Temps): word.Value {
    c := t.Load(&*env.vs, CombC)
    next := t.Load(&*env.vs, CombNext)
    rfn := t.Load(&*env.vs, CombResolveFn)
    if c == PromiseConstructorOf(&*env) && IsIntrinsicPromiseResolve(&*env, rfn) && HasIntrinsicPromiseConstructor(&*env, next) {
        return next
    }
    return CallFunction(env, rfn, c, &[next])
}

// ECMA-262 27.5.4.1.2 PerformPromiseAll (sec-performpromiseall)
// Steps 4.c to 4.o, and the allSettled, any and keyed forms' alike.
/// One element of the combinator whose state is in `t` (CombinatorStart's), its value in temporary CombNext, at list
/// index `index` (KeyedBit set for a keyed form, whose key the caller has put at `index - 1`). Undefined, or EXC or
/// TERM with an error pending.
export CombinatorElement(env: mut Env, form: Combinator, t: &Temps, index: i32): word.Value {
    // c. Append undefined to values.
    if !CombSet(env, t.Load(&*env.vs, CombRecord), Cast[u32](index & ~KeyedBit), word.Undefined) {
        return InternalIn(env)
    }
    // d. Let nextPromise be ? Call(promiseResolve, constructor, « next »).
    np := ResolveCombinatorElement(env, t)
    if word.IsSentinel(np) {
        return np
    }
    t.Store(mut *env.vs, CombNext, np)
    // e-l. The element functions with [[AlreadyCalled]] false, [[Index]], [[Values]], [[Capability]] and
    // [[RemainingElements]].
    made := NewElementFunctions(env, form, t, CombRecord, index, CombOut)
    if word.IsSentinel(made) {
        return made
    }
    // m. Set remainingElementsCount.[[Value]] to remainingElementsCount.[[Value]] + 1.
    _ = CombCount(env, t.Load(&*env.vs, CombRecord), 1)
    // n. Perform ? Invoke(nextPromise, "then", « onFulfilled, onRejected »).
    return InvokeThenDiscard(env, t, CombNext, CombOut)
}

/// Appends key `key` (temporary CombKey of `t`) to a keyed combinator's pairs list at `index` (27.5.4 keyed forms:
/// "Append key to keys"). False on a storage fault.
export CombinatorKey(env: mut Env, t: &Temps, index: u32): bool {
    return CombSet(env, t.Load(&*env.vs, CombRecord), index, t.Load(&*env.vs, CombKey))
}

/// The end of a combinator's loop (27.5.4.1.2 step 4.b): the count less one, the result when it reaches 0, then the
/// capability's promise; or a sentinel.
export CombinatorEnd(env: mut Env, t: &Temps, form: Combinator, keyed: bool): word.Value {
    // i. Set remainingElementsCount.[[Value]] to remainingElementsCount.[[Value]] - 1.
    if CombCount(env, t.Load(&*env.vs, CombRecord), -1) == 0 {
        // ii. If remainingElementsCount.[[Value]] = 0, the result through the capability.
        done := FinishCombinator(env, t.Load(&*env.vs, CombRecord), form == Combinator.Any, keyed)
        if word.IsSentinel(done) {
            return done
        }
    }
    // iii. Return resultCapability.[[Promise]].
    return t.Load(&*env.vs, CombCap)
}

// ECMA-262 27.5.4.5.1 PerformPromiseRace (sec-performpromiserace)
// Step 1.b-c.
/// One element of Promise.race: its value in temporary CombNext of `t` resolved through promiseResolve, then `then`
/// with the capability's [[Resolve]] and [[Reject]]. Undefined, or a sentinel.
export RaceElement(env: mut Env, t: &Temps): word.Value {
    // b. Let nextPromise be ? Call(promiseResolve, constructor, « next »).
    np := ResolveCombinatorElement(env, t)
    if word.IsSentinel(np) {
        return np
    }
    t.Store(mut *env.vs, CombNext, np)
    // c. Perform ? Invoke(nextPromise, "then", « resultCapability.[[Resolve]], resultCapability.[[Reject]] »).
    return InvokeThenDiscard(env, t, CombNext, CombCap +% 1)
}

/// Like `InvokeThen`, when the caller discards any derived Promise returned by `%Promise.prototype.then%`:
/// avoids allocating an unused derived `PromiseCapability` when `v` is an unmodified intrinsic Promise.
InvokeThenDiscard(env: mut Env, t: &Temps, v: u64, args: u64): word.Value {
    v_val := t.Load(&*env.vs, v)
    if HasIntrinsicPromiseConstructor(&*env, v_val) && HasPromiseSpeciesGetter(&*env) && HasIntrinsicPromiseThen(&*env) {
        init := [
            v_val,
            t.Load(&*env.vs, args),
            t.Load(&*env.vs, args +% 1),
            word.Undefined,
            word.Undefined,
            word.Undefined,
        ]
        pt := ReserveTopWith(env, &init) else {
            return word.Exc
        }
        defer Release(env, pt)
        return PerformPromiseThen(env, &pt, 0, 3)
    }
    return InvokeThen(env, t, v, args)
}

/// Invoke(V, "then", « a, b ») (ECMA-262 7.3.20) with V in temporary `v` of `t` and the arguments in `args` and
/// `args + 1`: the call's value, or a sentinel.
export InvokeThen(env: mut Env, t: &Temps, v: u64, args: u64): word.Value {
    then_atom := PromiseAtom(env, "then") else {
        return InternalIn(env)
    }
    // 1. Let func be ? GetV(V, P).
    f := GenericGetNamed(env, t.Load(&*env.vs, v), then_atom)
    if word.IsSentinel(f) {
        return f
    }
    // 2. Return ? Call(func, V, argumentsList).
    return CallFunction(env, f, t.Load(&*env.vs, v), &[t.Load(&*env.vs, args), t.Load(&*env.vs, args +% 1)])
}
