// Why: Implements `Array.prototype.join`, `toString`, and `toLocaleString` with linear-time string assembly and stack overflow protection.
// What: `ArrayJoin`, `ArrayToLocaleString`, `ArrayToString`.
// How: Checks available native stack (`JoinReserveBytes`) before allocating a `builder.Builder` for nested/cyclic `toString` recursion, roots separator/receiver/element values in `runtime.Temps`, and polls interrupts during element walks.

import builtins.object
import oct_heap.roots
import oct_heap.word
import runtime

/// The native stack one join needs before it recurses through an element's `toString`: the builder and the calls.
const JoinReserveBytes: u64 = 32768

/// The separator list `toLocaleString` puts between elements (23.1.3.32 step 4: implementation-defined).
const LocaleSeparator: str = ","

/// The temporaries of join and toLocaleString: roots.mk's four, then the builder's.
const JoinCells: u64 = TmpCells + BuilderCells

/// Native stack check before a join's builder takes the stack: throws `RangeError` when the stack is short.
StackRoom(env: mut runtime.Env): word.Value {
    return StackRoomFor(env, JoinReserveBytes)
}

/// Native stack check before a recursion that needs `reserve` bytes of native stack: throws `RangeError` when the stack is short,
/// True otherwise. `runtime.CheckStack` allocates only on the throw path, so a caller's words survive a True result.
StackRoomFor(env: mut runtime.Env, reserve: u64): word.Value {
    var h := roots.Heap.New(mut *env.s.agent_cx, env.pk) else {
        return runtime.InternalIn(env)
    }
    if word.IsSentinel(runtime.CheckStack(mut h, reserve)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Maximum call stack size exceeded")
    }
    return word.True
}

/// The loop join and toLocaleString share (23.1.3.18 steps 5 to 7, 23.1.3.32 steps 5 to 7): the `len` elements of O
/// (TmpO of `t`) joined by sep (TmpV, a String), each element's String made by `locale`'s rule.
JoinElements(env: mut runtime.Env, t: &runtime.Temps, len: u64, locale: bool): word.Value {
    room := StackRoom(env)
    if word.IsSentinel(room) {
        return room
    }
    // 5. Let R be the empty String. 6. Let k be 0.
    var b := NewRootedBuilder(t, TmpCells)
    // 7. Repeat, while k < len:
    for k in 0..len {
        p := Poll(env, k)
        if word.IsSentinel(p) {
            return p
        }
        // a. If k > 0, set R to the string-concatenation of R and sep.
        if k > 0 {
            r := b.Str(env, t.Load(&*env.vs, TmpV))
            if word.IsSentinel(r) {
                return r
            }
        }
        // b. Let element be ? Get(O, ! ToString(𝔽(k))).
        element := GetIndex(env, t.Load(&*env.vs, TmpO), k)
        if word.IsSentinel(element) {
            return element
        }
        // c. If element is either undefined or null, let next be the empty String; otherwise, let next be ?
        // ToString(element) (toLocaleString: ? ToString(? Invoke(element, "toLocaleString"))).
        if word.IsUndefinedOrNull(element) {
            continue
        }
        t.Store(mut *env.vs, TmpW, element)
        next := ElementString(env, t, locale)
        if word.IsSentinel(next) {
            return next
        }
        // d. Set R to the string-concatenation of R and next.
        r := b.Str(env, next)
        if word.IsSentinel(r) {
            return r
        }
    }
    // 8. Return R.
    return b.Finish(env)
}

/// The String of the element in TmpW of `t` for join (ToString) or for toLocaleString (ToString of Invoke(element,
/// "toLocaleString")).
ElementString(env: mut runtime.Env, t: &runtime.Temps, locale: bool): word.Value {
    if !locale {
        return runtime.ToString(env, t.Load(&*env.vs, TmpW))
    }
    atom := Atom(env, "toLocaleString") else {
        return word.Exc
    }
    // ECMA-262 7.3.20 Invoke: 1. Let func be ? GetV(V, P). 2. Return ? Call(func, V, argumentsList).
    f := runtime.GenericGetNamed(env, t.Load(&*env.vs, TmpW), atom)
    if word.IsSentinel(f) {
        return f
    }
    s := runtime.Call0(env, f, t.Load(&*env.vs, TmpW))
    return if word.IsSentinel(s) { s } else { runtime.ToString(env, s) }
}

// ECMA-262 23.1.3.18 Array.prototype.join (sec-array.prototype.join)
/// `Array.prototype.join(separator)`.
export ArrayJoin(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, JoinCells, JoinIn)
}

/// Array.prototype.join's steps over its temporaries `t`.
JoinIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Let O be ? ToObject(this value). 2. Let len be ? LengthOfArrayLike(O).
    len := ThisObjLenIn(env, fp, t) else {
        return word.Exc
    }
    // 3. If separator is undefined, let sep be ",". 4. Else, let sep be ? ToString(separator).
    s := runtime.Arg(&*env, fp, 0)
    sep := if word.IsUndefined(s) { AtomString(env, ",") } else { runtime.ToString(env, s) }
    if word.IsSentinel(sep) {
        return sep
    }
    t.Store(mut *env.vs, TmpV, sep)
    return JoinElements(env, t, len, false)
}

// ECMA-262 23.1.3.32 Array.prototype.toLocaleString (sec-array.prototype.tolocalestring)
/// `Array.prototype.toLocaleString()` (ignores locale arguments without ECMA-402).
export ArrayToLocaleString(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 0, JoinCells, ToLocaleStringIn)
}

/// Array.prototype.toLocaleString's steps over its temporaries `t`.
ToLocaleStringIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Let array be ? ToObject(this value). 2. Let len be ? LengthOfArrayLike(array).
    len := ThisObjLenIn(env, fp, t) else {
        return word.Exc
    }
    // 3. Let separator be the implementation-defined list-separator String.
    sep := AtomString(env, LocaleSeparator)
    if word.IsSentinel(sep) {
        return sep
    }
    t.Store(mut *env.vs, TmpV, sep)
    return JoinElements(env, t, len, true)
}

// ECMA-262 23.1.3.36 Array.prototype.toString (sec-array.prototype.tostring)
/// `Array.prototype.toString()`.
export ArrayToString(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 0, 2, ToStringIn)
}

/// Array.prototype.toString's steps over its temporaries `t`: array in TmpO.
ToStringIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. Let array be ? ToObject(this value).
    array := runtime.ToObject(env, runtime.ThisArg(&*env, fp))
    if word.IsSentinel(array) {
        return array
    }
    t.Store(mut *env.vs, TmpO, array)
    // 2. Let func be ? Get(array, "join").
    join := Atom(env, "join") else {
        return word.Exc
    }
    f := runtime.GenericGetNamed(env, t.Load(&*env.vs, TmpO), join)
    if word.IsSentinel(f) {
        return f
    }
    t.Store(mut *env.vs, TmpA, f)
    // 3. If IsCallable(func) is false, set func to the intrinsic function %Object.prototype.toString%.
    if !IsCallable(env, t.Load(&*env.vs, TmpA)) {
        return object.ObjectToString(env, t.Load(&*env.vs, TmpO))
    }
    // 4. Return ? Call(func, array).
    return runtime.Call0(env, t.Load(&*env.vs, TmpA), t.Load(&*env.vs, TmpO))
}
