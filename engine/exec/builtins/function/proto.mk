// Why: Implements `%Function.prototype%` itself and its methods (`apply`, `bind`, `call`, `toString`, `[Symbol.hasInstance]`).
// What: `MaxStackArgs`, `ApplyNative`, `BindNative`, `ToStringNative`, `HasInstanceNative`, `CallNative`, `FunctionPrototypeNative`.
// How: Roots `this` and temporary argument stores in `runtime.Temps` across `CreateListFromArrayLike` getters and `BindNative`, checks `NativeFunction` identifier grammar directly on own `.name` slots without invoking getters, and copies argument lists into stack or scratch buffers right before `runtime.Call` or `NewBoundFunction`.

import builtins.object
import oct_heap.word
import oct_object.cell
import oct_object.elements
import oct_object.exotic
import oct_object.prop
import oct_object.shape
import oct_object.value
import runtime
import std.math

/// The most arguments `apply`, `call` and `bind` pass from a stack buffer; a longer list takes a call-scoped scratch arena.
export const MaxStackArgs: int = 64

/// The longest argument list `apply` builds: a list past it is a RangeError before any element is read, since the VM
/// stack could not hold the callee's frame either.
const MaxListArgs: f64 = 16_777_216.0

/// The attributes of a function's `length` and `name` (10.2.9, 10.2.10): configurable only.
const FnPropAttrs: u8 = shape.AttrConfigurable

/// apply's arguments: `thisArg` then `argArray`.
const ApplyArity: u32 = 2

// ECMA-262 20.2.3.1 Function.prototype.apply (sec-function.prototype.apply)
/// The native of Function.prototype.apply: calls `this` with argument 0 as its `this` and the elements of argument 1
/// as its arguments, read into temporaries (a heap store past runtime.MaxTemps): its value, or a sentinel.
export ApplyNative(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let func be the this value. 2. If IsCallable(func) is false, throw a TypeError exception.
    if !runtime.IsCallable(env, runtime.ThisArg(&*env, fp)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Function.prototype.apply was called on a non-function")
    }
    // 3. If argArray is either undefined or null, then a. Perform PrepareForTailCall(). b. Return ? Call(func,
    // thisArg).
    if word.IsUndefinedOrNull(runtime.Arg(&*env, fp, 1)) {
        return runtime.Call0(env, runtime.ThisArg(&*env, fp), runtime.Arg(&*env, fp, 0))
    }
    // 4. Let argList be ? CreateListFromArrayLike(argArray).
    n := ArrayLikeLength(env, fp) else {
        return word.Exc
    }
    if n == 0 {
        return CallWith(env, fp, object.NoValues[..])
    }
    if Cast[u64](n) > runtime.MaxTemps {
        return ApplyStored(env, fp, n)
    }
    t := runtime.Reserve(env, fp, ApplyArity, Cast[u64](n)) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return ApplyIn(env, fp, &t, n)
}

/// apply's steps 4 to 6 with its `n` elements read into temporaries `t` (cell i holds element i).
ApplyIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps, n: int): word.Value {
    // 7.3.19 CreateListFromArrayLike 4-6: each element read by ? Get, which may run a getter.
    for i in 0..n {
        next := ElementOf(env, fp, i)
        if word.IsSentinel(next) {
            return next
        }
        t.Store(mut *env.vs, Cast[u64](i), next)
    }
    // 5. Perform PrepareForTailCall(). 6. Return ? Call(func, thisArg, argList): the list leaves its temporaries for a
    // buffer only now, with no collection point before Call writes it into the callee's frame.
    if n <= MaxStackArgs {
        var buf: [MaxStackArgs]word.Value = [word.Undefined; MaxStackArgs]
        for i in 0..n {
            buf[i] = t.Load(&*env.vs, Cast[u64](i))
        }
        return CallWith(env, fp, buf[0..n])
    }
    // Use a call-scoped scratch sub-arena so temporary argument slices are released on return.
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    var list := sc.Slice[word.Value](n) else {
        return runtime.InternalIn(env)
    }
    for i in 0..n {
        list[i] = t.Load(&*env.vs, Cast[u64](i))
    }
    return CallWith(env, fp, list[..])
}

/// apply's list past runtime.MaxTemps: its elements in a private Array, the heap store rooted from one
/// temporary, read into a scratch list just before the call.
ApplyStored(env: mut runtime.Env, fp: u64, n: int): word.Value {
    t := runtime.Reserve(env, fp, ApplyArity, 1) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return ApplyStoredIn(env, fp, &t, n)
}

/// ApplyStored's steps over its one temporary `t`, the store.
ApplyStoredIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps, n: int): word.Value {
    store := object.CreateArrayFromList(env, object.NoValues[..])
    if word.IsSentinel(store) {
        return store
    }
    t.Store(mut *env.vs, 0, store)
    for i in 0..n {
        next := ElementOf(env, fp, i)
        if word.IsSentinel(next) {
            return next
        }
        // The store is private and dense: one append per element, which may grow it (a collection point, after
        // which the store is read from its temporary again). One statement: the heap view is made after the store
        // and the element are read, and creating the heap view counts as a collection point.
        _ = exotic.ArraySetIndex(mut runtime.HeapOf(mut *env.s), word.RefIndex(t.Load(&*env.vs, 0)), Trunc[u32](Cast[u64](i)), next, true) else {
            return runtime.InternalIn(env)
        }
    }
    // Use a call-scoped scratch sub-arena so temporary argument slices are released on return.
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    var list := sc.Slice[word.Value](n) else {
        return runtime.InternalIn(env)
    }
    // No collection point from here to Call: lattice reads only.
    h := runtime.HeapOf(mut *env.s)
    arr := word.RefIndex(t.Load(&*env.vs, 0))
    for i in 0..n {
        list[i] = elements.GetElement(&h, arr, Trunc[u32](Cast[u64](i))) else { word.Undefined }
    }
    return CallWith(env, fp, list[..])
}

/// Calls apply's or call's function (`this`) with argument 0 as its `this` and `args`.
CallWith(env: mut runtime.Env, fp: u64, args: []word.Value): word.Value {
    return runtime.Call(env, runtime.ThisArg(&*env, fp), runtime.Arg(&*env, fp, 0), args)
}

// ECMA-262 7.3.19 CreateListFromArrayLike (sec-createlistfromarraylike), steps 1 to 3
/// The length of apply's array-like (argument 1 of the frame at `fp`): its count, or none with a sentinel pending (a
/// TypeError for a non-object, a RangeError past MaxListArgs).
ArrayLikeLength(env: mut runtime.Env, fp: u64): ?int {
    // 1. If elementTypes is not present, set elementTypes to all types. 2. If obj is not an Object, throw a TypeError.
    obj := runtime.Arg(&*env, fp, 1)
    if !word.IsObject(obj) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "CreateListFromArrayLike called on non-object")
        return none
    }
    // 3. Let len be ? LengthOfArrayLike(obj).
    lw := runtime.ToLength(env, runtime.GenericGetNamed(env, obj, env.names.length))
    if word.IsSentinel(lw) {
        return none
    }
    len := value.NumberValue(lw)
    if len > MaxListArgs {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Too many arguments in function call")
        return none
    }
    return some(Cast[int](len))
}

// ECMA-262 7.3.19 CreateListFromArrayLike, step 6
/// 6.a. Let indexName be ! ToString(index). b. Let next be ? Get(obj, indexName): element `i` of apply's array-like.
ElementOf(env: mut runtime.Env, fp: u64, i: int): word.Value {
    return runtime.GenericGetKeyed(env, runtime.Arg(&*env, fp, 1), word.BoxInt32(Cast[i32](i)))
}

/// bind's temporaries: the bound function F, then the target's name.
const BindF: u64 = 0
const BindName: u64 = 1
const BindCells: u64 = 2

// ECMA-262 20.2.3.2 Function.prototype.bind (sec-function.prototype.bind)
/// The native of Function.prototype.bind: a bound function of `this` with argument 0 as its `this` and the rest as
/// its arguments, its `length` and `name` set from the target's: the function, or a sentinel.
export BindNative(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let Target be the this value. 2. If IsCallable(Target) is false, throw a TypeError exception.
    if !runtime.IsCallable(env, runtime.ThisArg(&*env, fp)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Bind must be called on a function")
    }
    // The bound arguments' count, read before Reserve counts the temporaries in cell 3.
    n := RestCount(&*env, fp, 1)
    t := runtime.Reserve(env, fp, 1, BindCells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return BindIn(env, fp, &t, n)
}

/// bind's steps 3 to 11 over its temporaries `t`, with `n` bound arguments (arguments 1 to n).
BindIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps, n: int): word.Value {
    // 3. Let F be ? BoundFunctionCreate(Target, thisArg, args).
    f := NewBound(env, fp, n)
    if word.IsSentinel(f) {
        return f
    }
    t.Store(mut *env.vs, BindF, f)
    // 4. Let L be 0. 5. Let targetHasLength be ? HasOwnProperty(Target, "length").
    length_key := prop.AtomPropertyKey(env.s.Cells(), env.names.length)
    has := object.HasOwnProperty(env, word.RefIndex(runtime.ThisArg(&*env, fp)), length_key)
    if word.IsSentinel(has) {
        return has
    }
    var l: f64 = 0.0
    // 6. If targetHasLength is true, then a. Let targetLen be ? Get(Target, "length").
    if has == word.True {
        target := runtime.ThisArg(&*env, fp)
        target_len := runtime.GetProperty(env, word.RefIndex(target), length_key, target)
        if word.IsSentinel(target_len) {
            return target_len
        }
        // b. If targetLen is a Number, then i. If +inf, set L to +inf. ii. Else if -inf, set L to 0. iii. Else: 1.
        // Let targetLenAsInt be ! ToIntegerOrInfinity(targetLen). 2. Set L to max(targetLenAsInt - argCount, 0).
        if word.IsNumber(target_len) {
            tl := object.IntegerOrInfinity(value.NumberValue(target_len))
            l = math.Max(tl - Cast[f64](n), 0.0)
        }
    }
    // 7. Perform SetFunctionLength(F, L).
    if !DefineFnProp(env, t.Load(&*env.vs, BindF), length_key, value.FromNumber(l)) {
        return word.Exc
    }
    // 8. Let targetName be ? Get(Target, "name"). 9. If targetName is not a String, set targetName to "".
    name_key := prop.AtomPropertyKey(env.s.Cells(), env.names.name)
    target := runtime.ThisArg(&*env, fp)
    target_name := runtime.GetProperty(env, word.RefIndex(target), name_key, target)
    if word.IsSentinel(target_name) {
        return target_name
    }
    t.Store(mut *env.vs, BindName, target_name)
    // 10. Perform SetFunctionName(F, targetName, "bound"): "bound " then the name, the prefix's atom interned just
    // before its one use (an unreferenced atom is ephemeral).
    var name := object.AtomString(env, "bound ")
    if word.IsString(t.Load(&*env.vs, BindName)) {
        name = object.Join(env, name, t.Load(&*env.vs, BindName))
    }
    if word.IsSentinel(name) {
        return name
    }
    if !DefineFnProp(env, t.Load(&*env.vs, BindF), name_key, name) {
        return word.Exc
    }
    // 11. Return F.
    return t.Load(&*env.vs, BindF)
}

/// BoundFunctionCreate(Target, thisArg, args) over the frame at `fp`: its `n` bound arguments (arguments 1 to n) go
/// to a Mk buffer just before the call, from a stack buffer or a scratch arena past it.
// OCT: NewBoundFunction holds `args` across Target's [[GetPrototypeOf]] (a Proxy trap can run script).
NewBound(env: mut runtime.Env, fp: u64, n: int): word.Value {
    if n <= MaxStackArgs {
        var buf: [MaxStackArgs]word.Value = [word.Undefined; MaxStackArgs]
        CopyArgs(&*env, fp, 1, mut buf[0..n])
        return runtime.NewBoundFunction(env, runtime.ThisArg(&*env, fp), runtime.Arg(&*env, fp, 0), buf[0..n])
    }
    // Use a call-scoped scratch sub-arena so temporary argument slices are released on return.
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    var list := sc.Slice[word.Value](n) else {
        return runtime.InternalIn(env)
    }
    CopyArgs(&*env, fp, 1, mut list[..])
    return runtime.NewBoundFunction(env, runtime.ThisArg(&*env, fp), runtime.Arg(&*env, fp, 0), list[..])
}

/// Defines function `f`'s own `length` or `name` (`key`) as `v`, configurable only (SetFunctionLength,
/// SetFunctionName): false with a sentinel pending.
DefineFnProp(env: mut runtime.Env, f: word.Value, key: prop.PropertyKey, v: word.Value): bool {
    return object.DefinePropertyOrThrow(env, word.RefIndex(f), key, &runtime.DataDescriptor(v, FnPropAttrs))
}

/// toString's one temporary: the name, then "function " and the name.
const ToStringCells: u64 = 1

// ECMA-262 20.2.3.5 Function.prototype.toString (sec-function.prototype.tostring)
/// The native of Function.prototype.toString: the source text of `this`, or a sentinel.
// OCT: every function answers the NativeFunction form when the code record does not provide [[SourceText]].
export ToStringNative(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let func be the this value. 5. Throw a TypeError exception (not callable).
    if !runtime.IsCallable(env, runtime.ThisArg(&*env, fp)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Function.prototype.toString requires that 'this' be a Function")
    }
    t := runtime.Reserve(env, fp, 0, ToStringCells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return ToStringIn(env, fp, &t)
}

/// True when UTF-8 bytes `b` are a valid `NativeFunction` optional accessor + IdentifierName
/// (`[("get " | "set ")] [A-Za-z_$][A-Za-z0-9_$]*`, or empty). Non-identifier names like `[Symbol.match]` or
/// `"bound foo"` return false so `Function.prototype.toString` emits `"function () { [native code] }"` per
/// ECMA-262 20.2.3.5 `NativeFunction` grammar.
IsValidNativeFunctionName(b: []u8): bool {
    if b.Len() == 0 {
        return true
    }
    var i := 0
    if b.Len() > 4 && b[3] == 0x20 && ((b[0] == 0x67 && b[1] == 0x65 && b[2] == 0x74) || (b[0] == 0x73 && b[1] == 0x65 && b[2] == 0x74)) {
        // "get " or "set "
        i = 4
    }
    if i >= b.Len() {
        return false
    }
    first := b[i]
    if !((first >= 0x41 && first <= 0x5A) || (first >= 0x61 && first <= 0x7A) || first == 0x5F || first == 0x24) {
        return false
    }
    for j in (i + 1)..b.Len() {
        c := b[j]
        if !((c >= 0x41 && c <= 0x5A) || (c >= 0x61 && c <= 0x7A) || (c >= 0x30 && c <= 0x39) || c == 0x5F || c == 0x24) {
            return false
        }
    }
    return true
}

/// Reads a non-accessor own String `name` data slot directly from function cell `func` without invoking user
/// getters or Proxy traps (`ECMA-262 20.2.3.5`). Returns `word.Undefined` for non-function callables (BoundFunction,
/// Proxy), accessor/non-string `.name`, or names that are not valid `NativeFunction` names.
ReadSafeOwnFunctionName(env: mut runtime.Env, func: word.Value): word.Value {
    if !word.IsObject(func) {
        return word.Undefined
    }
    idx := word.RefIndex(func)
    name_pk := match prop.AtomPropertyKey(env.s.Cells(), env.names.name) {
        .Named(k) { k }
        .Index(i: _) { return word.Undefined }
    }
    var h := runtime.HeapOf(mut *env.s)
    rec := env.ss.GetShape(h.ShapeId(idx))
    if !cell.IsFunctionType(rec.instance_type) {
        return word.Undefined
    }
    keys := runtime.KeysOf(&h)
    desc := prop.GetOwnProperty[prop.CellKeys](&h, env.ss, &keys, idx, name_pk) else {
        return word.Undefined
    }
    if (desc.attrs & shape.AttrAccessor) != 0 || !word.IsString(desc.value) {
        return word.Undefined
    }
    return desc.value
}

/// toString's step 3/4 over its temporary `t` (never invokes user `.name` getters or Proxy traps).
ToStringIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 3-4. Built-in / callable NativeFunction representation: "function " + safeName + "() { [native code] }".
    // Never performs [[Get]](func, "name") so getters and Proxy traps cannot be observed.
    raw_name := ReadSafeOwnFunctionName(env, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, 0, raw_name)
    var use_name := false
    if word.IsString(t.Load(&*env.vs, 0)) {
        flat := env.s.Flattened(word.RefIndex(t.Load(&*env.vs, 0))) else {
            return runtime.InternalIn(env)
        }
        cl := env.s.Cells()
        if span := cl.SpanIn(flat) {
            if b := cl.SpanBytes(span) {
                use_name = b.Len() > 0 && IsValidNativeFunctionName(b)
            }
        }
    }
    if !use_name {
        return object.AtomString(env, "function () { [native code] }")
    }
    head := object.AtomString(env, "function ")
    if word.IsSentinel(head) {
        return head
    }
    joined := object.Join(env, head, t.Load(&*env.vs, 0))
    if word.IsSentinel(joined) {
        return joined
    }
    t.Store(mut *env.vs, 0, joined)
    tail := object.AtomString(env, "() { [native code] }")
    if word.IsSentinel(tail) {
        return tail
    }
    return object.Join(env, t.Load(&*env.vs, 0), tail)
}

// ECMA-262 20.2.3.6 Function.prototype [ %Symbol.hasInstance% ] (sec-function.prototype-%symbol.hasinstance%)
/// The native of Function.prototype[@@hasInstance]: OrdinaryHasInstance(this, V).
export HasInstanceNative(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let F be the this value. 2. Return ? OrdinaryHasInstance(F, V).
    return runtime.OrdinaryHasInstance(env, runtime.ThisArg(&*env, fp), runtime.Arg(&*env, fp, 0))
}

/// The count of the frame's arguments from index `from` on (read before any Reserve: cell 3 then counts temporaries).
RestCount(env: &runtime.Env, fp: u64, from: u32): int {
    argc := runtime.ArgCount(env, fp)
    return if argc > from { Cast[int](argc - from) } else { 0 }
}

/// Copies the frame's arguments from index `from` on into `out` (as many as it holds).
CopyArgs(env: &runtime.Env, fp: u64, from: u32, out: mut []word.Value) {
    for i in 0..out.Len() {
        out[i] = runtime.Arg(env, fp, from + Trunc[u32](Cast[u64](i)))
    }
}

/// The frame's arguments from index `from` on, copied into `buf`: their count, or none with an internal error
/// pending for more than the buffer holds (MaxStackArgs; the Function constructor's parameters).
RestArgs(env: mut runtime.Env, fp: u64, from: u32, buf: mut []word.Value): ?int {
    n := RestCount(&*env, fp, from)
    if n > buf.Len() {
        _ = runtime.InternalIn(env)
        return none
    }
    CopyArgs(&*env, fp, from, mut buf[0..n])
    return some(n)
}

// ECMA-262 20.2.3.3 Function.prototype.call (sec-function.prototype.call)
/// The native of Function.prototype.call.
export CallNative(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let func be the this value. 2. If IsCallable(func) is false, throw a TypeError exception.
    if !runtime.IsCallable(env, runtime.ThisArg(&*env, fp)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Function.prototype.call was called on a non-function")
    }
    // 3. Perform PrepareForTailCall(). 4. Return ? Call(func, thisArg, args): copied from the frame just before the
    // call, to a stack buffer, or a scratch arena past it.
    n := RestCount(&*env, fp, 1)
    if n <= MaxStackArgs {
        var buf: [MaxStackArgs]word.Value = [word.Undefined; MaxStackArgs]
        CopyArgs(&*env, fp, 1, mut buf[0..n])
        return CallWith(env, fp, buf[0..n])
    }
    // Use a call-scoped scratch sub-arena so temporary argument slices are released on return.
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    var list := sc.Slice[word.Value](n) else {
        return runtime.InternalIn(env)
    }
    CopyArgs(&*env, fp, 1, mut list[..])
    return CallWith(env, fp, list[..])
}

/// The native of %Function.prototype% itself (20.2.3: it accepts any arguments and returns undefined).
export FunctionPrototypeNative(env: mut runtime.Env, fp: u64): word.Value {
    _ = env
    _ = fp
    return word.Undefined
}
