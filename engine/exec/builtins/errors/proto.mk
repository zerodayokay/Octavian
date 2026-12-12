// Why: Implements `Error.prototype.toString`, the `Error.prototype.stack` accessor, `Error.isError`, `Error.captureStackTrace`, and `AggregateError`.
// What: `ErrorToString`, `IsError`, `ErrorStackGetterNative`, `ErrorStackSetterNative`, `CaptureStackTrace`, `ErrorToStringNative`, `IsErrorNative`, `CaptureStackTraceNative`, and `AggregateErrorNative`.
// How: Implements ECMA-262 20.5.2, 20.5.3.4, and 20.5.7.1 plus V8-compatible stack accessors, keeping objects, strings, and frame arrays rooted across calls.

import builtins.object
import oct_heap.word
import oct_object.cell
import oct_object.prop
import oct_object.realm
import runtime

// %Error.prototype%.toString, %Error.prototype%.stack accessor, Error.isError, Error.captureStackTrace and
// AggregateError.
// Rooting: `this` and the arguments are re-read from the frame; what a step makes and keeps across a
// call that may collect (toString's name and message, stack header and captured frames array, the errors Array, a key
// atom) lives in temporaries.

/// Error.prototype.toString's temporaries: the object, its name String and its message String.
const StrThis: u64 = 0
const StrName: u64 = 1
const StrMsg: u64 = 2
const StrCells: u64 = 3

/// Stack formatting temporaries (extends StrThis..StrMsg so ErrorToString shares indices 0..2).
const StackHeader: u64 = 3
const StackFrames: u64 = 4
const StackCells: u64 = 5

// ECMA-262 20.5.3.4 Error.prototype.toString (sec-error.prototype.tostring)
/// The String `name: message` of the value in StrThis of `t`, or a sentinel.
export ErrorToString(env: mut runtime.Env, t: &runtime.Temps): word.Value {
    // 1. Let O be the this value. 2. If O is not an Object, throw a TypeError exception.
    if !word.IsObject(t.Load(&*env.vs, StrThis)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Error.prototype.toString called on a non-object")
    }
    // 3. Let name be ? Get(O, "name"). 4. If name is undefined, set name to "Error"; otherwise ? ToString(name).
    name := StringOrDefault(env, t.Load(&*env.vs, StrThis), env.names.name, "Error")
    if word.IsSentinel(name) {
        return name
    }
    t.Store(mut *env.vs, StrName, name)
    // 5. Let msg be ? Get(O, "message"). 6. If msg is undefined, set msg to ""; otherwise ? ToString(msg).
    msg := StringOrDefault(env, t.Load(&*env.vs, StrThis), env.names.message, "")
    if word.IsSentinel(msg) {
        return msg
    }
    t.Store(mut *env.vs, StrMsg, msg)
    cl := env.s.Cells()
    // 7. If name is the empty String, return msg. 8. If msg is the empty String, return name.
    if cl.Units(word.RefIndex(t.Load(&*env.vs, StrName))) == 0 {
        return t.Load(&*env.vs, StrMsg)
    }
    if cl.Units(word.RefIndex(t.Load(&*env.vs, StrMsg))) == 0 {
        return t.Load(&*env.vs, StrName)
    }
    // 9. Return the string-concatenation of name, the code unit 0x003A (COLON), the code unit 0x0020 (SPACE), and msg.
    sep := object.AtomString(env, ": ")
    if word.IsSentinel(sep) {
        return sep
    }
    head := object.Join(env, t.Load(&*env.vs, StrName), sep)
    return object.Join(env, head, t.Load(&*env.vs, StrMsg))
}

/// ToString(Get(o, atom)) for one of the agent's names (runtime.Names: no interning), or the atom `fallback` when the
/// property is undefined, or a sentinel.
StringOrDefault(env: mut runtime.Env, o: word.Value, atom: u32, fallback: str): word.Value {
    v := runtime.GetProperty(env, word.RefIndex(o), prop.AtomPropertyKey(env.s.Cells(), atom), o)
    if word.IsSentinel(v) {
        return v
    }
    if word.IsUndefined(v) {
        return object.AtomString(env, fallback)
    }
    return runtime.ToString(env, v)
}

// ECMA-262 20.5.2.1 Error.isError (sec-error.iserror)
/// True when `arg` is an object with [[ErrorData]].
export IsError(env: mut runtime.Env, arg: word.Value): bool {
    // 1. If arg is not an Object, return false. 2. If arg has an [[ErrorData]] internal slot, return true.
    // 3. Return false.
    return word.IsObject(arg) && object.InstanceTypeOf(env, word.RefIndex(arg)) == cell.InstanceError
}

// Error Stack Accessor proposal: get Error.prototype.stack
/// Formats and caches `[[ErrorData]]`'s stack trace on first read of an Error instance; returns `undefined` for
/// non-Error objects and throws `TypeError` for non-objects.
ErrorStackGetterIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, StrThis, runtime.ThisArg(&*env, fp))
    var h_read := runtime.HeapOf(mut *env.s)
    err_idx := word.RefIndex(t.Load(&*env.vs, StrThis))
    rec := env.ss.GetShape(h_read.ShapeId(err_idx))
    size := cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))
    state := h_read.LoadValue(err_idx, size, OffErrorData)
    val := h_read.LoadValue(err_idx, size, OffErrorValue)
    if state == ErrorStateFormatted && word.IsString(val) {
        return val
    }
    var frames: [MaxStackFrames]runtime.FramePc = [runtime.FramePc(fn_index: 0, pc: 0); MaxStackFrames]
    is_inline := IsInlineErrorState(state)
    inline_n := if is_inline {
        t.Store(mut *env.vs, StackFrames, word.Undefined)
        DecodeInlineFrames(state, val, mut frames)
    } else if state == ErrorStateCaptured && word.IsObject(val) {
        t.Store(mut *env.vs, StackFrames, val)
        0
    } else {
        t.Store(mut *env.vs, StackFrames, word.Undefined)
        0
    }
    header := ErrorToString(env, t)
    if word.IsSentinel(header) {
        return header
    }
    t.Store(mut *env.vs, StackHeader, header)
    frame_n := if is_inline {
        inline_n
    } else {
        ReadCapturedFrames(env, t, StackFrames, mut frames)
    }
    full := AppendFormattedFrames(env, t, StackHeader, frames[0..frame_n])
    if word.IsSentinel(full) {
        return full
    }
    t.Store(mut *env.vs, StackHeader, full)
    var h_write := runtime.HeapOf(mut *env.s)
    w_idx := word.RefIndex(t.Load(&*env.vs, StrThis))
    w_rec := env.ss.GetShape(h_write.ShapeId(w_idx))
    w_size := cell.ObjectCellSize(u32(w_rec.internal_words), u32(w_rec.inline_cap))
    if !h_write.StoreValue(w_idx, w_size, OffErrorValue, t.Load(&*env.vs, StackHeader)) || !h_write.StoreRaw64(w_idx, w_size, OffErrorData, ErrorStateFormatted) {
        return runtime.InternalIn(env)
    }
    return t.Load(&*env.vs, StackHeader)
}

/// The native getter of Error.prototype.stack.
export ErrorStackGetterNative(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let E be the this value. 2. If Type(E) is not Object, throw a TypeError exception.
    if !word.IsObject(runtime.ThisArg(&*env, fp)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Error.prototype.stack getter called on a non-object")
    }
    // 3. If E does not have an [[ErrorData]] internal slot, return undefined.
    if object.InstanceTypeOf(env, word.RefIndex(runtime.ThisArg(&*env, fp))) != cell.InstanceError {
        return word.Undefined
    }
    if !CheckStackRoom(env) {
        return word.Exc
    }
    // Fast path: already formatted and cached in [[ErrorData]].
    data := LoadThisErrorData(mut *env.s, &*env.vs, env.ss, fp)
    if data.state == ErrorStateFormatted && word.IsString(data.val) {
        return data.val
    }
    t := runtime.Reserve(env, fp, 0, StackCells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return ErrorStackGetterIn(env, fp, &t)
}

// Error Stack Accessor proposal: set Error.prototype.stack
/// Assigns a string to the receiver without replacing the prototype accessor.
export ErrorStackSetterNative(env: mut runtime.Env, fp: u64): word.Value {
    // 1. Let E be the this value. 2. If Type(E) is not Object, throw a TypeError exception.
    if !word.IsObject(runtime.ThisArg(&*env, fp)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Error.prototype.stack setter called on a non-object")
    }
    // 3. Require a String without invoking ToString or coercion hooks.
    if !word.IsString(runtime.Arg(&*env, fp, 0)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Error.prototype.stack requires a string")
    }
    return runtime.WithTemps(env, fp, 1, object.PrototypeSetterCells, ErrorStackSetterIn)
}

ErrorStackSetterIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    if !RootName(env, t, object.PrototypeSetterKey, "stack") {
        return word.Exc
    }
    t.Store(mut *env.vs, 0, runtime.ThisArg(&*env, fp))
    t.Store(mut *env.vs, 1, runtime.Arg(&*env, fp, 0))
    // 4. An own property receives [[Set]], including its existing attributes.
    home := env.realm.GetIntrinsic(realm.IntrinsicId.ErrorProto)
    return object.SetterThatIgnoresPrototypeProperties(env, t, home, RootedKey(&*env, t, object.PrototypeSetterKey))
}

// V8's Error.captureStackTrace ( targetObject [ , constructorOpt ] )
/// Defines `stack` on argument 0 of the frame at `fp` (writable, configurable, not enumerable), with temporaries `t`:
/// undefined, or a sentinel.
export CaptureStackTrace(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. If targetObject is not an Object, throw a TypeError exception.
    if !word.IsObject(runtime.Arg(&*env, fp, 0)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Error.captureStackTrace: target is not an object")
    }
    // 2. Capture the call stack, eliding `constructorOpt` and every frame above it when callable.
    var frames: [MaxStackFrames]runtime.FramePc = [runtime.FramePc(fn_index: 0, pc: 0); MaxStackFrames]
    frame_n := CaptureStackFrames(env, fp, 1, true, mut frames)
    // 3. Format the header from target's `name` and `message`, then append the captured frames.
    t.Store(mut *env.vs, StrThis, runtime.Arg(&*env, fp, 0))
    header := ErrorToString(env, t)
    if word.IsSentinel(header) {
        return header
    }
    t.Store(mut *env.vs, StackHeader, header)
    full := AppendFormattedFrames(env, t, StackHeader, frames[0..frame_n])
    if word.IsSentinel(full) {
        return full
    }
    t.Store(mut *env.vs, StackHeader, full)
    // 4. Define `stack` as a configurable, writable, non-enumerable property; the key atom stays rooted in StrMsg.
    if !RootName(env, t, StrMsg, "stack") {
        return word.Exc
    }
    if !DefineHidden(env, runtime.Arg(&*env, fp, 0), RootedKey(&*env, t, StrMsg), t.Load(&*env.vs, StackHeader)) {
        return word.Exc
    }
    return word.Undefined
}

// ECMA-262 20.5.7.1.1 AggregateError (sec-aggregate-error)
/// The AggregateError for the frame at `fp` (`errors`, `message` and `options` its arguments 0 to 2) with
/// constructor temporaries `t`, or a sentinel.
ConstructAggregateError(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // 1. If NewTarget is undefined, let newTarget be the active function object (the caller's).
    // 2-4. OrdinaryCreateFromConstructor(newTarget, "%AggregateError.prototype%"), `message`, InstallErrorCause.
    o := ConstructError(env, fp, t, realm.IntrinsicId.AggregateError, realm.IntrinsicId.AggregateErrorProto, 1)
    if word.IsSentinel(o) {
        return o
    }
    // 5. Let errorsList be ? IteratorToList(? GetIterator(errors, sync)): the Array in ErrValue.
    list := IterableToArray(env, fp, t)
    if word.IsSentinel(list) {
        return list
    }
    // 6. Perform ! DefinePropertyOrThrow(O, "errors", PropertyDescriptor { [[Configurable]]: true, [[Enumerable]]:
    // false, [[Writable]]: true, [[Value]]: CreateArrayFromList(errorsList) }).
    if !RootName(env, t, ErrKey, "errors") {
        return word.Exc
    }
    if !DefineHidden(env, t.Load(&*env.vs, ErrObject), RootedKey(&*env, t, ErrKey), t.Load(&*env.vs, ErrValue)) {
        return word.Exc
    }
    // 7. Return O.
    return t.Load(&*env.vs, ErrObject)
}

const AggIterator: u64 = ErrCells
const AggNext: u64 = AggIterator + 1
const AggScratch: u64 = AggNext + 1
const AggCells: u64 = AggScratch + 1
const ArrayLengthLimit: u32 = 0xFFFF_FFFF

/// IteratorToList(GetIterator(errors, sync)) then CreateArrayFromList, as one Array built in ErrValue of `t` from
/// argument 0 of the frame at `fp`: no List outlives the call, and the intermediate List is unobservable.
IterableToArray(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    // An isolated intrinsic fixture may have no well-known symbols.
    if env.names.iterator == 0 {
        return CopyArrayErrors(env, fp, t)
    }
    // ErrKey is available until the final definition of "errors".
    t.Store(mut *env.vs, ErrKey, runtime.Arg(&*env, fp, 0))
    iter := runtime.GetIterator(env, t, ErrKey, AggIterator, AggNext, AggScratch)
    if word.IsSentinel(iter) {
        return iter
    }
    if !runtime.NewListIn(env, t, ErrValue) {
        return runtime.FailSentinel(&*env)
    }
    var index: u32 = 0
    for {
        // Abrupt IteratorStepValue completions propagate without closing.
        step := runtime.IteratorStepValue(env, t, AggIterator, AggNext, ErrKey, AggScratch)
        match step {
            .Done { return t.Load(&*env.vs, ErrValue) }
            .Throw { return word.Exc }
            .Term { return word.Term }
            .Value {}
        }
        if index == ArrayLengthLimit {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid array length")
        }
        if !runtime.SetItemIn(env, t, ErrValue, index, t.Load(&*env.vs, ErrKey)) {
            return runtime.FailSentinel(&*env)
        }
        index += 1
    }
}

CopyArrayErrors(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    n := object.IterableArrayLength(env, runtime.Arg(&*env, fp, 0)) else {
        return word.Exc
    }
    if !runtime.NewListIn(env, t, ErrValue) {
        return word.Exc
    }
    for i in 0..n {
        e := runtime.GenericGetKeyed(env, runtime.Arg(&*env, fp, 0), object.IndexWord(i))
        if word.IsSentinel(e) {
            return e
        }
        if !runtime.SetItemIn(env, t, ErrValue, i, e) {
            return word.Exc
        }
    }
    return t.Load(&*env.vs, ErrValue)
}

/// The native of Error.prototype.toString.
export ErrorToStringNative(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 0, StrCells) else {
        return word.Exc
    }
    t.Store(mut *env.vs, StrThis, runtime.ThisArg(&*env, fp))
    defer runtime.Release(env, t)
    return ErrorToString(env, &t)
}

/// The native of Error.isError.
export IsErrorNative(env: mut runtime.Env, fp: u64): word.Value {
    return word.BoxBool(IsError(env, runtime.Arg(&*env, fp, 0)))
}

/// The native of Error.captureStackTrace.
export CaptureStackTraceNative(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 2, StackCells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return CaptureStackTrace(env, fp, &t)
}

/// The native of AggregateError.
export AggregateErrorNative(env: mut runtime.Env, fp: u64): word.Value {
    t := runtime.Reserve(env, fp, 3, AggCells) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    return ConstructAggregateError(env, fp, &t)
}
