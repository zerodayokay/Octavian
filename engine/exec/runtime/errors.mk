import oct_heap.cx
// Why: JS exceptions thrown by runtime operations need real Error objects with the
// current realm's %NativeError.prototype% and own `message` property.
// What: MaterializePendingError, NewError, ThrowIn, and ThrowNamed.
// How: allocates an Error cell with its prototype and message string, upgrades placeholder
// sentinels via MaterializePendingError, and falls back to placeholders on OOM.

import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.realm
import oct_object.shape
import oct_platform.vm

/// The words of an Error cell after its header: [[ErrorData]]'s raw word, then its value word (cell.mk's Error row).
const OffErrorData: u64 = 16
const OffErrorValue: u64 = 24

/// The attributes of an Error's `message`: writable, configurable, not enumerable (CreateNonEnumerableDataPropertyOrThrow).
const MessageAttrs: u8 = shape.AttrWritable | shape.AttrConfigurable

/// The %NativeError.prototype% intrinsic of `kind` (`Error.prototype` for `ErrorKind.Internal` so caught errors are
/// real Error objects rather than negative integer sentinels).
ErrorProto(kind: ErrorKind): ?realm.IntrinsicId {
    return match kind {
        ErrorKind.TypeError { some(realm.IntrinsicId.TypeErrorProto) }
        ErrorKind.RangeError { some(realm.IntrinsicId.RangeErrorProto) }
        ErrorKind.ReferenceError { some(realm.IntrinsicId.ReferenceErrorProto) }
        ErrorKind.SyntaxError { some(realm.IntrinsicId.SyntaxErrorProto) }
        ErrorKind.Internal { some(realm.IntrinsicId.ErrorProto) }
        ErrorKind.UriError { some(realm.IntrinsicId.UriErrorProto) }
        ErrorKind.EvalError { some(realm.IntrinsicId.EvalErrorProto) }
    }
}

/// Default message used when materializing a low-level `roots.Heap` placeholder error into a real realm Error object.
DefaultErrorMessage(kind: ErrorKind): str {
    return match kind {
        ErrorKind.TypeError { "Type error" }
        ErrorKind.RangeError { "Maximum call stack size exceeded" }
        ErrorKind.ReferenceError { "Reference error" }
        ErrorKind.SyntaxError { "Syntax error" }
        ErrorKind.Internal { "Internal error" }
        ErrorKind.UriError { "URI error" }
        ErrorKind.EvalError { "Eval error" }
    }
}

/// Replaces any negative-integer placeholder error (`-1..-7`) in `cx.pending` with a real realm Error object
/// (guarantees no JS-visible catch or uncaught handler observes a negative integer sentinel).
export MaterializePendingError(env: mut Env) {
    if k := PlaceholderKind(env.s.agent_cx.pending) {
        _ = ThrowIn(env, k, DefaultErrorMessage(k))
    }
}

// ECMA-262 20.5.6.1.1 _NativeError_ (sec-nativeerror)
/// The Error object of `kind` with `message`, in the environment's current realm (CT12.1): its shape is the realm
/// subspace's interned Error shape with one `message` slot (S9, S11), so a throw allocates the object and its message
/// string and nothing else; none for `ErrorKind.Internal`.
export NewError(env: mut Env, kind: ErrorKind, message: []u8): vm.Error!?word.Value {
    proto := ErrorProto(kind) else {
        return none
    }
    // 1. NewTarget is undefined (a throw helper is no `new`): newTarget is the realm's %NativeError%.
    // 2. Let O be ? OrdinaryCreateFromConstructor(newTarget, "%NativeError.prototype%", « [[ErrorData]] »): the Error
    // instance type, whose prototype is the intrinsic number, resolved in the realm of the shape's subspace (S3, S4).
    root := try env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceError, realm.EncodeIntrinsicProto(proto), 1, 2, env.realm.Subspace(), 0))
    sid := try env.ss.AddDataProperty(root, env.names.message, MessageAttrs)
    rec := env.ss.GetShape(sid)
    // 3. If message is not undefined: a. Let msg be ? ToString(message): the String of `message`'s bytes.
    msg := env.s.NewFlat(message) else {
        fail OutOfMemory
    }
    // 3.b. Perform CreateNonEnumerableDataPropertyOrThrow(O, "message", msg): slot 0 of the shape, set at creation.
    var h := HeapOf(mut *env.s)
    slots := [word.EncodeStringUnchecked(msg)]
    o := try closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, &slots)
    if !h.StoreRaw64(o.idx, o.size, OffErrorData, 0) || !h.InitValue(o.idx, o.size, OffErrorValue, word.Undefined) {
        fail vm.RangeError
    }
    // 4. Perform ? InstallErrorCause(O, options): the helpers pass no options. 5. Return O.
    return some(word.EncodeObjectUnchecked(o.idx))
}

/// Throws an error of `kind` with `message` in the environment's current realm: sets `cx.pending` to NewError's object
/// and returns EXC. An internal error, or an Error the heap cannot make, leaves the kind's placeholder.
export ThrowIn(env: mut Env, kind: ErrorKind, message: str): word.Value {
    return ThrowBytes(env, kind, message.AsBytes())
}

/// ThrowIn with a message of WTF-8 bytes (T5), such as one built around a name (ThrowNamed).
ThrowBytes(env: mut Env, kind: ErrorKind, message: []u8): word.Value {
    if (env.s.agent_cx.flags & cx.FlagIntegrity) != 0 {
        return word.Term
    }
    var pending := PlaceholderError(kind)
    if made := NewError(env, kind, message) else { none } {
        pending = made
    }
    if (env.s.agent_cx.flags & cx.FlagIntegrity) != 0 {
        return word.Term
    }
    env.s.agent_cx.pending = pending
    return word.Exc
}

/// The longest name ThrowNamed copies into its message; a longer one is cut (a message, not a key).
const NameBytesMax: int = 200

/// Throws an error of `kind` whose message is atom `name`'s text followed by `suffix` ("x is not defined"): the bytes
/// are joined in a stack buffer, so the throw still allocates only the Error object and its message.
export ThrowNamed(env: mut Env, kind: ErrorKind, name: u32, suffix: str): word.Value {
    var buf: [256]u8 = [0; 256]
    cl := env.s.Cells()
    var n := 0
    if span := cl.SpanOf(name) {
        cut := span.len > u64(NameBytesMax)
        n = if cut { NameBytesMax } else { Cast[int](span.len) }
        cl.ReadBytes(span.idx, span.size, span.off, mut buf[0..n])
        // A cut name drops its last non-ASCII bytes, so no sequence is left half (T5).
        for cut && n > 0 && (buf[n - 1] & 0x80) != 0 {
            n -= 1
        }
    }
    tail := suffix.AsBytes()
    m := if tail.Len() > 256 - n { 256 - n } else { tail.Len() }
    for j in 0..m {
        buf[n + j] = tail[j]
    }
    return ThrowBytes(env, kind, buf[0..n + m])
}
