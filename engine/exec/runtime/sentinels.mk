// Why: interpreter arms and builtins need zero-allocation error sentinels and helper
// routines when returning exceptions or termination without borrowing Env.
// What: ErrorKind, PlaceholderError, PlaceholderKind, ThrowError, ThrowTypeError,
// ThrowRangeError, ThrowReferenceError, ThrowSyntaxError, and InternalError.
// How: returns word.Exc (tested via word.IsSentinel) while storing a distinct negative
// placeholder code in cx.pending until Env materializes a realm Error object.

import oct_heap.roots
import oct_heap.word

/// The error kinds the throw helpers throw (03 4.1.7), and `Internal` for an engine fault that reaches script as a
/// thrown value rather than a panic (G1).
export enum ErrorKind {
    TypeError
    RangeError
    ReferenceError
    SyntaxError
    Internal
    /// URIError and EvalError (ECMA-262 20.5.5.6, 20.5.5.1), after Internal so the placeholder codes stay put.
    UriError
    EvalError
}

/// The value the placeholder helpers leave in `cx.pending` for `kind`: the boxed int32 `-(1 + code)`, a
/// negative number naming the kind, distinct per kind. Real Error objects come from `ThrowIn` (`errors.mk`),
/// which needs the environment (`env.mk`); these helpers keep the placeholder when only `roots.Heap` is
/// available, and their signatures stay unchanged.
// OCT: placeholder sentinel encoding for `roots.Heap` helpers; a script that catches it sees a negative code.
export PlaceholderError(kind: ErrorKind): word.Value {
    code: i32 = match kind {
        ErrorKind.TypeError { 0 }
        ErrorKind.RangeError { 1 }
        ErrorKind.ReferenceError { 2 }
        ErrorKind.SyntaxError { 3 }
        ErrorKind.Internal { 4 }
        ErrorKind.UriError { 5 }
        ErrorKind.EvalError { 6 }
    }
    return word.BoxInt32(-1 - code)
}

/// The kind whose placeholder `w` is, or none: the inverse of PlaceholderError, for tests and the shell's report.
export PlaceholderKind(w: word.Value): ?ErrorKind {
    if !word.IsInt32(w) {
        return none
    }
    return match word.UnboxInt32(w) {
        -1 { some(ErrorKind.TypeError) }
        -2 { some(ErrorKind.RangeError) }
        -3 { some(ErrorKind.ReferenceError) }
        -4 { some(ErrorKind.SyntaxError) }
        -5 { some(ErrorKind.Internal) }
        -6 { some(ErrorKind.UriError) }
        -7 { some(ErrorKind.EvalError) }
        _ { none }
    }
}

/// Throws an error of `kind` with `message` in the current realm (`cx.realm`): sets `cx.pending` and returns EXC
/// (CT9.1). The pending value is PlaceholderError(kind) and `message` is not kept until this form reaches `ThrowIn`.
export ThrowError(h: mut roots.Heap, kind: ErrorKind, message: str): word.Value {
    _ = message
    h.CxMut().pending = PlaceholderError(kind)
    return word.Exc
}

/// Throws a TypeError (ThrowError).
export ThrowTypeError(h: mut roots.Heap, message: str): word.Value {
    return ThrowError(mut *h, ErrorKind.TypeError, message)
}

/// Throws a RangeError (ThrowError).
export ThrowRangeError(h: mut roots.Heap, message: str): word.Value {
    return ThrowError(mut *h, ErrorKind.RangeError, message)
}

/// Throws a ReferenceError (ThrowError).
export ThrowReferenceError(h: mut roots.Heap, message: str): word.Value {
    return ThrowError(mut *h, ErrorKind.ReferenceError, message)
}

/// Throws a SyntaxError (ThrowError).
export ThrowSyntaxError(h: mut roots.Heap, message: str): word.Value {
    return ThrowError(mut *h, ErrorKind.SyntaxError, message)
}

/// Fails an operation the engine cannot complete, such as an `Rt` stub whose runtime row has not landed or a
/// frame with no code: EXC with an internal error pending, never a panic.
export InternalError(h: mut roots.Heap): word.Value {
    return ThrowError(mut *h, ErrorKind.Internal, "internal error")
}
