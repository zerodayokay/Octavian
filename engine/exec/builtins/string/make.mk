// Why: String builtins need concise helpers to intern property/constant names, allocate flat Strings, and turn StrError into JS exceptions.
//
// What: NamedString, NewString, and StrFault.
//
// How: Maps StringTooLong to RangeError and heap/allocation errors to internal errors so no user input can panic.

import oct_heap.word
import oct_object.string
import runtime

/// The atom of `name` as a String word: interned once, so a later call allocates nothing.
export NamedString(env: mut runtime.Env, name: str): word.Value {
    atom := env.s.InternBytes(env.atoms, name.AsBytes()) else {
        return runtime.InternalIn(env)
    }
    return word.EncodeStringUnchecked(atom)
}

/// A new flat String of WTF-8 `b`, or StrFault's throw when the heap refuses it.
export NewString(env: mut runtime.Env, b: []u8): word.Value {
    idx := env.s.NewFlat(b) else err {
        return StrFault(env, err)
    }
    return word.EncodeStringUnchecked(idx)
}

/// A string constructor's failure as a throw: a String past the max length limit is a RangeError, as engines report
/// it; out of memory, or bytes a constructor refused, an internal error.
export StrFault(env: mut runtime.Env, e: string.StrError): word.Value {
    return match e {
        string.StringTooLong { runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Invalid string length") }
        _ { runtime.InternalIn(env) }
    }
}
