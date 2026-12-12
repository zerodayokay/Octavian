// Direct-to-wire UTF-8 JSON serialization.
// Formats JS values straight into host `List[u8]` wire buffers with ZERO intermediate Halo JS `String`
// allocations on the `JsonCleanShapeMeta` fast path, and exact ECMA-262 25.5.4 fallback on the slow path.

import oct_exec.builtins.json
import oct_exec.runtime
import oct_heap.word

/// Serializes JS value `val` directly to RFC 8259 UTF-8 JSON bytes appended onto `out`.
/// - On the fast path (`JsonCleanShapeMeta`, plain numbers/bools/null/strings/arrays/clean objects with no custom
///   `toJSON`/getters/Proxies), writes UTF-8 directly into `out` with **zero Halo JS `String` or heap allocations**.
/// - On the slow path (custom `toJSON`, Proxy, getters, BigInt `TypeError`, cyclic `TypeError`), runs full
///   spec-compliant ECMA-262 `JSON.stringify` semantics and appends UTF-8 bytes on success or fails with the
///   exact JS exception pending on `self` (retrievable via `TakeException`).
/// - Returns `true` when JSON bytes were appended to `out`, or `false` when top-level `val` is omitted
///   (`undefined`, function, or Symbol) with `out` left untouched. Errors also leave `out` untouched.
export Inside.StringifyJsonUtf8To(mut self, val: word.Value, out: mut List[u8]): EvalError!bool {
    res := try json.StringifyJsonUtf8To(mut self.env, val, out)
    if res == word.True {
        return true
    }
    if res == word.Undefined {
        return false
    }
    if res == word.Term {
        fail runtime.ScriptTerminated
    }
    fail runtime.ScriptThrow(phase: Phase.Runtime)
}

/// The `SyntaxError` message of `ParseJsonUtf8` for bytes that are not UTF-8.
const JsonNotUtf8Message: str = "JSON text is not valid UTF-8"

/// Parses UTF-8 JSON bytes straight into JS values, as `JSON.parse` of the same text with no reviver, with no JS
/// `String` made for the input: the native parser of JSON modules, so objects of the same
/// keys in the same order share one shape through the agent's JSON shape cache, and own `"__proto__"` keys stay data
/// properties. Text that is not JSON, trailing bytes and bytes that are not UTF-8 fail with a `SyntaxError` pending on
/// `self` (`TakeException`); termination fails with `ScriptTerminated`. The value is a plain word, as `NewStringUtf8`'s
/// is: hold it in a root (`ReserveCapiSlots`, a strong root) across calls that may collect.
export Inside.ParseJsonUtf8(mut self, bytes: []u8): EvalError!word.Value {
    // The native parser takes valid UTF-8 only: it makes its strings trusted (T9), so the JSON module loader checks the
    // source first, and so does this entry.
    _ = str.From(bytes) else {
        _ = runtime.ThrowIn(mut self.env, runtime.ErrorKind.SyntaxError, JsonNotUtf8Message)
        fail runtime.ScriptThrow(phase: Phase.Runtime)
    }
    v := json.ParseJsonUtf8(mut self.env, bytes)
    if v == word.Term {
        fail runtime.ScriptTerminated
    }
    if word.IsSentinel(v) {
        fail runtime.ScriptThrow(phase: Phase.Runtime)
    }
    return v
}
