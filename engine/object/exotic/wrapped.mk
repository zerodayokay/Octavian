// Why: ShadowRealm WrappedFunction exotic objects wrap a target callable across realm boundaries without exposing constructability or original properties.
// What: WrappedCaptureCount, capture slot constants, WrappedMagicWord, WrappedFunctionCreateCell, IsWrappedFunction, WrappedTargetFunction, WrappedCallerRealmId, and WrappedTargetRealmId.
// How: uses a non-constructor InstanceMethodFunction with four inline captures (magic tag, traced target callable, caller realm id, target realm id) so GC traces the target automatically.

import cell
import closure
import elements
import oct_base.bits
import oct_heap.trusted
import oct_heap.word
import oct_platform.vm
import shape

// Wrapped Function exotic objects (ECMA-262 ShadowRealm 3.1).
// Represented as a non-constructor callable `cell.InstanceMethodFunction` backed by the internal
// `WrappedFunctionCall` native function index with four inline captures:
//   capture 0: `WrappedMagicWord` (boxed i32 magic marker),
//   capture 1: `[[WrappedTargetFunction]]` (traced object word),
//   capture 2: `[[Realm]]` caller realm id (boxed i32 raw bits),
//   capture 3: target function's realm id (boxed i32 raw bits).
// Using `InstanceMethodFunction` ensures `typeof` is `"function"`, `IsCallable` holds,
// `IsConstructor` is false (`new` throws TypeError), `[[Prototype]]` resolves from the caller
// realm's `%Function.prototype%` via the shape's `realm_subspace`, and Halo traces capture 1.

/// Inline capture count carried by every `WrappedFunction` cell.
export const WrappedCaptureCount: u32 = 4

/// Capture slot 0: sentinel tag distinguishing wrapped functions from other method closures.
export const WrappedCapMagic: u32 = 0
/// Capture slot 1: `[[WrappedTargetFunction]]` object value.
export const WrappedCapTarget: u32 = 1
/// Capture slot 2: caller `[[Realm]]` identifier (`u32` bits boxed as Int32).
export const WrappedCapCallerRealm: u32 = 2
/// Capture slot 3: target function's realm identifier (`u32` bits boxed as Int32).
export const WrappedCapTargetRealm: u32 = 3

/// Magic Int32 marker stored at `WrappedCapMagic` (`"WRAP"`).
export const WrappedMagicWord: word.Value = word.BoxInt32(0x5752_4150)

/// ShadowRealm spec 3.1.2 WrappedFunctionCreate (esid sec-wrappedfunctioncreate), object-cell half:
/// allocates a non-constructor callable `InstanceMethodFunction` of `shape_id` (record `rec`) in the
/// caller realm's subspace pointing to internal native `wrapped_fn_index`, capturing `target`,
/// `caller_realm_id`, and `target_realm_id`. Caller sets `length` and `name` via `CopyNameAndLength`.
export WrappedFunctionCreateCell(
    h: mut elements.ObjectHeap,
    shape_id: u32,
    rec: &trusted.ShapeRecord,
    wrapped_fn_index: u32,
    target: word.Value,
    caller_realm_id: u32,
    target_realm_id: u32,
): vm.Error!u32 {
    if rec.instance_type != cell.InstanceMethodFunction ||
        u32(rec.internal_words) != closure.FunctionInternalWords(WrappedCaptureCount) ||
        !word.IsObject(target) {
        fail vm.RangeError
    }
    caps := [
        WrappedMagicWord,
        target,
        word.BoxInt32(bits.U32AsI32(caller_realm_id)),
        word.BoxInt32(bits.U32AsI32(target_realm_id)),
    ]
    return try closure.NewFunction(h, shape_id, rec, wrapped_fn_index, word.Undefined, caps[..])
}

/// Returns true iff `v` is an object cell representing a `WrappedFunction` exotic object.
export IsWrappedFunction(h: &elements.ObjectHeap, ss: &shape.ShapeSpace, v: word.Value, wrapped_fn_index: u32): bool {
    if !word.IsObject(v) {
        return false
    }
    idx := word.RefIndex(v)
    if idx == 0 {
        return false
    }
    sid := h.ShapeId(idx)
    rec := ss.GetShape(sid)
    if rec.instance_type != cell.InstanceMethodFunction ||
        u32(rec.internal_words) != closure.FunctionInternalWords(WrappedCaptureCount) {
        return false
    }
    if closure.FunctionIndex(h, idx) != wrapped_fn_index || closure.CaptureCount(h, idx) != WrappedCaptureCount {
        return false
    }
    return closure.LoadCapture(h, idx, WrappedCaptureCount, WrappedCapMagic) == WrappedMagicWord
}

/// Returns `[[WrappedTargetFunction]]` of wrapped function `f`.
export WrappedTargetFunction(h: &elements.ObjectHeap, f: u32): word.Value {
    return closure.LoadCapture(h, f, WrappedCaptureCount, WrappedCapTarget)
}

/// Returns caller `[[Realm]]` id of wrapped function `f`.
export WrappedCallerRealmId(h: &elements.ObjectHeap, f: u32): u32 {
    return bits.I32Bits(word.UnboxInt32(closure.LoadCapture(h, f, WrappedCaptureCount, WrappedCapCallerRealm)))
}

/// Returns the target function's realm id recorded on wrapped function `f`.
export WrappedTargetRealmId(h: &elements.ObjectHeap, f: u32): u32 {
    return bits.I32Bits(word.UnboxInt32(closure.LoadCapture(h, f, WrappedCaptureCount, WrappedCapTargetRealm)))
}
