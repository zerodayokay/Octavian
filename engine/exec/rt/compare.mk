// Why: Provides `Rt` fallback methods for equality, strict equality, relational comparisons, and undefined/null checks.
// What: `Rt.Generic{Eq,StrictEq,Ne,StrictNe,Lt,Le,Gt,Ge,IsUndefOrNull,IsUndef}`.
// How: Resolves `===`, `!==`, `IsUndefOrNull`, and `IsUndef` on primitive words directly and exits via `NeedsEnv()` for String/BigInt cell comparisons or script-invoking relational ops.

import oct_heap.roots
import oct_heap.stack
import oct_heap.word
import oct_object.value

StrictEq(a: word.Value, b: word.Value): ?bool {
    if word.IsNumber(a) && word.IsNumber(b) {
        return some(value.NumberEqual(a, b))
    }
    if a == b {
        return some(true)
    }
    if (word.IsString(a) && word.IsString(b)) || word.IsBigInt(a) || word.IsBigInt(b) {
        return none
    }
    return some(false)
}

// The answer of a comparison that is true or false; when the words do not decide it (two String cells, a BigInt)
// the environment compares them (runtime/drive.mk, runtime.IsStrictlyEqual).
Answer(h: mut roots.Heap, r: ?bool, negate: bool): word.Value {
    _ = h
    b := r else {
        return NeedsEnv()
    }
    return word.BoxBool(b != negate)
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericEq(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = fp
    _ = code
    return NeedsEnv()
}

/// `===` (ECMA-262 7.2.15 IsStrictlyEqual) over the operands' words.
export Rt.GenericStrictEq(h: mut roots.Heap, a: word.Value, b: word.Value): word.Value {
    return Answer(h, StrictEq(a, b), false)
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericNe(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = fp
    _ = code
    return NeedsEnv()
}

/// `!==`: the negation of IsStrictlyEqual (ECMA-262 13.11.1).
export Rt.GenericStrictNe(h: mut roots.Heap, a: word.Value, b: word.Value): word.Value {
    return Answer(h, StrictEq(a, b), true)
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericLt(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = fp
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericLe(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = fp
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericGt(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = fp
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericGe(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = fp
    _ = code
    return NeedsEnv()
}

/// `x == null` (ECMA-262 7.2.14 steps 2-3 & B.3.6.2 `[[IsHTMLDDA]]`): Objects exit to the environment to check `[[IsHTMLDDA]]`.
export Rt.GenericIsUndefOrNull(h: mut roots.Heap, a: word.Value): word.Value {
    _ = h
    if word.IsUndefinedOrNull(a) {
        return word.True
    }
    if word.IsObject(a) {
        return NeedsEnv()
    }
    return word.False
}

/// `x === undefined`.
export Rt.GenericIsUndef(h: mut roots.Heap, a: word.Value): word.Value {
    _ = h
    return word.BoxBool(word.IsUndefined(a))
}
