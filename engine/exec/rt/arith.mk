// Why: Provides `Rt` fallback methods for arithmetic, bitwise, shift, unary, conversion, and `typeof` opcodes.
// What: `Rt.Generic{Add,Sub,Mul,Div,Mod,Exp,BitAnd,BitOr,BitXor,Shl,Sar,Shr,Neg,BitNot,Inc,Dec,ToNumber,ToNumeric,ToString,ToPropertyKey,Not,TypeOf,AddImm,SubImm,ToObject}`.
// How: Handles word-only primitives (`Not`, `TypeOf`, `ToObject`) inline and exits Ray via `NeedsEnv()` or `Fallback` for cell-backed or script-invoking operations.

import oct_heap.roots
import oct_heap.stack
import oct_heap.word

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericAdd(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = fp
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericSub(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = fp
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericMul(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = fp
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericDiv(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = fp
    _ = code
    return NeedsEnv()
}

/// Stub returning `Fallback` so generated Ray arms take the fallback path.
export Rt.GenericMod(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return Fallback
}

/// Stub returning `Fallback` so generated Ray arms take the fallback path.
export Rt.GenericExp(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return Fallback
}

/// Stub returning `Fallback` so generated Ray arms take the fallback path.
export Rt.GenericBitAnd(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return Fallback
}

/// Stub returning `Fallback` so generated Ray arms take the fallback path.
export Rt.GenericBitOr(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return Fallback
}

/// Stub returning `Fallback` so generated Ray arms take the fallback path.
export Rt.GenericBitXor(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return Fallback
}

/// Stub returning `Fallback` so generated Ray arms take the fallback path.
export Rt.GenericShl(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return Fallback
}

/// Stub returning `Fallback` so generated Ray arms take the fallback path.
export Rt.GenericSar(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return Fallback
}

/// Stub returning `Fallback` so generated Ray arms take the fallback path.
export Rt.GenericShr(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return Fallback
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericNeg(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = fp
    _ = code
    return NeedsEnv()
}

/// Stub returning `Fallback` so generated Ray arms take the fallback path.
export Rt.GenericBitNot(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return Fallback
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericInc(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = fp
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericDec(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = fp
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericToNumber(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = fp
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericToNumeric(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = fp
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericToString(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = fp
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericToPropertyKey(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = fp
    _ = code
    return NeedsEnv()
}

/// `!` (ECMA-262 13.5.7.1): the negation of ToBoolean (Rt.ToBoolean).
export Rt.GenericNot(h: mut roots.Heap, a: word.Value): word.Value {
    // 13.5.7.1 1-2. Let oldValue be ToBoolean(? GetValue(expr)). 3. If oldValue is true, return false. 4. Return true.
    b := Rt.ToBoolean(h, a)
    if b == Fallback || word.IsSentinel(b) {
        return b
    }
    return word.BoxBool(b == word.False)
}

/// Performed by the environment (runtime/drive.mk): its answer is an interned String (NeedsEnv).
export Rt.GenericTypeOf(h: mut roots.Heap, a: word.Value): word.Value {
    _ = h
    _ = a
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericAddImm(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = fp
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericSubImm(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = fp
    _ = code
    return NeedsEnv()
}

/// ECMA-262 7.1.18 ToObject (sec-toobject) over the operand's word (runtime.ToObject is the whole operation).
export Rt.GenericToObject(h: mut roots.Heap, s: word.Value): word.Value {
    // Object: return argument.
    if word.IsObject(s) {
        return s
    }
    // Undefined, Null: leave for the environment so a real realm TypeError object is thrown (never a placeholder).
    if word.IsUndefinedOrNull(s) {
        return NeedsEnv()
    }
    // The other primitives are wrapped in a new object: the environment makes it (runtime/drive.mk).
    return NeedsEnv()
}
