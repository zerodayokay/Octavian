// Why: Declares `Rt` BigInt arithmetic, bitwise, shift, unary, and comparison runtime entry points.
// What: `Rt.BigInt{Add,Sub,Mul,Div,Mod,Exp,BitAnd,BitOr,BitXor,Shl,Sar,Neg,BitNot,Inc,Dec,Eq,Ne,Compare}`.
// How: Stubs returning `Fallback` so generated Ray arms exit to the runtime environment to operate on BigInt heap cells.

import oct_heap.roots
import oct_heap.word

/// Stub returning `Fallback` so generated Ray arms take the fallback path.
export Rt.BigIntAdd(h: mut roots.Heap, a: u32, b: u32): word.Value {
    _ = h
    _ = a
    _ = b
    return Fallback
}

/// Stub returning `Fallback` so generated Ray arms take the fallback path.
export Rt.BigIntSub(h: mut roots.Heap, a: u32, b: u32): word.Value {
    _ = h
    _ = a
    _ = b
    return Fallback
}

/// Stub returning `Fallback` so generated Ray arms take the fallback path.
export Rt.BigIntMul(h: mut roots.Heap, a: u32, b: u32): word.Value {
    _ = h
    _ = a
    _ = b
    return Fallback
}

/// Stub returning `Fallback` so generated Ray arms take the fallback path.
export Rt.BigIntDiv(h: mut roots.Heap, a: u32, b: u32): word.Value {
    _ = h
    _ = a
    _ = b
    return Fallback
}

/// Stub returning `Fallback` so generated Ray arms take the fallback path.
export Rt.BigIntMod(h: mut roots.Heap, a: u32, b: u32): word.Value {
    _ = h
    _ = a
    _ = b
    return Fallback
}

/// Stub returning `Fallback` so generated Ray arms take the fallback path.
export Rt.BigIntExp(h: mut roots.Heap, a: u32, b: u32): word.Value {
    _ = h
    _ = a
    _ = b
    return Fallback
}

/// Stub returning `Fallback` so generated Ray arms take the fallback path.
export Rt.BigIntBitAnd(h: mut roots.Heap, a: u32, b: u32): word.Value {
    _ = h
    _ = a
    _ = b
    return Fallback
}

/// Stub returning `Fallback` so generated Ray arms take the fallback path.
export Rt.BigIntBitOr(h: mut roots.Heap, a: u32, b: u32): word.Value {
    _ = h
    _ = a
    _ = b
    return Fallback
}

/// Stub returning `Fallback` so generated Ray arms take the fallback path.
export Rt.BigIntBitXor(h: mut roots.Heap, a: u32, b: u32): word.Value {
    _ = h
    _ = a
    _ = b
    return Fallback
}

/// Stub returning `Fallback` so generated Ray arms take the fallback path.
export Rt.BigIntShl(h: mut roots.Heap, a: u32, b: u32): word.Value {
    _ = h
    _ = a
    _ = b
    return Fallback
}

/// Stub returning `Fallback` so generated Ray arms take the fallback path.
export Rt.BigIntSar(h: mut roots.Heap, a: u32, b: u32): word.Value {
    _ = h
    _ = a
    _ = b
    return Fallback
}

/// Stub returning `Fallback` so generated Ray arms take the fallback path.
export Rt.BigIntNeg(h: mut roots.Heap, a: u32): word.Value {
    _ = h
    _ = a
    return Fallback
}

/// Stub returning `Fallback` so generated Ray arms take the fallback path.
export Rt.BigIntBitNot(h: mut roots.Heap, a: u32): word.Value {
    _ = h
    _ = a
    return Fallback
}

/// Stub returning `Fallback` so generated Ray arms take the fallback path.
export Rt.BigIntInc(h: mut roots.Heap, a: u32): word.Value {
    _ = h
    _ = a
    return Fallback
}

/// Stub returning `Fallback` so generated Ray arms take the fallback path.
export Rt.BigIntDec(h: mut roots.Heap, a: u32): word.Value {
    _ = h
    _ = a
    return Fallback
}

/// Stub returning `Fallback` so generated Ray arms take the fallback path.
export Rt.BigIntEq(h: mut roots.Heap, a: u32, b: u32): word.Value {
    _ = h
    _ = a
    _ = b
    return Fallback
}

/// Stub returning `Fallback` so generated Ray arms take the fallback path.
export Rt.BigIntNe(h: mut roots.Heap, a: u32, b: u32): word.Value {
    _ = h
    _ = a
    _ = b
    return Fallback
}

/// Stub returning `Fallback` so generated Ray arms take the fallback path.
export Rt.BigIntCompare(h: mut roots.Heap, a: u32, b: u32): word.Value {
    _ = h
    _ = a
    _ = b
    return Fallback
}
