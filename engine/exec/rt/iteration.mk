// Why: Provides `Rt` fallback methods for iterator acquisition, stepping, closing, and `for-in` enumeration.
// What: `Rt.Generic{GetIterator,GetAsyncIterator,IterNext,CheckIterResult,IterClose,IterCloseQuiet,ForInPrepare,ForInNext}`.
// How: Check result tags inline and leave script calls and error creation to the environment.

import oct_heap.roots
import oct_heap.stack
import oct_heap.word

/// Performed by the environment (runtime/drive.mk, iterator_ops.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericGetIterator(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk, iterator_ops.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericGetAsyncIterator(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return NeedsEnv()
}

/// Reject primitive iterator results before reading done or value.
export Rt.GenericCheckIterResult(h: mut roots.Heap, result: word.Value): word.Value {
    _ = h
    return if word.IsObject(result) { word.Undefined } else { NeedsEnv() }
}

/// Performed by the environment (runtime/drive.mk, iterator_ops.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericIterNext(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk, iterator_ops.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericIterClose(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk, iterator_ops.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericIterCloseQuiet(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk, forin.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericForInPrepare(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk, forin.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericForInNext(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    return NeedsEnv()
}
