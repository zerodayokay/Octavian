// Why: Provides `Rt` fallback methods for dynamic scope lookup and scope-chain push/pop opcodes.
// What: `Rt.Generic{LdName,TypeOfName,DeleteName,StName,PushWith,PushEvalScope,PushStaticScope}`.
// How: Each fallback returns `NeedsEnv()` so the Ray driver walks dynamic/with environment chains in `runtime.Env`.

import oct_heap.roots
import oct_heap.stack
import oct_heap.word

/// Performed by the environment (runtime/drive.mk, dynenv_ops.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericLdName(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk, dynenv_ops.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericTypeOfName(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk, dynenv_ops.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericDeleteName(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk, dynenv_ops.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericStName(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk, dynenv_ops.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericPushWith(h: mut roots.Heap, o: word.Value, outer: word.Value): word.Value {
    _ = h
    _ = o
    _ = outer
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk, dynenv_ops.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericPushEvalScope(h: mut roots.Heap, outer: word.Value): word.Value {
    _ = h
    _ = outer
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk, dynenv_ops.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericPushStaticScope(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return NeedsEnv()
}
