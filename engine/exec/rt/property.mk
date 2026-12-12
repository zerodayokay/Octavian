// Why: Provides `Rt` fallback methods for named, keyed, private, super, and global property access and predicates.
// What: `Rt.Generic{GetNamed,SetNamed,GetKeyed,SetKeyed,HasKeyed,DeleteKeyed,InstanceOf,In,GetNamedOpt,DefineNamed,DefineKeyed,DeleteNamed,GetPrivate,SetPrivate,DefinePrivate,HasPrivate,GetSuper,SetSuper,GetSuperKeyed,SetSuperKeyed,GetGlobal,SetGlobal,TypeOfGlobal,DeclareGlobals}`.
// How: Each fallback returns `NeedsEnv()` so the Ray driver executes IC misses, prototype walks, proxies, and global/private operations in `runtime.Env`.

import oct_heap.roots
import oct_heap.stack
import oct_heap.word

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericGetNamed(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = fp
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericSetNamed(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = fp
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericGetKeyed(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = fp
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericSetKeyed(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = fp
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericHasKeyed(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = fp
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericDeleteKeyed(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = fp
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericInstanceOf(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = fp
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericIn(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = fp
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericGetNamedOpt(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericDefineNamed(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = fp
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericDefineKeyed(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = fp
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericDeleteNamed(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = fp
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk, class.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericGetPrivate(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk, class.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericSetPrivate(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk, class.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericDefinePrivate(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk, class.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericHasPrivate(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk, class.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericGetSuper(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk, class.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericSetSuper(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk, class.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericGetSuperKeyed(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk, class.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericSetSuperKeyed(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericGetGlobal(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = fp
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericSetGlobal(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = fp
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): the global's lookup and its type's String (NeedsEnv).
export Rt.GenericTypeOfGlobal(h: mut roots.Heap, k: u32): word.Value {
    _ = h
    _ = k
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericDeclareGlobals(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = fp
    _ = code
    return NeedsEnv()
}

/// Resolve the base when forming a Super Reference Record. Handled by runtime/drive.mk.
export Rt.GenericLdSuperBase(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return NeedsEnv()
}

/// GetSuperConstructor precedes argument evaluation. Handled by runtime/drive.mk.
export Rt.GenericLdSuperConstructor(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return NeedsEnv()
}

/// Runtime creates a pinned private identity for the declaring class.
export Rt.GenericNewPrivateName(h: mut roots.Heap, atom: u32): word.Value {
    _ = h
    _ = atom
    return NeedsEnv()
}
