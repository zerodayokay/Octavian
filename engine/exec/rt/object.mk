// Why: Provides `Rt` fallback methods for object/array/class/RegExp/template/SharedStruct creation and property definition.
// What: `Rt.Generic{NewObject,NewArray,NewArrayFromRun,SpreadInto,CopyDataProps,NewRegExp,GetTemplateObject,CreateClass,DefineMethod,DefineGetter,DefineSetter,SetFunctionName,CreateSharedStruct,NewSharedStruct}`.
// How: Exits via `NeedsEnv()` for allocating or script-invoking operations and leaves `Fallback` when `SetFunctionName` cannot complete on words alone.

import oct_heap.roots
import oct_heap.stack
import oct_heap.word

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericNewObject(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = fp
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericNewArray(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericNewArrayFromRun(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericSpreadInto(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericCopyDataProps(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericNewRegExp(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericGetTemplateObject(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk, class.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericCreateClass(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericDefineMethod(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericDefineGetter(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = fp
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericDefineSetter(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = fp
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericSetFunctionName(h: mut roots.Heap, callee: word.Value, name: word.Value, prefix: i32): word.Value {
    _ = h
    _ = callee
    _ = name
    _ = prefix
    return NeedsEnv()
}

/// Performed by the environment: leaves Ray's loop at this instruction (`NeedsEnv`).
export Rt.GenericCreateSharedStruct(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = fp
    _ = code
    return NeedsEnv()
}

/// Performed by the environment: leaves Ray's loop at this instruction (`NeedsEnv`).
export Rt.GenericNewSharedStruct(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = fp
    _ = code
    return NeedsEnv()
}
