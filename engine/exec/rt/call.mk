// Why: Provides `Rt` fallback methods for closure/cell bindings, TDZ checks, `BindThis`, function calls, `new`, and intrinsic/runtime calls.
// What: `Rt.Generic{LdCapture,LdCell,StCell,LdCellChecked,StCellChecked,NewCell,LdLocalCell,StLocalCell,CheckTdz,CreateClosure,CreateArgs,CreateRest,BindThis,CoerceThis,Call,CallUndefThis,CallSpread,New,NewSpread,SuperCall,SuperCallSpread,CallIntrinsic,CallRuntime}`.
// How: Implements word-level TDZ checking (`GenericCheckTdz`) and `BindThis` fast handling directly, and exits Ray via `NeedsEnv()` for operations needing `Env`.

import oct_front.lumen
import oct_front.spectrum.ops
import oct_heap.roots
import oct_heap.stack
import oct_heap.word
import oct_object.closure
import runtime

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericLdCapture(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericLdCell(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericStCell(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericLdCellChecked(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericStCellChecked(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericNewCell(h: mut roots.Heap, s: word.Value): word.Value {
    _ = h
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericLdLocalCell(h: mut roots.Heap, c: word.Value): word.Value {
    _ = h
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericStLocalCell(h: mut roots.Heap, c: word.Value, v: word.Value): word.Value {
    _ = h
    return NeedsEnv()
}

/// `CheckTdz s, k` (ECMA-262 9.1.1.1.6 GetBindingValue step 3): nothing while `s` holds a value; while it holds
/// the TDZ special, the environment throws the ReferenceError naming `k` (runtime/drive.mk), so the check costs one
/// compare on its common path.
export Rt.GenericCheckTdz(h: mut roots.Heap, s: word.Value, k: u32): word.Value {
    _ = h
    _ = k
    if closure.IsTdz(s) {
        return NeedsEnv()
    }
    return word.Undefined
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericCreateClosure(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = fp
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericCreateArgs(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    return NeedsEnv()
}

/// Performed by the environment (runtime/env_cells.mk's CreateRestAt): the rest Array allocates (NeedsEnv).
export Rt.GenericCreateRest(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    return NeedsEnv()
}

// ECMA-262 9.1.1.3.1 BindThisValue (sec-bindthisvalue)
// For `BindThis d, s` in a derived constructor, whose `this` register `d` holds the TDZ special until it is bound.
/// BindThis's fallback (frame form, its Row sets `frame_cells`): binds `d` to `s`'s value and answers the next pc; a
/// `this` already bound leaves for the environment, which throws the ReferenceError (runtime/env_cells.mk's
/// BindThisIn), since making the Error allocates.
// OCT: SuperCall determines how a derived constructor frame holds its unbound `this`; the TDZ sentinel marks it until bound
// 1.5's hole.
export Rt.GenericBindThis(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    ins := lumen.DecodeInstruction(code, pc) else {
        return runtime.InternalError(mut *h)
    }
    if ins.op != ops.Op.BindThis {
        return runtime.InternalError(mut *h)
    }
    d := Trunc[u32](ins.operands[0].val)
    // 1. Assert: [[ThisBindingStatus]] is not lexical. 2. If it is initialized, throw a ReferenceError.
    if !closure.IsTdz(vs.ReadReg(fp, d)) {
        return NeedsEnv()
    }
    // 3. Set [[ThisValue]] to V. 4. Set [[ThisBindingStatus]] to initialized. 5. Return unused.
    vs.WriteReg(fp, d, vs.ReadReg(fp, Trunc[u32](ins.operands[1].val)))
    return u64(pc +% ins.len)
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericCoerceThis(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = fp
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericCall(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = fp
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericCallUndefThis(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = fp
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericCallSpread(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericNew(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = fp
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericNewSpread(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk, class.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericSuperCall(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk, class.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericSuperCallSpread(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return NeedsEnv()
}

/// Unimplemented stub: fails as an internal error (`word.Exc`, never `Fallback`).
export Rt.GenericCallIntrinsic(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return runtime.InternalError(mut *h)
}

/// Unimplemented stub: fails as an internal error (`word.Exc`, never `Fallback`).
export Rt.GenericCallRuntime(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return runtime.InternalError(mut *h)
}
