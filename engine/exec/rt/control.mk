// Why: Provides `Rt` fallback methods for jumps, loops, returns, throws, constant loads, resource disposal, and error throws.
// What: `Rt.Generic{Jmp,JmpTrue,JmpFalse,JmpNullish,Return,Throw,LdConst,Mov,LdUndef,LdNull,LdTrue,LdFalse,LdHole,LdInt,JmpUndef,Loop,ReThrow,AddDisposable,DisposeResources,ThrowConstAssign,ThrowTypeError,ThrowReferenceError,Debugger,Nop}`.
// How: Decodes unconditional jumps (`Jmp`, `Loop`) via `runtime.RayRt.JumpTarget`, evaluates word-level constants/throws directly, and exits via `NeedsEnv()` when `ToBoolean` or `Env` state is required.

import oct_front.lumen
import oct_front.spectrum.ops
import oct_heap.roots
import oct_heap.stack
import oct_heap.word
import oct_object.closure
import runtime

/// Jmp's fallback (frame form): the next pc is the jump's target, `pc` plus its offset, decoded from `code`,
/// the running frame's verified code the loop holds (`RayRt.JumpTarget`). The arm's case always answers, so only
/// the fallback-only loop reaches it; an instruction it cannot decode, which only a corrupt frame holds, fails
/// as an internal error.
export Rt.GenericJmp(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = vs
    _ = fp
    target := runtime.RayRt.JumpTarget(code, pc, 0) else {
        return runtime.InternalError(mut *h)
    }
    return u64(target)
}

/// JmpTrue's fallback past its fast cases (Boolean, int32): the environment jumps when ToBoolean of its
/// register is true (runtime/drive.mk's JumpAt). Deciding the other words here would inline Lumen's decoder into
/// RunFrame's arms and cost every hot arm extra registers.
export Rt.GenericJmpTrue(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = fp
    _ = code
    return NeedsEnv()
}

/// JmpFalse's fallback past its fast cases: the environment jumps when ToBoolean of its register is false.
export Rt.GenericJmpFalse(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = fp
    _ = code
    return NeedsEnv()
}

/// JmpNullish's fallback past its fast cases: the environment jumps when its register is undefined or null.
export Rt.GenericJmpNullish(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = fp
    _ = code
    return NeedsEnv()
}

/// Return's fallback: the returned register's value `s`; Ray pops the frame.
export Rt.GenericReturn(h: mut roots.Heap, s: word.Value): word.Value {
    _ = h
    return s
}

/// Throw's fallback: stores `s` in `cx.pending` and returns EXC.
export Rt.GenericThrow(h: mut roots.Heap, s: word.Value): word.Value {
    h.CxMut().pending = s
    return word.Exc
}

/// LdConst's fallback: `k` is the constant Ray read from the pool; a constant Ray cannot materialize without Env
/// (such as `ConstTag.BigInt`) arrives as `Fallback` and leaves for the environment (`drive.mk:LoadConstAt`).
export Rt.GenericLdConst(h: mut roots.Heap, k: word.Value): word.Value {
    _ = h
    if k == Fallback {
        return NeedsEnv()
    }
    return k
}

/// Mov's fallback: the source register's value `s` (fallback-only form of the move).
export Rt.GenericMov(h: mut roots.Heap, s: word.Value): word.Value {
    _ = h
    return s
}

/// Undef's fallback: the special word.
export Rt.GenericLdUndef(h: mut roots.Heap): word.Value {
    _ = h
    return word.Undefined
}

/// Null's fallback: the special word.
export Rt.GenericLdNull(h: mut roots.Heap): word.Value {
    _ = h
    return word.Null
}

/// True's fallback: the special word.
export Rt.GenericLdTrue(h: mut roots.Heap): word.Value {
    _ = h
    return word.True
}

/// False's fallback: the special word.
export Rt.GenericLdFalse(h: mut roots.Heap): word.Value {
    _ = h
    return word.False
}

/// LdHole's fallback: the hole, which a `let`, `const` or class binding's register or cell holds while it is
/// in its temporal dead zone (CL5), and which CheckTdz and the checked cell ops test for.
export Rt.GenericLdHole(h: mut roots.Heap): word.Value {
    _ = h
    return closure.TdzSpecial
}

/// LdInt's fallback: the immediate `v`, as Ray decoded it, boxed as an int32.
export Rt.GenericLdInt(h: mut roots.Heap, v: i32): word.Value {
    _ = h
    return word.BoxInt32(v)
}

/// JmpUndef's fallback past its fast cases: the environment jumps when its register is undefined.
export Rt.GenericJmpUndef(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = fp
    _ = code
    return NeedsEnv()
}

/// Loop's fallback (frame form: `o Jump, f Slot`, the one backward jump): the next pc is the loop header,
/// `pc` plus its (negative) offset, as the case's back-edge jumps. The interrupt poll and the budget a back-edge
/// spends are handled by Ray at every Loop, not the definition's, so neither the case nor this
/// fallback takes them. The case always answers, so only the fallback-only loop reaches it; an
/// instruction it cannot decode, which only a corrupt frame holds, fails as an internal error.
export Rt.GenericLoop(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = vs
    _ = fp
    target := runtime.RayRt.JumpTarget(code, pc, 0) else {
        return runtime.InternalError(mut *h)
    }
    return u64(target)
}

/// ReThrow's fallback (the fallback-only arms; the default arms throw in their case): `s` becomes the pending exception
/// and the frame leaves with EXC, as Throw.
export Rt.GenericReThrow(h: mut roots.Heap, s: word.Value): word.Value {
    h.CxMut().pending = s
    return word.Exc
}

/// Performed by the environment (runtime/drive.mk, disposable.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericAddDisposable(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return NeedsEnv()
}

/// Performed by the environment (runtime/drive.mk, disposable.mk): leaves Ray's loop at this instruction (NeedsEnv).
export Rt.GenericDisposeResources(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return NeedsEnv()
}

/// ThrowConstAssign's fallback (frame form: its `m Index` has no value-form type): the environment throws the TypeError
/// of message `m` in the running realm (runtime/env_cells.mk's ThrowMessageIn), since making the Error allocates.
export Rt.GenericThrowConstAssign(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    return NeedsEnv()
}

/// ThrowTypeError's fallback: the environment throws the TypeError of message `m` (ThrowMessageIn).
export Rt.GenericThrowTypeError(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    return NeedsEnv()
}

/// ThrowReferenceError's fallback: the environment throws the ReferenceError of message `m` (ThrowMessageIn).
export Rt.GenericThrowReferenceError(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    return NeedsEnv()
}

// ECMA-262 14.16.1 Evaluation (sec-debugger-statement-runtime-semantics-evaluation)
/// Debugger's fallback (frame form: a debugger reads the pc): the next pc.
// OCT: debugger breakpoint pausing routes through `rt.DebugBreak` rather than `GenericDebugger`,
// so step 1 never applies and the statement completes empty.
export Rt.GenericDebugger(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = vs
    _ = fp
    // 1. If an implementation-defined debugging facility is available and enabled: none is (above).
    // 2. Else, a. Return empty: go on after the instruction.
    ins := lumen.DecodeInstruction(code, pc) else {
        return runtime.InternalError(mut *h)
    }
    if ins.op != ops.Op.Debugger {
        return runtime.InternalError(mut *h)
    }
    return u64(pc +% ins.len)
}

/// Nop's fallback: does nothing and has no destination.
export Rt.GenericNop(h: mut roots.Heap): word.Value {
    _ = h
    return word.Undefined
}
