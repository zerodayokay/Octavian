// Why: jumps, conditional branches, moves, constants, loops, switches, exceptions, resource disposal,
// throws, and debugger traps need Spectrum definitions.
//
// What: Layer and Sem builders for Jmp, JmpTrue, JmpFalse, JmpNullish, JmpUndef, Return, Throw,
// LdConst, Mov, LdUndef, LdNull, LdTrue, LdFalse, LdHole, LdInt, Loop, SwitchInt, SwitchStr, ReThrow,
// GetPending, SwitchCompletion, AddDisposable, DisposeResources, ThrowConstAssign, ThrowTypeError,
// ThrowReferenceError, Debugger, Break, and Nop.
//
// How: models direct register/constant/jump cases in Sem where lowerable and uses StubDef/Generic* or
// DebugBreak fallbacks for runtime-handled control ops.

import spectrum.defs
import spectrum.ops
import spectrum.sem

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + defs.Layer() + ops.Layer()
}

/// Spectrum definition for Jmp (unconditional relative jump).
export Jmp(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.Jmp)))
    c := s.Case("jump", sem.FbNone)
    s.Jump(c, 0)
    s.Otherwise("GenericJmp")
}

/// Spectrum definition for JmpTrue (jump if ToBoolean(s) is true; fall through if false; fallback on ReadCell).
export JmpTrue(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.JmpTrue)))
    cond := s.Operand(0)

    c_taken := s.Case("taken", sem.FbNone)
    b1 := s.ToBool(c_taken, cond)
    s.GuardTrue(c_taken, b1)
    s.Jump(c_taken, 1)

    c_fall := s.Case("not-taken", sem.FbNone)
    b2 := s.ToBool(c_fall, cond)
    s.GuardFalse(c_fall, b2)
    s.Return(c_fall, cond)

    s.Otherwise("GenericJmpTrue")
}

/// Spectrum definition for JmpFalse (jump if ToBoolean(s) is false; fall through if true; fallback on ReadCell).
export JmpFalse(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.JmpFalse)))
    cond := s.Operand(0)

    c_taken := s.Case("taken", sem.FbNone)
    b1 := s.ToBool(c_taken, cond)
    s.GuardFalse(c_taken, b1)
    s.Jump(c_taken, 1)

    c_fall := s.Case("not-taken", sem.FbNone)
    b2 := s.ToBool(c_fall, cond)
    s.GuardTrue(c_fall, b2)
    s.Return(c_fall, cond)

    s.Otherwise("GenericJmpFalse")
}

/// Spectrum definition for JmpNullish (jump if s is undefined or null, fall through otherwise). The not-taken case
/// has no guard, so the arm always answers; the fallback serves fallback-only dispatch.
export JmpNullish(s: mut sem.Sem) {
    CondJump(s, ops.Op.JmpNullish, true, "GenericJmpNullish")
}

/// Spectrum definition for JmpUndef (jump if s is undefined, fall through otherwise), as JmpNullish.
export JmpUndef(s: mut sem.Sem) {
    CondJump(s, ops.Op.JmpUndef, false, "GenericJmpUndef")
}

// A jump on `s Reg, o Jump` taken when s is nullish (`nullish`) or undefined: the taken case jumps by operand 1, the
// other falls through (Return of the tested register, which a Row with no destination writes nowhere).
CondJump(s: mut sem.Sem, op: ops.Op, nullish: bool, fallback: str into s) {
    s.Begin(Cast[int](ops.OpCode(op)))
    v := s.Operand(0)

    c_taken := s.Case("taken", sem.FbNone)
    if nullish {
        s.GuardNullish(c_taken, v)
    } else {
        s.GuardUndefined(c_taken, v)
    }
    s.Jump(c_taken, 1)

    c_fall := s.Case("not-taken", sem.FbNone)
    s.Return(c_fall, v)

    s.Otherwise(fallback)
}

/// Spectrum definition for Return (return operand value from frame).
export Return(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.Return)))
    v := s.Operand(0)
    c := s.Case("return", sem.FbNone)
    s.Return(c, v)
    s.Otherwise("GenericReturn")
}

/// Spectrum definition for Throw (store cx.pending and return EXC).
export Throw(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.Throw)))
    v := s.Operand(0)
    c := s.Case("throw", sem.FbNone)
    s.Throw(c, v)
    s.Otherwise("GenericThrow")
}

/// Spectrum definition for LdConst (load constant-pool entry).
export LdConst(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.LdConst)))
    k := s.Operand(1)
    c := s.Case("const", sem.FbNone)
    args := [k]
    s.Return(c, s.ValueStep(c, sem.StepOp.ConstVal, args[..]))
    s.Otherwise("GenericLdConst")
}

/// Spectrum definition for Mov (register copy).
export Mov(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.Mov)))
    src := s.Operand(1)
    c := s.Case("mov", sem.FbNone)
    args := [src]
    s.Return(c, s.ValueStep(c, sem.StepOp.MovVal, args[..]))
    s.Otherwise("GenericMov")
}

/// Spectrum definition for LdUndef (load Undefined special word).
export LdUndef(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.LdUndef)))
    c := s.Case("undef", sem.FbNone)
    var empty: [0]sem.Val = []
    s.Return(c, s.ValueStep(c, sem.StepOp.Undefined, empty[..]))
    s.Otherwise("GenericLdUndef")
}

/// Spectrum definition for LdNull (load Null special word).
export LdNull(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.LdNull)))
    c := s.Case("null", sem.FbNone)
    var empty: [0]sem.Val = []
    s.Return(c, s.ValueStep(c, sem.StepOp.Null, empty[..]))
    s.Otherwise("GenericLdNull")
}

/// Spectrum definition for LdTrue (load True special word).
export LdTrue(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.LdTrue)))
    c := s.Case("true", sem.FbNone)
    var empty: [0]sem.Val = []
    s.Return(c, s.ValueStep(c, sem.StepOp.TrueVal, empty[..]))
    s.Otherwise("GenericLdTrue")
}

/// Spectrum definition for LdFalse (load False special word).
export LdFalse(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.LdFalse)))
    c := s.Case("false", sem.FbNone)
    var empty: [0]sem.Val = []
    s.Return(c, s.ValueStep(c, sem.StepOp.FalseVal, empty[..]))
    s.Otherwise("GenericLdFalse")
}

/// Spectrum definition for LdHole: lowers through GenericLdHole until Sem models the hole word directly.
export LdHole(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.LdHole, "GenericLdHole")
}

/// Spectrum definition for LdInt (`d = v`): the Imm reaches the case as its int32 word (Ray's LoadInput).
export LdInt(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.LdInt)))
    v := s.Operand(1)
    c := s.Case("imm", sem.FbNone)
    args := [v]
    s.Return(c, s.ValueStep(c, sem.StepOp.MovVal, args[..]))
    s.Otherwise("GenericLdInt")
}

/// Spectrum definition for Loop (the single backward jump, `o Jump, f Slot`): the case jumps back. The
/// interrupt poll and the budget a back-edge spends are handled by Ray at every Loop, not as steps of
/// the definition.
export Loop(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.Loop)))
    _ = s.Slot(sem.SlotKind.Loop)
    c := s.Case("back-edge", sem.FbNone)
    s.Jump(c, 0)
    s.Otherwise("GenericLoop")
}

/// Spectrum definition for SwitchInt: lowers through its generic runtime fallback.
export SwitchInt(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.SwitchInt, "GenericSwitchInt")
}

/// Spectrum definition for SwitchStr: lowers through its generic runtime fallback.
export SwitchStr(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.SwitchStr, "GenericSwitchStr")
}

/// Spectrum definition for ReThrow (`s Reg`): a `finally` that ran on EXC throws the exception GetPending gave it
/// again (a `finally` runs on exception only, so `s` is always an exception), as Throw does.
export ReThrow(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.ReThrow)))
    v := s.Operand(0)
    c := s.Case("rethrow", sem.FbNone)
    s.Throw(c, v)
    s.Otherwise("GenericReThrow")
}

/// Spectrum definition for GetPending: lowers through its generic runtime fallback.
export GetPending(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.GetPending, "GenericGetPending")
}

/// Spectrum definition for SwitchCompletion: lowers through its generic runtime fallback.
export SwitchCompletion(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.SwitchCompletion, "GenericSwitchCompletion")
}

/// Spectrum definition for AddDisposable: lowers through its generic runtime fallback.
export AddDisposable(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.AddDisposable, "GenericAddDisposable")
}

/// Spectrum definition for DisposeResources: lowers through its generic runtime fallback.
export DisposeResources(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.DisposeResources, "GenericDisposeResources")
}

/// Spectrum definition for ThrowConstAssign: lowers through its generic runtime fallback.
export ThrowConstAssign(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.ThrowConstAssign, "GenericThrowConstAssign")
}

/// Spectrum definition for ThrowTypeError: lowers through its generic runtime fallback.
export ThrowTypeError(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.ThrowTypeError, "GenericThrowTypeError")
}

/// Spectrum definition for ThrowReferenceError: lowers through its generic runtime fallback.
export ThrowReferenceError(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.ThrowReferenceError, "GenericThrowReferenceError")
}

/// Spectrum definition for Debugger: lowers through its generic runtime fallback.
export Debugger(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.Debugger, "GenericDebugger")
}

/// Spectrum definition for Break: no fast path, fallback is rt.DebugBreak.
export Break(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.Break, "DebugBreak")
}

/// Spectrum definition for Nop: no case yet. A case would Return a made value on a Row with no destination, which
/// Ray's lowering binds and never uses, so the fall-through delegates to GenericNop.
export Nop(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.Nop, "GenericNop")
}
