// Why: arithmetic, bitwise, comparison, and runtime-fallback opcodes share recurring Sem case patterns
// that should not be duplicated.
//
// What: Layer, BinArithWithBigInt, BinBitwise, BinCompare, and StubDef.
//
// How: encapsulates Int32, Double, BigInt, and fallback case construction while binding operands
// strictly by Row index.

import spectrum.ops
import spectrum.sem

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + ops.Layer()
}

/// Shared helper for binary arithmetic operations with int32, double, BigInt, and generic fallback cases.
export BinArithWithBigInt(
    s: mut sem.Sem,
    op: ops.Op,
    i_step: sem.StepOp,
    f_step: sem.StepOp,
    big_rt: str into s,
    fallback: str into s,
) {
    s.Begin(Cast[int](ops.OpCode(op)))
    // b first on purpose: Ray binds by Row index rather than declaration order.
    b := s.Operand(2)
    a := s.Operand(1)
    _ = s.Slot(sem.SlotKind.Arith)

    c_int := s.Case("int32", sem.FbInt32)
    x := s.GuardInt32(c_int, a)
    y := s.GuardInt32(c_int, b)
    s.Return(c_int, s.BoxInt32(c_int, s.BinInt32(c_int, i_step, x, y)))

    c_num := s.Case("double", sem.FbDouble)
    p := s.GuardNumber(c_num, a)
    q := s.GuardNumber(c_num, b)
    s.Return(c_num, s.BoxDouble(c_num, s.BinDouble(c_num, f_step, p, q)))

    c_big := s.Case("bigint", sem.FbBigInt)
    ba := s.GuardBigInt(c_big, a)
    bb := s.GuardBigInt(c_big, b)
    b_args := [ba, bb]
    s.Return(c_big, s.CallRuntime(c_big, big_rt, b_args[..]))

    s.Otherwise(fallback)
}

/// Shared helper for bitwise binary operations (int32 fast path, double->ToInt32F, BigInt, generic fallback).
export BinBitwise(
    s: mut sem.Sem,
    op: ops.Op,
    i_step: sem.StepOp,
    big_rt: str into s,
    has_bigint: bool,
    fallback: str into s,
) {
    s.Begin(Cast[int](ops.OpCode(op)))
    a := s.Operand(1)
    b := s.Operand(2)
    _ = s.Slot(sem.SlotKind.Arith)

    c_int := s.Case("int32", sem.FbInt32)
    x := s.GuardInt32(c_int, a)
    y := s.GuardInt32(c_int, b)
    s.Return(c_int, s.BoxInt32(c_int, s.BinInt32(c_int, i_step, x, y)))

    c_num := s.Case("double", sem.FbDouble)
    p := s.ToInt32F(c_num, s.GuardNumber(c_num, a))
    q := s.ToInt32F(c_num, s.GuardNumber(c_num, b))
    s.Return(c_num, s.BoxInt32(c_num, s.BinInt32(c_num, i_step, p, q)))

    if has_bigint {
        c_big := s.Case("bigint", sem.FbBigInt)
        ba := s.GuardBigInt(c_big, a)
        bb := s.GuardBigInt(c_big, b)
        b_args := [ba, bb]
        s.Return(c_big, s.CallRuntime(c_big, big_rt, b_args[..]))
    }

    s.Otherwise(fallback)
}

/// Shared helper for relational comparison operations (Lt, Le, Gt, Ge) with int32, double, string, and BigInt cases.
export BinCompare(
    s: mut sem.Sem,
    op: ops.Op,
    i_step: sem.StepOp,
    f_step: sem.StepOp,
    fallback: str into s,
) {
    s.Begin(Cast[int](ops.OpCode(op)))
    // b first on purpose: Ray binds by Row index rather than declaration order.
    b := s.Operand(2)
    a := s.Operand(1)
    _ = s.Slot(sem.SlotKind.Compare)

    c_int := s.Case("int32", sem.FbInt32)
    x := s.GuardInt32(c_int, a)
    y := s.GuardInt32(c_int, b)
    s.Return(c_int, s.BoxBool(c_int, s.CmpInt32(c_int, i_step, x, y)))

    c_num := s.Case("double", sem.FbDouble)
    p := s.GuardNumber(c_num, a)
    q := s.GuardNumber(c_num, b)
    s.Return(c_num, s.BoxBool(c_num, s.CmpDouble(c_num, f_step, p, q)))

    c_str := s.Case("string", sem.FbString)
    sa := s.GuardString(c_str, a)
    sb := s.GuardString(c_str, b)
    s_args := [sa, sb]
    s.Return(c_str, s.CallRuntime(c_str, "StringCompare", s_args[..]))

    c_big := s.Case("bigint", sem.FbBigInt)
    ba := s.GuardBigInt(c_big, a)
    bb := s.GuardBigInt(c_big, b)
    b_args := [ba, bb]
    s.Return(c_big, s.CallRuntime(c_big, "BigIntCompare", b_args[..]))

    s.Otherwise(fallback)
}

/// Shared definition builder for opcodes that delegate directly to their generic runtime fallback.
/// Attaches opcode metadata, declares operands and feedback slot if any, and sets `Otherwise(fallback)`.
export StubDef(s: mut sem.Sem, op: ops.Op, fallback: str into s) {
    s.Begin(Cast[int](ops.OpCode(op)))
    meta := ops.OpMetaOf(op)
    s.SetMeta(meta)
    var i: u8 = 0
    for i < meta.operand_count {
        k := meta.operands[Cast[int](i)]
        if k == sem.OperandKind.Slot {
            _ = s.Slot(meta.slot_kind)
        } else {
            _ = s.Operand(Cast[int](i))
        }
        i = i +% 1
    }
    s.Otherwise(fallback)
}
