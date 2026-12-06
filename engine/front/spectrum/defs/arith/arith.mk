// Why: arithmetic, bitwise, shift, unary, conversion, typeof, and ToObject opcodes need shared Sem
// fast-path cases and fallbacks.
//
// What: Layer and Sem builders for Add, Sub, Mul, Div, Mod, Exp, BitAnd, BitOr, BitXor, Shl, Sar, Shr,
// Neg, BitNot, Inc, Dec, ToNumber, ToNumeric, ToString, ToPropertyKey, Not, TypeOf, AddImm, SubImm,
// and ToObject.
//
// How: reuses BinArithWithBigInt and BinBitwise helpers for binary ops and defines unboxed
// Int32/Double/String/Boolean/Nullish fast paths with Generic* fallbacks.

import spectrum.defs
import spectrum.ops
import spectrum.sem

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + defs.Layer() + ops.Layer()
}

/// Spectrum definition for Add (int32, double, string, BigInt, GenericAdd).
export Add(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.Add)))
    a := s.Operand(1)
    b := s.Operand(2)
    _ = s.Slot(sem.SlotKind.Arith)

    c_int := s.Case("int32", sem.FbInt32)
    x := s.GuardInt32(c_int, a)
    y := s.GuardInt32(c_int, b)
    s.Return(c_int, s.BoxInt32(c_int, s.BinInt32(c_int, sem.StepOp.AddOverflow, x, y)))

    c_num := s.Case("double", sem.FbDouble)
    p := s.GuardNumber(c_num, a)
    q := s.GuardNumber(c_num, b)
    s.Return(c_num, s.BoxDouble(c_num, s.BinDouble(c_num, sem.StepOp.AddF, p, q)))

    c_str := s.Case("string", sem.FbString)
    l := s.GuardString(c_str, a)
    r := s.GuardString(c_str, b)
    s_args := [l, r]
    s.Return(c_str, s.CallRuntime(c_str, "StringConcat", s_args[..]))

    c_big := s.Case("bigint", sem.FbBigInt)
    ba := s.GuardBigInt(c_big, a)
    bb := s.GuardBigInt(c_big, b)
    b_args := [ba, bb]
    s.Return(c_big, s.CallRuntime(c_big, "BigIntAdd", b_args[..]))

    s.Otherwise("GenericAdd")
}

/// Spectrum definition for Sub (int32, double, BigInt, GenericSub).
export Sub(s: mut sem.Sem) {
    defs.BinArithWithBigInt(s, ops.Op.Sub, sem.StepOp.SubOverflow, sem.StepOp.SubF, "BigIntSub", "GenericSub")
}

/// Spectrum definition for Mul (int32, double, BigInt, GenericMul).
export Mul(s: mut sem.Sem) {
    defs.BinArithWithBigInt(s, ops.Op.Mul, sem.StepOp.MulOverflow, sem.StepOp.MulF, "BigIntMul", "GenericMul")
}

/// Spectrum definition for Div (exact int32, double, BigInt, GenericDiv).
export Div(s: mut sem.Sem) {
    defs.BinArithWithBigInt(s, ops.Op.Div, sem.StepOp.DivExact, sem.StepOp.DivF, "BigIntDiv", "GenericDiv")
}

/// Spectrum definition for Mod (int32, double, BigInt, GenericMod).
export Mod(s: mut sem.Sem) {
    defs.BinArithWithBigInt(s, ops.Op.Mod, sem.StepOp.ModInt, sem.StepOp.ModF, "BigIntMod", "GenericMod")
}

/// Spectrum definition for Exp (double, BigInt, GenericExp).
export Exp(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.Exp)))
    a := s.Operand(1)
    b := s.Operand(2)
    _ = s.Slot(sem.SlotKind.Arith)

    c_num := s.Case("double", sem.FbDouble)
    p := s.GuardNumber(c_num, a)
    q := s.GuardNumber(c_num, b)
    s.Return(c_num, s.BoxDouble(c_num, s.BinDouble(c_num, sem.StepOp.ExpF, p, q)))

    c_big := s.Case("bigint", sem.FbBigInt)
    ba := s.GuardBigInt(c_big, a)
    bb := s.GuardBigInt(c_big, b)
    b_args := [ba, bb]
    s.Return(c_big, s.CallRuntime(c_big, "BigIntExp", b_args[..]))

    s.Otherwise("GenericExp")
}

/// Spectrum definition for BitAnd (int32, double, BigInt, GenericBitAnd).
export BitAnd(s: mut sem.Sem) {
    defs.BinBitwise(s, ops.Op.BitAnd, sem.StepOp.BitAnd, "BigIntBitAnd", true, "GenericBitAnd")
}

/// Spectrum definition for BitOr (int32, double, BigInt, GenericBitOr).
export BitOr(s: mut sem.Sem) {
    defs.BinBitwise(s, ops.Op.BitOr, sem.StepOp.BitOr, "BigIntBitOr", true, "GenericBitOr")
}

/// Spectrum definition for BitXor (int32, double, BigInt, GenericBitXor).
export BitXor(s: mut sem.Sem) {
    defs.BinBitwise(s, ops.Op.BitXor, sem.StepOp.BitXor, "BigIntBitXor", true, "GenericBitXor")
}

/// Spectrum definition for Shl (int32, double, BigInt, GenericShl).
export Shl(s: mut sem.Sem) {
    defs.BinBitwise(s, ops.Op.Shl, sem.StepOp.Shl, "BigIntShl", true, "GenericShl")
}

/// Spectrum definition for Sar (>>) (int32, double, BigInt, GenericSar).
export Sar(s: mut sem.Sem) {
    defs.BinBitwise(s, ops.Op.Sar, sem.StepOp.Sar, "BigIntSar", true, "GenericSar")
}

/// Spectrum definition for Shr (>>>) (int32, double, GenericShr; BigInt throws TypeError in GenericShr).
export Shr(s: mut sem.Sem) {
    defs.BinBitwise(s, ops.Op.Shr, sem.StepOp.Shr, "", false, "GenericShr")
}

/// Spectrum definition for Neg (int32, double, BigInt, GenericNeg).
export Neg(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.Neg)))
    a := s.Operand(1)
    _ = s.Slot(sem.SlotKind.Arith)

    c_int := s.Case("int32", sem.FbInt32)
    x := s.GuardInt32(c_int, a)
    s.Return(c_int, s.BoxInt32(c_int, s.UnInt32(c_int, sem.StepOp.NegOverflow, x)))

    c_num := s.Case("double", sem.FbDouble)
    p := s.GuardNumber(c_num, a)
    s.Return(c_num, s.BoxDouble(c_num, s.UnDouble(c_num, sem.StepOp.NegF, p)))

    c_big := s.Case("bigint", sem.FbBigInt)
    ba := s.GuardBigInt(c_big, a)
    b_args := [ba]
    s.Return(c_big, s.CallRuntime(c_big, "BigIntNeg", b_args[..]))

    s.Otherwise("GenericNeg")
}

/// Spectrum definition for BitNot (int32, double, BigInt, GenericBitNot).
export BitNot(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.BitNot)))
    a := s.Operand(1)
    _ = s.Slot(sem.SlotKind.Arith)

    c_int := s.Case("int32", sem.FbInt32)
    x := s.GuardInt32(c_int, a)
    s.Return(c_int, s.BoxInt32(c_int, s.UnInt32(c_int, sem.StepOp.BitNot, x)))

    c_num := s.Case("double", sem.FbDouble)
    p := s.ToInt32F(c_num, s.GuardNumber(c_num, a))
    s.Return(c_num, s.BoxInt32(c_num, s.UnInt32(c_num, sem.StepOp.BitNot, p)))

    c_big := s.Case("bigint", sem.FbBigInt)
    ba := s.GuardBigInt(c_big, a)
    b_args := [ba]
    s.Return(c_big, s.CallRuntime(c_big, "BigIntBitNot", b_args[..]))

    s.Otherwise("GenericBitNot")
}

/// Spectrum definition for Inc (int32, double, BigInt, GenericInc).
export Inc(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.Inc)))
    a := s.Operand(1)
    _ = s.Slot(sem.SlotKind.Arith)

    c_int := s.Case("int32", sem.FbInt32)
    x := s.GuardInt32(c_int, a)
    s.Return(c_int, s.BoxInt32(c_int, s.UnInt32(c_int, sem.StepOp.IncOverflow, x)))

    c_num := s.Case("double", sem.FbDouble)
    p := s.GuardNumber(c_num, a)
    s.Return(c_num, s.BoxDouble(c_num, s.UnDouble(c_num, sem.StepOp.IncF, p)))

    c_big := s.Case("bigint", sem.FbBigInt)
    ba := s.GuardBigInt(c_big, a)
    b_args := [ba]
    s.Return(c_big, s.CallRuntime(c_big, "BigIntInc", b_args[..]))

    s.Otherwise("GenericInc")
}

/// Spectrum definition for Dec (int32, double, BigInt, GenericDec).
export Dec(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.Dec)))
    a := s.Operand(1)
    _ = s.Slot(sem.SlotKind.Arith)

    c_int := s.Case("int32", sem.FbInt32)
    x := s.GuardInt32(c_int, a)
    s.Return(c_int, s.BoxInt32(c_int, s.UnInt32(c_int, sem.StepOp.DecOverflow, x)))

    c_num := s.Case("double", sem.FbDouble)
    p := s.GuardNumber(c_num, a)
    s.Return(c_num, s.BoxDouble(c_num, s.UnDouble(c_num, sem.StepOp.DecF, p)))

    c_big := s.Case("bigint", sem.FbBigInt)
    ba := s.GuardBigInt(c_big, a)
    b_args := [ba]
    s.Return(c_big, s.CallRuntime(c_big, "BigIntDec", b_args[..]))

    s.Otherwise("GenericDec")
}

/// Spectrum definition for ToNumber (int32/double pass-through, GenericToNumber; BigInt throws in GenericToNumber).
export ToNumber(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.ToNumber)))
    a := s.Operand(1)
    _ = s.Slot(sem.SlotKind.Arith)

    c_int := s.Case("int32", sem.FbInt32)
    x := s.GuardInt32(c_int, a)
    s.Return(c_int, s.BoxInt32(c_int, x))

    c_num := s.Case("double", sem.FbDouble)
    p := s.GuardDouble(c_num, a)
    s.Return(c_num, s.BoxDouble(c_num, p))

    s.Otherwise("GenericToNumber")
}

/// Spectrum definition for ToNumeric (int32/double/BigInt pass-through, GenericToNumeric).
export ToNumeric(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.ToNumeric)))
    a := s.Operand(1)
    _ = s.Slot(sem.SlotKind.Arith)

    c_int := s.Case("int32", sem.FbInt32)
    x := s.GuardInt32(c_int, a)
    s.Return(c_int, s.BoxInt32(c_int, x))

    c_num := s.Case("double", sem.FbDouble)
    p := s.GuardDouble(c_num, a)
    s.Return(c_num, s.BoxDouble(c_num, p))

    c_big := s.Case("bigint", sem.FbBigInt)
    _ = s.GuardBigInt(c_big, a)
    s.Return(c_big, a)

    s.Otherwise("GenericToNumeric")
}

/// Spectrum definition for ToString (string pass-through, GenericToString; no feedback slot).
export ToString(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.ToString)))
    a := s.Operand(1)

    c_str := s.Case("string", sem.FbNone)
    _ = s.GuardString(c_str, a)
    s.Return(c_str, a)

    s.Otherwise("GenericToString")
}

/// Spectrum definition for ToPropertyKey (string/symbol pass-through, GenericToPropertyKey).
export ToPropertyKey(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.ToPropertyKey)))
    a := s.Operand(1)

    c_str := s.Case("string", sem.FbNone)
    _ = s.GuardString(c_str, a)
    s.Return(c_str, a)

    c_sym := s.Case("symbol", sem.FbNone)
    _ = s.GuardSymbol(c_sym, a)
    s.Return(c_sym, a)

    // An object's ToPrimitive may run script, so it belongs in the frame-form fallback, never a
    // value-form runtime call inside a case.
    s.Otherwise("GenericToPropertyKey")
}

/// Spectrum definition for Not (fast boolean and word-level ToBoolean negation, GenericNot fallback for cell reads).
export Not(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.Not)))
    a := s.Operand(1)

    c_bool := s.Case("bool", sem.FbNone)
    b := s.GuardBool(c_bool, a)
    s.Return(c_bool, s.BoxBool(c_bool, s.NotBool(c_bool, b)))

    c_tobool := s.Case("to-boolean", sem.FbNone)
    tb := s.ToBool(c_tobool, a)
    s.Return(c_tobool, s.BoxBool(c_tobool, s.NotBool(c_tobool, tb)))

    s.Otherwise("GenericNot")
}

/// Spectrum definition for TypeOf (value tag dispatch with GenericTypeOf fallback).
export TypeOf(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.TypeOf)))
    a := s.Operand(1)

    c_tag := s.Case("typeof-tag", sem.FbNone)
    args := [a]
    s.Return(c_tag, s.ValueStep(c_tag, sem.StepOp.TypeOfVal, args[..]))

    s.Otherwise("GenericTypeOf")
}

// An arithmetic op on a register and an Imm (`d, a, v, f`): int32 with overflow to the double case, then double.
// The Imm reaches a case as its int32 word (Ray's LoadInput), so its guard always passes (whether the compiler
// folds it away is unmeasured); a BigInt register mixes types, which the fallback throws on (ECMA-262 13.15.3
// ApplyStringOrNumericBinaryOperator step 6).
BinImm(s: mut sem.Sem, op: ops.Op, i_step: sem.StepOp, f_step: sem.StepOp, fallback: str into s) {
    s.Begin(Cast[int](ops.OpCode(op)))
    a := s.Operand(1)
    v := s.Operand(2)
    _ = s.Slot(sem.SlotKind.Arith)

    c_int := s.Case("int32", sem.FbInt32)
    x := s.GuardInt32(c_int, a)
    y := s.GuardInt32(c_int, v)
    s.Return(c_int, s.BoxInt32(c_int, s.BinInt32(c_int, i_step, x, y)))

    c_num := s.Case("double", sem.FbDouble)
    p := s.GuardNumber(c_num, a)
    q := s.GuardNumber(c_num, v)
    s.Return(c_num, s.BoxDouble(c_num, s.BinDouble(c_num, f_step, p, q)))

    s.Otherwise(fallback)
}

/// Spectrum definition for AddImm (`a + v`, v an Imm: int32, double, GenericAddImm).
export AddImm(s: mut sem.Sem) {
    BinImm(s, ops.Op.AddImm, sem.StepOp.AddOverflow, sem.StepOp.AddF, "GenericAddImm")
}

/// Spectrum definition for SubImm (`a - v`, v an Imm: int32, double, GenericSubImm).
export SubImm(s: mut sem.Sem) {
    BinImm(s, ops.Op.SubImm, sem.StepOp.SubOverflow, sem.StepOp.SubF, "GenericSubImm")
}

/// Spectrum definition for ToObject (ECMA-262 7.1.18, esid sec-toobject): an object is itself (step 1's Object row);
/// every other type, wrapped or thrown on, is GenericToObject's.
export ToObject(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.ToObject)))
    a := s.Operand(1)

    c_obj := s.Case("object", sem.FbNone)
    _ = s.GuardObject(c_obj, a)
    s.Return(c_obj, a)

    s.Otherwise("GenericToObject")
}
