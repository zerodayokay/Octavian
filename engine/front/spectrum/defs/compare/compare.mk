// Why: relational, equality, and nullish/undefined predicate opcodes need consistent Spectrum fast
// paths and fallbacks.
//
// What: Layer and Sem builders for Eq, StrictEq, Ne, StrictNe, Lt, Le, Gt, Ge, IsUndefOrNull, and
// IsUndef.
//
// How: delegates relational operators to defs.BinCompare and handles Int32, Double, Nullish, String,
// BigInt, and unguarded reference-equality cases cleanly.

import spectrum.defs
import spectrum.ops
import spectrum.sem

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + defs.Layer() + ops.Layer()
}

/// Spectrum definition for Eq (==): int32, double, nullish (null == undefined), string, BigInt, GenericEq.
export Eq(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.Eq)))
    a := s.Operand(1)
    b := s.Operand(2)
    _ = s.Slot(sem.SlotKind.Compare)

    c_int := s.Case("int32", sem.FbInt32)
    x := s.GuardInt32(c_int, a)
    y := s.GuardInt32(c_int, b)
    s.Return(c_int, s.BoxBool(c_int, s.CmpInt32(c_int, sem.StepOp.CmpEqI, x, y)))

    c_num := s.Case("double", sem.FbDouble)
    p := s.GuardNumber(c_num, a)
    q := s.GuardNumber(c_num, b)
    s.Return(c_num, s.BoxBool(c_num, s.CmpDouble(c_num, sem.StepOp.CmpEqF, p, q)))

    c_null := s.Case("nullish", sem.FbAny)
    s.GuardNullish(c_null, a)
    s.GuardNullish(c_null, b)
    var empty: [0]sem.Val = []
    s.Return(c_null, s.ValueStep(c_null, sem.StepOp.TrueVal, empty[..]))

    c_str := s.Case("string", sem.FbString)
    sa := s.GuardString(c_str, a)
    sb := s.GuardString(c_str, b)
    s_args := [sa, sb]
    s.Return(c_str, s.CallRuntime(c_str, "StringEq", s_args[..]))

    c_big := s.Case("bigint", sem.FbBigInt)
    ba := s.GuardBigInt(c_big, a)
    bb := s.GuardBigInt(c_big, b)
    b_args := [ba, bb]
    s.Return(c_big, s.CallRuntime(c_big, "BigIntEq", b_args[..]))

    s.Otherwise("GenericEq")
}

/// Spectrum definition for StrictEq (===): int32, double, bool, undefined, null, string, BigInt, GenericStrictEq.
export StrictEq(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.StrictEq)))
    a := s.Operand(1)
    b := s.Operand(2)
    _ = s.Slot(sem.SlotKind.Compare)

    c_int := s.Case("int32", sem.FbInt32)
    x := s.GuardInt32(c_int, a)
    y := s.GuardInt32(c_int, b)
    s.Return(c_int, s.BoxBool(c_int, s.CmpInt32(c_int, sem.StepOp.CmpEqI, x, y)))

    c_num := s.Case("double", sem.FbDouble)
    p := s.GuardNumber(c_num, a)
    q := s.GuardNumber(c_num, b)
    s.Return(c_num, s.BoxBool(c_num, s.CmpDouble(c_num, sem.StepOp.CmpEqF, p, q)))

    c_bool := s.Case("bool", sem.FbBool)
    ba := s.GuardBool(c_bool, a)
    bb := s.GuardBool(c_bool, b)
    s.Return(c_bool, s.BoxBool(c_bool, s.CmpBool(c_bool, sem.StepOp.CmpEqB, ba, bb)))

    c_undef := s.Case("undefined", sem.FbAny)
    s.GuardUndefined(c_undef, a)
    s.GuardUndefined(c_undef, b)
    var empty1: [0]sem.Val = []
    s.Return(c_undef, s.ValueStep(c_undef, sem.StepOp.TrueVal, empty1[..]))

    c_null := s.Case("null", sem.FbAny)
    s.GuardNull(c_null, a)
    s.GuardNull(c_null, b)
    var empty2: [0]sem.Val = []
    s.Return(c_null, s.ValueStep(c_null, sem.StepOp.TrueVal, empty2[..]))

    c_str := s.Case("string", sem.FbString)
    sa := s.GuardString(c_str, a)
    sb := s.GuardString(c_str, b)
    s_args := [sa, sb]
    s.Return(c_str, s.CallRuntime(c_str, "StringEq", s_args[..]))

    c_big := s.Case("bigint", sem.FbBigInt)
    ga := s.GuardBigInt(c_big, a)
    gb := s.GuardBigInt(c_big, b)
    g_args := [ga, gb]
    s.Return(c_big, s.CallRuntime(c_big, "BigIntEq", g_args[..]))

    s.Otherwise("GenericStrictEq")
}

/// Spectrum definition for Ne (!=): int32, double, nullish, string, BigInt, GenericNe.
export Ne(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.Ne)))
    a := s.Operand(1)
    b := s.Operand(2)
    _ = s.Slot(sem.SlotKind.Compare)

    c_int := s.Case("int32", sem.FbInt32)
    x := s.GuardInt32(c_int, a)
    y := s.GuardInt32(c_int, b)
    s.Return(c_int, s.BoxBool(c_int, s.CmpInt32(c_int, sem.StepOp.CmpNeI, x, y)))

    c_num := s.Case("double", sem.FbDouble)
    p := s.GuardNumber(c_num, a)
    q := s.GuardNumber(c_num, b)
    s.Return(c_num, s.BoxBool(c_num, s.CmpDouble(c_num, sem.StepOp.CmpNeF, p, q)))

    c_null := s.Case("nullish", sem.FbAny)
    s.GuardNullish(c_null, a)
    s.GuardNullish(c_null, b)
    var empty: [0]sem.Val = []
    s.Return(c_null, s.ValueStep(c_null, sem.StepOp.FalseVal, empty[..]))

    c_str := s.Case("string", sem.FbString)
    sa := s.GuardString(c_str, a)
    sb := s.GuardString(c_str, b)
    s_args := [sa, sb]
    s.Return(c_str, s.CallRuntime(c_str, "StringNe", s_args[..]))

    c_big := s.Case("bigint", sem.FbBigInt)
    ba := s.GuardBigInt(c_big, a)
    bb := s.GuardBigInt(c_big, b)
    b_args := [ba, bb]
    s.Return(c_big, s.CallRuntime(c_big, "BigIntNe", b_args[..]))

    s.Otherwise("GenericNe")
}

/// Spectrum definition for StrictNe (!==): int32, double, bool, undefined, null, string, BigInt, GenericStrictNe.
export StrictNe(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.StrictNe)))
    a := s.Operand(1)
    b := s.Operand(2)
    _ = s.Slot(sem.SlotKind.Compare)

    c_int := s.Case("int32", sem.FbInt32)
    x := s.GuardInt32(c_int, a)
    y := s.GuardInt32(c_int, b)
    s.Return(c_int, s.BoxBool(c_int, s.CmpInt32(c_int, sem.StepOp.CmpNeI, x, y)))

    c_num := s.Case("double", sem.FbDouble)
    p := s.GuardNumber(c_num, a)
    q := s.GuardNumber(c_num, b)
    s.Return(c_num, s.BoxBool(c_num, s.CmpDouble(c_num, sem.StepOp.CmpNeF, p, q)))

    c_bool := s.Case("bool", sem.FbBool)
    ba := s.GuardBool(c_bool, a)
    bb := s.GuardBool(c_bool, b)
    s.Return(c_bool, s.BoxBool(c_bool, s.CmpBool(c_bool, sem.StepOp.CmpNeB, ba, bb)))

    c_undef := s.Case("undefined", sem.FbAny)
    s.GuardUndefined(c_undef, a)
    s.GuardUndefined(c_undef, b)
    var empty1: [0]sem.Val = []
    s.Return(c_undef, s.ValueStep(c_undef, sem.StepOp.FalseVal, empty1[..]))

    c_null := s.Case("null", sem.FbAny)
    s.GuardNull(c_null, a)
    s.GuardNull(c_null, b)
    var empty2: [0]sem.Val = []
    s.Return(c_null, s.ValueStep(c_null, sem.StepOp.FalseVal, empty2[..]))

    c_str := s.Case("string", sem.FbString)
    sa := s.GuardString(c_str, a)
    sb := s.GuardString(c_str, b)
    s_args := [sa, sb]
    s.Return(c_str, s.CallRuntime(c_str, "StringNe", s_args[..]))

    c_big := s.Case("bigint", sem.FbBigInt)
    ga := s.GuardBigInt(c_big, a)
    gb := s.GuardBigInt(c_big, b)
    g_args := [ga, gb]
    s.Return(c_big, s.CallRuntime(c_big, "BigIntNe", g_args[..]))

    s.Otherwise("GenericStrictNe")
}

/// Spectrum definition for Lt (<).
export Lt(s: mut sem.Sem) {
    defs.BinCompare(s, ops.Op.Lt, sem.StepOp.CmpLtI, sem.StepOp.CmpLtF, "GenericLt")
}

/// Spectrum definition for Le (<=).
export Le(s: mut sem.Sem) {
    defs.BinCompare(s, ops.Op.Le, sem.StepOp.CmpLeI, sem.StepOp.CmpLeF, "GenericLe")
}

/// Spectrum definition for Gt (>).
export Gt(s: mut sem.Sem) {
    defs.BinCompare(s, ops.Op.Gt, sem.StepOp.CmpGtI, sem.StepOp.CmpGtF, "GenericGt")
}

/// Spectrum definition for Ge (>=).
export Ge(s: mut sem.Sem) {
    defs.BinCompare(s, ops.Op.Ge, sem.StepOp.CmpGeI, sem.StepOp.CmpGeF, "GenericGe")
}

/// Spectrum definition for IsUndefOrNull (`d = s == null`): true for undefined and null, false for every other value.
/// The second case has no guard, so the arm always answers; the fallback serves fallback-only dispatch.
export IsUndefOrNull(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.IsUndefOrNull)))
    a := s.Operand(1)

    c_yes := s.Case("nullish", sem.FbNone)
    s.GuardNullish(c_yes, a)
    var none1: [0]sem.Val = []
    s.Return(c_yes, s.ValueStep(c_yes, sem.StepOp.TrueVal, none1[..]))

    c_no := s.Case("other", sem.FbNone)
    var none2: [0]sem.Val = []
    s.Return(c_no, s.ValueStep(c_no, sem.StepOp.FalseVal, none2[..]))

    s.Otherwise("GenericIsUndefOrNull")
}

/// Spectrum definition for IsUndef (`d = s === undefined`): true for undefined, false for every other value; as
/// IsUndefOrNull, the arm always answers.
export IsUndef(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.IsUndef)))
    a := s.Operand(1)

    c_yes := s.Case("undefined", sem.FbNone)
    s.GuardUndefined(c_yes, a)
    var none1: [0]sem.Val = []
    s.Return(c_yes, s.ValueStep(c_yes, sem.StepOp.TrueVal, none1[..]))

    c_no := s.Case("other", sem.FbNone)
    var none2: [0]sem.Val = []
    s.Return(c_no, s.ValueStep(c_no, sem.StepOp.FalseVal, none2[..]))

    s.Otherwise("GenericIsUndef")
}
