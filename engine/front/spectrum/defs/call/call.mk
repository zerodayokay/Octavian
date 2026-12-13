// Why: call, closure, arguments, rest, `this`-binding, capture, cell, and TDZ opcodes need canonical
// Spectrum definitions.
//
// What: Layer and Sem builders for LdCapture, LdCell, StCell, LdCellChecked, StCellChecked, NewCell,
// LdLocalCell, StLocalCell, CheckTdz, CreateClosure, CreateArgs, CreateRest, BindThis, CoerceThis,
// Call, CallUndefThis, CallSpread, New, NewSpread, SuperCall, SuperCallSpread, CallIntrinsic,
// CallRuntime, LdCallee, LdLocalCellChecked, StLocalCellChecked, NewTarget, and DirectEval.
//
// How: attaches fast frame-cell cases where applicable (such as LdCallee) and delegates complex
// frame/runtime semantics to Generic* fallbacks.

import spectrum.defs
import spectrum.ops
import spectrum.sem

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + defs.Layer() + ops.Layer()
}

/// Spectrum definition for LdCapture: lowers through its generic runtime fallback.
export LdCapture(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.LdCapture, "GenericLdCapture")
}

/// Spectrum definition for LdCell: lowers through its generic runtime fallback.
export LdCell(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.LdCell, "GenericLdCell")
}

/// Spectrum definition for StCell: lowers through its generic runtime fallback.
export StCell(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.StCell, "GenericStCell")
}

/// Spectrum definition for LdCellChecked: lowers through its generic runtime fallback.
export LdCellChecked(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.LdCellChecked, "GenericLdCellChecked")
}

/// Spectrum definition for StCellChecked: lowers through its generic runtime fallback.
export StCellChecked(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.StCellChecked, "GenericStCellChecked")
}

/// Spectrum definition for NewCell: lowers through its generic runtime fallback.
export NewCell(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.NewCell, "GenericNewCell")
}

/// Spectrum definition for LdLocalCell: lowers through its generic runtime fallback.
export LdLocalCell(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.LdLocalCell, "GenericLdLocalCell")
}

/// Spectrum definition for StLocalCell: lowers through its generic runtime fallback.
export StLocalCell(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.StLocalCell, "GenericStLocalCell")
}

/// Spectrum definition for CheckTdz: lowers through its generic runtime fallback.
export CheckTdz(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.CheckTdz, "GenericCheckTdz")
}

/// Spectrum definition for CreateClosure: lowers through its generic runtime fallback.
export CreateClosure(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.CreateClosure, "GenericCreateClosure")
}

/// Spectrum definition for CreateArgs: lowers through its generic runtime fallback.
export CreateArgs(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.CreateArgs, "GenericCreateArgs")
}

/// Spectrum definition for CreateRest: lowers through its generic runtime fallback.
export CreateRest(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.CreateRest, "GenericCreateRest")
}

/// Spectrum definition for BindThis: lowers through its generic runtime fallback.
export BindThis(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.BindThis, "GenericBindThis")
}

/// Spectrum definition for CoerceThis: lowers through its generic runtime fallback.
export CoerceThis(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.CoerceThis, "GenericCoerceThis")
}

/// Spectrum definition for Call: lowers through its generic runtime fallback.
export Call(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.Call, "GenericCall")
}

/// Spectrum definition for CallUndefThis: lowers through its generic runtime fallback.
export CallUndefThis(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.CallUndefThis, "GenericCallUndefThis")
}

/// Spectrum definition for CallSpread: lowers through its generic runtime fallback.
export CallSpread(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.CallSpread, "GenericCallSpread")
}

/// Spectrum definition for New: lowers through its generic runtime fallback.
export New(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.New, "GenericNew")
}

/// Spectrum definition for NewSpread: lowers through its generic runtime fallback.
export NewSpread(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.NewSpread, "GenericNewSpread")
}

/// Spectrum definition for SuperCall: lowers through its generic runtime fallback.
export SuperCall(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.SuperCall, "GenericSuperCall")
}

/// Spectrum definition for SuperCallSpread: lowers through its generic runtime fallback.
export SuperCallSpread(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.SuperCallSpread, "GenericSuperCallSpread")
}

/// Spectrum definition for CallIntrinsic: lowers through its generic runtime fallback.
export CallIntrinsic(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.CallIntrinsic, "GenericCallIntrinsic")
}

/// Spectrum definition for CallRuntime: lowers through its generic runtime fallback.
export CallRuntime(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.CallRuntime, "GenericCallRuntime")
}

/// Spectrum definition for LdCallee (15.2.5 step 3's binding of a named function expression's own name): one load of
/// frame cell 5, which never fails; the fallback (LoadCallee) is the same read decoded from the code.
export LdCallee(s: mut sem.Sem) {
    s.Begin(Cast[int](ops.OpCode(ops.Op.LdCallee)))
    c := s.Case("callee", sem.FbNone)
    s.Return(c, s.LoadCallee(c))
    s.Otherwise("GenericLdCallee")
}

/// Spectrum definition for LdLocalCellChecked: lowers through its generic runtime fallback.
export LdLocalCellChecked(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.LdLocalCellChecked, "GenericLdLocalCellChecked")
}

/// Spectrum definition for StLocalCellChecked: lowers through its generic runtime fallback.
export StLocalCellChecked(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.StLocalCellChecked, "GenericStLocalCellChecked")
}

/// Spectrum definition for LdNewTarget (ECMA-262 13.3.12.1): reads frame cell 6 via GenericLdNewTarget.
export LdNewTarget(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.LdNewTarget, "GenericLdNewTarget")
}

/// Spectrum definition for CallEval (ECMA-262 13.3.6.1 direct eval): GenericCallEval fallback.
export CallEval(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.CallEval, "GenericCallEval")
}

/// Spectrum definition for CallEvalSpread (ECMA-262 13.3.6.1 direct eval with spread): GenericCallEvalSpread fallback.
export CallEvalSpread(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.CallEvalSpread, "GenericCallEvalSpread")
}

/// GetSuperConstructor precedes argument evaluation.
export LdSuperConstructor(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.LdSuperConstructor, "GenericLdSuperConstructor")
}
