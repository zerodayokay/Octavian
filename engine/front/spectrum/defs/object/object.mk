// Why: object/array/RegExp/template/class/shared-struct creation and method-definition opcodes need
// Spectrum definitions.
//
// What: Layer and Sem builders for NewObject, NewArray, NewArrayFromRun, SpreadInto, CopyDataProps,
// NewRegExp, GetTemplateObject, CreateClass, DefineMethod, DefineGetter, DefineSetter,
// SetFunctionName, CreateSharedStruct, NewSharedStruct, and SetProtoLiteral.
//
// How: binds each opcode to its Generic* fallback handler with appropriate allocation feedback slots
// where applicable.

import spectrum.defs
import spectrum.ops
import spectrum.sem

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + defs.Layer() + ops.Layer()
}

/// Spectrum definition for NewObject: lowers through its generic runtime fallback.
export NewObject(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.NewObject, "GenericNewObject")
}

/// Spectrum definition for NewArray: lowers through its generic runtime fallback.
export NewArray(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.NewArray, "GenericNewArray")
}

/// Spectrum definition for NewArrayFromRun: lowers through its generic runtime fallback.
export NewArrayFromRun(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.NewArrayFromRun, "GenericNewArrayFromRun")
}

/// Spectrum definition for SpreadInto: lowers through its generic runtime fallback.
export SpreadInto(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.SpreadInto, "GenericSpreadInto")
}

/// Spectrum definition for CopyDataProps: lowers through its generic runtime fallback.
export CopyDataProps(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.CopyDataProps, "GenericCopyDataProps")
}

/// Spectrum definition for NewRegExp: lowers through its generic runtime fallback.
export NewRegExp(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.NewRegExp, "GenericNewRegExp")
}

/// Spectrum definition for GetTemplateObject: lowers through its generic runtime fallback.
export GetTemplateObject(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.GetTemplateObject, "GenericGetTemplateObject")
}

/// Spectrum definition for CreateClass: lowers through its generic runtime fallback.
export CreateClass(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.CreateClass, "GenericCreateClass")
}

/// Spectrum definition for DefineMethod: lowers through its generic runtime fallback.
export DefineMethod(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.DefineMethod, "GenericDefineMethod")
}

/// Spectrum definition for DefineGetter: lowers through its generic runtime fallback.
export DefineGetter(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.DefineGetter, "GenericDefineGetter")
}

/// Spectrum definition for DefineSetter: lowers through its generic runtime fallback.
export DefineSetter(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.DefineSetter, "GenericDefineSetter")
}

/// Spectrum definition for SetFunctionName: lowers through its generic runtime fallback.
export SetFunctionName(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.SetFunctionName, "GenericSetFunctionName")
}

/// Spectrum definition for CreateSharedStruct: calls `GenericCreateSharedStruct` (`NeedsEnv`).
export CreateSharedStruct(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.CreateSharedStruct, "GenericCreateSharedStruct")
}

/// Spectrum definition for NewSharedStruct: calls `GenericNewSharedStruct` (`NeedsEnv`).
export NewSharedStruct(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.NewSharedStruct, "GenericNewSharedStruct")
}

/// Spectrum definition for SetProtoLiteral (ECMA-262 B.3.1 / 13.2.5.5): sets object literal [[Prototype]].
export SetProtoLiteral(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.SetProtoLiteral, "GenericSetProtoLiteral")
}
