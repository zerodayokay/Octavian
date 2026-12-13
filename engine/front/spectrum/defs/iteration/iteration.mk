// Why: iterator and for-in opcodes need Spectrum definitions with their iteration slot kinds and
// fallbacks.
//
// What: Layer and Sem builders for GetIterator, GetAsyncIterator, IterNext, CheckIterResult, IterClose, IterCloseQuiet,
// ForInPrepare, and ForInNext.
//
// How: delegates each opcode to defs.StubDef with its Generic* runtime handler.

import spectrum.defs
import spectrum.ops
import spectrum.sem

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + defs.Layer() + ops.Layer()
}

/// Spectrum definition for GetIterator: lowers through its generic runtime fallback.
export GetIterator(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.GetIterator, "GenericGetIterator")
}

/// Spectrum definition for GetAsyncIterator: lowers through its generic runtime fallback.
export GetAsyncIterator(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.GetAsyncIterator, "GenericGetAsyncIterator")
}

/// Reject primitive iterator results before reading done or value.
export CheckIterResult(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.CheckIterResult, "GenericCheckIterResult")
}

/// Spectrum definition for IterNext: lowers through its generic runtime fallback.
export IterNext(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.IterNext, "GenericIterNext")
}

/// Spectrum definition for IterClose: lowers through its generic runtime fallback.
export IterClose(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.IterClose, "GenericIterClose")
}

/// Spectrum definition for IterCloseQuiet: lowers through its generic runtime fallback.
export IterCloseQuiet(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.IterCloseQuiet, "GenericIterCloseQuiet")
}

/// Spectrum definition for ForInPrepare: lowers through its generic runtime fallback.
export ForInPrepare(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.ForInPrepare, "GenericForInPrepare")
}

/// Spectrum definition for ForInNext: lowers through its generic runtime fallback.
export ForInNext(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.ForInNext, "GenericForInNext")
}
