// Why: generator and async control opcodes need Spectrum definitions registering their fallbacks.
//
// What: Layer and Sem builders for GenStart, Yield, YieldResult, Await, GenResumeMode, AsyncReturn, and AsyncThrow.
//
// How: delegates each opcode to defs.StubDef with its Generic* runtime handler.

import spectrum.defs
import spectrum.ops
import spectrum.sem

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + defs.Layer() + ops.Layer()
}

/// Spectrum definition for GenStart: lowers through its generic runtime fallback.
export GenStart(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.GenStart, "GenericGenStart")
}

/// Forward the delegate result unchanged from a sync generator.
export YieldResult(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.YieldResult, "GenericYieldResult")
}

/// Spectrum definition for Yield: lowers through its generic runtime fallback.
export Yield(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.Yield, "GenericYield")
}

/// Spectrum definition for Await: lowers through its generic runtime fallback.
export Await(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.Await, "GenericAwait")
}

/// Spectrum definition for GenResumeMode: lowers through its generic runtime fallback.
export GenResumeMode(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.GenResumeMode, "GenericGenResumeMode")
}

/// Spectrum definition for AsyncReturn: lowers through its generic runtime fallback.
export AsyncReturn(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.AsyncReturn, "GenericAsyncReturn")
}

/// Spectrum definition for AsyncThrow: lowers through its generic runtime fallback.
export AsyncThrow(s: mut sem.Sem) {
    defs.StubDef(s, ops.Op.AsyncThrow, "GenericAsyncThrow")
}
