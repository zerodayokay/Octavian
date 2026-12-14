// Why: An embedder that compiles source to LUMA must tell its user where the source is wrong, as a source run does,
// and an error can carry no text built at run time.
// What: `LumaDiagnostic`, what a failed compile's `LumaError` says about its source, and the helper that places one.
// How: The compile sets the message from the static text of Prism's or the generator's error kind. The name a source
// run shows (`prism.DisplaySourceName`) is copied into a fixed buffer, cut at a character boundary; the line and
// column come from `prism.SourcePosition`.

import lumen
import prism

/// The most bytes of a source name a `LumaDiagnostic` keeps.
export const LumaDiagNameBytes: int = 256

// The name is held by value because an error may hold only plain data and static strings: it can neither borrow the
// caller's name nor own an allocation. So every `LumaError!T` result, on the verify path too, is at least as large as a
// `LumaError` (304 bytes with Mk 0.12.0). A failed verify, the path where the copy costs most, leads to a recompile.

// A UTF-8 continuation byte is 0b10xx_xxxx.
const Utf8ContinuationMask: u8 = 0xC0
const Utf8ContinuationTag: u8 = 0x80

/// What a failed compile says about its source: Prism's first diagnostic for `ParseFailed`, the generator's for
/// `CompileFailed`. An embedder prints it as `{ModuleName()}:{line}:{column}: {message}`.
export struct LumaDiagnostic {
    /// What is wrong, in the words a source run's SyntaxError uses; empty when the error has no diagnostic.
    export message: str
    /// 1-based line of the error; 0 when it has no position.
    export line: u32
    /// 1-based column in UTF-16 code units, as JavaScript reports columns; 0 when it has no position.
    export column: u32
    name: [LumaDiagNameBytes]u8
    name_len: u32
}

/// The diagnostic of a `LumaError` that says nothing about the source.
export const LumaNoDiagnostic: LumaDiagnostic = LumaDiagnostic(
    message: "",
    line: 0,
    column: 0,
    name: [0; LumaDiagNameBytes],
    name_len: 0,
)

/// The source name as a source run shows it: the name the compile was given, or `<script>` when that is empty or
/// holds a control character or line break (`prism.DisplaySourceName`); whole, or its longest prefix of whole
/// characters within `LumaDiagNameBytes`. Empty for a diagnostic with no source.
export LumaDiagnostic.ModuleName(&self): str from self {
    return str.From(self.name[0..int(self.name_len)]) else { "" }
}

// A diagnostic, with no message yet, for the source named `name` at byte `pos` of `bytes` (the bytes Prism parsed),
// or at no position when `pos` is none. The caller sets `message` from a static text.
LumaDiagnosticAt(name: str, bytes: []u8, pos: ?u32): LumaDiagnostic {
    var d := LumaNoDiagnostic
    raw := prism.DisplaySourceName(name).AsBytes()
    var n := if raw.Len() > LumaDiagNameBytes { LumaDiagNameBytes } else { raw.Len() }
    if n < raw.Len() {
        for n > 0 && (raw[n] & Utf8ContinuationMask) == Utf8ContinuationTag {
            n -= 1
        }
    }
    (mut d.name[0..n]).CopyFrom(raw[0..n])
    d.name_len = Trunc[u32](Cast[u64](n))
    if at := pos {
        lc := prism.SourcePosition(bytes, at)
        d.line = lc.line
        d.column = lc.col
    }
    return d
}

// The texts of the generator's failures (Prism's come from its error kinds).
const LumaTooLargeMessage: str = "Source text exceeds maximum length"
const LumaGenTooDeepMessage: str = "Maximum call stack size exceeded"
const LumaGenIsolatedMessage: str = "Function breaks import isolation"
const LumaGenInternalMessage: str = "Internal compiler error"
const LumaGenFailedMessage: str = "Bytecode generation failed"

// The `LumaError` for a source named `name` too large to parse.
LumaTooLarge(name: str): LumaError {
    var d := LumaDiagnosticAt(name, &LumaEmptyBytesArr, none)
    d.message = LumaTooLargeMessage
    return LumaError(kind: LumaErrorKind.ParseFailed, diag: d)
}

// The `LumaError` for Prism's failure `err` on the source named `name`, whose parsed bytes are `bytes`.
LumaParseFailure(name: str, bytes: []u8, err: prism.ParseResultError): LumaError {
    var pos: ?u32 = none
    var message := ""
    match err {
        OutOfMemory {
            return LumaError.Of(LumaErrorKind.OutOfMemory)
        }
        prism.LexError(kind, pos: p) {
            pos = some(p)
            message = kind.Message()
        }
        prism.ParseError(kind, pos: p, phase: _) {
            pos = some(p)
            message = kind.Message()
        }
    }
    var d := LumaDiagnosticAt(name, bytes, pos)
    d.message = message
    return LumaError(kind: LumaErrorKind.ParseFailed, diag: d)
}

// The `LumaError` for the generator's failure `err` on the source named `name`, whose parsed bytes are `bytes`.
LumaGenFailure(name: str, bytes: []u8, err: lumen.GenError): LumaError {
    var pos: ?u32 = none
    var message := LumaGenFailedMessage
    match err {
        OutOfMemory {
            return LumaError.Of(LumaErrorKind.OutOfMemory)
        }
        lumen.GenStackOverflow(pos: p) {
            pos = some(p)
            message = LumaGenTooDeepMessage
        }
        lumen.IsolatedRejected(pos: p) {
            pos = some(p)
            message = LumaGenIsolatedMessage
        }
        lumen.GenInternal(pos: p) {
            pos = some(p)
            message = LumaGenInternalMessage
        }
        _ {}
    }
    var d := LumaDiagnosticAt(name, bytes, pos)
    d.message = message
    return LumaError(kind: LumaErrorKind.CompileFailed, diag: d)
}
