// regression: a LUMA compile that fails on its source says where and why, so an embedder can print
// `file:line:col: message` as a source run does. `LumaError` used to carry only its kind, `ParseFailed` or
// `CompileFailed`, and Velox could only say that a module did not parse. A syntax error and a schema type error now
// each report the source name, line, UTF-16 column and Prism's message, the same position and message a source run's
// SyntaxError gives; a type error inside an imported declaration stands at the root module's reference to it. Errors
// about an envelope carry no diagnostic, and `err.kind` reads as before.

import oct_heap.word
import std.simd

// The emoji takes two UTF-16 code units, so the column of the `;` after `+` is 32, not 31.
const I40SyntaxSrc: str = "export const ok = 1;\nconst e = \"\u{1F600}\"; const bad = 1 +;\n"
const I40SyntaxName: str = "/app/bad.ts"
const I40SyntaxLine: u32 = 2
const I40SyntaxColumn: u32 = 32
const I40SyntaxMessage: str = "Unexpected token"

const I40TypeName: str = "/app/route.ts"
const I40TypeSrc: str = "function schema(d) { return d; }\nexport const s = schema<Missing>();\n"
const I40TypeLine: u32 = 2
const I40TypeColumn: u32 = 25
const I40TypeMessage: str = "Unresolved TypeScript type in Velox schema lowering"

const I40ImportedSrc: str = "import type { T } from \"./t.ts\";\nfunction schema(d) { return d; }\n\nexport const s = schema<T>();\n"
const I40ImportedLine: u32 = 4
const I40ImportedColumn: u32 = 25
const I40TypesSrc: str = "export interface T {\n  a: string;\n  b: Nope;\n}\n"

// Longer than `LumaDiagNameBytes`, with a two-byte character across the cut.
const I40LongNamePad: int = 255
const I40LongNameKept: int = 255

// The diagnostic of a `ParseFailed` error, or one with line 0 for any other kind.
I40ParseDiag(err: LumaError): LumaDiagnostic {
    if err.kind == LumaErrorKind.ParseFailed {
        return err.diag
    }
    return LumaNoDiagnostic
}

// What compiling `src` as module `name` (against `index` when given) reported, or a diagnostic with line 0 if it
// compiled.
I40Diag(a: &Arena, name: str, src: str, index: ?&TypeSummaryIndex): LumaDiagnostic {
    if idx := index {
        _ = CompileToLumaWithTypeIndex(a, name, src, true, JsxOptions.Default(), idx) else err {
            return I40ParseDiag(err)
        }
        return LumaNoDiagnostic
    }
    _ = CompileToLuma(a, name, src, true, JsxOptions.Default()) else err {
        return I40ParseDiag(err)
    }
    return LumaNoDiagnostic
}

// Whether a truncated envelope fails with no diagnostic.
I40EnvelopeHasNoDiag(): bool {
    garbage: [4]u8 = [1, 2, 3, 4]
    _ = VerifyLuma(&garbage) else err {
        return err.kind == LumaErrorKind.Truncated && err.diag.line == 0 && err.diag.message.Len() == 0
    }
    return false
}

test "a syntax error in a LUMA compile reports its file, line, column and message" (sys: &System) {
    d := I40Diag(sys.arena, I40SyntaxName, I40SyntaxSrc, none)
    Assert(d.ModuleName() == I40SyntaxName)
    Assert(d.line == I40SyntaxLine && d.column == I40SyntaxColumn)
    Assert(d.message == I40SyntaxMessage)
}

test "a schema type error in a LUMA compile reports where the module names the type" (sys: &System) {
    a := sys.arena
    var idx := TypeSummaryIndex.New(a)
    idx.AddSource("/app/t.ts", I40TypesSrc, false).Must()
    d := I40Diag(a, I40TypeName, I40TypeSrc, some(&idx))
    Assert(d.ModuleName() == I40TypeName)
    Assert(d.line == I40TypeLine && d.column == I40TypeColumn)
    Assert(d.message == I40TypeMessage)

    // `Nope` is in `/app/t.ts`; the error stands at this module's `T`.
    di := I40Diag(a, I40TypeName, I40ImportedSrc, some(&idx))
    Assert(di.line == I40ImportedLine && di.column == I40ImportedColumn)
    Assert(di.message == I40TypeMessage)
}

test "envelope errors carry no diagnostic and a long source name is cut at a character boundary" (sys: &System) {
    a := sys.arena
    Assert(I40EnvelopeHasNoDiag())

    var name := List[u8].New(a)
    for _ in 0..I40LongNamePad {
        name.Extend("a".AsBytes()).Must()
    }
    // U+00E9 is two bytes, the second past the kept prefix.
    name.Extend("\u{E9}.ts".AsBytes()).Must()
    long := str.From(name.Items()).Must()
    d := I40Diag(a, long, I40SyntaxSrc, none)
    Assert(d.ModuleName().Len() == I40LongNameKept)
    Assert(simd.Equal(d.ModuleName().AsBytes(), long.AsBytes()[0..I40LongNameKept]))
    Assert(d.line == I40SyntaxLine && d.column == I40SyntaxColumn)
}

// Runs the syntax error as a module in the agent and checks its SyntaxError names the LUMA diagnostic's position.
I40SourceRunBody(w: mut Inside, p: mut &Probe) {
    var sc := w.a.Sub() else {
        p.That(false)
        return
    }
    defer sc.Free()
    d := I40Diag(&sc, I40SyntaxName, I40SyntaxSrc, none)
    var threw := false
    _ = w.EvalModule(I40SyntaxName, I40SyntaxSrc, 0) else {
        threw = true
        word.Undefined
    }
    p.That(threw)
    report := w.TakeExceptionReport(&sc) else {
        p.That(false)
        return
    }
    want := sc.Fmt("{m} ({n}:{l}:{c})", (m: d.message, n: d.ModuleName(), l: d.line, c: d.column)) else {
        p.That(false)
        return
    }
    p.That(d.line != 0 && report.Find(want).IsSome())
}

test "a LUMA compile's diagnostic matches the SyntaxError of a source run" (sys: &System) {
    Assert(RunInside(sys, I40SourceRunBody))
}
