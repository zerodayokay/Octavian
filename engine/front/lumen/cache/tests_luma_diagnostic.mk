// Why: A failed compile's `LumaError` is all an embedder has to tell its user where the source is wrong.
// What: Tests that `ParseFailed` carries the source name, line, column and message, and other errors carry none.
// How: Compiles a lexical error, an early error and a valid module, and verifies a truncated envelope.

import prism
import prism.ts

const DiagLexSrc: str = "let a = 1;\n  let s = 'abc\n"
const DiagLexLine: u32 = 2
const DiagLexColumn: u32 = 11
const DiagEarlySrc: str = "let x = 1;\nlet x = 2;\n"
const DiagEarlyLine: u32 = 2
const DiagEarlyColumn: u32 = 5

test "ParseFailed carries Prism's diagnostic; other errors carry none" (sys: &System) {
    a := sys.arena
    jsx := ts.JsxOptions.Default()
    var lex := LumaNoDiagnostic
    _ = CompileToLumaWithBuild(a, "lex.js", DiagLexSrc, false, jsx, &BuildA, 0) else err {
        Assert(err.kind == LumaErrorKind.ParseFailed)
        lex = err.diag
        &LumaEmptyBytesArr
    }
    Assert(lex.ModuleName() == "lex.js")
    Assert(lex.line == DiagLexLine && lex.column == DiagLexColumn)
    Assert(lex.message == "Unterminated string literal")

    var early := LumaNoDiagnostic
    _ = CompileToLumaWithBuild(a, "early.js", DiagEarlySrc, false, jsx, &BuildA, 0) else err {
        Assert(err.kind == LumaErrorKind.ParseFailed)
        early = err.diag
        &LumaEmptyBytesArr
    }
    Assert(early.line == DiagEarlyLine && early.column == DiagEarlyColumn)
    Assert(early.message == "Identifier has already been declared")

    ok := CompileToLumaWithBuild(a, "ok.js", "let y = 1;", false, jsx, &BuildA, 0).Must()
    hdr := VerifyLumaWithBuild(ok, some(&BuildA)).Must()

    var none_diag := false
    _ = VerifyLumaWithBuild(ok[0..1], some(&BuildA)) else err {
        none_diag = err.kind == LumaErrorKind.Truncated && err.diag.line == 0 && err.diag.ModuleName().Len() == 0
        hdr
    }
    Assert(none_diag)
}

test "A diagnostic names its source as a source run does" (sys: &System) {
    a := sys.arena
    jsx := ts.JsxOptions.Default()
    // Empty, C0 control, DEL and U+2028: a source run shows `<script>`; a plain name is kept.
    names: [5]str = ["", "a\nb.js", "a\u{1B}b.js", "a\u{7F}b.js", "a\u{2028}b.js"]
    for name in names {
        var d := LumaNoDiagnostic
        _ = CompileToLumaWithBuild(a, name, DiagEarlySrc, false, jsx, &BuildA, 0) else err {
            d = err.diag
            &LumaEmptyBytesArr
        }
        Assert(d.ModuleName() == prism.ScriptDisplayName && d.line == DiagEarlyLine)
    }
    var plain := LumaNoDiagnostic
    _ = CompileToLumaWithBuild(a, "src/app.js", DiagEarlySrc, false, jsx, &BuildA, 0) else err {
        plain = err.diag
        &LumaEmptyBytesArr
    }
    Assert(plain.ModuleName() == "src/app.js")
}
