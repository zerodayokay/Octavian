// Why: Provides the public entry points and core error/goal types for parsing JavaScript, TypeScript, and JSX sources in `oct_front.prism`.
// What: `Layer`, `SourceKind`, `ParseGoal`, `SourceTooLarge`, `SourceCreateError`, `LexErrorKind`, `LexError`, `LexResultError`, `ParseScript`, and `ParseModule`.
// How: Constructs a `Source` from input text and delegates to `ParseSource`, mapping 4 GiB length overflows and lexer errors cleanly without panicking.

import oct_base.num
import oct_base.unicode
import oct_object.string
import prism.regexp
import prism.ts

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + num.Layer() + string.Layer() + regexp.Layer() + ts.Layer() + unicode.Layer()
}

/// Source text kind controlling JavaScript, Module, TypeScript, and JSX parsing rules.
export enum SourceKind {
    /// Classic ECMAScript Script.
    Script
    /// ECMAScript Module.
    Module
    /// TypeScript Script.
    TypeScript
    /// TypeScript Module.
    TypeScriptModule
    /// TypeScript + JSX Script.
    Tsx
    /// TypeScript + JSX Module.
    TsxModule
}

/// Returns true iff `kind` represents an ECMAScript or TypeScript module.
export SourceKind.IsModule(self): bool {
    return match self {
        .Module | .TypeScriptModule | .TsxModule { true }
        .Script | .TypeScript | .Tsx { false }
    }
}

/// Returns true iff `kind` is TypeScript (`.ts`, `.mts`, `.cts`, `.tsx`): types are parsed and erased.
export SourceKind.IsTypeScript(self): bool {
    return match self {
        .TypeScript | .TypeScriptModule | .Tsx | .TsxModule { true }
        .Script | .Module { false }
    }
}

/// Top-level compilation goal passed to Prism.
export enum ParseGoal {
    /// Top-level Script.
    ScriptGoal
    /// Top-level ES Module.
    ModuleGoal
    /// Direct or indirect `eval` body.
    EvalGoal
    /// `Function` / `GeneratorFunction` / `AsyncFunction` dynamic body.
    FunctionGoal
}

/// Error raised when a source exceeds the 4 GiB position limit.
export error SourceTooLarge

/// Combined error set for constructing a `Source` record.
export type SourceCreateError = OutOfMemory | SourceTooLarge

/// Specific lexical error kind reported by the Prism lexer.
export enum LexErrorKind {
    /// Unexpected source byte or code point outside any valid token.
    UnexpectedChar
    /// Unterminated `/* ... */` block comment.
    UnterminatedComment
    /// Unterminated single- or double-quoted string literal (including unescaped LF/CR).
    UnterminatedString
    /// Unterminated template literal chunk.
    UnterminatedTemplate
    /// Unterminated `/.../` regular-expression literal.
    UnterminatedRegExp
    /// Malformed numeric literal or misplaced `_` numeric separator.
    MalformedNumber
    /// Numeric literal immediately followed by an IdentifierStart or DecimalDigit.
    NumberFollowedByIdent
    /// Legacy octal numeric literal (`077`) or non-octal decimal (`08`) in strict mode.
    LegacyOctalInStrict
    /// Legacy octal string escape (`\01`..`\377`) or `\8`/`\9` in strict mode.
    LegacyOctalEscapeInStrict
    /// Malformed `\xHH`, `\uHHHH`, or `\u{H+}` escape in string or identifier.
    InvalidEscape
    /// Invalid or non-identifier Unicode escape in identifier or private identifier.
    InvalidUnicodeIdent
    /// Private identifier `#` not followed by a valid `IdentifierStart`.
    InvalidPrivateIdent
    /// Invalid RegExp literal flags (`dgimsuvy` rules or `\u` escape in flags).
    InvalidRegExpFlags
    /// Malformed RegExp literal pattern reported by `prism.regexp`.
    InvalidRegExpPattern
    /// Invalid escape sequence inside an untagged template literal.
    InvalidTemplateEscape
}

/// Human-readable lexical diagnostics shared by scripts and modules.
export LexErrorKind.Message(self): str {
    return match self {
        .UnexpectedChar { "Unexpected character" }
        .UnterminatedComment { "Unterminated block comment" }
        .UnterminatedString { "Unterminated string literal" }
        .UnterminatedTemplate { "Unterminated template literal" }
        .UnterminatedRegExp { "Unterminated regular expression" }
        .MalformedNumber { "Invalid numeric literal" }
        .NumberFollowedByIdent { "Identifier immediately after numeric literal" }
        .LegacyOctalInStrict { "Octal literal in strict mode" }
        .LegacyOctalEscapeInStrict { "Octal escape in strict mode" }
        .InvalidEscape { "Invalid escape sequence" }
        .InvalidUnicodeIdent { "Invalid Unicode escape in identifier" }
        .InvalidPrivateIdent { "Invalid private identifier" }
        .InvalidRegExpFlags { "Invalid regular expression flags" }
        .InvalidRegExpPattern { "Invalid regular expression pattern" }
        .InvalidTemplateEscape { "Invalid escape sequence in template literal" }
    }
}

/// Error returned when the lexer encounters invalid lexical syntax at byte offset `pos`.
export error LexError(kind: LexErrorKind, pos: u32)

/// Combined error set for lexer operations that may allocate in an arena.
export type LexResultError = OutOfMemory | LexError

/// Convenience helper parsing an ECMAScript Script from `text` with `opts`.
export ParseScript(a: &Arena, name: str into a, text: str, opts: ParseOptions): (OutOfMemory | SourceTooLarge | LexError | ParseError)!ParseUnit from a {
    src := try Source.FromStr(a, name, text, SourceKind.Script, ParseGoal.ScriptGoal)
    return try ParseSource(a, src, opts)
}

/// Convenience helper parsing an ECMAScript Module from `text` with `opts`.
export ParseModule(a: &Arena, name: str into a, text: str, opts: ParseOptions): (OutOfMemory | SourceTooLarge | LexError | ParseError)!ParseUnit from a {
    src := try Source.FromStr(a, name, text, SourceKind.Module, ParseGoal.ModuleGoal)
    return try ParseSource(a, src, opts)
}
