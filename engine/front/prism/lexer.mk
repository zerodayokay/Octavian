// Why: Defines the Prism lexer state machine, lexical goals, and zero-allocation rewind checkpoints.
// What: `LexGoal`, `LexerCheckpoint`, `Lexer`, `Lexer.New`, `Lexer.NewBytes`, `Lexer.Save`, `Lexer.Restore`, `Lexer.FinishLineTable`, and `Lexer.SnapshotLineTable`.
// How: Scans UTF-8/WTF-8 source bytes without buffering tokens, switches SIMD vs scalar scanners dynamically, and records line starts incrementally into `LineTableBuilder`.

/// Lexical goal passed to `Lexer.NextToken` (ECMA-262 12).
export enum LexGoal {
    /// `/` is division (`/`, `/=`) or comment; `}` is `RBrace`.
    Div
    /// `/` (not `//` or `/*`) starts a regular expression literal; `}` is `RBrace`.
    RegExp
    /// `}` resumes a template literal (`TemplateMiddle` or `TemplateTail`).
    TemplateTail
    /// `/` starts a regular expression literal AND `}` resumes a template literal.
    RegExpOrTemplateTail
    /// At byte offset 0 allows `#!` HashbangComment; `/` starts a regular expression literal.
    HashbangOrRegExp
}

/// Saved lexer position for parser speculation / rewind.
export struct LexerCheckpoint {
    pos: int
    line_count: int
    last_line_ascii: bool
    hashbang_checked: bool
}

/// Pull-based ECMAScript lexer combining the SIMD vector layer (`simd_scan.mk`)
/// and scalar token state machine (ECMA-262 12, Annex B.1).
export view struct Lexer {
    a: &Arena
    src: []u8
    pos: int
    is_module: bool
    strict: bool
    ts: bool
    hashbang_checked: bool
    line_builder: LineTableBuilder
    scan_fn: ScanNextFn
}

/// Creates a new `Lexer` over `source` in arena `a`, selecting the SIMD scanner via `simd.Dispatch`.
export Lexer.New(a: &Arena, source: &Source, strict: bool): OutOfMemory!Lexer from a, source {
    lb := try LineTableBuilder.New(a)
    return Lexer(
        a: a,
        src: source.bytes,
        pos: 0,
        is_module: source.kind.IsModule(),
        strict: strict || source.kind.IsModule(),
        ts: source.kind.IsTypeScript(),
        hashbang_checked: false,
        line_builder: lb,
        scan_fn: SelectScanner(),
    )
}

/// Creates a new `Lexer` over raw WTF-8 bytes `bytes` in arena `a`.
export Lexer.NewBytes(a: &Arena, bytes: []u8, is_module: bool, strict: bool): OutOfMemory!Lexer from a, bytes {
    lb := try LineTableBuilder.New(a)
    return Lexer(
        a: a,
        src: bytes,
        pos: 0,
        is_module: is_module,
        strict: strict || is_module,
        ts: false,
        hashbang_checked: false,
        line_builder: lb,
        scan_fn: SelectScanner(),
    )
}

/// Updates strict-mode flag (e.g. upon encountering `"use strict"` in a directive prologue).
export Lexer.SetStrict(mut self, strict: bool) {
    self.strict = strict
}

/// Enables or disables TypeScript lexical mode (e.g. `@` decorator punctuator).
export Lexer.SetTs(mut self, ts: bool) {
    self.ts = ts
}

/// Returns current byte offset in `self.src`.
export Lexer.Offset(&self): u32 {
    return Trunc[u32](self.pos)
}

/// Saves a lightweight rewind checkpoint for speculative parsing.
export Lexer.Save(&self): LexerCheckpoint {
    lc := self.line_builder.entries.Len()
    last_ascii := if lc > 0 { self.line_builder.entries.Items()[lc - 1].is_ascii } else { true }
    return LexerCheckpoint(
        pos: self.pos,
        line_count: lc,
        last_line_ascii: last_ascii,
        hashbang_checked: self.hashbang_checked,
    )
}

/// Restores the lexer to a previously saved `LexerCheckpoint`.
export Lexer.Restore(mut self, cp: LexerCheckpoint) {
    self.pos = cp.pos
    self.hashbang_checked = cp.hashbang_checked
    if cp.line_count > 0 && cp.line_count <= self.line_builder.entries.Len() {
        self.line_builder.entries.Truncate(cp.line_count)
        self.line_builder.entries.ItemsMut()[cp.line_count - 1].is_ascii = cp.last_line_ascii
    }
}

/// Returns a snapshot of the `LineTable` built so far, allocated in `self.a`.
export Lexer.FinishLineTable(&self): OutOfMemory!LineTable from self.a {
    return try self.line_builder.Finish(self.a)
}

/// Returns a snapshot of the current `LineTable` in arena `a`.
export Lexer.SnapshotLineTable(&self, a: &Arena): OutOfMemory!LineTable from a {
    return try self.line_builder.Finish(a)
}
