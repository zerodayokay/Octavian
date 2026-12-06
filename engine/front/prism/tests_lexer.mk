// Why: Tests ECMAScript lexical scanning, token layout, keyword classification, numeric/string/template/RegExp cooking, line tables, and lexical early errors.
// What: `LexAll`, `CheckLexError`, and lexer/line-table unit tests.
// How: Exercises `Lexer.NextToken`, `RescanTemplateTail`, `NumericValue`, and `LineTable` across ASCII, Unicode, surrogate, and Annex B inputs.

import oct_base.num
import prism.regexp
import std.math

// Helper: lexes all tokens from `text` under `goal` in script/module mode.
LexAll(a: &Arena, text: str, is_module: bool, strict: bool, goal: LexGoal): LexResultError![]Token from a {
    kind := if is_module { SourceKind.Module } else { SourceKind.Script }
    src := Source.FromStr(a, "test.js", text, kind, if is_module { ParseGoal.ModuleGoal } else { ParseGoal.ScriptGoal }) else {
        fail LexError(kind: LexErrorKind.UnexpectedChar, pos: 0)
    }
    var lex := try Lexer.New(a, &src, strict)
    var toks := List[Token].New(a)
    for {
        t := try lex.NextToken(goal)
        try toks.Push(t)
        if t.kind == TokenKind.Eof {
            break
        }
    }
    return toks.Done()[..]
}

CheckLexError(a: &Arena, text: str, is_module: bool, strict: bool, goal: LexGoal, want: LexErrorKind): bool {
    _ = LexAll(a, text, is_module, strict, goal) else e {
        match e {
            LexError(kind: k, pos: _) {
                return k == want
            }
            _ {
                return false
            }
        }
    }
    return false
}

test "token size is 16 bytes target" {
    Assert(SizeOf[Token]() == 16)
}

test "lexer punctuators including optional chaining ?.3 vs ?.a" (sys: &System) {
    a := sys.arena
    text := "{ } ( ) [ ] . ... ; , < > <= >= == != === !== + - * % ** ++ -- << >> >>> & | ^ ! ~ && || ?? ? ?. : = += -= *= %= **= <<= >>= >>>= &= |= ^= &&= ||= ??= => / /="
    toks := try LexAll(a, text, false, false, LexGoal.Div)
    want: [56]TokenKind = [
        TokenKind.LBrace, TokenKind.RBrace, TokenKind.LParen, TokenKind.RParen,
        TokenKind.LBracket, TokenKind.RBracket, TokenKind.Dot, TokenKind.DotDotDot,
        TokenKind.Semicolon, TokenKind.Comma, TokenKind.Lt, TokenKind.Gt,
        TokenKind.LtEq, TokenKind.GtEq, TokenKind.EqEq, TokenKind.BangEq,
        TokenKind.EqEqEq, TokenKind.BangEqEq, TokenKind.Plus, TokenKind.Minus,
        TokenKind.Star, TokenKind.Percent, TokenKind.StarStar, TokenKind.PlusPlus,
        TokenKind.MinusMinus, TokenKind.LtLt, TokenKind.GtGt, TokenKind.GtGtGt,
        TokenKind.Amp, TokenKind.Pipe, TokenKind.Caret, TokenKind.Bang,
        TokenKind.Tilde, TokenKind.AmpAmp, TokenKind.PipePipe, TokenKind.QuestionQuestion,
        TokenKind.Question, TokenKind.QuestionDot, TokenKind.Colon, TokenKind.Eq,
        TokenKind.PlusEq, TokenKind.MinusEq, TokenKind.StarEq, TokenKind.PercentEq,
        TokenKind.StarStarEq, TokenKind.LtLtEq, TokenKind.GtGtEq, TokenKind.GtGtGtEq,
        TokenKind.AmpEq, TokenKind.PipeEq, TokenKind.CaretEq, TokenKind.AmpAmpEq,
        TokenKind.PipePipeEq, TokenKind.QuestionQuestionEq, TokenKind.Arrow,
        TokenKind.Slash,
    ]
    Assert(toks.Len() == 58) // 56 + SlashEq + Eof
    for i in 0..56 {
        Assert(toks[i].kind == want[i])
    }
    Assert(toks[56].kind == TokenKind.SlashEq)
    Assert(toks[57].kind == TokenKind.Eof)

    // ECMA-262 12.8: `a?.3:1` lexes as `a`, `?`, `.3`, `:`, `1` (not `?.`)
    opt := try LexAll(a, "a?.3:1; a?.b", false, false, LexGoal.Div)
    Assert(opt[0].kind == TokenKind.Ident)
    Assert(opt[1].kind == TokenKind.Question)
    Assert(opt[2].kind == TokenKind.Number)
    Assert(opt[3].kind == TokenKind.Colon)
    Assert(opt[4].kind == TokenKind.Number)
    Assert(opt[5].kind == TokenKind.Semicolon)
    Assert(opt[6].kind == TokenKind.Ident)
    Assert(opt[7].kind == TokenKind.QuestionDot)
    Assert(opt[8].kind == TokenKind.Ident)
}

test "lexer keywords, strict reserved words, contextual words, Unicode identifiers, and escaped keywords" (sys: &System) {
    a := sys.arena
    kw_text := "await break case catch class const continue debugger default delete do else enum export extends false finally for function if import in instanceof new null return super switch this throw true try typeof var void while with yield"
    toks := try LexAll(a, kw_text, false, false, LexGoal.Div)
    Assert(toks.Len() == 39) // 38 keywords + Eof
    Assert(toks[0].kind == TokenKind.KwAwait)
    Assert(toks[1].kind == TokenKind.KwBreak)
    Assert(toks[19].kind == TokenKind.KwIf)
    Assert(toks[37].kind == TokenKind.KwYield)

    // Strict-mode and contextual classification helpers
    Assert(IsStrictReservedWord("implements"))
    Assert(IsStrictReservedWord("let"))
    Assert(IsStrictReservedWord("static"))
    Assert(!IsStrictReservedWord("async"))
    Assert(IsReservedWord("let", true, false, false, false))
    Assert(!IsReservedWord("let", false, false, false, false))
    Assert(IsReservedWord("await", false, true, false, false))
    Assert(IsReservedWord("await", false, false, true, false))
    Assert(!IsReservedWord("await", true, false, false, false))

    // Unicode ID_Start / ID_Continue (including ZWNJ U+200C, ZWJ U+200D, \uXXXX, \u{...}) and private ident
    id_src := "\u{03C0} a\u{200C}\u{200D}b foo\\u0062ar \\u{10000} #priv\\u005Fx bre\\u0061k"
    src := try Source.FromStr(a, "ids.js", id_src, SourceKind.Script, ParseGoal.ScriptGoal)
    var lex := try Lexer.New(a, &src, false)

    t0 := try lex.NextToken(LexGoal.Div)
    Assert(t0.kind == TokenKind.Ident && !t0.HasEscape())
    Assert((try CookIdentifier(a, src.bytes, t0)) == "\u{03C0}")

    t1 := try lex.NextToken(LexGoal.Div)
    Assert(t1.kind == TokenKind.Ident)
    Assert((try CookIdentifier(a, src.bytes, t1)) == "a\u{200C}\u{200D}b")

    t2 := try lex.NextToken(LexGoal.Div)
    Assert(t2.kind == TokenKind.Ident && t2.HasEscape())
    Assert((try CookIdentifier(a, src.bytes, t2)) == "foobar")

    t3 := try lex.NextToken(LexGoal.Div)
    Assert(t3.kind == TokenKind.Ident && t3.HasEscape())
    Assert((try CookIdentifier(a, src.bytes, t3)) == "\u{10000}")

    t4 := try lex.NextToken(LexGoal.Div)
    Assert(t4.kind == TokenKind.PrivateIdent && t4.HasEscape())
    Assert((try CookIdentifier(a, src.bytes, t4)) == "priv_x")

    t5 := try lex.NextToken(LexGoal.Div)
    Assert(t5.kind == TokenKind.Ident && t5.HasEscape())
    esc_kw := try CheckEscapedKeyword(a, src.bytes, t5)
    Assert(esc_kw.is_keyword && esc_kw.kw_class == KeywordClass.ReservedKeyword)
}

test "lexer numeric literals, separators, BigInt, Annex B.1.1, and NumericLiteralValue (L-314)" (sys: &System) {
    a := sys.arena
    num_src := "0 42 1_000_000 3.14_15 1. .5 2.5e-2 0xFF_FF 0o7_7 0b1010_0101 0n 1_000n 0xff_ffn 077 08 08.5 08e1 123..toString"
    src := try Source.FromStr(a, "num.js", num_src, SourceKind.Script, ParseGoal.ScriptGoal)
    var lex := try Lexer.New(a, &src, false)

    t0 := try lex.NextToken(LexGoal.Div) // 0
    Assert(t0.kind == TokenKind.Number && NumericValue(src.bytes, t0) == 0.0)
    t1 := try lex.NextToken(LexGoal.Div) // 42
    Assert(t1.kind == TokenKind.Number && NumericValue(src.bytes, t1) == 42.0)
    t2 := try lex.NextToken(LexGoal.Div) // 1_000_000
    Assert(t2.kind == TokenKind.Number && t2.HasSeparator() && NumericValue(src.bytes, t2) == 1000000.0)
    t3 := try lex.NextToken(LexGoal.Div) // 3.14_15
    Assert(t3.kind == TokenKind.Number && t3.HasSeparator() && math.Abs(NumericValue(src.bytes, t3) - 3.1415) < 1e-12)
    t4 := try lex.NextToken(LexGoal.Div) // 1.
    Assert(t4.kind == TokenKind.Number && NumericValue(src.bytes, t4) == 1.0)
    t5 := try lex.NextToken(LexGoal.Div) // .5
    Assert(t5.kind == TokenKind.Number && NumericValue(src.bytes, t5) == 0.5)
    t6 := try lex.NextToken(LexGoal.Div) // 2.5e-2
    Assert(t6.kind == TokenKind.Number && math.Abs(NumericValue(src.bytes, t6) - 0.025) < 1e-12)
    t7 := try lex.NextToken(LexGoal.Div) // 0xFF_FF
    Assert(t7.kind == TokenKind.Number && NumericValue(src.bytes, t7) == 65535.0)
    t8 := try lex.NextToken(LexGoal.Div) // 0o7_7
    Assert(t8.kind == TokenKind.Number && NumericValue(src.bytes, t8) == 63.0)
    t9 := try lex.NextToken(LexGoal.Div) // 0b1010_0101
    Assert(t9.kind == TokenKind.Number && NumericValue(src.bytes, t9) == 165.0)

    t10 := try lex.NextToken(LexGoal.Div) // 0n
    Assert(t10.kind == TokenKind.BigInt)
    Assert((str.From(BigIntRawSpan(src.bytes, t10)).Must()) == "0")
    t11 := try lex.NextToken(LexGoal.Div) // 1_000n
    Assert(t11.kind == TokenKind.BigInt && t11.HasSeparator())
    Assert((str.From(BigIntRawSpan(src.bytes, t11)).Must()) == "1_000")
    t12 := try lex.NextToken(LexGoal.Div) // 0xff_ffn
    Assert(t12.kind == TokenKind.BigInt && t12.HasSeparator())

    // Annex B.1.1 in sloppy mode
    t13 := try lex.NextToken(LexGoal.Div) // 077
    Assert(t13.kind == TokenKind.Number && t13.HasLegacyOctalLiteral() && !t13.IsNonOctalDecimal())
    Assert(NumericValue(src.bytes, t13) == 63.0)
    t14 := try lex.NextToken(LexGoal.Div) // 08
    Assert(t14.kind == TokenKind.Number && t14.HasLegacyOctalLiteral() && t14.IsNonOctalDecimal())
    Assert(NumericValue(src.bytes, t14) == 8.0)
    t15 := try lex.NextToken(LexGoal.Div) // 08.5
    Assert(t15.kind == TokenKind.Number && t15.HasLegacyOctalLiteral() && t15.IsNonOctalDecimal())
    Assert(NumericValue(src.bytes, t15) == 8.5)
    t15e := try lex.NextToken(LexGoal.Div) // 08e1: a DecimalIntegerLiteral takes an exponent (12.9.3)
    Assert(t15e.kind == TokenKind.Number && t15e.IsNonOctalDecimal() && NumericValue(src.bytes, t15e) == 80.0)

    // 123..toString -> Number(123.), Dot, Ident(toString)
    t16 := try lex.NextToken(LexGoal.Div)
    Assert(t16.kind == TokenKind.Number && NumericValue(src.bytes, t16) == 123.0)
    t17 := try lex.NextToken(LexGoal.Div)
    Assert(t17.kind == TokenKind.Dot)
    t18 := try lex.NextToken(LexGoal.Div)
    Assert(t18.kind == TokenKind.Ident)
    _ = num.Layer()
}

test "lexer strings, escapes, Annex B.1.2, surrogates, and line continuations" (sys: &System) {
    a := sys.arena
    s := "'abc' \"a\\nb\\x41\\u0042\\u{1F600}\\uD83D\\uDE00\" \"a\\\nb\u{2028}c\" '\\0\\07\\377\\8\\9\\uD800'"
    src := try Source.FromStr(a, "str.js", s, SourceKind.Script, ParseGoal.ScriptGoal)
    var lex := try Lexer.New(a, &src, false)

    t0 := try lex.NextToken(LexGoal.Div)
    Assert(t0.kind == TokenKind.String && !t0.HasEscape())
    Assert((str.From(try CookString(a, src.bytes, t0)).Must()) == "abc")

    t1 := try lex.NextToken(LexGoal.Div)
    Assert(t1.kind == TokenKind.String && t1.HasEscape() && !t1.HasLegacyOctalEscape())
    c1 := try CookString(a, src.bytes, t1)
    Assert((str.From(c1).Must()) == "a\nbAB\u{1F600}\u{1F600}")

    t2 := try lex.NextToken(LexGoal.Div)
    c2 := try CookString(a, src.bytes, t2)
    Assert((str.From(c2).Must()) == "ab\u{2028}c")

    t3 := try lex.NextToken(LexGoal.Div)
    Assert(t3.HasLegacyOctalEscape())
    c3 := try CookString(a, src.bytes, t3)
    // \0 (0x00), \07 (0x07), \377 (0xFF -> C3 BF in UTF-8), \8 ('8'), \9 ('9'), \uD800 (ED A0 80 in WTF-8)
    Assert(c3.Len() == 9)
    Assert(c3[0] == 0x00 && c3[1] == 0x07 && c3[2] == 0xC3 && c3[3] == 0xBF && c3[4] == 0x38 && c3[5] == 0x39)
    Assert(c3[6] == 0xED && c3[7] == 0xA0 && c3[8] == 0x80)
}

test "lexer templates (no-sub, head, middle, tail, tagged invalid escape, CRLF normalization)" (sys: &System) {
    a := sys.arena
    tpl := "`plain\r\nline` `h ${ 1 } m ${ 2 } t` `bad\\unicode\\8\\01`"
    src := try Source.FromStr(a, "tpl.js", tpl, SourceKind.Script, ParseGoal.ScriptGoal)
    var lex := try Lexer.New(a, &src, false)

    t0 := try lex.NextToken(LexGoal.Div)
    Assert(t0.kind == TokenKind.TemplateNoSub && !t0.HasInvalidTemplateEscape())
    r0 := try RawTemplate(a, src.bytes, t0)
    c0 := (try CookTemplate(a, src.bytes, t0)).Must()
    Assert((str.From(r0).Must()) == "plain\nline")
    Assert((str.From(c0).Must()) == "plain\nline")

    t_head := try lex.NextToken(LexGoal.Div)
    Assert(t_head.kind == TokenKind.TemplateHead)
    t_n1 := try lex.NextToken(LexGoal.RegExp)
    Assert(t_n1.kind == TokenKind.Number)
    t_mid := try lex.NextToken(LexGoal.TemplateTail)
    Assert(t_mid.kind == TokenKind.TemplateMiddle)
    t_n2 := try lex.NextToken(LexGoal.RegExp)
    Assert(t_n2.kind == TokenKind.Number)
    t_tail := try lex.NextToken(LexGoal.RegExpOrTemplateTail)
    Assert(t_tail.kind == TokenKind.TemplateTail)

    // Invalid escape tolerated by lexer for tagged templates (`CookTemplate` returns none)
    t_bad := try lex.NextToken(LexGoal.Div)
    Assert(t_bad.kind == TokenKind.TemplateNoSub && t_bad.HasInvalidTemplateEscape())
    Assert((try CookTemplate(a, src.bytes, t_bad)).IsNone())
    rb := try RawTemplate(a, src.bytes, t_bad)
    Assert((str.From(rb).Must()) == "bad\\unicode\\8\\01")
}

test "lexer goals (Div, RegExp, HashbangOrRegExp), comments, Annex B.1.3 HTML comments, and checkpoint rewind" (sys: &System) {
    a := sys.arena
    // Hashbang + RegExp + Div + comments + HTML-like comments in script
    script := "#!/usr/bin/env octavian\n<!-- html open\n/a[\\/]b/gi / 2\n--> html close\nx /* multi\nline */ y"
    src := try Source.FromStr(a, "hb.js", script, SourceKind.Script, ParseGoal.ScriptGoal)
    var lex := try Lexer.New(a, &src, false)

    t0 := try lex.NextToken(LexGoal.HashbangOrRegExp)
    Assert(t0.kind == TokenKind.RegExp && t0.HasNewlineBefore())
    _ = try ValidateRegExpToken(a, src.bytes, t0)

    t1 := try lex.NextToken(LexGoal.Div)
    Assert(t1.kind == TokenKind.Slash)
    t2 := try lex.NextToken(LexGoal.RegExp)
    Assert(t2.kind == TokenKind.Number)

    // Save checkpoint before 'x'
    cp := lex.Save()
    t3 := try lex.NextToken(LexGoal.Div)
    Assert(t3.kind == TokenKind.Ident && t3.HasNewlineBefore())
    t4 := try lex.NextToken(LexGoal.Div)
    Assert(t4.kind == TokenKind.Ident && t4.HasNewlineBefore()) // newline inside /* ... */!

    // Restore checkpoint and verify exact replay
    lex.Restore(cp)
    t3_again := try lex.NextToken(LexGoal.Div)
    Assert(t3_again.start == t3.start && t3_again.kind == t3.kind)

    // In Module mode, `<!--` is NOT a comment (lexes as `<`, `!`, `--`)
    mod_toks := try LexAll(a, "a<!--b", true, true, LexGoal.Div)
    Assert(mod_toks[0].kind == TokenKind.Ident)
    Assert(mod_toks[1].kind == TokenKind.Lt)
    Assert(mod_toks[2].kind == TokenKind.Bang)
    Assert(mod_toks[3].kind == TokenKind.MinusMinus)
    Assert(mod_toks[4].kind == TokenKind.Ident)
}

test "lexer early errors of 03 1.4: planted failing sources" (sys: &System) {
    a := sys.arena

    // Malformed numeric literals & separators
    Assert(CheckLexError(a, "0_1", false, false, LexGoal.Div, LexErrorKind.MalformedNumber))
    Assert(CheckLexError(a, "1__2", false, false, LexGoal.Div, LexErrorKind.MalformedNumber))
    Assert(CheckLexError(a, "1_", false, false, LexGoal.Div, LexErrorKind.MalformedNumber))
    Assert(CheckLexError(a, "1._2", false, false, LexGoal.Div, LexErrorKind.MalformedNumber))
    Assert(CheckLexError(a, "1_.2", false, false, LexGoal.Div, LexErrorKind.MalformedNumber))
    Assert(CheckLexError(a, "1e_2", false, false, LexGoal.Div, LexErrorKind.MalformedNumber))
    Assert(CheckLexError(a, "1e", false, false, LexGoal.Div, LexErrorKind.MalformedNumber))
    Assert(CheckLexError(a, "0x", false, false, LexGoal.Div, LexErrorKind.MalformedNumber))
    Assert(CheckLexError(a, "0x_1", false, false, LexGoal.Div, LexErrorKind.MalformedNumber))
    Assert(CheckLexError(a, "0b2", false, false, LexGoal.Div, LexErrorKind.MalformedNumber))
    Assert(CheckLexError(a, "0o8", false, false, LexGoal.Div, LexErrorKind.MalformedNumber))
    Assert(CheckLexError(a, "1.5n", false, false, LexGoal.Div, LexErrorKind.MalformedNumber))
    Assert(CheckLexError(a, "07.5", false, false, LexGoal.Div, LexErrorKind.MalformedNumber))
    Assert(CheckLexError(a, "123abc", false, false, LexGoal.Div, LexErrorKind.NumberFollowedByIdent))
    Assert(CheckLexError(a, "123.toString", false, false, LexGoal.Div, LexErrorKind.NumberFollowedByIdent))
    Assert(CheckLexError(a, "123\\u0061", false, false, LexGoal.Div, LexErrorKind.NumberFollowedByIdent))

    // Strict mode legacy octal literals and escapes / \8 \9
    Assert(CheckLexError(a, "077", false, true, LexGoal.Div, LexErrorKind.LegacyOctalInStrict))
    Assert(CheckLexError(a, "08", false, true, LexGoal.Div, LexErrorKind.LegacyOctalInStrict))
    Assert(CheckLexError(a, "'\\01'", false, true, LexGoal.Div, LexErrorKind.LegacyOctalEscapeInStrict))
    Assert(CheckLexError(a, "'\\7'", false, true, LexGoal.Div, LexErrorKind.LegacyOctalEscapeInStrict))
    Assert(CheckLexError(a, "'\\8'", false, true, LexGoal.Div, LexErrorKind.LegacyOctalEscapeInStrict))
    Assert(CheckLexError(a, "'\\9'", false, true, LexGoal.Div, LexErrorKind.LegacyOctalEscapeInStrict))

    // Invalid escapes in strings & identifiers
    Assert(CheckLexError(a, "'\\x1'", false, false, LexGoal.Div, LexErrorKind.InvalidEscape))
    Assert(CheckLexError(a, "'\\u123'", false, false, LexGoal.Div, LexErrorKind.InvalidEscape))
    Assert(CheckLexError(a, "'\\u{110000}'", false, false, LexGoal.Div, LexErrorKind.InvalidEscape))
    Assert(CheckLexError(a, "\\uD800", false, false, LexGoal.Div, LexErrorKind.InvalidUnicodeIdent))
    Assert(CheckLexError(a, "\\u0030abc", false, false, LexGoal.Div, LexErrorKind.InvalidUnicodeIdent))
    Assert(CheckLexError(a, "a\\u0020", false, false, LexGoal.Div, LexErrorKind.InvalidUnicodeIdent))
    Assert(CheckLexError(a, "#1abc", false, false, LexGoal.Div, LexErrorKind.InvalidPrivateIdent))

    // Unterminated literals & comments
    Assert(CheckLexError(a, "/* unterminated", false, false, LexGoal.Div, LexErrorKind.UnterminatedComment))
    Assert(CheckLexError(a, "\"unterminated", false, false, LexGoal.Div, LexErrorKind.UnterminatedString))
    Assert(CheckLexError(a, "'line\nbreak'", false, false, LexGoal.Div, LexErrorKind.UnterminatedString))
    Assert(CheckLexError(a, "`unterminated", false, false, LexGoal.Div, LexErrorKind.UnterminatedTemplate))
    Assert(CheckLexError(a, "/unterminated", false, false, LexGoal.RegExp, LexErrorKind.UnterminatedRegExp))
    Assert(CheckLexError(a, "/a\nb/", false, false, LexGoal.RegExp, LexErrorKind.UnterminatedRegExp))

    // RegExp escape in flags & invalid RegExp pattern/flags via ValidateRegExpToken
    Assert(CheckLexError(a, "/a/\\u0067", false, false, LexGoal.RegExp, LexErrorKind.InvalidRegExpFlags))
    rx_src := try Source.FromStr(a, "rx.js", "/[z-a]/u /a/gg", SourceKind.Script, ParseGoal.ScriptGoal)
    var rx_lex := try Lexer.New(a, &rx_src, false)
    rt0 := try rx_lex.NextToken(LexGoal.RegExp)
    var bad_pat := false
    _ = ValidateRegExpToken(a, rx_src.bytes, rt0) else e {
        match e {
            LexError(kind: k, pos: _) {
                if k == LexErrorKind.InvalidRegExpPattern {
                    bad_pat = true
                }
            }
            _ {}
        }
        try regexp.Parse(a, "", "")
    }
    Assert(bad_pat)

    rt1 := try rx_lex.NextToken(LexGoal.RegExp)
    var bad_flg := false
    _ = ValidateRegExpToken(a, rx_src.bytes, rt1) else e {
        match e {
            LexError(kind: k, pos: _) {
                if k == LexErrorKind.InvalidRegExpFlags {
                    bad_flg = true
                }
            }
            _ {}
        }
        try regexp.Parse(a, "", "")
    }
    Assert(bad_flg)

    // Unexpected char (`@` outside TS, `#!` not in HashbangOrRegExp or not at pos 0)
    Assert(CheckLexError(a, "@", false, false, LexGoal.Div, LexErrorKind.UnexpectedChar))
    Assert(CheckLexError(a, " #!/bin/sh", false, false, LexGoal.HashbangOrRegExp, LexErrorKind.InvalidPrivateIdent))
    Assert(CheckLexError(a, "07e1", false, false, LexGoal.Div, LexErrorKind.MalformedNumber))
    Assert(CheckLexError(a, "08n", false, false, LexGoal.Div, LexErrorKind.MalformedNumber))
    Assert(CheckLexError(a, "07n", false, false, LexGoal.Div, LexErrorKind.MalformedNumber))
    Assert(CheckLexError(a, "1e+", false, false, LexGoal.Div, LexErrorKind.MalformedNumber))
    Assert(CheckLexError(a, "'\\u{}'", false, false, LexGoal.Div, LexErrorKind.InvalidEscape))
}

test "lexer builds incremental LineTable across comments, strings, and templates, plus RescanTemplateTail" (sys: &System) {
    a := sys.arena
    text := "a /*\nb\n*/ `c\nd ${ 1 } e` '\\\nf'\r\ng"
    src := try Source.FromStr(a, "lt.js", text, SourceKind.Script, ParseGoal.ScriptGoal)
    var lex := try Lexer.New(a, &src, false)

    _ = try lex.NextToken(LexGoal.Div)      // a
    t_tpl := try lex.NextToken(LexGoal.Div) // `c\nd ${
    Assert(t_tpl.kind == TokenKind.TemplateHead)
    _ = try lex.NextToken(LexGoal.Div) // 1
    // Simulate parser reading RBrace under Div goal then rescanning as template tail
    t_rb := try lex.NextToken(LexGoal.Div)
    Assert(t_rb.kind == TokenKind.RBrace)
    t_tail := try lex.RescanTemplateTail(t_rb)
    Assert(t_tail.kind == TokenKind.TemplateTail)
    t_str := try lex.NextToken(LexGoal.Div)
    Assert(t_str.kind == TokenKind.String)
    t_g := try lex.NextToken(LexGoal.Div)
    Assert(t_g.kind == TokenKind.Ident && t_g.HasNewlineBefore())

    lt_inc := try lex.FinishLineTable()
    lt_ref := try LineTable.FromBytes(a, src.bytes)
    Assert(lt_inc.LineCount() == lt_ref.LineCount())
    for i in 0..lt_inc.LineCount() {
        Assert(lt_inc.entries[i].start == lt_ref.entries[i].start)
    }

    // Annex B.1.3: `-->` mid-line is `--` followed by `>` (not a comment)
    mid := try LexAll(a, "i-->0", false, false, LexGoal.Div)
    Assert(mid.Len() == 5)
    Assert(mid[0].kind == TokenKind.Ident && mid[1].kind == TokenKind.MinusMinus && mid[2].kind == TokenKind.Gt && mid[3].kind == TokenKind.Number)

    // Module mode: `-->` at line start is NOT a comment
    mod_close := try LexAll(a, "--> x", true, true, LexGoal.Div)
    Assert(mod_close[0].kind == TokenKind.MinusMinus && mod_close[1].kind == TokenKind.Gt)

    // G1 robustness: arbitrary random/malformed bytes never panic Lexer
    var rng: u64 = 0x1357_9BDF_2468_ACE1
    var fuzz_buf: [64]u8 = [0; 64]
    for _ in 0..100 {
        for k in 0..64 {
            rng = rng ^ (rng << 13)
            rng = rng ^ (rng >> 7)
            rng = rng ^ (rng << 17)
            fuzz_buf[k] = Trunc[u8](rng)
        }
        var flex := try Lexer.NewBytes(a, fuzz_buf[..], false, false)
        for _ in 0..64 {
            tok := flex.NextToken(LexGoal.RegExp) else { break }
            if tok.kind == TokenKind.Eof {
                break
            }
        }
    }
}

test "lexer tracks non-ASCII and U+2028/U+2029 inside strings and templates and validates WTF-8 surrogate RegExp literals" (sys: &System) {
    a := sys.arena
    // Astral emoji inside string and template must mark line non-ASCII so UTF-16 columns are accurate,
    // and literal U+2028/U+2029 inside ES2019 strings and templates must record line starts.
    text := "\"\u{1F600}\" x; `\u{1F600}` y;\n\"a\u{2028}b\" `c\u{2029}d` z"
    src := try Source.FromStr(a, "nl_nonascii.js", text, SourceKind.Script, ParseGoal.ScriptGoal)
    var lex := try Lexer.New(a, &src, false)

    _ = try lex.NextToken(LexGoal.Div) // "😀"
    tok_x := try lex.NextToken(LexGoal.Div)
    Assert(tok_x.kind == TokenKind.Ident)
    _ = try lex.NextToken(LexGoal.Div) // ;
    _ = try lex.NextToken(LexGoal.Div) // `😀`
    tok_y := try lex.NextToken(LexGoal.Div)
    Assert(tok_y.kind == TokenKind.Ident)
    _ = try lex.NextToken(LexGoal.Div) // ;
    _ = try lex.NextToken(LexGoal.Div) // "a\u2028b"
    _ = try lex.NextToken(LexGoal.Div) // `c\u2029d`
    tok_z := try lex.NextToken(LexGoal.Div)
    Assert(tok_z.kind == TokenKind.Ident)

    lt_inc := try lex.FinishLineTable()
    lt_ref := try LineTable.FromBytes(a, src.bytes)
    Assert(lt_inc.LineCount() == lt_ref.LineCount())
    Assert(lt_inc.LineCount() == 4)
    for i in 0..lt_inc.LineCount() {
        Assert(lt_inc.entries[i].start == lt_ref.entries[i].start)
        Assert(lt_inc.entries[i].is_ascii == lt_ref.entries[i].is_ascii)
    }
    // Line 1: '"'(1) + '😀'(2 UTF-16 units) + '"'(1) + ' '(1) = col0 5 for 'x'
    Assert(lt_inc.Lookup(src.bytes, tok_x.start).col0 == 5)
    // Line 1: '"' + '😀'(2) + '"' + ' ' + 'x' + ';' + ' ' + '`' + '😀'(2) + '`' + ' ' = col0 13 for 'y'
    Assert(lt_inc.Lookup(src.bytes, tok_y.start).col0 == 13)
    Assert(lt_inc.Lookup(src.bytes, tok_z.start).line == 4)

    // RegExp literal containing a literal lone surrogate in WTF-8 (via Source.FromUtf16) validates without error.
    // Source: /<D800>/u
    rx_units: [4]u16 = [0x002F, 0xD800, 0x002F, 0x0075]
    rx_src := try Source.FromUtf16(a, "surr_rx.js", rx_units[..], SourceKind.Script, ParseGoal.ScriptGoal)
    var rx_lex := try Lexer.New(a, &rx_src, false)
    rx_tok := try rx_lex.NextToken(LexGoal.RegExp)
    Assert(rx_tok.kind == TokenKind.RegExp)
    _ = try ValidateRegExpToken(a, rx_src.bytes, rx_tok)
}
