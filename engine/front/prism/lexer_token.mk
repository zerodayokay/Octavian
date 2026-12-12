// Why: Implements the main token dispatch loop producing one `Token` per call according to the caller's `LexGoal`.
// What: `Lexer.NextToken` and `Lexer.RescanTemplateTail`.
// How: Handles hashbang comments at offset 0, template-tail rescanning after `}`, optional chaining `?.` decimal lookahead, and `/` disambiguation between division and RegExp literals.

const SemicolonByte: u8 = 0x3B

// ECMA-262 14.4 Empty Statement (sec-empty-statement)
/// Check an eval String for only trivia and empty statements. Stop
/// before scanning any expression. A lexical error, including an unfinished
/// comment, leaves the regular parser responsible for diagnostics.
export IsEmptyEval(a: &Arena, bytes: []u8, strict: bool): bool {
    _ = ValidateSourceLen(Cast[u64](bytes.Len())) else { return false }
    var lex := Lexer.NewBytes(a, bytes, false, strict) else { return false }
    var goal := LexGoal.HashbangOrRegExp
    for {
        _ = lex.SkipTrivia(goal) else { return false }
        if lex.pos == lex.src.Len() { return true }
        if lex.src[lex.pos] != SemicolonByte { return false }
        lex.pos += 1
        goal = LexGoal.RegExp
    }
}

/// Scans and returns the next ECMAScript token under lexical `goal`.
// ECMA-262 12 Lexical Grammar (sec-ecmascript-language-lexical-grammar)
export Lexer.NextToken(mut self, goal: LexGoal): LexResultError!Token {
    n := self.src.Len()
    is_template_tail := match goal {
        .TemplateTail | .RegExpOrTemplateTail { true }
        _ { false }
    }

    newline_before := try self.SkipTrivia(goal)
    nl_flag: u8 = if newline_before { FlagNewlineBefore } else { 0 }
    if self.pos >= n {
        return Token(kind: TokenKind.Eof, flags: nl_flag, start: Trunc[u32](self.pos), len: 0, aux: 0)
    }

    start_pos := Trunc[u32](self.pos)
    b := self.src[self.pos]

    if b == 0x7D {
        if is_template_tail {
            return try self.LexTemplate(start_pos, true, newline_before)
        }
        self.pos += 1
        return Token(kind: TokenKind.RBrace, flags: nl_flag, start: start_pos, len: 1, aux: 0)
    }

    // Fast path for identifiers/keywords, numbers, strings, templates, and punctuators.
    if IsAsciiIdentStart(b) || b == 0x5C || b >= 0x80 {
        return try self.LexIdent(start_pos, newline_before, false)
    }
    if IsDecimalByte(b) {
        return try self.LexNumber(start_pos, newline_before, false)
    }
    if b == 0x22 || b == 0x27 {
        return try self.LexString(start_pos, b, newline_before)
    }
    if b == 0x60 {
        return try self.LexTemplate(start_pos, false, newline_before)
    }
    if b == 0x23 {
        // '#' -> PrivateIdentifier
        self.pos += 1
        return try self.LexIdent(start_pos, newline_before, true)
    }
    if b == 0x40 && self.ts {
        // '@' -> TypeScript decorator prefix
        self.pos += 1
        return Token(kind: TokenKind.At, flags: nl_flag, start: start_pos, len: 1, aux: 0)
    }

    // Punctuators (ECMA-262 12.8)
    if b == 0x7B {
        self.pos += 1
        return Token(kind: TokenKind.LBrace, flags: nl_flag, start: start_pos, len: 1, aux: 0)
    }
    if b == 0x28 {
        self.pos += 1
        return Token(kind: TokenKind.LParen, flags: nl_flag, start: start_pos, len: 1, aux: 0)
    }
    if b == 0x29 {
        self.pos += 1
        return Token(kind: TokenKind.RParen, flags: nl_flag, start: start_pos, len: 1, aux: 0)
    }
    if b == 0x5B {
        self.pos += 1
        return Token(kind: TokenKind.LBracket, flags: nl_flag, start: start_pos, len: 1, aux: 0)
    }
    if b == 0x5D {
        self.pos += 1
        return Token(kind: TokenKind.RBracket, flags: nl_flag, start: start_pos, len: 1, aux: 0)
    }
    if b == SemicolonByte {
        self.pos += 1
        return Token(kind: TokenKind.Semicolon, flags: nl_flag, start: start_pos, len: 1, aux: 0)
    }
    if b == 0x2C {
        self.pos += 1
        return Token(kind: TokenKind.Comma, flags: nl_flag, start: start_pos, len: 1, aux: 0)
    }
    if b == 0x3A {
        self.pos += 1
        return Token(kind: TokenKind.Colon, flags: nl_flag, start: start_pos, len: 1, aux: 0)
    }
    if b == 0x7E {
        self.pos += 1
        return Token(kind: TokenKind.Tilde, flags: nl_flag, start: start_pos, len: 1, aux: 0)
    }
    if b == 0x2E {
        // '.', '...', or '.digits'
        if self.pos + 1 < n && IsDecimalByte(self.src[self.pos + 1]) {
            return try self.LexNumber(start_pos, newline_before, true)
        }
        if self.pos + 2 < n && self.src[self.pos + 1] == 0x2E && self.src[self.pos + 2] == 0x2E {
            self.pos += 3
            return Token(kind: TokenKind.DotDotDot, flags: nl_flag, start: start_pos, len: 3, aux: 0)
        }
        self.pos += 1
        return Token(kind: TokenKind.Dot, flags: nl_flag, start: start_pos, len: 1, aux: 0)
    }
    if b == 0x3F {
        // '?', '?.', '??', '??='
        if self.pos + 1 < n {
            b1 := self.src[self.pos + 1]
            if b1 == 0x3F {
                if self.pos + 2 < n && self.src[self.pos + 2] == 0x3D {
                    self.pos += 3
                    return Token(kind: TokenKind.QuestionQuestionEq, flags: nl_flag, start: start_pos, len: 3, aux: 0)
                }
                self.pos += 2
                return Token(kind: TokenKind.QuestionQuestion, flags: nl_flag, start: start_pos, len: 2, aux: 0)
            }
            // ECMA-262 12.8: OptionalChainingPunctuator :: ?. [lookahead not in DecimalDigit]
            if b1 == 0x2E && (self.pos + 2 >= n || !IsDecimalByte(self.src[self.pos + 2])) {
                self.pos += 2
                return Token(kind: TokenKind.QuestionDot, flags: nl_flag, start: start_pos, len: 2, aux: 0)
            }
        }
        self.pos += 1
        return Token(kind: TokenKind.Question, flags: nl_flag, start: start_pos, len: 1, aux: 0)
    }
    if b == 0x3D {
        // '=', '==', '===', '=>'
        if self.pos + 1 < n {
            b1 := self.src[self.pos + 1]
            if b1 == 0x3D {
                if self.pos + 2 < n && self.src[self.pos + 2] == 0x3D {
                    self.pos += 3
                    return Token(kind: TokenKind.EqEqEq, flags: nl_flag, start: start_pos, len: 3, aux: 0)
                }
                self.pos += 2
                return Token(kind: TokenKind.EqEq, flags: nl_flag, start: start_pos, len: 2, aux: 0)
            }
            if b1 == 0x3E {
                self.pos += 2
                return Token(kind: TokenKind.Arrow, flags: nl_flag, start: start_pos, len: 2, aux: 0)
            }
        }
        self.pos += 1
        return Token(kind: TokenKind.Eq, flags: nl_flag, start: start_pos, len: 1, aux: 0)
    }
    if b == 0x21 {
        // '!', '!=', '!=='
        if self.pos + 1 < n && self.src[self.pos + 1] == 0x3D {
            if self.pos + 2 < n && self.src[self.pos + 2] == 0x3D {
                self.pos += 3
                return Token(kind: TokenKind.BangEqEq, flags: nl_flag, start: start_pos, len: 3, aux: 0)
            }
            self.pos += 2
            return Token(kind: TokenKind.BangEq, flags: nl_flag, start: start_pos, len: 2, aux: 0)
        }
        self.pos += 1
        return Token(kind: TokenKind.Bang, flags: nl_flag, start: start_pos, len: 1, aux: 0)
    }
    if b == 0x3C {
        // '<', '<=', '<<', '<<='
        if self.pos + 1 < n {
            b1 := self.src[self.pos + 1]
            if b1 == 0x3D {
                self.pos += 2
                return Token(kind: TokenKind.LtEq, flags: nl_flag, start: start_pos, len: 2, aux: 0)
            }
            if b1 == 0x3C {
                if self.pos + 2 < n && self.src[self.pos + 2] == 0x3D {
                    self.pos += 3
                    return Token(kind: TokenKind.LtLtEq, flags: nl_flag, start: start_pos, len: 3, aux: 0)
                }
                self.pos += 2
                return Token(kind: TokenKind.LtLt, flags: nl_flag, start: start_pos, len: 2, aux: 0)
            }
        }
        self.pos += 1
        return Token(kind: TokenKind.Lt, flags: nl_flag, start: start_pos, len: 1, aux: 0)
    }
    if b == 0x3E {
        // '>', '>=', '>>', '>>=', '>>>', '>>>='
        if self.pos + 1 < n {
            b1 := self.src[self.pos + 1]
            if b1 == 0x3D {
                self.pos += 2
                return Token(kind: TokenKind.GtEq, flags: nl_flag, start: start_pos, len: 2, aux: 0)
            }
            if b1 == 0x3E {
                if self.pos + 2 < n {
                    b2 := self.src[self.pos + 2]
                    if b2 == 0x3E {
                        if self.pos + 3 < n && self.src[self.pos + 3] == 0x3D {
                            self.pos += 4
                            return Token(kind: TokenKind.GtGtGtEq, flags: nl_flag, start: start_pos, len: 4, aux: 0)
                        }
                        self.pos += 3
                        return Token(kind: TokenKind.GtGtGt, flags: nl_flag, start: start_pos, len: 3, aux: 0)
                    }
                    if b2 == 0x3D {
                        self.pos += 3
                        return Token(kind: TokenKind.GtGtEq, flags: nl_flag, start: start_pos, len: 3, aux: 0)
                    }
                }
                self.pos += 2
                return Token(kind: TokenKind.GtGt, flags: nl_flag, start: start_pos, len: 2, aux: 0)
            }
        }
        self.pos += 1
        return Token(kind: TokenKind.Gt, flags: nl_flag, start: start_pos, len: 1, aux: 0)
    }
    if b == 0x2B {
        // '+', '++', '+='
        if self.pos + 1 < n {
            b1 := self.src[self.pos + 1]
            if b1 == 0x2B {
                self.pos += 2
                return Token(kind: TokenKind.PlusPlus, flags: nl_flag, start: start_pos, len: 2, aux: 0)
            }
            if b1 == 0x3D {
                self.pos += 2
                return Token(kind: TokenKind.PlusEq, flags: nl_flag, start: start_pos, len: 2, aux: 0)
            }
        }
        self.pos += 1
        return Token(kind: TokenKind.Plus, flags: nl_flag, start: start_pos, len: 1, aux: 0)
    }
    if b == 0x2D {
        // '-', '--', '-='
        if self.pos + 1 < n {
            b1 := self.src[self.pos + 1]
            if b1 == 0x2D {
                self.pos += 2
                return Token(kind: TokenKind.MinusMinus, flags: nl_flag, start: start_pos, len: 2, aux: 0)
            }
            if b1 == 0x3D {
                self.pos += 2
                return Token(kind: TokenKind.MinusEq, flags: nl_flag, start: start_pos, len: 2, aux: 0)
            }
        }
        self.pos += 1
        return Token(kind: TokenKind.Minus, flags: nl_flag, start: start_pos, len: 1, aux: 0)
    }
    if b == 0x2A {
        // '*', '**', '*=', '**='
        if self.pos + 1 < n {
            b1 := self.src[self.pos + 1]
            if b1 == 0x2A {
                if self.pos + 2 < n && self.src[self.pos + 2] == 0x3D {
                    self.pos += 3
                    return Token(kind: TokenKind.StarStarEq, flags: nl_flag, start: start_pos, len: 3, aux: 0)
                }
                self.pos += 2
                return Token(kind: TokenKind.StarStar, flags: nl_flag, start: start_pos, len: 2, aux: 0)
            }
            if b1 == 0x3D {
                self.pos += 2
                return Token(kind: TokenKind.StarEq, flags: nl_flag, start: start_pos, len: 2, aux: 0)
            }
        }
        self.pos += 1
        return Token(kind: TokenKind.Star, flags: nl_flag, start: start_pos, len: 1, aux: 0)
    }
    if b == 0x25 {
        // '%', '%='
        if self.pos + 1 < n && self.src[self.pos + 1] == 0x3D {
            self.pos += 2
            return Token(kind: TokenKind.PercentEq, flags: nl_flag, start: start_pos, len: 2, aux: 0)
        }
        self.pos += 1
        return Token(kind: TokenKind.Percent, flags: nl_flag, start: start_pos, len: 1, aux: 0)
    }
    if b == 0x26 {
        // '&', '&&', '&=', '&&='
        if self.pos + 1 < n {
            b1 := self.src[self.pos + 1]
            if b1 == 0x26 {
                if self.pos + 2 < n && self.src[self.pos + 2] == 0x3D {
                    self.pos += 3
                    return Token(kind: TokenKind.AmpAmpEq, flags: nl_flag, start: start_pos, len: 3, aux: 0)
                }
                self.pos += 2
                return Token(kind: TokenKind.AmpAmp, flags: nl_flag, start: start_pos, len: 2, aux: 0)
            }
            if b1 == 0x3D {
                self.pos += 2
                return Token(kind: TokenKind.AmpEq, flags: nl_flag, start: start_pos, len: 2, aux: 0)
            }
        }
        self.pos += 1
        return Token(kind: TokenKind.Amp, flags: nl_flag, start: start_pos, len: 1, aux: 0)
    }
    if b == 0x7C {
        // '|', '||', '|=', '||='
        if self.pos + 1 < n {
            b1 := self.src[self.pos + 1]
            if b1 == 0x7C {
                if self.pos + 2 < n && self.src[self.pos + 2] == 0x3D {
                    self.pos += 3
                    return Token(kind: TokenKind.PipePipeEq, flags: nl_flag, start: start_pos, len: 3, aux: 0)
                }
                self.pos += 2
                return Token(kind: TokenKind.PipePipe, flags: nl_flag, start: start_pos, len: 2, aux: 0)
            }
            if b1 == 0x3D {
                self.pos += 2
                return Token(kind: TokenKind.PipeEq, flags: nl_flag, start: start_pos, len: 2, aux: 0)
            }
        }
        self.pos += 1
        return Token(kind: TokenKind.Pipe, flags: nl_flag, start: start_pos, len: 1, aux: 0)
    }
    if b == 0x5E {
        // '^', '^='
        if self.pos + 1 < n && self.src[self.pos + 1] == 0x3D {
            self.pos += 2
            return Token(kind: TokenKind.CaretEq, flags: nl_flag, start: start_pos, len: 2, aux: 0)
        }
        self.pos += 1
        return Token(kind: TokenKind.Caret, flags: nl_flag, start: start_pos, len: 1, aux: 0)
    }
    if b == 0x2F {
        // '/' -> RegExp in RegExp-allowing goals, else Slash / SlashEq
        allow_regex := match goal {
            .RegExp | .RegExpOrTemplateTail | .HashbangOrRegExp { true }
            _ { false }
        }
        if allow_regex {
            return try self.LexRegExp(start_pos, newline_before)
        }
        if self.pos + 1 < n && self.src[self.pos + 1] == 0x3D {
            self.pos += 2
            return Token(kind: TokenKind.SlashEq, flags: nl_flag, start: start_pos, len: 2, aux: 0)
        }
        self.pos += 1
        return Token(kind: TokenKind.Slash, flags: nl_flag, start: start_pos, len: 1, aux: 0)
    }

    fail LexError(kind: LexErrorKind.UnexpectedChar, pos: start_pos)
}

/// Rewinds to `rbrace_tok.start` and re-lexes it as a template continuation (`TemplateMiddle` / `TemplateTail`).
export Lexer.RescanTemplateTail(mut self, rbrace_tok: Token): LexResultError!Token {
    self.pos = int(rbrace_tok.start)
    return try self.LexTemplate(rbrace_tok.start, true, rbrace_tok.HasNewlineBefore())
}
