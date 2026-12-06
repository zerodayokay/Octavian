// Why: Defines Prism's 16-byte `Token` record, `TokenKind` enum, bitflags, and ECMA-262 keyword classification.
// What: `Flag*` constants, `TokenKind`, `Token`, `KeywordClass`, `ClassifyWord`, `IsStrictReservedWord`, and `IsReservedWord`.
// How: Packs kind, flags, byte offset, length, and aux payload into 16 bytes and classifies words by strict/module/async/generator context.

/// Token flags bitset stored in `Token.flags`.
export const FlagNewlineBefore: u8 = 0x01
/// Set on `Ident`, `PrivateIdent`, or `String` containing escape sequences.
export const FlagHasEscape: u8 = 0x02
/// Set on `String` containing Annex B.1.2 legacy octal escapes or `\8`/`\9`.
export const FlagLegacyOctalEscape: u8 = 0x04
/// Set on `Number` that is an Annex B.1.1 legacy octal (`077`) or non-octal decimal (`08`, `09`).
export const FlagLegacyOctalLiteral: u8 = 0x08
/// Set on template tokens containing an invalid escape sequence (`NotEscapeSequence`).
export const FlagInvalidTemplateEscape: u8 = 0x10
/// Set on `Number` or `BigInt` containing `_` numeric separators.
export const FlagHasSeparator: u8 = 0x20
/// Set on `Number` that is an Annex B.1.1 `NonOctalDecimalIntegerLiteral` (`08`, `08.5`, `09e1`).
export const FlagNonOctalDecimal: u8 = 0x40

/// Lexical token kind covering all ECMAScript punctuators, keywords, literals, and templates (ECMA-262 12).
export enum TokenKind {
    /// End of source input.
    Eof
    /// Identifier (including escaped identifiers and contextual/strict-reserved words).
    Ident
    /// Private identifier `#name`.
    PrivateIdent
    /// Numeric literal (decimal, hex, octal, binary, legacy octal/non-octal decimal).
    Number
    /// BigInt literal (`...n`).
    BigInt
    /// Single- or double-quoted string literal.
    String
    /// Template literal with no substitutions `` `...` ``.
    TemplateNoSub
    /// Template literal head `` `...${ ``.
    TemplateHead
    /// Template literal middle `} ... ${`.
    TemplateMiddle
    /// Template literal tail `` } ... ` ``.
    TemplateTail
    /// Regular expression literal `/pattern/flags`.
    RegExp

    // Reserved keywords (ECMA-262 12.7.2)
    /// `await`
    KwAwait
    /// `break`
    KwBreak
    /// `case`
    KwCase
    /// `catch`
    KwCatch
    /// `class`
    KwClass
    /// `const`
    KwConst
    /// `continue`
    KwContinue
    /// `debugger`
    KwDebugger
    /// `default`
    KwDefault
    /// `delete`
    KwDelete
    /// `do`
    KwDo
    /// `else`
    KwElse
    /// `enum`
    KwEnum
    /// `export`
    KwExport
    /// `extends`
    KwExtends
    /// `false`
    KwFalse
    /// `finally`
    KwFinally
    /// `for`
    KwFor
    /// `function`
    KwFunction
    /// `if`
    KwIf
    /// `import`
    KwImport
    /// `in`
    KwIn
    /// `instanceof`
    KwInstanceof
    /// `new`
    KwNew
    /// `null`
    KwNull
    /// `return`
    KwReturn
    /// `super`
    KwSuper
    /// `switch`
    KwSwitch
    /// `this`
    KwThis
    /// `throw`
    KwThrow
    /// `true`
    KwTrue
    /// `try`
    KwTry
    /// `typeof`
    KwTypeof
    /// `var`
    KwVar
    /// `void`
    KwVoid
    /// `while`
    KwWhile
    /// `with`
    KwWith
    /// `yield`
    KwYield

    // Punctuators (ECMA-262 12.8)
    /// `{`
    LBrace
    /// `}`
    RBrace
    /// `(`
    LParen
    /// `)`
    RParen
    /// `[`
    LBracket
    /// `]`
    RBracket
    /// `.`
    Dot
    /// `...`
    DotDotDot
    /// `;`
    Semicolon
    /// `,`
    Comma
    /// `<`
    Lt
    /// `>`
    Gt
    /// `<=`
    LtEq
    /// `>=`
    GtEq
    /// `==`
    EqEq
    /// `!=`
    BangEq
    /// `===`
    EqEqEq
    /// `!==`
    BangEqEq
    /// `+`
    Plus
    /// `-`
    Minus
    /// `*`
    Star
    /// `%`
    Percent
    /// `**`
    StarStar
    /// `++`
    PlusPlus
    /// `--`
    MinusMinus
    /// `<<`
    LtLt
    /// `>>`
    GtGt
    /// `>>>`
    GtGtGt
    /// `&`
    Amp
    /// `|`
    Pipe
    /// `^`
    Caret
    /// `!`
    Bang
    /// `~`
    Tilde
    /// `&&`
    AmpAmp
    /// `||`
    PipePipe
    /// `??`
    QuestionQuestion
    /// `?`
    Question
    /// `?.`
    QuestionDot
    /// `:`
    Colon
    /// `=`
    Eq
    /// `+=`
    PlusEq
    /// `-=`
    MinusEq
    /// `*=`
    StarEq
    /// `%=`
    PercentEq
    /// `**=`
    StarStarEq
    /// `<<=`
    LtLtEq
    /// `>>=`
    GtGtEq
    /// `>>>=`
    GtGtGtEq
    /// `&=`
    AmpEq
    /// `|=`
    PipeEq
    /// `^=`
    CaretEq
    /// `&&=`
    AmpAmpEq
    /// `||=`
    PipePipeEq
    /// `??=`
    QuestionQuestionEq
    /// `=>`
    Arrow
    /// `/`
    Slash
    /// `/=`
    SlashEq
    /// `@` (TypeScript decorator prefix, lexed only in TypeScript mode)
    At
}

/// Returns true iff `self` is a reserved-word token (ECMA-262 12.7.2), usable as an `IdentifierName`.
export TokenKind.IsKeyword(self): bool {
    return match self {
        .KwAwait | .KwBreak | .KwCase | .KwCatch | .KwClass | .KwConst |
            .KwContinue | .KwDebugger | .KwDefault | .KwDelete | .KwDo | .KwElse |
            .KwEnum | .KwExport | .KwExtends | .KwFalse | .KwFinally | .KwFor |
            .KwFunction | .KwIf | .KwImport | .KwIn | .KwInstanceof | .KwNew |
            .KwNull | .KwReturn | .KwSuper | .KwSwitch | .KwThis | .KwThrow |
            .KwTrue | .KwTry | .KwTypeof | .KwVar | .KwVoid | .KwWhile |
            .KwWith | .KwYield { true }
        _ { false }
    }
}

/// Compact 16-byte lexical token record.
export struct Token {
    /// Token kind discriminant.
    export kind: TokenKind
    /// Bitset of `Flag*` constants.
    export flags: u8
    /// Byte offset of the first byte of the token in `Source.bytes`.
    export start: u32
    /// Byte length of the token span in `Source.bytes`.
    export len: u32
    /// Auxiliary payload (atom/literal index or regex `/` split offset).
    export aux: u32
}

/// Returns true iff a LineTerminator preceded this token.
export Token.HasNewlineBefore(&self): bool {
    return (self.flags & FlagNewlineBefore) != 0
}

/// Returns true iff this identifier, private identifier, or string contained escapes.
export Token.HasEscape(&self): bool {
    return (self.flags & FlagHasEscape) != 0
}

/// Returns true iff this string contained a legacy octal escape or `\8`/`\9`.
export Token.HasLegacyOctalEscape(&self): bool {
    return (self.flags & FlagLegacyOctalEscape) != 0
}

/// Returns true iff this number was a legacy octal (`077`) or non-octal decimal (`08`, `09`).
export Token.HasLegacyOctalLiteral(&self): bool {
    return (self.flags & FlagLegacyOctalLiteral) != 0
}

/// Returns true iff this template token contained an invalid escape (`NotEscapeSequence`).
export Token.HasInvalidTemplateEscape(&self): bool {
    return (self.flags & FlagInvalidTemplateEscape) != 0
}

/// Returns true iff this numeric literal contained `_` separators.
export Token.HasSeparator(&self): bool {
    return (self.flags & FlagHasSeparator) != 0
}

/// Returns true iff this numeric literal was a non-octal decimal integer (`08`, `08.5`).
export Token.IsNonOctalDecimal(&self): bool {
    return (self.flags & FlagNonOctalDecimal) != 0
}

/// Word classification for ECMAScript reserved, strict-mode future reserved, and contextual keywords.
export enum KeywordClass {
    /// Ordinary identifier.
    NotKeyword
    /// Unconditional ECMAScript `Keyword` (`break`, `if`, etc.).
    ReservedKeyword
    /// Strict-mode `FutureReservedWord` (`implements`, `interface`, `let`, `package`, `private`, `protected`, `public`, `static`).
    StrictReserved
    /// `await` (keyword in Module / async functions).
    AwaitKeyword
    /// `yield` (keyword in strict mode / generators).
    YieldKeyword
    /// Contextual keyword (`as`, `async`, `from`, `get`, `meta`, `of`, `set`, `target`, `accessor`, `using`).
    ContextualKeyword
}

/// Classifies an identifier string (raw or cooked) per ECMA-262 12.7.2.
// ECMA-262 12.7.2 Keywords and Reserved Words (sec-keywords-and-reserved-words)
export ClassifyWord(word: str): (kind: TokenKind, kw_class: KeywordClass) {
    n := word.Len()
    if n < 2 || n > 10 {
        return (kind: TokenKind.Ident, kw_class: KeywordClass.NotKeyword)
    }
    b0 := word.Byte(0)
    if b0 == 0x61 {
        // 'a'
        if word == "await" {
            return (kind: TokenKind.KwAwait, kw_class: KeywordClass.AwaitKeyword)
        }
        if word == "async" || word == "as" || word == "accessor" {
            return (kind: TokenKind.Ident, kw_class: KeywordClass.ContextualKeyword)
        }
    } else if b0 == 0x62 {
        // 'b'
        if word == "break" {
            return (kind: TokenKind.KwBreak, kw_class: KeywordClass.ReservedKeyword)
        }
    } else if b0 == 0x63 {
        // 'c'
        if word == "case" {
            return (kind: TokenKind.KwCase, kw_class: KeywordClass.ReservedKeyword)
        }
        if word == "catch" {
            return (kind: TokenKind.KwCatch, kw_class: KeywordClass.ReservedKeyword)
        }
        if word == "class" {
            return (kind: TokenKind.KwClass, kw_class: KeywordClass.ReservedKeyword)
        }
        if word == "const" {
            return (kind: TokenKind.KwConst, kw_class: KeywordClass.ReservedKeyword)
        }
        if word == "continue" {
            return (kind: TokenKind.KwContinue, kw_class: KeywordClass.ReservedKeyword)
        }
    } else if b0 == 0x64 {
        // 'd'
        if word == "debugger" {
            return (kind: TokenKind.KwDebugger, kw_class: KeywordClass.ReservedKeyword)
        }
        if word == "default" {
            return (kind: TokenKind.KwDefault, kw_class: KeywordClass.ReservedKeyword)
        }
        if word == "delete" {
            return (kind: TokenKind.KwDelete, kw_class: KeywordClass.ReservedKeyword)
        }
        if word == "do" {
            return (kind: TokenKind.KwDo, kw_class: KeywordClass.ReservedKeyword)
        }
    } else if b0 == 0x65 {
        // 'e'
        if word == "else" {
            return (kind: TokenKind.KwElse, kw_class: KeywordClass.ReservedKeyword)
        }
        if word == "enum" {
            return (kind: TokenKind.KwEnum, kw_class: KeywordClass.ReservedKeyword)
        }
        if word == "export" {
            return (kind: TokenKind.KwExport, kw_class: KeywordClass.ReservedKeyword)
        }
        if word == "extends" {
            return (kind: TokenKind.KwExtends, kw_class: KeywordClass.ReservedKeyword)
        }
    } else if b0 == 0x66 {
        // 'f'
        if word == "false" {
            return (kind: TokenKind.KwFalse, kw_class: KeywordClass.ReservedKeyword)
        }
        if word == "finally" {
            return (kind: TokenKind.KwFinally, kw_class: KeywordClass.ReservedKeyword)
        }
        if word == "for" {
            return (kind: TokenKind.KwFor, kw_class: KeywordClass.ReservedKeyword)
        }
        if word == "function" {
            return (kind: TokenKind.KwFunction, kw_class: KeywordClass.ReservedKeyword)
        }
        if word == "from" {
            return (kind: TokenKind.Ident, kw_class: KeywordClass.ContextualKeyword)
        }
    } else if b0 == 0x67 {
        // 'g'
        if word == "get" {
            return (kind: TokenKind.Ident, kw_class: KeywordClass.ContextualKeyword)
        }
    } else if b0 == 0x69 {
        // 'i'
        if word == "if" {
            return (kind: TokenKind.KwIf, kw_class: KeywordClass.ReservedKeyword)
        }
        if word == "import" {
            return (kind: TokenKind.KwImport, kw_class: KeywordClass.ReservedKeyword)
        }
        if word == "in" {
            return (kind: TokenKind.KwIn, kw_class: KeywordClass.ReservedKeyword)
        }
        if word == "instanceof" {
            return (kind: TokenKind.KwInstanceof, kw_class: KeywordClass.ReservedKeyword)
        }
        if word == "implements" || word == "interface" {
            return (kind: TokenKind.Ident, kw_class: KeywordClass.StrictReserved)
        }
    } else if b0 == 0x6C {
        // 'l'
        if word == "let" {
            return (kind: TokenKind.Ident, kw_class: KeywordClass.StrictReserved)
        }
    } else if b0 == 0x6D {
        // 'm'
        if word == "meta" {
            return (kind: TokenKind.Ident, kw_class: KeywordClass.ContextualKeyword)
        }
    } else if b0 == 0x6E {
        // 'n'
        if word == "new" {
            return (kind: TokenKind.KwNew, kw_class: KeywordClass.ReservedKeyword)
        }
        if word == "null" {
            return (kind: TokenKind.KwNull, kw_class: KeywordClass.ReservedKeyword)
        }
    } else if b0 == 0x6F {
        // 'o'
        if word == "of" {
            return (kind: TokenKind.Ident, kw_class: KeywordClass.ContextualKeyword)
        }
    } else if b0 == 0x70 {
        // 'p'
        if word == "package" || word == "private" || word == "protected" || word == "public" {
            return (kind: TokenKind.Ident, kw_class: KeywordClass.StrictReserved)
        }
    } else if b0 == 0x72 {
        // 'r'
        if word == "return" {
            return (kind: TokenKind.KwReturn, kw_class: KeywordClass.ReservedKeyword)
        }
    } else if b0 == 0x73 {
        // 's'
        if word == "super" {
            return (kind: TokenKind.KwSuper, kw_class: KeywordClass.ReservedKeyword)
        }
        if word == "switch" {
            return (kind: TokenKind.KwSwitch, kw_class: KeywordClass.ReservedKeyword)
        }
        if word == "static" {
            return (kind: TokenKind.Ident, kw_class: KeywordClass.StrictReserved)
        }
        if word == "set" {
            return (kind: TokenKind.Ident, kw_class: KeywordClass.ContextualKeyword)
        }
    } else if b0 == 0x74 {
        // 't'
        if word == "this" {
            return (kind: TokenKind.KwThis, kw_class: KeywordClass.ReservedKeyword)
        }
        if word == "throw" {
            return (kind: TokenKind.KwThrow, kw_class: KeywordClass.ReservedKeyword)
        }
        if word == "true" {
            return (kind: TokenKind.KwTrue, kw_class: KeywordClass.ReservedKeyword)
        }
        if word == "try" {
            return (kind: TokenKind.KwTry, kw_class: KeywordClass.ReservedKeyword)
        }
        if word == "typeof" {
            return (kind: TokenKind.KwTypeof, kw_class: KeywordClass.ReservedKeyword)
        }
        if word == "target" {
            return (kind: TokenKind.Ident, kw_class: KeywordClass.ContextualKeyword)
        }
    } else if b0 == 0x75 {
        // 'u'
        if word == "using" {
            return (kind: TokenKind.Ident, kw_class: KeywordClass.ContextualKeyword)
        }
    } else if b0 == 0x76 {
        // 'v'
        if word == "var" {
            return (kind: TokenKind.KwVar, kw_class: KeywordClass.ReservedKeyword)
        }
        if word == "void" {
            return (kind: TokenKind.KwVoid, kw_class: KeywordClass.ReservedKeyword)
        }
    } else if b0 == 0x77 {
        // 'w'
        if word == "while" {
            return (kind: TokenKind.KwWhile, kw_class: KeywordClass.ReservedKeyword)
        }
        if word == "with" {
            return (kind: TokenKind.KwWith, kw_class: KeywordClass.ReservedKeyword)
        }
    } else if b0 == 0x79 {
        // 'y'
        if word == "yield" {
            return (kind: TokenKind.KwYield, kw_class: KeywordClass.YieldKeyword)
        }
    }
    return (kind: TokenKind.Ident, kw_class: KeywordClass.NotKeyword)
}

/// Returns true iff `word` is a strict-mode `FutureReservedWord` or `yield`.
export IsStrictReservedWord(word: str): bool {
    c := ClassifyWord(word)
    return match c.kw_class {
        .StrictReserved | .YieldKeyword { true }
        _ { false }
    }
}

/// Returns true iff `word` is a reserved word (cannot be used as an `Identifier`) in the given context.
// ECMA-262 12.1.1 / 12.7.2 ReservedWord check
export IsReservedWord(word: str, strict: bool, in_module: bool, in_async: bool, in_generator: bool): bool {
    c := ClassifyWord(word)
    return match c.kw_class {
        .ReservedKeyword { true }
        .StrictReserved { strict }
        .AwaitKeyword { in_module || in_async }
        .YieldKeyword { strict || in_generator }
        .ContextualKeyword | .NotKeyword { false }
    }
}
