// Why: Defines the public RegExp AST, character-class item types, flag decoding, error types, and parse/validate APIs for `prism.regexp`.
// What: `Layer`, `RegexFlags`, `RegexErrorKind`, `RegexParseError`, `ParseError`, `NamedGroup`, `ClassEscapeKind`, `RegNodeKind`, `ClassItemKind`, `ClassItem`, `RegNode`, `ParsedPattern`, `ParseFlags`, `Parse`, and `Validate`.
// How: Rejects incompatible `u`+`v` or duplicate flags in `ParseFlags` and represents patterns as flat index-linked `RegNode` and `ClassItem` arrays.

import oct_base.unicode

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + unicode.Layer()
}

/// Decoded ECMAScript RegExp flags (ECMA-262 22.2.1 / 22.2.5.4).
export struct RegexFlags {
    /// Flag `d` (`hasIndices`).
    export has_indices: bool
    /// Flag `g` (`global`).
    export global: bool
    /// Flag `i` (`ignoreCase`).
    export ignore_case: bool
    /// Flag `m` (`multiline`).
    export multiline: bool
    /// Flag `s` (`dotAll`).
    export dot_all: bool
    /// Flag `u` (`unicode`).
    export unicode: bool
    /// Flag `v` (`unicodeSets`).
    export unicode_sets: bool
    /// Flag `y` (`sticky`).
    export sticky: bool
}

/// Returns default empty RegExp flags.
export RegexFlags.Empty(): RegexFlags {
    return RegexFlags(
        has_indices: false,
        global: false,
        ignore_case: false,
        multiline: false,
        dot_all: false,
        unicode: false,
        unicode_sets: false,
        sticky: false,
    )
}

/// Returns true iff Unicode mode (`u` or `v`) is active.
export RegexFlags.IsUnicode(&self): bool {
    return self.unicode || self.unicode_sets
}

/// Specific static early error kind produced by RegExp flag or pattern parsing.
export enum RegexErrorKind {
    /// Unknown flag character outside `dgimsuvy`.
    InvalidFlag
    /// Repeated flag character.
    DuplicateFlag
    /// Both `u` and `v` flags supplied together.
    IncompatibleFlags
    /// Empty named capturing group `(?<>...)`.
    EmptyGroupName
    /// Invalid identifier syntax in `(?<name>...)` or `\k<name>`.
    InvalidGroupName
    /// Duplicate capturing group name reachable in the same alternative.
    DuplicateGroupName
    /// Invalid, empty, duplicate, or conflicting `(?ims-ims:...)` modifier flags.
    InvalidModifierFlags
    /// Unmatched closing parenthesis `)`.
    UnmatchedCloseParen
    /// Unclosed capturing, non-capturing, lookaround, or modifier group `(`.
    UnterminatedGroup
    /// Unclosed character class `[`.
    UnterminatedClass
    /// Quantifier with no preceding quantifiable atom.
    QuantifierWithoutAtom
    /// Quantifier immediately following another quantifier.
    NestedQuantifier
    /// Braced quantifier `{min,max}` where `min > max`.
    InvalidQuantifierRange
    /// Quantifier applied to an assertion (`^`, `$`, `\b`, `\B`, lookbehind, or lookahead in `u`/`v`).
    UnquantifiableAssertion
    /// Unescaped `{` or `}` in `u`/`v` mode (or `InvalidBracedQuantifier` in Annex B).
    LoneQuantifierBracket
    /// Unescaped `]` outside a character class in `u`/`v` mode.
    LoneCloseBracket
    /// Trailing `\` at end of pattern.
    TrailingBackslash
    /// Malformed or disallowed escape sequence (`\x`, `\u`, `\c`, `\p`, `\P`, `\k`, `\q`, identity escape).
    InvalidEscape
    /// Numeric backreference exceeding capture count (`u`/`v`) or unknown `\k<name>`.
    InvalidBackreference
    /// Unknown Unicode property name or value in `\p{...}` / `\P{...}`.
    InvalidUnicodeProperty
    /// Property of strings (`\p{Basic_Emoji}`, etc.) used under `u` flag instead of `v`.
    StringPropInUnicodeMode
    /// Property of strings or multi-code-point string disjunction inside `\P{...}` or `[^...]`.
    NegatedStringProp
    /// Character class range `a-z` with out-of-order bounds or class-escape endpoint.
    InvalidClassRange
    /// Mixing union, intersection `&&`, and subtraction `--` in the same `v`-mode class level.
    MixedClassOperators
    /// Unescaped reserved double punctuator (`&&`, `!!`, `^^`, etc.) in `v`-mode character class.
    DoublePunctuatorInClass
    /// Unescaped `ClassSetSyntaxCharacter` inside `v`-mode character class.
    UnescapedSyntaxCharInClass
    /// Missing operand around `&&` or `--` in `v`-mode character class.
    InvalidClassSetOperand
    /// Malformed `\q{...}` string disjunction in `v`-mode character class.
    InvalidStringDisjunction
    /// Pattern nesting exceeds parser recursion limit (G1).
    PatternTooDeep
}

/// Error returned when RegExp flags or pattern fail ECMA-262 syntax/early-error validation.
export error RegexParseError(kind: RegexErrorKind, pos: u32)

/// Combined error type for arena-allocating RegExp parsing entry points.
export type ParseError = OutOfMemory | RegexParseError

/// Named capturing group metadata recorded during pattern parsing.
export struct NamedGroup {
    /// Group name (cooked WTF-8 identifier).
    export name: str
    /// 1-based capturing parenthesis index.
    export index: u32
}

/// Built-in shorthand character class escape kind.
export enum ClassEscapeKind {
    /// `\d` (ASCII digits `0-9`).
    Digit
    /// `\D` (non-digits).
    NonDigit
    /// `\s` (ECMA-262 WhiteSpace + LineTerminator).
    Space
    /// `\S` (non-whitespace).
    NonSpace
    /// `\w` (ASCII word chars `0-9A-Za-z_`).
    Word
    /// `\W` (non-word chars).
    NonWord
}

/// Node kind in the parsed RegExp syntax tree.
export enum RegNodeKind {
    /// Empty alternative.
    Empty
    /// Sequence (`Alternative`) of child nodes in `children[start..start+count]`.
    Sequence
    /// Alternation (`Disjunction`) of child alternatives in `children[start..start+count]`.
    Disjunction
    /// Single literal code point or UTF-16 code unit (`cp`).
    Literal
    /// Wildcard `.`.
    Dot
    /// Start-of-input / start-of-line `^`.
    AnchorStart
    /// End-of-input / end-of-line `$`.
    AnchorEnd
    /// Word boundary `\b`.
    WordBoundary
    /// Non-word boundary `\B`.
    NonWordBoundary
    /// Built-in class escape (`\d`, `\D`, `\s`, `\S`, `\w`, `\W`).
    BuiltinClass
    /// Unicode property escape `\p{...}` / `\P{...}` (`prop_kind`, `prop_id`, `negated`).
    UnicodeProp
    /// Character class (`[...]`, `[^...]`, including `v`-mode nested set expressions).
    CharClass
    /// Quantifier wrapping `child` (`min`, `max`, `unbounded`, `greedy`).
    Quantifier
    /// Capturing group `(...)` or `(?<name>...)` (`capture_idx`, `child`).
    CaptureGroup
    /// Non-capturing group `(?:...)` or modifier group `(?ims-ims:...)` (`child`, `mod_add`, `mod_sub`).
    NonCaptureGroup
    /// Lookaround assertion `(?=...)`, `(?!...)`, `(?<=...)`, `(?<!...)` (`look_ahead`, `look_positive`, `child`).
    Lookaround
    /// Numeric backreference `\N` (`capture_idx`).
    Backref
    /// Named backreference `\k<name>` (`named_idx`).
    NamedBackref
}

/// Kind of one member of a character class (`ParsedPattern.class_items`).
export enum ClassItemKind {
    /// The units (code points with `u` or `v`) `lo` to `hi`: a ClassAtom, or a ClassRange or ClassSetRange.
    Range
    /// A class escape: `lo` is its `ClassEscapeKind` ordinal.
    Escape
    /// `\p{...}` or `\P{...}`: `lo` the property id, `hi` its `RegNode.prop_kind` ordinal, `flags` bit 0 `\P`.
    Property
    /// `\q{...}` (`v`): `hi` alternatives at `ParsedPattern.class_strings[lo ..]`, each its length then its code points.
    Strings
    /// A nested class (`v`): items `lo .. lo + hi`, `flags` as a CharClass node's.
    Nested
}

/// One member of a character class.
export struct ClassItem {
    export kind: ClassItemKind
    export lo: u32
    export hi: u32
    export flags: u8
}

/// CharClass flags (a CharClass node's `flags` and a Nested item's): `[^`.
export const ClassNegated: u8 = 1
/// The `v` grammar's operator between a class's items (`flags & ClassOpMask`): union, `&&` or `--`.
export const ClassOpMask: u8 = 6
/// ClassUnion: the items' union (every class without `v`).
export const ClassUnion: u8 = 0
/// ClassIntersection: `&&` between the items.
export const ClassIntersection: u8 = 2
/// ClassSubtraction: `--` between the items.
export const ClassSubtraction: u8 = 4

/// Flat arena-stored AST node for an ECMA-262 RegExp pattern (consumed by regex compilation). A CharClass keeps its
/// `[` position in `val`, its items `class_items[aux_a .. aux_a + aux_b]` and the `Class*` flags.
export struct RegNode {
    /// Syntax node kind.
    export kind: RegNodeKind
    /// Literal code point/unit, builtin class ordinal, or Unicode property id.
    export val: u32
    /// Auxiliary datum: capture index, child start offset, or modifier mask.
    export aux_a: u32
    /// Auxiliary datum: child count, quantifier max, or modifier sub mask.
    export aux_b: u32
    /// Extra flags: negated / greedy / unbounded / positive / lookahead.
    export flags: u8
    /// Unicode property kind ordinal when `kind == RegNodeKind.UnicodeProp`.
    export prop_kind: u8
}

/// Result of parsing and validating an ECMA-262 RegExp pattern + flags.
export struct ParsedPattern {
    /// Parsed flags.
    export flags: RegexFlags
    /// Total number of capturing parentheses (`NcapturingParens`).
    export capture_count: u32
    /// All named capturing groups in left-to-right declaration order.
    export named_groups: []NamedGroup
    /// Flat node pool; `root` indexes the top-level Disjunction node.
    export nodes: []RegNode
    /// Child node index pool referenced by Sequence / Disjunction nodes.
    export children: []u32
    /// Root node index in `nodes`.
    export root: u32
    /// The members of every character class, each class's contiguous (a nested class's before its parent's).
    export class_items: []ClassItem
    /// The `\q{...}` alternatives of `v` classes: each its length, then its code points.
    export class_strings: []u32
}

/// Parses and validates an ECMAScript RegExp flag string (`d`, `g`, `i`, `m`, `s`, `u`, `v`, `y`).
/// Rejects unknown flags, duplicate flags, and simultaneous `u` + `v` (ECMA-262 22.2.3.1).
// ECMA-262 22.2.3.1 RegExpInitialize / 12.9.5.1 RegularExpressionFlags (sec-regexpinitialize)
export ParseFlags(flags: str): RegexParseError!RegexFlags {
    var f := RegexFlags.Empty()
    bs := flags.AsBytes()
    for i in 0..bs.Len() {
        c := bs[i]
        pos := Trunc[u32](i)
        if c == 0x64 {
            // 'd'
            if f.has_indices {
                fail RegexParseError(kind: RegexErrorKind.DuplicateFlag, pos: pos)
            }
            f.has_indices = true
        } else if c == 0x67 {
            // 'g'
            if f.global {
                fail RegexParseError(kind: RegexErrorKind.DuplicateFlag, pos: pos)
            }
            f.global = true
        } else if c == 0x69 {
            // 'i'
            if f.ignore_case {
                fail RegexParseError(kind: RegexErrorKind.DuplicateFlag, pos: pos)
            }
            f.ignore_case = true
        } else if c == 0x6D {
            // 'm'
            if f.multiline {
                fail RegexParseError(kind: RegexErrorKind.DuplicateFlag, pos: pos)
            }
            f.multiline = true
        } else if c == 0x73 {
            // 's'
            if f.dot_all {
                fail RegexParseError(kind: RegexErrorKind.DuplicateFlag, pos: pos)
            }
            f.dot_all = true
        } else if c == 0x75 {
            // 'u'
            if f.unicode {
                fail RegexParseError(kind: RegexErrorKind.DuplicateFlag, pos: pos)
            }
            if f.unicode_sets {
                fail RegexParseError(kind: RegexErrorKind.IncompatibleFlags, pos: pos)
            }
            f.unicode = true
        } else if c == 0x76 {
            // 'v'
            if f.unicode_sets {
                fail RegexParseError(kind: RegexErrorKind.DuplicateFlag, pos: pos)
            }
            if f.unicode {
                fail RegexParseError(kind: RegexErrorKind.IncompatibleFlags, pos: pos)
            }
            f.unicode_sets = true
        } else if c == 0x79 {
            // 'y'
            if f.sticky {
                fail RegexParseError(kind: RegexErrorKind.DuplicateFlag, pos: pos)
            }
            f.sticky = true
        } else {
            fail RegexParseError(kind: RegexErrorKind.InvalidFlag, pos: pos)
        }
    }
    return f
}

/// Parses and validates an ECMAScript RegExp `pattern` with raw `flags` string.
/// Enforces Annex B (when neither `u` nor `v`), `u` mode, and `v` UnicodeSets mode.
// ECMA-262 22.2.1 Patterns (sec-patterns)
export Parse(a: &Arena, pattern: str, flags: str): ParseError!ParsedPattern from a {
    f := try ParseFlags(flags)
    return try ParseWithFlags(a, pattern, f)
}

/// Validates an ECMAScript RegExp `pattern` and `flags` without returning the AST.
// ECMA-262 22.2.1 Patterns (sec-patterns)
export Validate(a: &Arena, pattern: str, flags: str): ParseError!void {
    _ = try Parse(a, pattern, flags)
}
