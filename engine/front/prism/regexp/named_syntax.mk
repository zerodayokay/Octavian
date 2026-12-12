// Why: an Annex B identity escape must leave the rest of the pattern
// for the normal parser, even when a group name could be parsed there.
// What: the NamedCaptureGroups grammar parameter for non-Unicode patterns.
// How: on the first ambiguous escape, look for an unescaped capture outside
// character classes. Unicode mode and earlier named captures need no scan.

const NamedReferenceLetter: u32 = 0x6B // k
const EscapePrefix: u8 = 0x5C
const ClassOpen: u8 = 0x5B
const ClassClose: u8 = 0x5D
const GroupOpen: u8 = 0x28
const GroupModifier: u8 = 0x3F
const NameOpen: u8 = 0x3C
const PositiveBehind: u8 = 0x3D
const NegativeBehind: u8 = 0x21

// ECMA-262 B.1.2 Patterns (sec-regular-expressions-patterns)
RegexParser.NamedReferences(mut self): bool {
    if self.flags.IsUnicode() || self.named_groups.Len() > 0 {
        return true
    }
    if enabled := self.named_syntax {
        return enabled
    }
    named := ContainsNamedCapture(self.cur.b)
    self.named_syntax = some(named)
    return named
}

ContainsNamedCapture(pattern: []u8): bool {
    var in_class := false
    var escaped := false
    for i in 0..pattern.Len() {
        ch := pattern[i]
        if escaped {
            escaped = false
        } else if ch == EscapePrefix {
            escaped = true
        } else if in_class {
            in_class = ch != ClassClose
        } else if ch == ClassOpen {
            in_class = true
        } else if ch == GroupOpen && pattern.Len() - i >= 4 &&
            pattern[i + 1] == GroupModifier && pattern[i + 2] == NameOpen &&
            pattern[i + 3] != PositiveBehind && pattern[i + 3] != NegativeBehind {
            return true
        }
    }
    return false
}
