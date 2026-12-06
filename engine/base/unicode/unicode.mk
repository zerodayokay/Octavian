// Why: Provides UCD 17.0.0 identifier predicates, RegExp Unicode property lookups, WTF-8/UTF-8 decoding, and ECMA-262 full/locale-sensitive case conversion.
// What: `Layer`, `Version`, `PropKind`, `UnicodeProperty`, identifier/case predicates (`IsIdStart`, `IsIdContinue`, `SimpleCaseFold`, `SimpleUpper`, `IsCased`), property queries (`LookupProperty`, `HasPropertyCodePoint`, `HasStringProperty`), and full case converters (`ToLower*`, `ToUpper*`).
// How: Binary-searches the sorted tables in `tables.mk` and implements Unicode SpecialCasing context checks (`Final_Sigma`, `After_Soft_Dotted`, `After_I`, `More_Above`, `Before_Dot`) over WTF-8 byte slices.

import bits

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + bits.Layer()
}

/// Unicode Character Database version pinned for Octavian.
export const Version: str = UnicodeVersion

/// Property category kind for RegExp Unicode property escapes.
export enum PropKind {
    GeneralCategory
    Script
    ScriptExtensions
    Binary
    StringProp
}

/// Resolved Unicode property descriptor returned by property name/alias lookup.
export struct UnicodeProperty {
    /// Category kind of the resolved property.
    export kind: PropKind
    /// Canonical property id within its kind table.
    export id: u16
}

// Binary-search a sorted interleaved [lo, hi, ...] range slice for cp.
InRanges(rs: []u32, cp: u32): bool {
    count := rs.Len() / 2
    if count == 0 {
        return false
    }
    var lo := 0
    var hi := count
    for lo < hi {
        mid := lo + (hi - lo) / 2
        idx := mid * 2
        r_lo := rs[idx]
        r_hi := rs[idx + 1]
        if cp < r_lo {
            hi = mid
        } else if cp > r_hi {
            lo = mid + 1
        } else {
            return true
        }
    }
    return false
}

// Binary-search a sorted alias name table and return the matching id.
LookupAlias(names: []str, ids: []u16, target: str): ?u16 {
    var lo := 0
    var hi := names.Len()
    for lo < hi {
        mid := lo + (hi - lo) / 2
        k := names[mid]
        if target < k {
            hi = mid
        } else if target > k {
            lo = mid + 1
        } else {
            return some(ids[mid])
        }
    }
    return none
}

// Binary-search a sorted u32 -> u32 table, returning the mapped value or cp itself.
LookupSimpleMap(keys: []u32, vals: []u32, cp: u32): u32 {
    var lo := 0
    var hi := keys.Len()
    for lo < hi {
        mid := lo + (hi - lo) / 2
        k := keys[mid]
        if cp < k {
            hi = mid
        } else if cp > k {
            lo = mid + 1
        } else {
            return vals[mid]
        }
    }
    return cp
}

// Binary-search a sorted u32 -> packed u64 case-mapping table, returning 0 if unmapped.
LookupPackedMap(keys: []u32, vals: []u64, cp: u32): u64 {
    var lo := 0
    var hi := keys.Len()
    for lo < hi {
        mid := lo + (hi - lo) / 2
        k := keys[mid]
        if cp < k {
            hi = mid
        } else if cp > k {
            lo = mid + 1
        } else {
            return vals[mid]
        }
    }
    return 0
}

/// Returns true iff `cp` has Unicode `ID_Start` (UCD 17.0.0).
export IsIdStart(cp: u32): bool {
    return InRanges(IdStartRanges[..], cp)
}

/// Returns true iff `cp` has Unicode `ID_Continue` or is U+200C (ZWNJ) or U+200D (ZWJ) per ECMA-262 12.7.
export IsIdContinue(cp: u32): bool {
    return InRanges(IdContinueRanges[..], cp)
}

/// Returns the simple case folding of `cp` from CaseFolding.txt (statuses C and S) for RegExp `u`/`v` Canonicalize.
export SimpleCaseFold(cp: u32): u32 {
    return LookupSimpleMap(CaseFoldKeys[..], CaseFoldVals[..], cp)
}

/// Returns the simple uppercase mapping of `cp` from UnicodeData.txt for non-Unicode RegExp Canonicalize.
export SimpleUpper(cp: u32): u32 {
    return LookupSimpleMap(SimpleUpperKeys[..], SimpleUpperVals[..], cp)
}

// Binary property IDs matching tables.mk's BinPropNames order.
const BinIdCaseIgnorable: u16 = 7
const BinIdCased: u16 = 8
const BinIdSoftDotted: u16 = 45

/// Returns true iff `cp` has the `Cased` derived core property.
export IsCased(cp: u32): bool {
    return HasBinaryProperty(BinIdCased, cp)
}

/// Returns true iff `cp` has the `Case_Ignorable` derived core property.
export IsCaseIgnorable(cp: u32): bool {
    return HasBinaryProperty(BinIdCaseIgnorable, cp)
}

/// Returns true iff `cp` has the `Soft_Dotted` property.
export IsSoftDotted(cp: u32): bool {
    return HasBinaryProperty(BinIdSoftDotted, cp)
}

/// Returns true iff `cp` has Canonical_Combining_Class == 230 (Above).
export IsCombiningAbove(cp: u32): bool {
    return InRanges(Ccc230Ranges[..], cp)
}

/// Returns true iff `cp` has Canonical_Combining_Class == 0.
export IsCombiningZero(cp: u32): bool {
    if cp > 0x10FFFF {
        return true
    }
    return !InRanges(CccNonZeroRanges[..], cp)
}

/// Resolves a General_Category canonical name or alias (exact ECMA-262 matching).
export LookupGeneralCategory(name: str): ?u16 {
    return LookupAlias(GcAliasNames[..], GcAliasIds[..], name)
}

/// Resolves a Script or Script_Extensions canonical name or alias (exact ECMA-262 matching).
export LookupScript(name: str): ?u16 {
    return LookupAlias(ScriptAliasNames[..], ScriptAliasIds[..], name)
}

/// Resolves an ECMA-262 Table 66 binary property canonical name or alias.
export LookupBinaryProperty(name: str): ?u16 {
    return LookupAlias(BinPropAliasNames[..], BinPropAliasIds[..], name)
}

/// Resolves an ECMA-262 Table 67 property-of-strings name (`Basic_Emoji`, `RGI_Emoji`, etc.).
export LookupStringProperty(name: str): ?u16 {
    for i in 0..StringPropNames.Len() {
        if StringPropNames[i] == name {
            return some(Trunc[u16](i))
        }
    }
    return none
}

/// Resolves `\p{prop=val}` property expressions (`General_Category`/`gc`, `Script`/`sc`, `Script_Extensions`/`scx`).
export LookupProperty(prop_name: str, val_name: str): ?UnicodeProperty {
    if prop_name == "General_Category" || prop_name == "gc" {
        id := LookupGeneralCategory(val_name) else { return none }
        return some(UnicodeProperty(kind: PropKind.GeneralCategory, id: id))
    }
    if prop_name == "Script" || prop_name == "sc" {
        id := LookupScript(val_name) else { return none }
        return some(UnicodeProperty(kind: PropKind.Script, id: id))
    }
    if prop_name == "Script_Extensions" || prop_name == "scx" {
        id := LookupScript(val_name) else { return none }
        return some(UnicodeProperty(kind: PropKind.ScriptExtensions, id: id))
    }
    return none
}

/// Resolves lone `\p{name}` property expressions (binary properties, General_Category values, or properties of strings).
export LookupLoneProperty(name: str): ?UnicodeProperty {
    if id := LookupBinaryProperty(name) {
        return some(UnicodeProperty(kind: PropKind.Binary, id: id))
    }
    if id := LookupGeneralCategory(name) {
        return some(UnicodeProperty(kind: PropKind.GeneralCategory, id: id))
    }
    if id := LookupStringProperty(name) {
        return some(UnicodeProperty(kind: PropKind.StringProp, id: id))
    }
    return none
}

// Shared empty u32 slice constant for out-of-range or empty-range returns.
const EmptyU32: [0]u32 = []

/// Returns the static `[lo, hi, ...]` range slice for General_Category `gc_id`.
export GeneralCategoryRanges(gc_id: u16): []u32 {
    idx := int(gc_id)
    if idx >= GcRangeStarts.Len() {
        return (&EmptyU32)[..]
    }
    s := int(GcRangeStarts[idx])
    l := int(GcRangeLens[idx])
    return (&GcRangePool)[s..s + l]
}

/// Returns the static `[lo, hi, ...]` range slice for Script `sc_id`.
export ScriptRanges(sc_id: u16): []u32 {
    idx := int(sc_id)
    if idx >= ScriptRangeStarts.Len() {
        return (&EmptyU32)[..]
    }
    s := int(ScriptRangeStarts[idx])
    l := int(ScriptRangeLens[idx])
    return (&ScriptRangePool)[s..s + l]
}

/// Returns the static `[lo, hi, ...]` range slice for Script_Extensions `sc_id`.
export ScriptExtensionRanges(sc_id: u16): []u32 {
    idx := int(sc_id)
    if idx >= ScxRangeStarts.Len() {
        return (&EmptyU32)[..]
    }
    s := int(ScxRangeStarts[idx])
    l := int(ScxRangeLens[idx])
    return (&ScxRangePool)[s..s + l]
}

/// Returns the static `[lo, hi, ...]` range slice for binary property `bin_id`.
export BinaryPropertyRanges(bin_id: u16): []u32 {
    idx := int(bin_id)
    if idx >= BinPropRangeStarts.Len() {
        return (&EmptyU32)[..]
    }
    s := int(BinPropRangeStarts[idx])
    l := int(BinPropRangeLens[idx])
    return (&BinPropRangePool)[s..s + l]
}

/// Returns the static `[lo, hi, ...]` single-code-point range slice for `Basic_Emoji`.
export BasicEmojiSingleRanges(): []u32 {
    return (&BasicEmojiRanges)[..]
}

/// Returns true iff `cp` belongs to General_Category `gc_id`.
export InGeneralCategory(gc_id: u16, cp: u32): bool {
    return InRanges(GeneralCategoryRanges(gc_id), cp)
}

/// Returns true iff `cp` has Script `sc_id`.
export InScript(sc_id: u16, cp: u32): bool {
    return InRanges(ScriptRanges(sc_id), cp)
}

/// Returns true iff `cp` has Script_Extensions containing `sc_id`.
export InScriptExtension(sc_id: u16, cp: u32): bool {
    return InRanges(ScriptExtensionRanges(sc_id), cp)
}

/// Returns true iff `cp` has binary property `bin_id`.
export HasBinaryProperty(bin_id: u16, cp: u32): bool {
    return InRanges(BinaryPropertyRanges(bin_id), cp)
}

/// Returns true iff `prop` is a property of strings (ECMA-262 Table 67).
export IsStringProperty(prop: UnicodeProperty): bool {
    return prop.kind == PropKind.StringProp
}

/// Returns the `[lo, hi, ...]` single-code-point range slice for `prop` (empty for multi-cp-only string properties).
export PropertyRanges(prop: UnicodeProperty): []u32 {
    return match prop.kind {
        .GeneralCategory { GeneralCategoryRanges(prop.id) }
        .Script { ScriptRanges(prop.id) }
        .ScriptExtensions { ScriptExtensionRanges(prop.id) }
        .Binary { BinaryPropertyRanges(prop.id) }
        .StringProp {
            if prop.id == 0 || prop.id == 6 { (&BasicEmojiRanges)[..] } else { (&EmptyU32)[..] }
        }
    }
}

/// Returns true iff single code point `cp` matches `prop` (`Basic_Emoji` and `RGI_Emoji` also match singletons).
export HasPropertyCodePoint(prop: UnicodeProperty, cp: u32): bool {
    return match prop.kind {
        .GeneralCategory { InGeneralCategory(prop.id, cp) }
        .Script { InScript(prop.id, cp) }
        .ScriptExtensions { InScriptExtension(prop.id, cp) }
        .Binary { HasBinaryProperty(prop.id, cp) }
        .StringProp {
            if prop.id == 0 || prop.id == 6 { InRanges(BasicEmojiRanges[..], cp) } else { false }
        }
    }
}

// Compares two code point slices lexicographically (<0, 0, >0).
CompareCpSlices(a_s: []u32, b_s: []u32): int {
    n := if a_s.Len() < b_s.Len() { a_s.Len() } else { b_s.Len() }
    for i in 0..n {
        if a_s[i] < b_s[i] {
            return -1
        }
        if a_s[i] > b_s[i] {
            return 1
        }
    }
    if a_s.Len() < b_s.Len() {
        return -1
    }
    if a_s.Len() > b_s.Len() {
        return 1
    }
    return 0
}

// Binary-searches multi-codepoint sequences of string property `pidx` (0..5).
InStringPropSeqs(pidx: int, cps: []u32): bool {
    if pidx < 0 || pidx >= 6 {
        return false
    }
    first := int(EmojiPropSeqFirst[pidx])
    count := int(EmojiPropSeqCount[pidx])
    var lo := 0
    var hi := count
    for lo < hi {
        mid := lo + (hi - lo) / 2
        idx := first + mid
        s := int(EmojiSeqStarts[idx])
        e := int(EmojiSeqStarts[idx + 1])
        cmp := CompareCpSlices(cps, EmojiSeqPool[s..e])
        if cmp < 0 {
            hi = mid
        } else if cmp > 0 {
            lo = mid + 1
        } else {
            return true
        }
    }
    return false
}

/// Returns the number of multi-codepoint sequences stored for string property `prop_id` (0..5; 6 sums 0..5).
export StringPropertySeqCount(prop_id: u16): int {
    idx := int(prop_id)
    if idx < 6 {
        return int(EmojiPropSeqCount[idx])
    }
    if idx == 6 {
        var sum := 0
        for i in 0..6 {
            sum = sum + int(EmojiPropSeqCount[i])
        }
        return sum
    }
    return 0
}

/// Returns the `i`-th multi-codepoint sequence slice for string property `prop_id` (empty if out of bounds).
export StringPropertySeqAt(prop_id: u16, i: int): []u32 {
    if i < 0 {
        return (&EmptyU32)[..]
    }
    idx := int(prop_id)
    if idx < 6 {
        if i >= int(EmojiPropSeqCount[idx]) {
            return (&EmptyU32)[..]
        }
        seq_idx := int(EmojiPropSeqFirst[idx]) + i
        s := int(EmojiSeqStarts[seq_idx])
        e := int(EmojiSeqStarts[seq_idx + 1])
        return (&EmojiSeqPool)[s..e]
    }
    if idx == 6 {
        var rem := i
        for p in 0..6 {
            cnt := int(EmojiPropSeqCount[p])
            if rem < cnt {
                seq_idx := int(EmojiPropSeqFirst[p]) + rem
                s := int(EmojiSeqStarts[seq_idx])
                e := int(EmojiSeqStarts[seq_idx + 1])
                return (&EmojiSeqPool)[s..e]
            }
            rem = rem - cnt
        }
    }
    return (&EmptyU32)[..]
}

/// Returns true iff code point sequence `cps` belongs to string property `prop_id` (ECMA-262 Table 67).
export HasStringProperty(prop_id: u16, cps: []u32): bool {
    if cps.Len() == 0 {
        return false
    }
    idx := int(prop_id)
    if cps.Len() == 1 {
        if idx == 0 || idx == 6 {
            return InRanges(BasicEmojiRanges[..], cps[0])
        }
        return false
    }
    if idx < 6 {
        return InStringPropSeqs(idx, cps)
    }
    if idx == 6 {
        for p in 0..6 {
            if InStringPropSeqs(p, cps) {
                return true
            }
        }
    }
    return false
}

// Decodes one WTF-8/UTF-8 sequence starting at b[i], returning (cp, byte_len, is_valid_utf8).
DecodeWtf8At(b: []u8, i: int): (cp: u32, n: int, valid: bool) {
    lead := u32(b[i])
    if lead < 0x80 {
        return (cp: lead, n: 1, valid: true)
    }
    if lead >= 0xC2 && lead <= 0xDF && i + 1 < b.Len() {
        b1 := u32(b[i + 1])
        if (b1 & 0xC0) == 0x80 {
            return (cp: ((lead & 0x1F) << 6) | (b1 & 0x3F), n: 2, valid: true)
        }
    }
    if lead >= 0xE0 && lead <= 0xEF && i + 2 < b.Len() {
        b1 := u32(b[i + 1])
        b2 := u32(b[i + 2])
        if (b1 & 0xC0) == 0x80 && (b2 & 0xC0) == 0x80 {
            cp := ((lead & 0x0F) << 12) | ((b1 & 0x3F) << 6) | (b2 & 0x3F)
            if cp >= 0x800 {
                is_surr := cp >= 0xD800 && cp <= 0xDFFF
                return (cp: cp, n: 3, valid: !is_surr)
            }
        }
    }
    if lead >= 0xF0 && lead <= 0xF4 && i + 3 < b.Len() {
        b1 := u32(b[i + 1])
        b2 := u32(b[i + 2])
        b3 := u32(b[i + 3])
        if (b1 & 0xC0) == 0x80 && (b2 & 0xC0) == 0x80 && (b3 & 0xC0) == 0x80 {
            cp := ((lead & 0x07) << 18) | ((b1 & 0x3F) << 12) | ((b2 & 0x3F) << 6) | (b3 & 0x3F)
            if cp >= 0x10000 && cp <= 0x10FFFF {
                return (cp: cp, n: 4, valid: true)
            }
        }
    }
    return (cp: lead, n: 1, valid: false)
}

// Decodes one WTF-8/UTF-8 sequence ending at b[end], returning (cp, byte_len, valid).
DecodeWtf8Before(b: []u8, end: int): (cp: u32, n: int, valid: bool) {
    if end <= 0 {
        return (cp: 0, n: 0, valid: false)
    }
    var start := end - 1
    var steps := 0
    for start > 0 && steps < 3 && (b[start] & 0xC0) == 0x80 {
        start = start - 1
        steps = steps + 1
    }
    dec := DecodeWtf8At(b, start)
    if start + dec.n == end {
        return dec
    }
    return (cp: u32(b[end - 1]), n: 1, valid: false)
}

// Appends scalar `cp` encoded as UTF-8 to byte list `out`.
PushUtf8Cp(out: mut List[u8], cp: u32): OutOfMemory!void {
    if cp < 0x80 {
        try out.Push(Trunc[u8](cp))
    } else if cp < 0x800 {
        try out.Push(Trunc[u8](0xC0 | (cp >> 6)))
        try out.Push(Trunc[u8](0x80 | (cp & 0x3F)))
    } else if cp < 0x10000 {
        try out.Push(Trunc[u8](0xE0 | (cp >> 12)))
        try out.Push(Trunc[u8](0x80 | ((cp >> 6) & 0x3F)))
        try out.Push(Trunc[u8](0x80 | (cp & 0x3F)))
    } else {
        try out.Push(Trunc[u8](0xF0 | (cp >> 18)))
        try out.Push(Trunc[u8](0x80 | ((cp >> 12) & 0x3F)))
        try out.Push(Trunc[u8](0x80 | ((cp >> 6) & 0x3F)))
        try out.Push(Trunc[u8](0x80 | (cp & 0x3F)))
    }
}

// Appends packed 1..3 scalars from `packed` into byte list `out`.
PushPackedCps(out: mut List[u8], packed: u64): OutOfMemory!void {
    c0 := Trunc[u32](packed & 0x1FFFFF)
    c1 := Trunc[u32]((packed >> 21) & 0x1FFFFF)
    c2 := Trunc[u32]((packed >> 42) & 0x1FFFFF)
    if c0 != 0 {
        try PushUtf8Cp(out, c0)
    }
    if c1 != 0 {
        try PushUtf8Cp(out, c1)
    }
    if c2 != 0 {
        try PushUtf8Cp(out, c2)
    }
}

// Checks Unicode SpecialCasing Final_Sigma context at b[pos..next_pos] for U+03A3.
IsFinalSigma(b: []u8, pos: int, next_pos: int): bool {
    var before_cased := false
    var p := pos
    for p > 0 {
        dec := DecodeWtf8Before(b, p)
        if dec.n == 0 {
            break
        }
        p = p - dec.n
        if !dec.valid {
            break
        }
        if IsCased(dec.cp) {
            before_cased = true
            break
        }
        if !IsCaseIgnorable(dec.cp) {
            break
        }
    }
    if !before_cased {
        return false
    }
    var q := next_pos
    for q < b.Len() {
        dec := DecodeWtf8At(b, q)
        q = q + dec.n
        if !dec.valid {
            break
        }
        if IsCased(dec.cp) {
            return false
        }
        if !IsCaseIgnorable(dec.cp) {
            break
        }
    }
    return true
}

// Checks Unicode SpecialCasing After_Soft_Dotted context before byte offset `pos`.
IsAfterSoftDotted(b: []u8, pos: int): bool {
    var p := pos
    for p > 0 {
        dec := DecodeWtf8Before(b, p)
        if dec.n == 0 {
            break
        }
        p = p - dec.n
        if !dec.valid {
            break
        }
        if IsSoftDotted(dec.cp) {
            return true
        }
        if IsCombiningZero(dec.cp) || IsCombiningAbove(dec.cp) {
            return false
        }
    }
    return false
}

// Checks Unicode SpecialCasing After_I context before byte offset `pos`.
IsAfterI(b: []u8, pos: int): bool {
    var p := pos
    for p > 0 {
        dec := DecodeWtf8Before(b, p)
        if dec.n == 0 {
            break
        }
        p = p - dec.n
        if !dec.valid {
            break
        }
        if dec.cp == 0x0049 {
            return true
        }
        if IsCombiningZero(dec.cp) || IsCombiningAbove(dec.cp) {
            return false
        }
    }
    return false
}

// Checks Unicode SpecialCasing More_Above context after byte offset `next_pos`.
IsMoreAbove(b: []u8, next_pos: int): bool {
    var q := next_pos
    for q < b.Len() {
        dec := DecodeWtf8At(b, q)
        q = q + dec.n
        if !dec.valid {
            break
        }
        if IsCombiningAbove(dec.cp) {
            return true
        }
        if IsCombiningZero(dec.cp) {
            return false
        }
    }
    return false
}

// Checks Unicode SpecialCasing Before_Dot context after byte offset `next_pos`.
IsBeforeDot(b: []u8, next_pos: int): bool {
    var q := next_pos
    for q < b.Len() {
        dec := DecodeWtf8At(b, q)
        q = q + dec.n
        if !dec.valid {
            break
        }
        if dec.cp == 0x0307 {
            return true
        }
        if IsCombiningZero(dec.cp) || IsCombiningAbove(dec.cp) {
            return false
        }
    }
    return false
}

// Locale kind constants for SpecialCasing language-sensitive rules.
const LocDefault: int = 0
const LocTurkic: int = 1
const LocLithuanian: int = 2

// Parses primary language subtag of a BCP 47 tag into LocDefault / LocTurkic / LocLithuanian.
ParseCaseLocale(locale: str): int {
    bs := locale.AsBytes()
    var end := 0
    for end < bs.Len() && bs[end] != 45 && bs[end] != 95 {
        end = end + 1
    }
    if end != 2 {
        return LocDefault
    }
    c0 := if bs[0] >= 65 && bs[0] <= 90 { bs[0] + 32 } else { bs[0] }
    c1 := if bs[1] >= 65 && bs[1] <= 90 { bs[1] + 32 } else { bs[1] }
    if (c0 == 116 && c1 == 114) || (c0 == 97 && c1 == 122) {
        return LocTurkic
    }
    if c0 == 108 && c1 == 116 {
        return LocLithuanian
    }
    return LocDefault
}

/// Converts WTF-8 byte slice `b` to lowercase using ECMA-262 / Unicode 17.0.0 full case mappings
/// and SpecialCasing rules (including Greek Final_Sigma and optional `tr`/`az`/`lt` locale),
/// preserving lone surrogates in place.
export ToLowerWtf8Bytes(a: &Arena, b: []u8, locale: str): OutOfMemory![]u8 from a {
    loc := ParseCaseLocale(locale)
    var out := List[u8].New(a)
    var i := 0
    for i < b.Len() {
        c := b[i]
        if c < 0x80 {
            if c == 0x49 && loc == LocTurkic {
                if IsBeforeDot(b, i + 1) {
                    try out.Push(0x69)
                } else {
                    try PushUtf8Cp(mut out, 0x0131)
                }
            } else if c == 0x49 && loc == LocLithuanian && IsMoreAbove(b, i + 1) {
                try out.Push(0x69)
                try PushUtf8Cp(mut out, 0x0307)
            } else if c == 0x4A && loc == LocLithuanian && IsMoreAbove(b, i + 1) {
                try out.Push(0x6A)
                try PushUtf8Cp(mut out, 0x0307)
            } else if c >= 0x41 && c <= 0x5A {
                try out.Push(c + 0x20)
            } else {
                try out.Push(c)
            }
            i = i + 1
            continue
        }
        dec := DecodeWtf8At(b, i)
        next_i := i + dec.n
        if !dec.valid {
            for k in i..next_i {
                try out.Push(b[k])
            }
            i = next_i
            continue
        }
        cp := dec.cp
        if cp == 0x03A3 && IsFinalSigma(b, i, next_i) {
            try PushUtf8Cp(mut out, 0x03C2)
            i = next_i
            continue
        }
        if loc == LocTurkic {
            if cp == 0x0130 {
                try out.Push(0x69)
                i = next_i
                continue
            }
            if cp == 0x0307 && IsAfterI(b, i) {
                i = next_i
                continue
            }
        } else if loc == LocLithuanian {
            if cp == 0x012E && IsMoreAbove(b, next_i) {
                try PushUtf8Cp(mut out, 0x012F)
                try PushUtf8Cp(mut out, 0x0307)
                i = next_i
                continue
            }
            if cp == 0x00CC {
                try PushUtf8Cp(mut out, 0x0069)
                try PushUtf8Cp(mut out, 0x0307)
                try PushUtf8Cp(mut out, 0x0300)
                i = next_i
                continue
            }
            if cp == 0x00CD {
                try PushUtf8Cp(mut out, 0x0069)
                try PushUtf8Cp(mut out, 0x0307)
                try PushUtf8Cp(mut out, 0x0301)
                i = next_i
                continue
            }
            if cp == 0x0128 {
                try PushUtf8Cp(mut out, 0x0069)
                try PushUtf8Cp(mut out, 0x0307)
                try PushUtf8Cp(mut out, 0x0303)
                i = next_i
                continue
            }
        }
        packed := LookupPackedMap(LowerMapKeys[..], LowerMapVals[..], cp)
        if packed != 0 {
            try PushPackedCps(mut out, packed)
        } else {
            for k in i..next_i {
                try out.Push(b[k])
            }
        }
        i = next_i
    }
    return out.Done()[..]
}

/// Converts WTF-8 byte slice `b` to uppercase using ECMA-262 / Unicode 17.0.0 full case mappings
/// and SpecialCasing rules (including multi-scalar expansions and optional `tr`/`az`/`lt` locale),
/// preserving lone surrogates in place.
export ToUpperWtf8Bytes(a: &Arena, b: []u8, locale: str): OutOfMemory![]u8 from a {
    loc := ParseCaseLocale(locale)
    var out := List[u8].New(a)
    var i := 0
    for i < b.Len() {
        c := b[i]
        if c < 0x80 {
            if c == 0x69 && loc == LocTurkic {
                try PushUtf8Cp(mut out, 0x0130)
            } else if c >= 0x61 && c <= 0x7A {
                try out.Push(c - 0x20)
            } else {
                try out.Push(c)
            }
            i = i + 1
            continue
        }
        dec := DecodeWtf8At(b, i)
        next_i := i + dec.n
        if !dec.valid {
            for k in i..next_i {
                try out.Push(b[k])
            }
            i = next_i
            continue
        }
        cp := dec.cp
        if loc == LocLithuanian && cp == 0x0307 && IsAfterSoftDotted(b, i) {
            i = next_i
            continue
        }
        packed := LookupPackedMap(UpperMapKeys[..], UpperMapVals[..], cp)
        if packed != 0 {
            try PushPackedCps(mut out, packed)
        } else {
            for k in i..next_i {
                try out.Push(b[k])
            }
        }
        i = next_i
    }
    return out.Done()[..]
}

/// Converts valid UTF-8 `s` to lowercase using ECMA-262 / Unicode 17.0.0 full case mappings.
export ToLowerFull(a: &Arena, s: str): OutOfMemory!str from a {
    return try ToLowerLocale(a, s, "")
}

/// Converts valid UTF-8 `s` to uppercase using ECMA-262 / Unicode 17.0.0 full case mappings.
export ToUpperFull(a: &Arena, s: str): OutOfMemory!str from a {
    return try ToUpperLocale(a, s, "")
}

/// Converts valid UTF-8 `s` to lowercase with locale-sensitive SpecialCasing (`tr`, `az`, `lt`).
export ToLowerLocale(a: &Arena, s: str, locale: str): OutOfMemory!str from a {
    bytes := try ToLowerWtf8Bytes(a, s.AsBytes(), locale)
    return str.From(bytes) else {
        // Fallback copy when an unusual invalid sequence appeared; preserves memory safety.
        return try a.Dup(s)
    }
}

/// Converts valid UTF-8 `s` to uppercase with locale-sensitive SpecialCasing (`tr`, `az`, `lt`).
export ToUpperLocale(a: &Arena, s: str, locale: str): OutOfMemory!str from a {
    bytes := try ToUpperWtf8Bytes(a, s.AsBytes(), locale)
    return str.From(bytes) else {
        return try a.Dup(s)
    }
}
