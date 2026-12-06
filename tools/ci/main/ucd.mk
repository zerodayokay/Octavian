// Why: Parses Unicode 17.0.0 UCD data files and drives `oct_ci ucd` generation and reproducibility checks for `engine/base/unicode/tables.mk`.
// What: `UcdArgs`, `CpRange`, `AliasPair`, `CaseEntry`, `SimpleEntry`, `ScriptInfo`, `ScxRule`, `EmojiSeq`, `ParseUcdArgs`, `CoalesceRanges`, `WriteU32List`, `WriteU16List`, `WriteU64List`, `WriteStrList`, `WriteRanges`, `RunUcdCommand`, and `RunUcdCheck`.
// How: Defines ECMA-262 General_Category, Script, Binary Property, and Properties-of-Strings lookup tables and helper codecs/emitters used by `GenerateUcdTables` in `ucd_gen.mk`.

import std.fs

error BadUcdData

type UcdError = IoError | BadUcdData | OutOfMemory

// CLI options for `oct_ci ucd`.
struct UcdArgs {
    root: str
    data_dir: str
    out_path: str
    check: bool
    show_help: bool
}

// A single code point range [lo, hi] inclusive.
struct CpRange {
    lo: u32
    hi: u32
}

// An alias entry mapping an alias string to a canonical table id.
struct AliasPair {
    name: str
    id: u16
}

// A case-mapping entry mapping a source scalar to 1..3 destination scalars.
struct CaseEntry {
    cp: u32
    packed: u64
}

// A simple 1-to-1 scalar mapping entry.
struct SimpleEntry {
    cp: u32
    dst: u32
}

// A script name entry from PropertyValueAliases.txt.
struct ScriptInfo {
    long_name: str
    short_name: str
    extra: str
}

// A ScriptExtensions entry mapping a code point range to a list of script indices.
struct ScxRule {
    lo: u32
    hi: u32
    scripts: List[u16]
}

// A multi-codepoint emoji sequence.
struct EmojiSeq {
    cps: List[u32]
}

// Number of code points in Unicode (0x000000..0x10FFFF).
const NumCodePoints: int = 0x110000

// Number of leaf General_Category values (Lu..Cn) and total including 8 grouped classes.
const NumGcLeaf: int = 30
const NumGcTotal: int = 38

// Number of ECMA-262 Table 66 binary properties.
const NumBinProps: int = 53

// Indices of special binary properties in the 53-property table.
const BinPropAscii: int = 0
const BinPropAny: int = 3
const BinPropAssigned: int = 4
const BinPropBidiMirrored: int = 6
const BinPropCwkcf: int = 12
const BinPropDefaultIgnorable: int = 16
const BinPropIdContinue: int = 31
const BinPropIdStart: int = 32

// Canonical short names for the 30 leaf General_Category values.
const GcLeafShort: [30]str = [
    "Lu", "Ll", "Lt", "Lm", "Lo",
    "Mn", "Mc", "Me",
    "Nd", "Nl", "No",
    "Pc", "Pd", "Ps", "Pe", "Pi", "Pf", "Po",
    "Sm", "Sc", "Sk", "So",
    "Zs", "Zl", "Zp",
    "Cc", "Cf", "Cs", "Co", "Cn",
]

// Canonical names for all 38 General_Category entries (30 leaf + 8 grouped).
const GcAllShort: [38]str = [
    "Lu", "Ll", "Lt", "Lm", "Lo",
    "Mn", "Mc", "Me",
    "Nd", "Nl", "No",
    "Pc", "Pd", "Ps", "Pe", "Pi", "Pf", "Po",
    "Sm", "Sc", "Sk", "So",
    "Zs", "Zl", "Zp",
    "Cc", "Cf", "Cs", "Co", "Cn",
    "LC", "L", "M", "N", "P", "S", "Z", "C",
]

// Canonical names for the 53 ECMA-262 Table 66 binary properties.
const BinPropNames: [53]str = [
    "ASCII",
    "ASCII_Hex_Digit",
    "Alphabetic",
    "Any",
    "Assigned",
    "Bidi_Control",
    "Bidi_Mirrored",
    "Case_Ignorable",
    "Cased",
    "Changes_When_Casefolded",
    "Changes_When_Casemapped",
    "Changes_When_Lowercased",
    "Changes_When_NFKC_Casefolded",
    "Changes_When_Titlecased",
    "Changes_When_Uppercased",
    "Dash",
    "Default_Ignorable_Code_Point",
    "Deprecated",
    "Diacritic",
    "Emoji",
    "Emoji_Component",
    "Emoji_Modifier",
    "Emoji_Modifier_Base",
    "Emoji_Presentation",
    "Extended_Pictographic",
    "Extender",
    "Grapheme_Base",
    "Grapheme_Extend",
    "Hex_Digit",
    "IDS_Binary_Operator",
    "IDS_Trinary_Operator",
    "ID_Continue",
    "ID_Start",
    "Ideographic",
    "Join_Control",
    "Logical_Order_Exception",
    "Lowercase",
    "Math",
    "Noncharacter_Code_Point",
    "Pattern_Syntax",
    "Pattern_White_Space",
    "Quotation_Mark",
    "Radical",
    "Regional_Indicator",
    "Sentence_Terminal",
    "Soft_Dotted",
    "Terminal_Punctuation",
    "Unified_Ideograph",
    "Uppercase",
    "Variation_Selector",
    "White_Space",
    "XID_Continue",
    "XID_Start",
]

// Canonical names for the 7 ECMA-262 Table 67 properties of strings.
const StringPropOrder: [7]str = [
    "Basic_Emoji",
    "Emoji_Keycap_Sequence",
    "RGI_Emoji_Modifier_Sequence",
    "RGI_Emoji_Flag_Sequence",
    "RGI_Emoji_Tag_Sequence",
    "RGI_Emoji_ZWJ_Sequence",
    "RGI_Emoji",
]

// ParseUcdArgs parses arguments after `oct_ci ucd`.
ParseUcdArgs(args: []str): BadArgs!UcdArgs from args {
    var root := "."
    var data_dir := ""
    var out_path := ""
    var check := false
    var show_help := false
    var i := 0
    for i < args.Len() {
        arg := args[i]
        if arg == "-h" || arg == "--help" {
            show_help = true
            i = i + 1
        } else if arg == "--check" {
            check = true
            i = i + 1
        } else if arg == "--root" {
            if i + 1 >= args.Len() || args[i + 1].Len() == 0 {
                fail BadArgs
            }
            root = args[i + 1]
            i = i + 2
        } else if HasPrefix(arg, "--root=") {
            root = arg[7..arg.Len()]
            if root.Len() == 0 {
                fail BadArgs
            }
            i = i + 1
        } else if arg == "--data" {
            if i + 1 >= args.Len() || args[i + 1].Len() == 0 {
                fail BadArgs
            }
            data_dir = args[i + 1]
            i = i + 2
        } else if HasPrefix(arg, "--data=") {
            data_dir = arg[7..arg.Len()]
            if data_dir.Len() == 0 {
                fail BadArgs
            }
            i = i + 1
        } else if arg == "--out" {
            if i + 1 >= args.Len() || args[i + 1].Len() == 0 {
                fail BadArgs
            }
            out_path = args[i + 1]
            i = i + 2
        } else if HasPrefix(arg, "--out=") {
            out_path = arg[6..arg.Len()]
            if out_path.Len() == 0 {
                fail BadArgs
            }
            i = i + 1
        } else {
            fail BadArgs
        }
    }
    return UcdArgs(root: root, data_dir: data_dir, out_path: out_path, check: check, show_help: show_help)
}

// ReadUcdFile reads a required UCD file from disk.
ReadUcdFile(a: &Arena, io: Io, path: str): UcdError!str from a {
    return fs.ReadText(a, io, path) else e {
        match e {
            OutOfMemory { fail OutOfMemory }
            _ { fail IoError }
        }
    }
}

// StripUcdComment strips `# ...` from a UCD line and trims horizontal/newline whitespace.
StripUcdComment(line: str): str from line {
    hash := FindByte(line, ByteHash)
    s := if hash >= 0 { line[0..hash] } else { line }
    return TrimAll(s)
}

// SplitSemi splits s on `;` and trims each field.
SplitSemi(a: &Arena, s: str): OutOfMemory!List[str] from a {
    var out := List[str].New(a)
    bs := s.AsBytes()
    var start := 0
    var i := 0
    for i <= bs.Len() {
        if i == bs.Len() || bs[i] == 59 {
            part := TrimAll(s[start..i])
            try out.Push(try DupStr(a, part))
            start = i + 1
        }
        i = i + 1
    }
    return out
}

// SplitWs splits s on ASCII spaces and tabs, skipping empty segments.
SplitWs(a: &Arena, s: str): OutOfMemory!List[str] from a {
    var out := List[str].New(a)
    bs := s.AsBytes()
    var i := 0
    for i < bs.Len() {
        for i < bs.Len() && IsSpace(bs[i]) {
            i = i + 1
        }
        if i >= bs.Len() {
            break
        }
        start := i
        for i < bs.Len() && !IsSpace(bs[i]) {
            i = i + 1
        }
        try out.Push(try DupStr(a, s[start..i]))
    }
    return out
}

// ParseHexU32 parses a non-empty hex code point into u32.
ParseHexU32(s: str): ?u32 {
    bs := s.AsBytes()
    if bs.Len() == 0 || bs.Len() > 8 {
        return none
    }
    var v: u32 = 0
    for b in bs {
        var d: u32 = 0
        if b >= ByteZero && b <= ByteNine {
            d = u32(b - ByteZero)
        } else if b >= ByteLowerA && b <= ByteLowerF {
            d = u32(b - ByteLowerA + 10)
        } else if b >= ByteUpperA && b <= ByteUpperF {
            d = u32(b - ByteUpperA + 10)
        } else {
            return none
        }
        v = (v << 4) | d
    }
    return some(v)
}

// ParseCp parses a valid Unicode scalar/codepoint (0..=0x10FFFF).
ParseCp(s: str): ?u32 {
    v := ParseHexU32(s) else { return none }
    if v > 0x10FFFF {
        return none
    }
    return some(v)
}

// ParseCpRange parses `XXXX` or `XXXX..YYYY` into an inclusive [lo, hi] range.
ParseCpRange(s: str): ?CpRange {
    dots := FindSub(s, "..", 0)
    if dots < 0 {
        cp := ParseCp(s) else { return none }
        return some(CpRange(lo: cp, hi: cp))
    }
    lo := ParseCp(TrimAll(s[0..dots])) else { return none }
    hi := ParseCp(TrimAll(s[dots + 2..s.Len()])) else { return none }
    if lo > hi {
        return none
    }
    return some(CpRange(lo: lo, hi: hi))
}

// ParseCpSeq parses space-separated hex code points and packs 1..3 into u64.
ParsePackedCps(a: &Arena, s: str): UcdError!u64 {
    toks := try SplitWs(a, s)
    if toks.Len() == 0 || toks.Len() > 3 {
        fail BadUcdData
    }
    var packed: u64 = 0
    var shift: u64 = 0
    for tok in toks.Items() {
        cp := ParseCp(tok) else { fail BadUcdData }
        packed = packed | (u64(cp) << shift)
        shift = shift + 21
    }
    return packed
}

// EncodeUtf8Cp encodes a scalar cp into buf and returns byte length (0 if surrogate/invalid).
EncodeUtf8Cp(cp: u32, buf: mut [4]u8): int {
    if cp < 0x80 {
        buf[0] = Trunc[u8](cp)
        return 1
    }
    if cp < 0x800 {
        buf[0] = Trunc[u8](0xC0 | (cp >> 6))
        buf[1] = Trunc[u8](0x80 | (cp & 0x3F))
        return 2
    }
    if cp >= 0xD800 && cp <= 0xDFFF {
        return 0
    }
    if cp < 0x10000 {
        buf[0] = Trunc[u8](0xE0 | (cp >> 12))
        buf[1] = Trunc[u8](0x80 | ((cp >> 6) & 0x3F))
        buf[2] = Trunc[u8](0x80 | (cp & 0x3F))
        return 3
    }
    if cp <= 0x10FFFF {
        buf[0] = Trunc[u8](0xF0 | (cp >> 18))
        buf[1] = Trunc[u8](0x80 | ((cp >> 12) & 0x3F))
        buf[2] = Trunc[u8](0x80 | ((cp >> 6) & 0x3F))
        buf[3] = Trunc[u8](0x80 | (cp & 0x3F))
        return 4
    }
    return 0
}

// AppendUtf8Cp appends scalar cp as UTF-8 bytes to Text.
AppendUtf8Cp(t: mut Text, cp: u32): OutOfMemory!void {
    var buf: [4]u8 = [0; 4]
    n := EncodeUtf8Cp(cp, mut buf)
    if n == 0 {
        return
    }
    s := str.From(buf[0..n]) else { return }
    try t.Push(s)
}

// DecodeUtf8At decodes one scalar from b at index i, returning (cp, byte_len).
DecodeUtf8At(b: []u8, i: int): (cp: u32, n: int) {
    lead := u32(b[i])
    if lead < 0x80 {
        return (cp: lead, n: 1)
    }
    if lead < 0xE0 && i + 1 < b.Len() {
        return (cp: ((lead & 0x1F) << 6) | (u32(b[i + 1]) & 0x3F), n: 2)
    }
    if lead < 0xF0 && i + 2 < b.Len() {
        return (cp: ((lead & 0x0F) << 12) | ((u32(b[i + 1]) & 0x3F) << 6) | (u32(b[i + 2]) & 0x3F), n: 3)
    }
    if i + 3 < b.Len() {
        return (cp: ((lead & 0x07) << 18) | ((u32(b[i + 1]) & 0x3F) << 12) | ((u32(b[i + 2]) & 0x3F) << 6) | (u32(b[i + 3]) & 0x3F), n: 4)
    }
    return (cp: lead, n: 1)
}

// FindGcLeafIndex returns 0..29 for a leaf General_Category short name, or -1.
FindGcLeafIndex(short_name: str): int {
    for i in 0..NumGcLeaf {
        if GcLeafShort[i] == short_name {
            return i
        }
    }
    return -1
}

// FindGcAllIndex returns 0..37 for any General_Category short name, or -1.
FindGcAllIndex(short_name: str): int {
    for i in 0..NumGcTotal {
        if GcAllShort[i] == short_name {
            return i
        }
    }
    return -1
}

// FindBinPropIndex returns 0..52 for a canonical binary property name, or -1.
FindBinPropIndex(name: str): int {
    for i in 0..NumBinProps {
        if BinPropNames[i] == name {
            return i
        }
    }
    return -1
}

// FindStringPropIndex returns 0..6 for a property of strings name, or -1.
FindStringPropIndex(name: str): int {
    for i in 0..7 {
        if StringPropOrder[i] == name {
            return i
        }
    }
    return -1
}

// CoalesceRanges sorts and merges adjacent or overlapping CpRange items.
CoalesceRanges(a: &Arena, input: []CpRange): OutOfMemory!List[CpRange] from a {
    var out := List[CpRange].New(a)
    if input.Len() == 0 {
        return out
    }
    var sorted := List[CpRange].New(a)
    for r in input {
        try sorted.Push(r)
    }
    try sorted.SortStable(a.Alloc(), fn(x: &CpRange, y: &CpRange): bool {
        if x.lo != y.lo {
            return x.lo < y.lo
        }
        return x.hi < y.hi
    })
    var cur := sorted[0]
    for i in 1..sorted.Len() {
        nxt := sorted[i]
        if nxt.lo <= cur.hi + 1 {
            if nxt.hi > cur.hi {
                cur = CpRange(lo: cur.lo, hi: nxt.hi)
            }
        } else {
            try out.Push(cur)
            cur = nxt
        }
    }
    try out.Push(cur)
    return out
}

// AddAliasUnique appends an alias pair if (name, id) is not already present.
AddAliasUnique(a: &Arena into list, list: mut List[AliasPair], name: str, id: u16): OutOfMemory!void {
    if name.Len() == 0 {
        return
    }
    for it in list.Items() {
        if it.name == name {
            return
        }
    }
    try list.Push(AliasPair(name: try DupStr(a, name), id: id))
}

// SortAliases sorts alias pairs bytewise ascending by name.
SortAliases(a: &Arena, list: mut List[AliasPair]): OutOfMemory!void {
    try list.SortStable(a.Alloc(), fn(x: &AliasPair, y: &AliasPair): bool {
        return x.name < y.name
    })
}

// CompareSeqs returns true if a_seq < b_seq lexicographically.
CompareSeqs(a_seq: &EmojiSeq, b_seq: &EmojiSeq): bool {
    la := a_seq.cps.Len()
    lb := b_seq.cps.Len()
    n := if la < lb { la } else { lb }
    for i in 0..n {
        if a_seq.cps[i] != b_seq.cps[i] {
            return a_seq.cps[i] < b_seq.cps[i]
        }
    }
    return la < lb
}

// SeqsEqual returns true if two EmojiSeq values have identical code points.
SeqsEqual(a_seq: &EmojiSeq, b_seq: &EmojiSeq): bool {
    if a_seq.cps.Len() != b_seq.cps.Len() {
        return false
    }
    for i in 0..a_seq.cps.Len() {
        if a_seq.cps[i] != b_seq.cps[i] {
            return false
        }
    }
    return true
}

// WriteU32List writes `const <name>: [N]u32 = [...]` with 12 hex entries per line.
WriteU32List(w: mut Writer, name: str, vals: []u32): WriteError!void {
    if vals.Len() == 0 {
        try Print(w, "const {name}: [0]u32 = []\n", (name: name))
        return
    }
    try Print(w, "const {name}: [{n}]u32 = [\n", (name: name, n: vals.Len()))
    var i := 0
    for i < vals.Len() {
        try w.Str("   ")
        var j := 0
        for j < 12 && i + j < vals.Len() {
            v := vals[i + j]
            try Print(w, " 0x{v:X},", (v: v))
            j = j + 1
        }
        try w.Str("\n")
        i = i + j
    }
    try w.Str("]\n")
}

// WriteU16List writes `const <name>: [N]u16 = [...]` with 16 decimal entries per line.
WriteU16List(w: mut Writer, name: str, vals: []u16): WriteError!void {
    if vals.Len() == 0 {
        try Print(w, "const {name}: [0]u16 = []\n", (name: name))
        return
    }
    try Print(w, "const {name}: [{n}]u16 = [\n", (name: name, n: vals.Len()))
    var i := 0
    for i < vals.Len() {
        try w.Str("   ")
        var j := 0
        for j < 16 && i + j < vals.Len() {
            v := vals[i + j]
            try Print(w, " {v},", (v: v))
            j = j + 1
        }
        try w.Str("\n")
        i = i + j
    }
    try w.Str("]\n")
}

// WriteU64List writes `const <name>: [N]u64 = [...]` with 8 hex entries per line.
WriteU64List(w: mut Writer, name: str, vals: []u64): WriteError!void {
    if vals.Len() == 0 {
        try Print(w, "const {name}: [0]u64 = []\n", (name: name))
        return
    }
    try Print(w, "const {name}: [{n}]u64 = [\n", (name: name, n: vals.Len()))
    var i := 0
    for i < vals.Len() {
        try w.Str("   ")
        var j := 0
        for j < 8 && i + j < vals.Len() {
            v := vals[i + j]
            try Print(w, " 0x{v:X},", (v: v))
            j = j + 1
        }
        try w.Str("\n")
        i = i + j
    }
    try w.Str("]\n")
}

// WriteStrList writes `const <name>: [N]str = [...]` one string per line.
WriteStrList(w: mut Writer, name: str, vals: []str): WriteError!void {
    if vals.Len() == 0 {
        try Print(w, "const {name}: [0]str = []\n", (name: name))
        return
    }
    try Print(w, "const {name}: [{n}]str = [\n", (name: name, n: vals.Len()))
    for s in vals {
        try Print(w, "    \"{s}\",\n", (s: s))
    }
    try w.Str("]\n")
}

// WriteRanges writes `const <name>: [2*N]u32 = [...]` from coalesced CpRange items.
WriteRanges(a: &Arena, w: mut Writer, name: str, rs: []CpRange): OutOfMemory|WriteError!void {
    var flat := List[u32].New(a)
    for r in rs {
        try flat.Push(r.lo)
        try flat.Push(r.hi)
    }
    try WriteU32List(w, name, flat.Items())
}

// BuildMaskRanges emits coalesced ranges for every code point matching `bit` in `props`.
BuildMaskRanges(a: &Arena, props: []u64, bit: int): OutOfMemory!List[CpRange] from a {
    var out := List[CpRange].New(a)
    mask := u64(1) << Trunc[u64](bit)
    var in_run := false
    var run_lo: u32 = 0
    for cp in 0..NumCodePoints {
        has := (props[cp] & mask) != 0
        if has {
            if !in_run {
                in_run = true
                run_lo = Trunc[u32](cp)
            }
        } else if in_run {
            try out.Push(CpRange(lo: run_lo, hi: Trunc[u32](cp - 1)))
            in_run = false
        }
    }
    if in_run {
        try out.Push(CpRange(lo: run_lo, hi: 0x10FFFF))
    }
    return out
}

// RunUcdCommand runs `oct_ci ucd` (generate or `--check`), returning true on success.
RunUcdCommand(sys: &System, opts: UcdArgs): OutOfMemory!bool {
    data_dir := if opts.data_dir.Len() > 0 {
        try DupStr(sys.arena, opts.data_dir)
    } else {
        try JoinPath(sys.arena, opts.root, "engine/base/data/ucd")
    }
    out_path := if opts.out_path.Len() > 0 {
        try DupStr(sys.arena, opts.out_path)
    } else {
        try JoinPath(sys.arena, opts.root, "engine/base/unicode/tables.mk")
    }
    generated := GenerateUcdTables(sys.arena, sys.io, data_dir) else e {
        match e {
            OutOfMemory { fail OutOfMemory }
            IoError {
                sys.PrintErr("oct_ci ucd: I/O error reading UCD data in {d}\n", (d: data_dir)) else {}
                return false
            }
            BadUcdData {
                sys.PrintErr("oct_ci ucd: malformed UCD data in {d}\n", (d: data_dir)) else {}
                return false
            }
        }
    }
    if opts.check {
        existing := fs.ReadText(sys.arena, sys.io, out_path) else {
            sys.PrintErr("oct_ci ucd --check: cannot read {p}\n", (p: out_path)) else {}
            return false
        }
        if existing != generated {
            sys.PrintErr(
                "oct_ci ucd --check: {p} is out of date or modified (run `oct_ci ucd` to regenerate)\n",
                (p: out_path),
            ) else {}
            return false
        }
        return true
    }
    fs.WriteAll(sys.io, out_path, generated.AsBytes()) else {
        sys.PrintErr("oct_ci ucd: cannot write {p}\n", (p: out_path)) else {}
        return false
    }
    return true
}

// RunUcdCheck runs the T1 byte-for-byte reproducibility check for engine/base/unicode/tables.mk.
RunUcdCheck(sys: &System, root: str): OutOfMemory!bool {
    sys.Print("[ci] oct_ci ucd --check (UCD 17.0.0 tables reproducibility) ... ") else {}
    opts := UcdArgs(root: root, data_dir: "", out_path: "", check: true, show_help: false)
    ok := try RunUcdCommand(sys, opts)
    if !ok {
        sys.Print("FAIL\n") else {}
        return false
    }
    sys.Print("OK\n") else {}
    return true
}
