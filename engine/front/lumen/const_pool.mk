// Why: Lumen bytecode needs an O(1)-deduplicated per-function constant pool covering primitives,
// atoms, blueprints, switch tables, and import cells.
//
// What: ConstTag, ConstEntry, SwitchCase, SwitchTableData, ConstPool (Add*, PatchSwitchTable,
// DecodeSwitchTable, Encode), and DecodeConstPool.
//
// How: indexes fixed-size ConstEntry records with a hash chain table and packs variable-length
// payloads (UTF-8/WTF-8 bytes, blueprints, switch cases) into a flat byte blob.

import oct_base.bits
import spectrum.sem
import std.hash

/// Constant pool entry tag covering all Lumen constant kinds.
export enum ConstTag {
    /// IEEE-754 double stored by exact 64-bit pattern (preserves -0.0 and NaN bits).
    Double
    /// Signed 32-bit integer literal.
    Int32
    /// String / identifier atom (atom id + WTF-8 bytes).
    Atom
    /// BigInt literal digits string.
    BigInt
    /// Tagged template object site descriptor (site id + raw/cooked payload).
    Template
    /// Regular expression literal (flags + pattern bytes).
    RegExp
    /// Nested sub-function code-table / function-state index.
    Function
    /// Object literal shape/property blueprint.
    ObjectBlueprint
    /// Array literal elements-kind/length blueprint.
    ArrayBlueprint
    /// Class boilerplate (private names count + element descriptors).
    ClassBlueprint
    /// Shared struct boilerplate (field count + field descriptors).
    StructBlueprint
    /// Static scope descriptor for DynEnv resolution.
    ScopeDesc
    /// Switch jump table for SwitchInt / SwitchStr / SwitchCompletion.
    SwitchTable
    /// Global/eval declaration instantiation list.
    GlobalDecls
    /// Isolated-function import-cell indirection `(module_id, export_index, name_atom)`.
    ImportCell
}

/// Converts ConstTag to its canonical u8 encoding (0..14).
export ConstTagToU8(tag: ConstTag): u8 {
    return match tag {
        ConstTag.Double { 0 }
        ConstTag.Int32 { 1 }
        ConstTag.Atom { 2 }
        ConstTag.BigInt { 3 }
        ConstTag.Template { 4 }
        ConstTag.RegExp { 5 }
        ConstTag.Function { 6 }
        ConstTag.ObjectBlueprint { 7 }
        ConstTag.ArrayBlueprint { 8 }
        ConstTag.ClassBlueprint { 9 }
        ConstTag.StructBlueprint { 10 }
        ConstTag.ScopeDesc { 11 }
        ConstTag.SwitchTable { 12 }
        ConstTag.GlobalDecls { 13 }
        ConstTag.ImportCell { 14 }
    }
}

/// Decodes a canonical u8 tag (0..14) into ConstTag, or none if invalid.
export ConstTagFromU8(b: u8): ?ConstTag {
    return match b {
        0 { some(ConstTag.Double) }
        1 { some(ConstTag.Int32) }
        2 { some(ConstTag.Atom) }
        3 { some(ConstTag.BigInt) }
        4 { some(ConstTag.Template) }
        5 { some(ConstTag.RegExp) }
        6 { some(ConstTag.Function) }
        7 { some(ConstTag.ObjectBlueprint) }
        8 { some(ConstTag.ArrayBlueprint) }
        9 { some(ConstTag.ClassBlueprint) }
        10 { some(ConstTag.StructBlueprint) }
        11 { some(ConstTag.ScopeDesc) }
        12 { some(ConstTag.SwitchTable) }
        13 { some(ConstTag.GlobalDecls) }
        14 { some(ConstTag.ImportCell) }
        _ { none }
    }
}

/// Maps a Lumen ConstTag to its Spectrum verifier sem.ConstKind.
export ConstTagToSemKind(tag: ConstTag): sem.ConstKind {
    return match tag {
        ConstTag.Double { sem.ConstKind.Double }
        ConstTag.Int32 { sem.ConstKind.Int32 }
        ConstTag.Atom { sem.ConstKind.Atom }
        ConstTag.BigInt { sem.ConstKind.BigInt }
        ConstTag.Template { sem.ConstKind.Template }
        ConstTag.RegExp { sem.ConstKind.RegExp }
        ConstTag.Function { sem.ConstKind.Function }
        ConstTag.ObjectBlueprint { sem.ConstKind.Boilerplate }
        ConstTag.ArrayBlueprint { sem.ConstKind.Boilerplate }
        ConstTag.ClassBlueprint { sem.ConstKind.Class }
        ConstTag.StructBlueprint { sem.ConstKind.Struct }
        ConstTag.ScopeDesc { sem.ConstKind.ScopeDesc }
        ConstTag.SwitchTable { sem.ConstKind.SwitchTable }
        ConstTag.GlobalDecls { sem.ConstKind.GlobalDecls }
        ConstTag.ImportCell { sem.ConstKind.None }
    }
}

/// Returns true iff constant pool tag satisfies the verifier's expected sem.ConstKind (LV5).
export ConstTagMatches(tag: ConstTag, want: sem.ConstKind): bool {
    if want == sem.ConstKind.None {
        return false
    }
    if want == sem.ConstKind.Any {
        return match tag {
            ConstTag.Double { true }
            ConstTag.Int32 { true }
            ConstTag.Atom { true }
            ConstTag.BigInt { true }
            _ { false }
        }
    }
    return ConstTagToSemKind(tag) == want
}

/// Single constant-pool entry header referencing variable-length bytes in ConstPool.blob.
export struct ConstEntry {
    /// Discriminator tag.
    export tag: ConstTag
    /// Primary 64-bit payload (exact IEEE-754 bits for Double).
    export u64_val: u64
    /// Primary 32-bit signed payload (Int32 value).
    export i32_val: i32
    /// First auxiliary u32 (atom id, function index, regexp flags, template site, etc.).
    export u32_a: u32
    /// Second auxiliary u32 (property/element count, array length, etc.).
    export u32_b: u32
    /// Byte offset into ConstPool.blob.
    export blob_off: u32
    /// Byte length in ConstPool.blob.
    export blob_len: u32
}

/// Single branch case inside a SwitchTable constant-pool entry.
export struct SwitchCase {
    /// True for SwitchStr (str_atom key), false for SwitchInt / SwitchCompletion (int_key).
    export is_str: bool
    /// Integer or completion kind key when is_str is false.
    export int_key: i32
    /// Atom index key when is_str is true.
    export str_atom: u32
    /// Resolved bytecode offset (pc) of the case target instruction.
    export target_pc: u32
}

/// Decoded switch jump table constant entry.
export view struct SwitchTableData {
    /// Ordered switch cases.
    export cases: List[SwitchCase]
    /// Resolved default target bytecode offset (pc).
    export default_pc: u32
}

// Appends a u16 in little-endian byte order to out.
PushU16LE(out: mut List[u8], v: u16): OutOfMemory!void {
    try out.Push(Trunc[u8](v))
    try out.Push(Trunc[u8](v >> 8))
}

// Appends a u32 in little-endian byte order to out.
PushU32LE(out: mut List[u8], v: u32): OutOfMemory!void {
    try out.Push(Trunc[u8](v))
    try out.Push(Trunc[u8](v >> 8))
    try out.Push(Trunc[u8](v >> 16))
    try out.Push(Trunc[u8](v >> 24))
}

// Appends a u64 in little-endian byte order to out.
PushU64LE(out: mut List[u8], v: u64): OutOfMemory!void {
    try PushU32LE(out, Trunc[u32](v))
    try PushU32LE(out, Trunc[u32](v >> 32))
}

// Reads a u16 in little-endian byte order from b[off..off+2].
ReadU16LEAt(b: []u8, off: int): ?u16 {
    if off < 0 || b.Len() < 2 || off > b.Len() - 2 {
        return none
    }
    return some(u16(b[off]) | (u16(b[off + 1]) << 8))
}

// Returns true iff two byte slices are byte-for-byte identical.
BytesEqual(a: []u8, b: []u8): bool {
    if a.Len() != b.Len() {
        return false
    }
    for i in 0..a.Len() {
        if a[i] != b[i] {
            return false
        }
    }
    return true
}

// No entry: the end of a dedup chain.
const NoConst: u32 = 0xFFFF_FFFF

// The longest dedup chain searched. Source text chooses the constants, so a chain is capped:
// an entry whose chain is full is added without an index entry, which costs only a duplicate.
const MaxDedupChain: int = 8

/// Deduplicated per-function Lumen constant pool. Deduplication finds a
/// candidate by hash (`index` maps a hash to the newest entry with it, `next` chains older
/// ones), so adding a constant is O(1) regardless of pool size.
export view struct ConstPool {
    /// Flat list of constant entries indexed by Const operands.
    export entries: List[ConstEntry]
    /// Concatenated variable-length constant payloads.
    export blob: List[u8]
    index: Map[u64, u32]
    next: List[u32]
}

/// Creates an empty ConstPool backed by arena `a`.
export ConstPool.New(a: &Arena): ConstPool {
    return ConstPool(
        entries: List[ConstEntry].New(a),
        blob: List[u8].New(a),
        index: Map[u64, u32].New(a),
        next: List[u32].New(a),
    )
}

/// Makes a pool of decoded `entries` and `blob`: it is read, never added to, so it has no dedup index.
export ConstPool.Of(a: &Arena, entries: List[ConstEntry], blob: List[u8]): ConstPool from a, entries, blob {
    return ConstPool(entries: entries, blob: blob, index: Map[u64, u32].New(a), next: List[u32].New(a))
}

/// Returns the number of entries in the constant pool.
export ConstPool.Len(&self): int {
    return self.entries.Len()
}

/// Returns constant entry `idx`, or none if out of bounds.
export ConstPool.Get(&self, idx: u32): ?ConstEntry {
    i := Cast[int](idx)
    if i < 0 || i >= self.entries.Len() {
        return none
    }
    return some(self.entries.Items()[i])
}

/// Returns the payload byte slice in `self.blob` for entry `e` (clamped if malformed).
export ConstPool.BlobSlice(&self, e: ConstEntry): []u8 from self {
    off := Cast[int](e.blob_off)
    len := Cast[int](e.blob_len)
    bs := self.blob.Items()
    if off < 0 || len < 0 || off > bs.Len() || len > bs.Len() - off {
        return bs[0..0]
    }
    return bs[off..off + len]
}

/// Returns the WTF-8 bytes of an Atom constant at `idx`, or none if invalid/wrong tag.
export ConstPool.AtomBytes(&self, idx: u32): ?[]u8 from self {
    ent := self.Get(idx) else { return none }
    if ent.tag != ConstTag.Atom {
        return none
    }
    return some(self.BlobSlice(ent))
}

/// Returns the UTF-8 string of an Atom constant at `idx`, or none if invalid/non-UTF-8.
export ConstPool.AtomStr(&self, idx: u32): ?str from self {
    bs := self.AtomBytes(idx) else { return none }
    s := str.From(bs) else { return none }
    return some(s)
}

/// Returns the decimal digits string of a BigInt constant at `idx`, or none if wrong tag.
export ConstPool.BigIntDigits(&self, idx: u32): ?str from self {
    ent := self.Get(idx) else { return none }
    if ent.tag != ConstTag.BigInt {
        return none
    }
    bs := self.BlobSlice(ent)
    s := str.From(bs) else { return none }
    return some(s)
}

// The dedup hash of an entry: its payload under a seed mixing its fixed fields.
ConstHash(tag: ConstTag, u64_val: u64, i32_val: i32, u32_a: u32, u32_b: u32, payload: []u8): u64 {
    var seed := u64(ConstTagToU8(tag)) *% 0x9E37_79B9_7F4A_7C15
    seed = (seed ^ u64_val) *% 0xBF58_476D_1CE4_E5B9
    seed = (seed ^ u64(bits.I32Bits(i32_val)) ^ (u64(u32_a) << 32)) *% 0x94D0_49BB_1331_11EB
    seed = seed ^ u64(u32_b)
    return hash.Xx64(payload, seed)
}

// The dedup chain of hash `h` searched for an entry matching (tag, u64_val, i32_val, u32_a,
// u32_b, payload): the match, or none and the chain's length (up to MaxDedupChain).
ConstPool.FindMatch(
    &self,
    h: u64,
    tag: ConstTag,
    u64_val: u64,
    i32_val: i32,
    u32_a: u32,
    u32_b: u32,
    payload: []u8,
): (hit: ?u32, chain: int) {
    head := self.index.Get(&h) else {
        return (hit: none, chain: 0)
    }
    items := self.entries.Items()
    var i := *head
    var n := 0
    for n < MaxDedupChain && i != NoConst && int(i) < items.Len() {
        e := items[int(i)]
        if e.tag == tag && e.u64_val == u64_val && e.i32_val == i32_val && e.u32_a == u32_a && e.u32_b == u32_b && e.blob_len == Trunc[u32](payload.Len()) {
            if BytesEqual(self.BlobSlice(e), payload) {
                return (hit: some(i), chain: n)
            }
        }
        n += 1
        i = self.next.Items()[int(i)]
    }
    return (hit: none, chain: n)
}

// Appends a new entry (with optional deduplication) and returns its pool index: one map lookup
// and one chain walk find a match, and a new entry becomes its hash's head with one map update.
// Only a pool built by AddEntry is indexed; a decoded or copied pool appends without
// deduplication.
ConstPool.AddEntry(
    mut self,
    tag: ConstTag,
    u64_val: u64,
    i32_val: i32,
    u32_a: u32,
    u32_b: u32,
    payload: []u8,
    dedup: bool,
): OutOfMemory!u32 {
    indexed := dedup && self.next.Len() == self.entries.Len()
    var h: u64 = 0
    var chain := MaxDedupChain
    if indexed {
        h = ConstHash(tag, u64_val, i32_val, u32_a, u32_b, payload)
        found := self.FindMatch(h, tag, u64_val, i32_val, u32_a, u32_b, payload)
        if hit := found.hit {
            return hit
        }
        chain = found.chain
    }
    off := Trunc[u32](self.blob.Len())
    for b in payload {
        try self.blob.Push(b)
    }
    idx := Trunc[u32](self.entries.Len())
    try self.entries.Push(ConstEntry(
        tag: tag,
        u64_val: u64_val,
        i32_val: i32_val,
        u32_a: u32_a,
        u32_b: u32_b,
        blob_off: off,
        blob_len: Trunc[u32](payload.Len()),
    ))
    if self.next.Len() + 1 != self.entries.Len() {
        return idx
    }
    var link := NoConst
    if indexed && chain < MaxDedupChain {
        if old := try self.index.Replace(h, idx) {
            link = old
        }
    }
    try self.next.Push(link)
    return idx
}

/// Adds or deduplicates an IEEE-754 double constant by exact 64-bit representation.
export ConstPool.AddDouble(mut self, bits_val: u64): OutOfMemory!u32 {
    empty := b""
    return try self.AddEntry(ConstTag.Double, bits_val, 0, 0, 0, empty, true)
}

/// Adds or deduplicates an f64 float constant by exact bit representation.
export ConstPool.AddFloat(mut self, val: f64): OutOfMemory!u32 {
    return try self.AddDouble(val.Bits())
}

/// Adds or deduplicates a signed 32-bit integer constant.
export ConstPool.AddInt32(mut self, val: i32): OutOfMemory!u32 {
    empty := b""
    return try self.AddEntry(ConstTag.Int32, 0, val, 0, 0, empty, true)
}

/// Adds or deduplicates an interned string/identifier atom constant.
export ConstPool.AddAtom(mut self, atom_id: u32, text: str): OutOfMemory!u32 {
    return try self.AddAtomBytes(atom_id, text.AsBytes())
}

/// Adds or deduplicates an atom constant from its WTF-8 bytes (a string literal may hold a lone
/// surrogate, which is not UTF-8).
export ConstPool.AddAtomBytes(mut self, atom_id: u32, bytes: []u8): OutOfMemory!u32 {
    return try self.AddEntry(ConstTag.Atom, 0, 0, atom_id, 0, bytes, true)
}

/// Adds or deduplicates a string literal constant (atom_id 0 until realm interning).
export ConstPool.AddString(mut self, text: str): OutOfMemory!u32 {
    return try self.AddAtom(0, text)
}

/// Adds or deduplicates a BigInt literal digits constant.
export ConstPool.AddBigInt(mut self, digits: str): OutOfMemory!u32 {
    return try self.AddBigIntBytes(digits.AsBytes())
}

/// Adds or deduplicates a BigInt literal constant from its source digits (parsed into a
/// BigInt at first use; a `0x`, `0o` or `0b` prefix and separators are the runtime's to read).
export ConstPool.AddBigIntBytes(mut self, digits: []u8): OutOfMemory!u32 {
    return try self.AddEntry(ConstTag.BigInt, 0, 0, 0, 0, digits, true)
}

/// Adds or deduplicates a tagged template object site constant.
export ConstPool.AddTemplate(mut self, site_id: u32, raw_payload: []u8): OutOfMemory!u32 {
    return try self.AddEntry(ConstTag.Template, 0, 0, site_id, 0, raw_payload, true)
}

/// Adds or deduplicates a regular expression literal constant (flags + pattern).
export ConstPool.AddRegExp(mut self, flags: u32, pattern: str): OutOfMemory!u32 {
    return try self.AddRegExpBytes(flags, pattern.AsBytes())
}

/// Adds or deduplicates a regular expression literal constant from its pattern's source bytes.
export ConstPool.AddRegExpBytes(mut self, flags: u32, pattern: []u8): OutOfMemory!u32 {
    return try self.AddEntry(ConstTag.RegExp, 0, 0, flags, 0, pattern, true)
}

/// Adds or deduplicates a nested sub-function index constant.
export ConstPool.AddFunction(mut self, fn_index: u32): OutOfMemory!u32 {
    empty := b""
    return try self.AddEntry(ConstTag.Function, 0, 0, fn_index, 0, empty, true)
}

/// Adds or deduplicates an `ImportCell` constant `(module_id, export_index, name_atom)`.
export ConstPool.AddImportCell(mut self, module_id: u32, export_index: u32, name_atom: u32): OutOfMemory!u32 {
    empty := b""
    packed := (u64(module_id) << 32) | u64(export_index)
    return try self.AddEntry(ConstTag.ImportCell, packed, bits.U32AsI32(name_atom), module_id, export_index, empty, true)
}

/// Adds or deduplicates an object literal boilerplate/blueprint constant.
export ConstPool.AddObjectBlueprint(mut self, shape_id: u32, prop_count: u32, payload: []u8): OutOfMemory!u32 {
    return try self.AddEntry(ConstTag.ObjectBlueprint, 0, 0, shape_id, prop_count, payload, true)
}

/// Adds or deduplicates an array literal boilerplate/blueprint constant.
export ConstPool.AddArrayBlueprint(mut self, elems_kind: u32, length: u32, payload: []u8): OutOfMemory!u32 {
    return try self.AddEntry(ConstTag.ArrayBlueprint, 0, 0, elems_kind, length, payload, true)
}

/// Adds or deduplicates a class boilerplate constant.
export ConstPool.AddClassBlueprint(mut self, private_count: u32, payload: []u8): OutOfMemory!u32 {
    return try self.AddEntry(ConstTag.ClassBlueprint, 0, 0, private_count, 0, payload, true)
}

/// Adds or deduplicates a shared struct boilerplate constant.
export ConstPool.AddStructBlueprint(mut self, field_count: u32, payload: []u8): OutOfMemory!u32 {
    return try self.AddEntry(ConstTag.StructBlueprint, 0, 0, field_count, 0, payload, true)
}

/// Adds or deduplicates a DynEnv static scope descriptor constant.
export ConstPool.AddScopeDesc(mut self, slot_count: u32, payload: []u8): OutOfMemory!u32 {
    return try self.AddEntry(ConstTag.ScopeDesc, 0, 0, slot_count, 0, payload, true)
}

/// Adds or deduplicates a global/eval declaration list constant.
export ConstPool.AddGlobalDecls(mut self, decl_count: u32, payload: []u8): OutOfMemory!u32 {
    return try self.AddEntry(ConstTag.GlobalDecls, 0, 0, decl_count, 0, payload, true)
}

// Encodes SwitchCase list into contiguous bytes (9 bytes per case: is_str u8, key u32, target_pc u32).
EncodeSwitchCases(a: &Arena, cases: []SwitchCase): OutOfMemory!List[u8] from a {
    var buf := List[u8].New(a)
    for c in cases {
        try buf.Push(if c.is_str { 1 } else { 0 })
        key_u32 := if c.is_str { c.str_atom } else { bits.I32Bits(c.int_key) }
        try PushU32LE(mut buf, key_u32)
        try PushU32LE(mut buf, c.target_pc)
    }
    return buf
}

/// Adds a SwitchTable constant entry with resolved default_pc and cases (never deduplicated before patching).
export ConstPool.AddSwitchTable(mut self, a: &Arena, default_pc: u32, cases: []SwitchCase): OutOfMemory!u32 {
    buf := try EncodeSwitchCases(a, cases)
    return try self.AddEntry(ConstTag.SwitchTable, 0, 0, default_pc, Trunc[u32](cases.Len()), buf.Items(), false)
}

/// Updates an existing SwitchTable entry after jump relaxation resolves its target bytecode offsets.
export ConstPool.PatchSwitchTable(
    mut self,
    a: &Arena,
    idx: u32,
    default_pc: u32,
    cases: []SwitchCase,
): LumenError!void {
    i := Cast[int](idx)
    if i < 0 || i >= self.entries.Len() {
        fail BadConstEntry
    }
    ent := self.entries.Items()[i]
    if ent.tag != ConstTag.SwitchTable {
        fail BadConstEntry
    }
    buf := try EncodeSwitchCases(a, cases)
    if buf.Len() == Cast[int](ent.blob_len) {
        off := Cast[int](ent.blob_off)
        if off < 0 || off > self.blob.Len() || buf.Len() > self.blob.Len() - off {
            fail BadConstEntry
        }
        bs := self.blob.ItemsMut()
        for k in 0..buf.Len() {
            bs[off + k] = buf.Items()[k]
        }
        self.entries.ItemsMut()[i].u32_a = default_pc
        self.entries.ItemsMut()[i].u32_b = Trunc[u32](cases.Len())
        return
    }
    new_off := Trunc[u32](self.blob.Len())
    for b in buf.Items() {
        try self.blob.Push(b)
    }
    self.entries.ItemsMut()[i].u32_a = default_pc
    self.entries.ItemsMut()[i].u32_b = Trunc[u32](cases.Len())
    self.entries.ItemsMut()[i].blob_off = new_off
    self.entries.ItemsMut()[i].blob_len = Trunc[u32](buf.Len())
}

/// Decodes a SwitchTable constant entry into SwitchTableData.
export ConstPool.DecodeSwitchTable(&self, a: &Arena, idx: u32): LumenError!SwitchTableData from a {
    ent := self.Get(idx) else {
        fail BadConstEntry
    }
    if ent.tag != ConstTag.SwitchTable {
        fail BadConstEntry
    }
    bs := self.BlobSlice(ent)
    count := Cast[int](ent.u32_b)
    if bs.Len() != count * 9 {
        fail BadConstEntry
    }
    var out := List[SwitchCase].New(a)
    for i in 0..count {
        base := i * 9
        is_str := bs[base] != 0
        key_u32 := bits.ReadU32LE(bs, base + 1) else { fail BadConstEntry }
        tgt := bits.ReadU32LE(bs, base + 5) else { fail BadConstEntry }
        int_k := if is_str { 0 } else { bits.U32AsI32(key_u32) }
        atom_k := if is_str { key_u32 } else { 0 }
        try out.Push(SwitchCase(is_str: is_str, int_key: int_k, str_atom: atom_k, target_pc: tgt))
    }
    return SwitchTableData(cases: out, default_pc: ent.u32_a)
}

/// Encodes the entire ConstPool into `out`.
export ConstPool.Encode(&self, out: mut List[u8]): OutOfMemory!void {
    try PushU32LE(out, Trunc[u32](self.entries.Len()))
    try PushU32LE(out, Trunc[u32](self.blob.Len()))
    for e in self.entries.Items() {
        try out.Push(ConstTagToU8(e.tag))
        try PushU64LE(out, e.u64_val)
        try PushU32LE(out, bits.I32Bits(e.i32_val))
        try PushU32LE(out, e.u32_a)
        try PushU32LE(out, e.u32_b)
        try PushU32LE(out, e.blob_off)
        try PushU32LE(out, e.blob_len)
    }
    for b in self.blob.Items() {
        try out.Push(b)
    }
}

/// Decodes a ConstPool from `data` starting at `*pos_ref`, validating all bounds and tags without panicking.
export DecodeConstPool(a: &Arena, data: []u8, pos_ref: mut int): LumenError!ConstPool from a {
    var pos := *pos_ref
    cnt_u32 := bits.ReadU32LE(data, pos) else { fail TruncatedInstruction }
    pos += 4
    blob_len_u32 := bits.ReadU32LE(data, pos) else { fail TruncatedInstruction }
    pos += 4

    count := Cast[int](cnt_u32)
    blob_len := Cast[int](blob_len_u32)
    // Fixed entry encoding is 29 bytes per entry.
    if count < 0 || blob_len < 0 || count > 1_000_000 {
        fail BadConstEntry
    }
    needed_entries := count * 29
    if pos > data.Len() || needed_entries > data.Len() - pos {
        fail TruncatedInstruction
    }
    if blob_len > data.Len() - (pos + needed_entries) {
        fail TruncatedInstruction
    }

    var pool := ConstPool.New(a)
    for _ in 0..count {
        tag := ConstTagFromU8(data[pos]) else { fail BadConstEntry }
        pos += 1
        u64_val := bits.ReadU64LE(data, pos) else { fail TruncatedInstruction }
        pos += 8
        i32_bits := bits.ReadU32LE(data, pos) else { fail TruncatedInstruction }
        pos += 4
        u32_a := bits.ReadU32LE(data, pos) else { fail TruncatedInstruction }
        pos += 4
        u32_b := bits.ReadU32LE(data, pos) else { fail TruncatedInstruction }
        pos += 4
        boff := bits.ReadU32LE(data, pos) else { fail TruncatedInstruction }
        pos += 4
        blen := bits.ReadU32LE(data, pos) else { fail TruncatedInstruction }
        pos += 4

        bo := Cast[int](boff)
        bl := Cast[int](blen)
        if bo < 0 || bl < 0 || bo > blob_len || bl > blob_len - bo {
            fail BadConstEntry
        }
        try pool.entries.Push(ConstEntry(
            tag: tag,
            u64_val: u64_val,
            i32_val: bits.U32AsI32(i32_bits),
            u32_a: u32_a,
            u32_b: u32_b,
            blob_off: boff,
            blob_len: blen,
        ))
    }
    for _ in 0..blob_len {
        try pool.blob.Push(data[pos])
        pos += 1
    }
    *pos_ref = pos
    return pool
}
