// Why: pre-bootstrapped realm snapshots (`OCTI`) must serialize deterministically and decode with strict panic-free bounds and integrity checks.
// What: `EncodeSnapshot`, `VerifySnapshot`, and `DecodeSnapshot`.
// How: writes a BLAKE3-checksummed binary payload over 7 sections (atoms, symbols, shapes, cells, relocations, intrinsics, globals) and validates every table bound, tag, and cross-section reference on decode.

import oct_base.bits
import std.hash
import std.simd
import word

const CountsBlockBytes: int = 40

struct BufWriter {
    out: List[u8]
}

BufWriter.New(a: &Arena): BufWriter from a {
    return BufWriter(out: List[u8].New(a))
}

BufWriter.PushU8(mut self, v: u8): ImageError!void {
    self.out.Push(v) else { fail OutOfMemory }
}

BufWriter.PushU16(mut self, v: u16): ImageError!void {
    var b: [2]u8 = [Trunc[u8](v & 0xFF), Trunc[u8]((v >> 8) & 0xFF)]
    try self.PushBytes(&b)
}

BufWriter.PushU32(mut self, v: u32): ImageError!void {
    var b: [4]u8 = [0; 4]
    _ = bits.WriteU32LE(mut b, 0, v)
    try self.PushBytes(&b)
}

BufWriter.PushU64(mut self, v: u64): ImageError!void {
    var b: [8]u8 = [0; 8]
    _ = bits.WriteU64LE(mut b, 0, v)
    try self.PushBytes(&b)
}

BufWriter.PushBytes(mut self, src: []u8): ImageError!void {
    for b in src {
        self.out.Push(b) else { fail OutOfMemory }
    }
}

BufWriter.PushNodeRef(mut self, r: NodeRef): ImageError!void {
    try self.PushU8(u8(r.kind))
    try self.PushU32(r.id)
}

BufWriter.PushEncodedValue(mut self, ev: EncodedValue): ImageError!void {
    try self.PushU8(u8(ev.kind))
    if ev.kind == ValKind.Raw {
        try self.PushU64(ev.raw)
    } else {
        try self.PushNodeRef(ev.target)
    }
}

view struct BufReader {
    data: []u8
    pos: int
}

BufReader.New(data: []u8): BufReader from data {
    return BufReader(data: data, pos: 0)
}

BufReader.Remaining(&self): int {
    return self.data.Len() - self.pos
}

BufReader.ReadU8(mut self): ImageError!u8 {
    if self.pos >= self.data.Len() {
        fail Truncated
    }
    v := self.data[self.pos]
    self.pos += 1
    return v
}

BufReader.ReadU16(mut self): ImageError!u16 {
    if self.Remaining() < 2 {
        fail Truncated
    }
    lo := u16(self.data[self.pos])
    hi := u16(self.data[self.pos + 1])
    self.pos += 2
    return lo | (hi << 8)
}

BufReader.ReadU32(mut self): ImageError!u32 {
    if self.Remaining() < 4 {
        fail Truncated
    }
    v := bits.ReadU32LE(self.data, self.pos) else {
        fail Truncated
    }
    self.pos += 4
    return v
}

BufReader.ReadU64(mut self): ImageError!u64 {
    if self.Remaining() < 8 {
        fail Truncated
    }
    v := bits.ReadU64LE(self.data, self.pos) else {
        fail Truncated
    }
    self.pos += 8
    return v
}

BufReader.ReadRange(mut self, n: int): ImageError!(off: u32, len: u32) {
    if n < 0 || self.Remaining() < n {
        fail Truncated
    }
    off := Trunc[u32](Cast[u64](self.pos))
    self.pos += n
    return (off: off, len: Trunc[u32](Cast[u64](n)))
}

DecodeRefKind(b: u8): ImageError!RefKind {
    if b == u8(RefKind.Null) { return RefKind.Null }
    if b == u8(RefKind.Atom) { return RefKind.Atom }
    if b == u8(RefKind.Symbol) { return RefKind.Symbol }
    if b == u8(RefKind.Cell) { return RefKind.Cell }
    fail InvalidReference
}

DecodeValKind(b: u8): ImageError!ValKind {
    if b == u8(ValKind.Raw) { return ValKind.Raw }
    if b == u8(ValKind.Object) { return ValKind.Object }
    if b == u8(ValKind.String) { return ValKind.String }
    if b == u8(ValKind.Symbol) { return ValKind.Symbol }
    if b == u8(ValKind.BigInt) { return ValKind.BigInt }
    fail CorruptPayload
}

DecodeSymbolKind(b: u8): ImageError!SymbolKind {
    if b == u8(SymbolKind.WellKnown) { return SymbolKind.WellKnown }
    if b == u8(SymbolKind.Private) { return SymbolKind.Private }
    if b == u8(SymbolKind.Registered) { return SymbolKind.Registered }
    fail CorruptPayload
}

DecodeProtoKind(b: u8): ImageError!ShapeProtoKind {
    if b == u8(ShapeProtoKind.Raw) { return ShapeProtoKind.Raw }
    if b == u8(ShapeProtoKind.ObjectCell) { return ShapeProtoKind.ObjectCell }
    fail InvalidShapeGraph
}

DecodeKeyKind(b: u8): ImageError!ShapeKeyKind {
    if b == u8(ShapeKeyKind.Raw) { return ShapeKeyKind.Raw }
    if b == u8(ShapeKeyKind.NodeRef) { return ShapeKeyKind.NodeRef }
    fail InvalidShapeGraph
}

DecodeRelocKind(b: u8): ImageError!RelocKind {
    if b == u8(RelocKind.Value) { return RelocKind.Value }
    if b == u8(RelocKind.Ref32) { return RelocKind.Ref32 }
    fail InvalidRelocation
}

ValidateNodeRef(r: NodeRef, atom_n: u32, sym_n: u32, cell_n: u32): ImageError!void {
    match r.kind {
        .Null {
            if r.id != 0 {
                fail InvalidReference
            }
        }
        .Atom {
            if r.id >= atom_n {
                fail InvalidReference
            }
        }
        .Symbol {
            if r.id >= sym_n {
                fail InvalidReference
            }
        }
        .Cell {
            if r.id >= cell_n {
                fail InvalidReference
            }
        }
    }
}

BufReader.ReadNodeRef(mut self, atom_n: u32, sym_n: u32, cell_n: u32): ImageError!NodeRef {
    kind := try DecodeRefKind(try self.ReadU8())
    id := try self.ReadU32()
    r := NodeRef(kind: kind, id: id)
    try ValidateNodeRef(r, atom_n, sym_n, cell_n)
    return r
}

ValidateRawWord(raw: u64): ImageError!void {
    if word.IsReference(raw) || word.IsSentinel(raw) || bits.High16(raw) == word.TagReserved {
        fail CorruptPayload
    }
}

ValidateValRefKind(kind: ValKind, target: NodeRef): ImageError!void {
    match kind {
        .Raw {
            if target.kind != RefKind.Null || target.id != 0 {
                fail InvalidReference
            }
        }
        .String {
            if target.kind != RefKind.Atom && target.kind != RefKind.Cell {
                fail InvalidReference
            }
        }
        .Symbol {
            if target.kind != RefKind.Symbol {
                fail InvalidReference
            }
        }
        .Object | .BigInt {
            if target.kind != RefKind.Cell {
                fail InvalidReference
            }
        }
    }
}

ValidateValCellKind(kind: ValKind, target: NodeRef, cells: []CellEntry): ImageError!void {
    if target.kind != RefKind.Cell {
        return
    }
    if Cast[int](target.id) >= cells.Len() {
        fail InvalidReference
    }
    is_str := cells[Cast[int](target.id)].is_string_bytes
    match kind {
        .String {
            if !is_str {
                fail InvalidReference
            }
        }
        .Object | .BigInt {
            if is_str {
                fail InvalidReference
            }
        }
        _ { fail InvalidReference }
    }
}

ValidateEncodedValueStruct(ev: EncodedValue, atom_n: u32, sym_n: u32, cell_n: u32, cells: []CellEntry): ImageError!void {
    if ev.kind == ValKind.Raw {
        try ValidateRawWord(ev.raw)
        return
    }
    try ValidateNodeRef(ev.target, atom_n, sym_n, cell_n)
    try ValidateValRefKind(ev.kind, ev.target)
    try ValidateValCellKind(ev.kind, ev.target, cells)
}

BufReader.ReadEncodedValue(mut self, atom_n: u32, sym_n: u32, cell_n: u32): ImageError!EncodedValue {
    kind := try DecodeValKind(try self.ReadU8())
    if kind == ValKind.Raw {
        raw := try self.ReadU64()
        try ValidateRawWord(raw)
        return EncodedValue(kind: ValKind.Raw, raw: raw, target: NullNodeRef)
    }
    target := try self.ReadNodeRef(atom_n, sym_n, cell_n)
    try ValidateValRefKind(kind, target)
    return EncodedValue(kind: kind, raw: 0, target: target)
}

ComputeSnapshotChecksum(bytes: []u8): [32]u8 {
    var st := hash.Blake3State.New()
    st.Bytes(bytes[0..32])
    st.Bytes(bytes[SnapshotHeaderBytes..])
    return st.Sum()
}

/// Encodes `snap` into a deterministic, BLAKE3-authenticated binary `"OCTI"` snapshot allocated in `a` (`IMG2`, `IMG6`).
/// Validates every count, reference, shape ordering, and cell relocation before emitting bytes.
export EncodeSnapshot(a: &Arena, snap: &SnapshotData): ImageError![]u8 from a {
    atom_n := Cast[u32](snap.atoms.Len())
    sym_n := Cast[u32](snap.symbols.Len())
    shape_n := Cast[u32](snap.shapes.Len())
    cell_n := Cast[u32](snap.cells.Len())
    reloc_n := Cast[u32](snap.relocs.Len())
    intr_n := Cast[u32](snap.intrinsics.Len())
    glob_n := Cast[u32](snap.globals.Len())
    if atom_n > MaxSnapshotAtoms || sym_n > MaxSnapshotSymbols || shape_n > MaxSnapshotShapes ||
        cell_n > MaxSnapshotCells || reloc_n > MaxSnapshotRelocs || intr_n > MaxSnapshotIntrinsics ||
        glob_n > MaxSnapshotGlobals {
        fail LimitExceeded
    }

    var w := BufWriter.New(a)
    // Reserve 64-byte header (filled after payload length and BLAKE3 are known).
    var zeros: [SnapshotHeaderBytes]u8 = [0; SnapshotHeaderBytes]
    try w.PushBytes(&zeros)

    // Section counts & global object metadata (40 bytes).
    try w.PushU32(atom_n)
    try w.PushU32(sym_n)
    try w.PushU32(shape_n)
    try w.PushU32(cell_n)
    try w.PushU32(reloc_n)
    try w.PushU32(intr_n)
    try w.PushU32(glob_n)
    try w.PushU8(u8(snap.global_proto_kind))
    try w.PushU8(if snap.global_extensible { 1 } else { 0 })
    try w.PushU16(0)
    if snap.global_proto_kind == ShapeProtoKind.ObjectCell {
        if snap.global_proto_ref.kind != RefKind.Cell {
            fail InvalidReference
        }
        try ValidateNodeRef(snap.global_proto_ref, atom_n, sym_n, cell_n)
        if snap.cells[Cast[int](snap.global_proto_ref.id)].is_string_bytes {
            fail InvalidReference
        }
        try w.PushU64(u64(snap.global_proto_ref.id))
    } else {
        try w.PushU64(snap.global_proto_raw)
    }

    // Section 1: Atoms.
    blob_len := Cast[u64](snap.blob.Len())
    for i in 0..snap.atoms.Len() {
        atom := snap.atoms[i]
        if u64(atom.len) > u64(MaxSnapshotStringBytes) || u64(atom.off) +% u64(atom.len) > blob_len {
            fail CorruptPayload
        }
        try w.PushU32(atom.len)
        s := Cast[int](atom.off)
        try w.PushBytes(snap.blob[s..s + Cast[int](atom.len)])
    }

    // Section 2: Symbols.
    for sym in snap.symbols {
        try ValidateEncodedValueStruct(sym.desc, atom_n, sym_n, cell_n, snap.cells)
        try w.PushU8(u8(sym.kind))
        try w.PushU8(sym.wk_id)
        try w.PushU8(sym.flags)
        try w.PushEncodedValue(sym.desc)
    }

    // Section 3: Shapes (strict topological parent < index order).
    for i in 0..snap.shapes.Len() {
        sh := &snap.shapes[i]
        if sh.parent != NoParentShape && sh.parent >= Cast[u32](i) {
            fail InvalidShapeGraph
        }
        try w.PushU32(sh.parent)
        try w.PushU16(sh.instance_type)
        try w.PushU16(sh.flags)
        try w.PushU8(sh.inline_cap)
        try w.PushU8(sh.internal_words)
        try w.PushU8(sh.transition_kind)
        try w.PushU8(sh.transition_attrs)
        try w.PushU8(u8(sh.proto_kind))
        try w.PushU8(u8(sh.key_kind))
        try w.PushU8(if sh.is_agent_local { 1 } else { 0 })
        if sh.proto_kind == ShapeProtoKind.ObjectCell {
            if sh.proto_ref.kind != RefKind.Cell {
                fail InvalidReference
            }
            try ValidateNodeRef(sh.proto_ref, atom_n, sym_n, cell_n)
            if snap.cells[Cast[int](sh.proto_ref.id)].is_string_bytes {
                fail InvalidReference
            }
            try w.PushNodeRef(sh.proto_ref)
        } else {
            try w.PushU64(sh.proto_raw)
        }
        if sh.key_kind == ShapeKeyKind.NodeRef {
            if sh.key_ref.kind == RefKind.Null {
                fail InvalidReference
            }
            try ValidateNodeRef(sh.key_ref, atom_n, sym_n, cell_n)
            try w.PushNodeRef(sh.key_ref)
        } else {
            try w.PushU64(sh.key_raw)
        }
    }

    // Section 4: Cells.
    for i in 0..snap.cells.Len() {
        ce := snap.cells[i]
        var cflags: u8 = 0
        if ce.is_dynamic_shape {
            if ce.shape_id >= shape_n {
                fail InvalidShapeGraph
            }
            cflags = cflags | 1
        }
        if ce.is_string_bytes {
            cflags = cflags | 2
            if u64(ce.payload_len) > u64(MaxSnapshotStringBytes) {
                fail LimitExceeded
            }
        } else {
            if ce.cell_bytes < 8 || (ce.cell_bytes & 7) != 0 || ce.cell_bytes > MaxSnapshotCellBytes {
                fail CorruptPayload
            }
            if u64(ce.payload_len) != u64(ce.cell_bytes) -% 8 {
                fail CorruptPayload
            }
        }
        if u64(ce.payload_off) +% u64(ce.payload_len) > blob_len {
            fail CorruptPayload
        }
        try w.PushU8(cflags)
        try w.PushU32(ce.shape_id)
        try w.PushU8(ce.aux8)
        try w.PushU16(ce.aux16)
        try w.PushU32(ce.cell_bytes)
        try w.PushU32(ce.payload_len)
        ps := Cast[int](ce.payload_off)
        try w.PushBytes(snap.blob[ps..ps + Cast[int](ce.payload_len)])
    }

    // Section 5: Field relocations.
    for r in snap.relocs {
        if r.cell_id >= cell_n {
            fail InvalidRelocation
        }
        ce := &snap.cells[Cast[int](r.cell_id)]
        if ce.is_string_bytes {
            fail InvalidRelocation
        }
        width: u32 = if r.kind == RelocKind.Value { 8 } else { 4 }
        if r.off < 8 || (r.off & (width -% 1)) != 0 || u64(r.off) +% u64(width) > u64(ce.cell_bytes) {
            fail InvalidRelocation
        }
        try ValidateNodeRef(r.target, atom_n, sym_n, cell_n)
        if r.kind == RelocKind.Value {
            if r.val_kind == ValKind.Raw {
                fail InvalidRelocation
            }
            try ValidateValRefKind(r.val_kind, r.target)
            try ValidateValCellKind(r.val_kind, r.target, snap.cells)
        } else if r.target.kind == RefKind.Null {
            fail InvalidRelocation
        }
        try w.PushU32(r.cell_id)
        try w.PushU32(r.off)
        try w.PushU8(u8(r.kind))
        try w.PushU8(u8(r.val_kind))
        try w.PushNodeRef(r.target)
    }

    // Section 6: Intrinsics.
    for ev in snap.intrinsics {
        try ValidateEncodedValueStruct(ev, atom_n, sym_n, cell_n, snap.cells)
        try w.PushEncodedValue(ev)
    }

    // Section 7: Globals.
    for g in snap.globals {
        if g.key.kind != RefKind.Atom && g.key.kind != RefKind.Symbol {
            fail InvalidReference
        }
        try ValidateNodeRef(g.key, atom_n, sym_n, cell_n)
        try ValidateEncodedValueStruct(g.val, atom_n, sym_n, cell_n, snap.cells)
        try w.PushNodeRef(g.key)
        try w.PushU8(g.attrs)
        try w.PushEncodedValue(g.val)
    }

    // Section 8 (optional): App code & metadata bundle.
    has_code := snap.code_bundle.Len() > 0
    if has_code {
        if Cast[u64](snap.code_bundle.Len()) > u64(MaxSnapshotCodeBundleBytes) {
            fail LimitExceeded
        }
        try w.PushU32(Trunc[u32](Cast[u64](snap.code_bundle.Len())))
        try w.PushBytes(snap.code_bundle)
    }

    total_len := w.out.Len()
    if total_len > MaxSnapshotBytes {
        fail LimitExceeded
    }
    payload_len := Cast[u64](total_len - SnapshotHeaderBytes)
    out := a.Slice[u8](total_len) else { fail OutOfMemory }
    src := w.out.Items()
    for i in 0..total_len {
        out[i] = src[i]
    }
    for i in 0..4 {
        out[i] = SnapshotMagic[i]
    }
    hdr_flags: u32 = if has_code { SnapshotExpectedFlags | SnapshotFlagHasCode } else { SnapshotExpectedFlags }
    hdr_secs: u32 = if has_code { SnapshotAppSectionCount } else { SnapshotSectionCount }
    _ = bits.WriteU32LE(out, 4, SnapshotVersion)
    _ = bits.WriteU32LE(out, 8, hdr_flags)
    _ = bits.WriteU32LE(out, 12, hdr_secs)
    _ = bits.WriteU64LE(out, 16, snap.abi_fingerprint)
    _ = bits.WriteU64LE(out, 24, payload_len)
    sum := ComputeSnapshotChecksum(out[..])
    for i in 0..32 {
        out[32 + i] = sum[i]
    }
    return out[..]
}

VerifyHeaderAndCounts(bytes: []u8, expected_fingerprint: ?u64): ImageError!SnapshotInfo {
    if bytes.Len() > MaxSnapshotBytes {
        fail LimitExceeded
    }
    if bytes.Len() < SnapshotHeaderBytes + CountsBlockBytes {
        if bytes.Len() >= 4 {
            if bytes[0] != SnapshotMagic[0] || bytes[1] != SnapshotMagic[1] || bytes[2] != SnapshotMagic[2] || bytes[3] != SnapshotMagic[3] {
                fail BadMagic
            }
        }
        fail Truncated
    }
    if bytes[0] != SnapshotMagic[0] || bytes[1] != SnapshotMagic[1] || bytes[2] != SnapshotMagic[2] || bytes[3] != SnapshotMagic[3] {
        fail BadMagic
    }
    version := bits.ReadU32LE(bytes, 4) else { fail CorruptHeader }
    if version != SnapshotVersion {
        fail UnsupportedVersion
    }
    flags := bits.ReadU32LE(bytes, 8) else { fail CorruptHeader }
    has_code := flags == (SnapshotExpectedFlags | SnapshotFlagHasCode)
    if flags != SnapshotExpectedFlags && !has_code {
        fail BadFlags
    }
    sec_count := bits.ReadU32LE(bytes, 12) else { fail CorruptHeader }
    expected_secs: u32 = if has_code { SnapshotAppSectionCount } else { SnapshotSectionCount }
    if sec_count != expected_secs {
        fail CorruptHeader
    }
    fp := bits.ReadU64LE(bytes, 16) else { fail CorruptHeader }
    if exp := expected_fingerprint {
        if fp != exp {
            fail FingerprintMismatch
        }
    }
    payload_len := bits.ReadU64LE(bytes, 24) else { fail CorruptHeader }
    actual_payload := Cast[u64](bytes.Len() - SnapshotHeaderBytes)
    if payload_len > actual_payload {
        fail Truncated
    }
    if payload_len < actual_payload {
        fail TrailingBytes
    }
    expected_sum := ComputeSnapshotChecksum(bytes)
    if !simd.Equal(bytes[32..64], &expected_sum) {
        fail ChecksumMismatch
    }
    var r := BufReader.New(bytes[SnapshotHeaderBytes..])
    atom_n := try r.ReadU32()
    sym_n := try r.ReadU32()
    shape_n := try r.ReadU32()
    cell_n := try r.ReadU32()
    reloc_n := try r.ReadU32()
    intr_n := try r.ReadU32()
    glob_n := try r.ReadU32()
    if atom_n > MaxSnapshotAtoms || sym_n > MaxSnapshotSymbols || shape_n > MaxSnapshotShapes ||
        cell_n > MaxSnapshotCells || reloc_n > MaxSnapshotRelocs || intr_n > MaxSnapshotIntrinsics ||
        glob_n > MaxSnapshotGlobals {
        fail LimitExceeded
    }
    return SnapshotInfo(
        version: version,
        flags: flags,
        abi_fingerprint: fp,
        total_bytes: Cast[u64](bytes.Len()),
        payload_bytes: payload_len,
        checksum: expected_sum,
        atom_count: atom_n,
        symbol_count: sym_n,
        shape_count: shape_n,
        cell_count: cell_n,
        reloc_count: reloc_n,
        intrinsic_count: intr_n,
        global_count: glob_n,
    )
}

/// Verifies header magic, version, flags, optional ABI fingerprint, BLAKE3 checksum, and every structural section
/// bound without allocating decoded output tables (`IMG4`, G1 panic-free).
export VerifySnapshot(bytes: []u8, expected_fingerprint: ?u64): ImageError!SnapshotInfo {
    info := try VerifyHeaderAndCounts(bytes, expected_fingerprint)
    var r := BufReader.New(bytes[SnapshotHeaderBytes..])
    _ = try r.ReadRange(28)
    gpk := try DecodeProtoKind(try r.ReadU8())
    gext := try r.ReadU8()
    gres := try r.ReadU16()
    gproto := try r.ReadU64()
    if gext > 1 || gres != 0 {
        fail CorruptHeader
    }
    if gpk == ShapeProtoKind.ObjectCell && gproto >= u64(info.cell_count) {
        fail InvalidReference
    }
    for _ in 0..Cast[int](info.atom_count) {
        n := try r.ReadU32()
        if n > MaxSnapshotStringBytes {
            fail LimitExceeded
        }
        _ = try r.ReadRange(int(n))
    }
    for _ in 0..Cast[int](info.symbol_count) {
        _ = try DecodeSymbolKind(try r.ReadU8())
        _ = try r.ReadU8()
        _ = try r.ReadU8()
        _ = try r.ReadEncodedValue(info.atom_count, info.symbol_count, info.cell_count)
    }
    for i in 0..Cast[int](info.shape_count) {
        parent := try r.ReadU32()
        if parent != NoParentShape && parent >= Cast[u32](i) {
            fail InvalidShapeGraph
        }
        _ = try r.ReadU16()
        _ = try r.ReadU16()
        _ = try r.ReadU8()
        _ = try r.ReadU8()
        _ = try r.ReadU8()
        _ = try r.ReadU8()
        pk := try DecodeProtoKind(try r.ReadU8())
        kk := try DecodeKeyKind(try r.ReadU8())
        al := try r.ReadU8()
        if al > 1 {
            fail InvalidShapeGraph
        }
        if pk == ShapeProtoKind.ObjectCell {
            pref := try r.ReadNodeRef(info.atom_count, info.symbol_count, info.cell_count)
            if pref.kind != RefKind.Cell {
                fail InvalidReference
            }
        } else {
            _ = try r.ReadU64()
        }
        if kk == ShapeKeyKind.NodeRef {
            kref := try r.ReadNodeRef(info.atom_count, info.symbol_count, info.cell_count)
            if kref.kind == RefKind.Null {
                fail InvalidReference
            }
        } else {
            _ = try r.ReadU64()
        }
    }
    for _ in 0..Cast[int](info.cell_count) {
        cflags := try r.ReadU8()
        if (cflags & ~u8(3)) != 0 {
            fail CorruptPayload
        }
        sid := try r.ReadU32()
        if (cflags & 1) != 0 && sid >= info.shape_count {
            fail InvalidShapeGraph
        }
        _ = try r.ReadU8()
        _ = try r.ReadU16()
        cbytes := try r.ReadU32()
        plen := try r.ReadU32()
        if (cflags & 2) != 0 {
            if plen > MaxSnapshotStringBytes {
                fail LimitExceeded
            }
        } else {
            if cbytes < 8 || (cbytes & 7) != 0 || cbytes > MaxSnapshotCellBytes || u64(plen) != u64(cbytes) -% 8 {
                fail CorruptPayload
            }
        }
        _ = try r.ReadRange(int(plen))
    }
    for _ in 0..Cast[int](info.reloc_count) {
        cid := try r.ReadU32()
        off := try r.ReadU32()
        rk := try DecodeRelocKind(try r.ReadU8())
        vk := try DecodeValKind(try r.ReadU8())
        target := try r.ReadNodeRef(info.atom_count, info.symbol_count, info.cell_count)
        width: u32 = if rk == RelocKind.Value { 8 } else { 4 }
        if cid >= info.cell_count || off < 8 || (off & (width -% 1)) != 0 {
            fail InvalidRelocation
        }
        if rk == RelocKind.Value {
            if vk == ValKind.Raw {
                fail InvalidRelocation
            }
            try ValidateValRefKind(vk, target)
        } else if target.kind == RefKind.Null {
            fail InvalidRelocation
        }
    }
    for _ in 0..Cast[int](info.intrinsic_count) {
        _ = try r.ReadEncodedValue(info.atom_count, info.symbol_count, info.cell_count)
    }
    for _ in 0..Cast[int](info.global_count) {
        key := try r.ReadNodeRef(info.atom_count, info.symbol_count, info.cell_count)
        if key.kind != RefKind.Atom && key.kind != RefKind.Symbol {
            fail InvalidReference
        }
        _ = try r.ReadU8()
        _ = try r.ReadEncodedValue(info.atom_count, info.symbol_count, info.cell_count)
    }
    if (info.flags & SnapshotFlagHasCode) != 0 {
        cb_len := try r.ReadU32()
        if cb_len == 0 {
            fail CorruptPayload
        }
        if cb_len > MaxSnapshotCodeBundleBytes {
            fail LimitExceeded
        }
        _ = try r.ReadRange(int(cb_len))
    }
    if r.Remaining() != 0 {
        fail TrailingBytes
    }
    return info
}

/// Verifies and decodes a binary `"OCTI"` snapshot into arena `a`, borrowing `bytes[SnapshotHeaderBytes..]`
/// directly as `SnapshotData.blob` with zero payload copies (`IMG2`, `IMG4`, G1 panic-free).
export DecodeSnapshot(a: &Arena, bytes: []u8, expected_fingerprint: ?u64): ImageError!SnapshotData from a, bytes {
    info := try VerifyHeaderAndCounts(bytes, expected_fingerprint)
    payload_bytes := bytes[SnapshotHeaderBytes..]
    var r := BufReader.New(payload_bytes)
    _ = try r.ReadRange(28)
    gpk := try DecodeProtoKind(try r.ReadU8())
    gext := try r.ReadU8()
    gres := try r.ReadU16()
    gproto := try r.ReadU64()
    if gext > 1 || gres != 0 {
        fail CorruptHeader
    }
    var gproto_ref := NullNodeRef
    if gpk == ShapeProtoKind.ObjectCell {
        if gproto >= u64(info.cell_count) {
            fail InvalidReference
        }
        gproto_ref = NodeRef(kind: RefKind.Cell, id: Trunc[u32](gproto))
    }

    atoms := a.Slice[AtomEntry](Cast[int](info.atom_count)) else { fail OutOfMemory }
    for i in 0..Cast[int](info.atom_count) {
        n := try r.ReadU32()
        if n > MaxSnapshotStringBytes {
            fail LimitExceeded
        }
        rng := try r.ReadRange(int(n))
        atoms[i] = AtomEntry(off: rng.off, len: rng.len)
    }

    symbols := a.Slice[SymbolEntry](Cast[int](info.symbol_count)) else { fail OutOfMemory }
    for i in 0..Cast[int](info.symbol_count) {
        sk := try DecodeSymbolKind(try r.ReadU8())
        wk := try r.ReadU8()
        fl := try r.ReadU8()
        desc := try r.ReadEncodedValue(info.atom_count, info.symbol_count, info.cell_count)
        symbols[i] = SymbolEntry(kind: sk, wk_id: wk, flags: fl, desc: desc)
    }

    shapes := a.Slice[ShapeEntry](Cast[int](info.shape_count)) else { fail OutOfMemory }
    for i in 0..Cast[int](info.shape_count) {
        parent := try r.ReadU32()
        if parent != NoParentShape && parent >= Cast[u32](i) {
            fail InvalidShapeGraph
        }
        inst := try r.ReadU16()
        sflags := try r.ReadU16()
        icap := try r.ReadU8()
        iwords := try r.ReadU8()
        tkind := try r.ReadU8()
        tattrs := try r.ReadU8()
        pk := try DecodeProtoKind(try r.ReadU8())
        kk := try DecodeKeyKind(try r.ReadU8())
        al := try r.ReadU8()
        if al > 1 {
            fail InvalidShapeGraph
        }
        var praw: u64 = 0
        var pref := NullNodeRef
        if pk == ShapeProtoKind.ObjectCell {
            pref = try r.ReadNodeRef(info.atom_count, info.symbol_count, info.cell_count)
            if pref.kind != RefKind.Cell {
                fail InvalidReference
            }
        } else {
            praw = try r.ReadU64()
        }
        var kraw: u64 = 0
        var kref := NullNodeRef
        if kk == ShapeKeyKind.NodeRef {
            kref = try r.ReadNodeRef(info.atom_count, info.symbol_count, info.cell_count)
            if kref.kind == RefKind.Null {
                fail InvalidReference
            }
        } else {
            kraw = try r.ReadU64()
        }
        shapes[i] = ShapeEntry(
            parent: parent,
            instance_type: inst,
            flags: sflags,
            inline_cap: icap,
            internal_words: iwords,
            transition_kind: tkind,
            transition_attrs: tattrs,
            proto_kind: pk,
            key_kind: kk,
            is_agent_local: al != 0,
            proto_raw: praw,
            proto_ref: pref,
            key_raw: kraw,
            key_ref: kref,
        )
    }

    cells := a.Slice[CellEntry](Cast[int](info.cell_count)) else { fail OutOfMemory }
    for i in 0..Cast[int](info.cell_count) {
        cflags := try r.ReadU8()
        if (cflags & ~u8(3)) != 0 {
            fail CorruptPayload
        }
        is_dyn := (cflags & 1) != 0
        is_str := (cflags & 2) != 0
        sid := try r.ReadU32()
        if is_dyn && sid >= info.shape_count {
            fail InvalidShapeGraph
        }
        aux8 := try r.ReadU8()
        aux16 := try r.ReadU16()
        cbytes := try r.ReadU32()
        plen := try r.ReadU32()
        if is_str {
            if plen > MaxSnapshotStringBytes {
                fail LimitExceeded
            }
        } else {
            if cbytes < 8 || (cbytes & 7) != 0 || cbytes > MaxSnapshotCellBytes || u64(plen) != u64(cbytes) -% 8 {
                fail CorruptPayload
            }
        }
        prng := try r.ReadRange(int(plen))
        cells[i] = CellEntry(
            is_dynamic_shape: is_dyn,
            is_string_bytes: is_str,
            shape_id: sid,
            aux8: aux8,
            aux16: aux16,
            cell_bytes: cbytes,
            payload_off: prng.off,
            payload_len: prng.len,
        )
    }

    // Cross-validate earlier forward references against decoded `cells` (string vs object cell kind).
    if gpk == ShapeProtoKind.ObjectCell && cells[Cast[int](gproto_ref.id)].is_string_bytes {
        fail InvalidReference
    }
    for sym in symbols {
        try ValidateValCellKind(sym.desc.kind, sym.desc.target, cells[..])
    }
    for sh in shapes {
        if sh.proto_kind == ShapeProtoKind.ObjectCell && cells[Cast[int](sh.proto_ref.id)].is_string_bytes {
            fail InvalidReference
        }
    }

    relocs := a.Slice[FieldReloc](Cast[int](info.reloc_count)) else { fail OutOfMemory }
    for i in 0..Cast[int](info.reloc_count) {
        cid := try r.ReadU32()
        off := try r.ReadU32()
        rk := try DecodeRelocKind(try r.ReadU8())
        vk := try DecodeValKind(try r.ReadU8())
        target := try r.ReadNodeRef(info.atom_count, info.symbol_count, info.cell_count)
        if cid >= info.cell_count {
            fail InvalidRelocation
        }
        ce := &cells[int(cid)]
        width: u32 = if rk == RelocKind.Value { 8 } else { 4 }
        if ce.is_string_bytes || off < 8 || (off & (width -% 1)) != 0 || u64(off) +% u64(width) > u64(ce.cell_bytes) {
            fail InvalidRelocation
        }
        if rk == RelocKind.Value {
            if vk == ValKind.Raw {
                fail InvalidRelocation
            }
            try ValidateValRefKind(vk, target)
            try ValidateValCellKind(vk, target, cells[..])
        } else if target.kind == RefKind.Null {
            fail InvalidRelocation
        }
        relocs[i] = FieldReloc(cell_id: cid, off: off, kind: rk, val_kind: vk, target: target)
    }

    intrinsics := a.Slice[EncodedValue](Cast[int](info.intrinsic_count)) else { fail OutOfMemory }
    for i in 0..Cast[int](info.intrinsic_count) {
        ev := try r.ReadEncodedValue(info.atom_count, info.symbol_count, info.cell_count)
        try ValidateValCellKind(ev.kind, ev.target, cells[..])
        intrinsics[i] = ev
    }

    globals := a.Slice[GlobalEntry](Cast[int](info.global_count)) else { fail OutOfMemory }
    for i in 0..Cast[int](info.global_count) {
        key := try r.ReadNodeRef(info.atom_count, info.symbol_count, info.cell_count)
        if key.kind != RefKind.Atom && key.kind != RefKind.Symbol {
            fail InvalidReference
        }
        attrs := try r.ReadU8()
        val := try r.ReadEncodedValue(info.atom_count, info.symbol_count, info.cell_count)
        try ValidateValCellKind(val.kind, val.target, cells[..])
        globals[i] = GlobalEntry(key: key, attrs: attrs, val: val)
    }

    var code_bundle: []u8 = payload_bytes[0..0]
    if (info.flags & SnapshotFlagHasCode) != 0 {
        cb_len := try r.ReadU32()
        if cb_len == 0 {
            fail CorruptPayload
        }
        if cb_len > MaxSnapshotCodeBundleBytes {
            fail LimitExceeded
        }
        cb_rng := try r.ReadRange(int(cb_len))
        cb_start := Cast[int](cb_rng.off)
        code_bundle = payload_bytes[cb_start..cb_start + Cast[int](cb_rng.len)]
    }

    if r.Remaining() != 0 {
        fail TrailingBytes
    }
    return SnapshotData(
        abi_fingerprint: info.abi_fingerprint,
        global_proto_kind: gpk,
        global_proto_raw: gproto,
        global_proto_ref: gproto_ref,
        global_extensible: gext != 0,
        blob: payload_bytes,
        atoms: atoms[..],
        symbols: symbols[..],
        shapes: shapes[..],
        cells: cells[..],
        relocs: relocs[..],
        intrinsics: intrinsics[..],
        globals: globals[..],
        code_bundle: code_bundle,
    )
}
