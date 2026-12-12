// Why: snapshot encoders, decoders, and runtime loaders need shared binary format constants, error variants, record types, and ABI fingerprint helpers.
// What: `Layer`, snapshot header/limit constants (`SnapshotMagic`..`MaxSnapshotStringBytes`), `ImageError`, `RefKind`, `NodeRef`, `ValKind`, `EncodedValue`, section entry structs, `SnapshotData`, `SnapshotInfo`, `BaseAbiFingerprint`, and `MixFingerprint`.
// How: defines explicit `u32`/`int` capacity bounds and FNV/SipHash ABI fingerprinting so corrupt or incompatible snapshot images fail cleanly.

import cage
import halo
import oct_base.bits
import oct_base.hash
import trusted
import walk
import word

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + halo.Layer() + walk.Layer()
}

/// 4-byte binary snapshot magic (`"OCTI"`).
export const SnapshotMagic: [4]u8 = [0x4F, 0x43, 0x54, 0x49]

/// Binary snapshot format version.
export const SnapshotVersion: u32 = 1

/// Fixed header size in bytes (magic + version + flags + section_count + fingerprint + payload_len + BLAKE3).
export const SnapshotHeaderBytes: int = 64

/// Fixed section count in version 1 (`atoms`, `symbols`, `shapes`, `cells`, `relocs`, `intrinsics`, `globals`).
export const SnapshotSectionCount: u32 = 7

/// Section count when `SnapshotFlagHasCode` is set (sections 1-7 + Section 8 `code_bundle`).
export const SnapshotAppSectionCount: u32 = 8

/// Header flag: little-endian payload encoding.
export const SnapshotFlagLittleEndian: u32 = 1 << 0
/// Header flag: 64-bit NaN-boxed word model.
export const SnapshotFlag64Bit: u32 = 1 << 1
/// Header flag: relocatable pre-bootstrapped realm template (`IMG1`).
export const SnapshotFlagRealmTemplate: u32 = 1 << 2
/// Header flag: snapshot includes Section 8 `code_bundle` (compiled JS bytecode functions, ES module records, native class metadata).
export const SnapshotFlagHasCode: u32 = 1 << 3

/// Expected flags mask for host snapshots on 64-bit little-endian targets.
export const SnapshotExpectedFlags: u32 = SnapshotFlagLittleEndian | SnapshotFlag64Bit | SnapshotFlagRealmTemplate

/// Defensive G1 upper bound on Section 8 `code_bundle` byte length (`64 MiB`).
export const MaxSnapshotCodeBundleBytes: u32 = 64 * 1024 * 1024

/// Sentinel `ShapeEntry.parent` value denoting a root shape.
export const NoParentShape: u32 = 0xFFFF_FFFF

/// Defensive upper bound on total `"OCTI"` snapshot byte length (guarantees `u32`/`int` offset safety).
export const MaxSnapshotBytes: int = 0x7FFF_FFFF
/// Defensive G1 upper bound on snapshot atom table length.
export const MaxSnapshotAtoms: u32 = 1_000_000
/// Defensive G1 upper bound on snapshot symbol table length.
export const MaxSnapshotSymbols: u32 = 256_000
/// Defensive G1 upper bound on snapshot shape table length.
export const MaxSnapshotShapes: u32 = 256_000
/// Defensive G1 upper bound on snapshot cell table length.
export const MaxSnapshotCells: u32 = 1_000_000
/// Defensive G1 upper bound on snapshot field relocation table length.
export const MaxSnapshotRelocs: u32 = 4_000_000
/// Defensive G1 upper bound on snapshot realm intrinsic slots.
export const MaxSnapshotIntrinsics: u32 = 1024
/// Defensive G1 upper bound on snapshot global dictionary entries.
export const MaxSnapshotGlobals: u32 = 256_000
/// Defensive G1 upper bound on a single snapshot cell byte size.
export const MaxSnapshotCellBytes: u32 = 16 * 1024 * 1024
/// Defensive G1 upper bound on a single snapshot atom or string byte length.
export const MaxSnapshotStringBytes: u32 = 16 * 1024 * 1024

/// Snapshot byte slice ended before the declared header or payload completed (`IMG4`).
export error Truncated
/// Snapshot leading 4 bytes did not match `"OCTI"` (`IMG4`).
export error BadMagic
/// Snapshot format version is unsupported by this engine build (`IMG4`).
export error UnsupportedVersion
/// Snapshot header flags do not match the host 64-bit little-endian template flags (`IMG4`).
export error BadFlags
/// Snapshot ABI/feature fingerprint does not match the loading cluster (`IMG4` step 1).
export error FingerprintMismatch
/// Snapshot BLAKE3 header/payload checksum failed verification (`IMG3`, `IMG4`).
export error ChecksumMismatch
/// Snapshot header section count or metadata fields are malformed (`IMG4`).
export error CorruptHeader
/// Snapshot payload record flags, sizes, or enum tags are invalid (`IMG4`).
export error CorruptPayload
/// Snapshot contains unexpected bytes past the declared payload length (`IMG4`).
export error TrailingBytes
/// Snapshot count or element byte size exceeds defensive G1 caps (`IMG4`).
export error LimitExceeded
/// Snapshot canonical `NodeRef` points out of bounds (`IMG4`).
export error InvalidReference
/// Snapshot shape parent chain or edge specification is invalid or cyclic (`IMG4` step 2).
export error InvalidShapeGraph
/// Snapshot cell field relocation offset, alignment, or target is invalid (`IMG4`).
export error InvalidRelocation

/// Error union for binary `"OCTI"` snapshot operations (`IMG4`).
export type ImageError = OutOfMemory | Truncated | BadMagic | UnsupportedVersion | BadFlags | FingerprintMismatch | ChecksumMismatch | CorruptHeader | CorruptPayload | TrailingBytes | LimitExceeded | InvalidReference | InvalidShapeGraph | InvalidRelocation

/// Target category for a canonical snapshot reference.
export enum RefKind: u8 {
    Null
    Atom
    Symbol
    Cell
}

/// Relocatable reference into one of the snapshot's canonical node tables.
export struct NodeRef {
    export kind: RefKind
    export id: u32
}

/// Null canonical reference (`cage` index 0).
export const NullNodeRef: NodeRef = NodeRef(kind: RefKind.Null, id: 0)

/// Encoding category for a NaN-boxed JavaScript value inside a snapshot.
export enum ValKind: u8 {
    /// Non-reference primitive (`Undefined`, `Null`, `Boolean`, `Int32`, `Double`, `Hole`), stored in `raw`.
    Raw
    /// Object reference (`word.EncodeObject`).
    Object
    /// String reference (`word.EncodeString`).
    String
    /// Symbol reference (`word.EncodeSymbol`).
    Symbol
    /// BigInt reference (`word.EncodeBigInt`).
    BigInt
}

/// Relocatable NaN-boxed value entry.
export struct EncodedValue {
    export kind: ValKind
    export raw: u64
    export target: NodeRef
}

/// Helper for encoding a raw primitive value word.
export RawEncodedValue(v: word.Value): EncodedValue {
    return EncodedValue(kind: ValKind.Raw, raw: v, target: NullNodeRef)
}

/// Canonical WTF-8 atom record indexing into `SnapshotData.blob` (hashes omitted and recomputed per secret, `IMG3`).
export struct AtomEntry {
    export off: u32
    export len: u32
}

/// Symbol category inside a snapshot.
export enum SymbolKind: u8 {
    WellKnown
    Private
    Registered
}

/// Canonical symbol record (recreated with target cluster's identity-hash generator & secret, `IMG3`).
export struct SymbolEntry {
    export kind: SymbolKind
    export wk_id: u8
    export flags: u8
    export desc: EncodedValue
}

/// Prototype representation on a root shape or global object.
export enum ShapeProtoKind: u8 {
    /// Raw encoded prototype (`ProtoNull` or `EncodeIntrinsicProto(...)`).
    Raw
    /// Tagged heap object prototype referencing a snapshot cell.
    ObjectCell
}

/// Transition-key representation on a non-root shape edge.
export enum ShapeKeyKind: u8 {
    /// Raw non-reference edge key (capacity, dictionary flags, intrinsic/null proto).
    Raw
    /// Relocatable cage-index key (atom, symbol, or object-prototype cell).
    NodeRef
}

/// Canonical shape record ordered topologically (`parent == NoParentShape` or `parent < index`).
export struct ShapeEntry {
    export parent: u32
    export instance_type: u16
    export flags: u16
    export inline_cap: u8
    export internal_words: u8
    export transition_kind: u8
    export transition_attrs: u8
    export proto_kind: ShapeProtoKind
    export key_kind: ShapeKeyKind
    export is_agent_local: bool
    export proto_raw: u64
    export proto_ref: NodeRef
    export key_raw: u64
    export key_ref: NodeRef
}

/// Relocation slot kind inside a cell's payload.
export enum RelocKind: u8 {
    /// 8-byte NaN-boxed `word.Value` field.
    Value
    /// 4-byte `ref32` cage-index field.
    Ref32
}

/// Relocation patch inside cell `cell_id` at byte offset `off`.
export struct FieldReloc {
    export cell_id: u32
    export off: u32
    export kind: RelocKind
    export val_kind: ValKind
    export target: NodeRef
}

/// Canonical heap cell record.
export struct CellEntry {
    /// True when `shape_id` indexes `SnapshotData.shapes`; false when `shape_id` is an internal layout id (`1..255`).
    export is_dynamic_shape: bool
    /// True when this cell is a non-atom flat string whose WTF-8 bytes live in `blob[payload_off..]` (rehashed on load, `IMG3`).
    export is_string_bytes: bool
    export shape_id: u32
    export aux8: u8
    export aux16: u16
    export cell_bytes: u32
    /// Byte offset and length inside `SnapshotData.blob` (`cell_bytes - 8` raw bytes with relocs zeroed, or WTF-8 bytes if `is_string_bytes`).
    export payload_off: u32
    export payload_len: u32
}

/// Canonical global property dictionary record (`EX8`, `VC7`).
export struct GlobalEntry {
    export key: NodeRef
    export attrs: u8
    export val: EncodedValue
}

/// Complete decoded in-memory representation of a binary `"OCTI"` snapshot (`IMG2`).
export view struct SnapshotData {
    export abi_fingerprint: u64
    export global_proto_kind: ShapeProtoKind
    export global_proto_raw: u64
    export global_proto_ref: NodeRef
    export global_extensible: bool
    /// Backing byte slice referenced by `AtomEntry` (`off`/`len`) and `CellEntry` (`payload_off`/`payload_len`).
    export blob: []u8
    export atoms: []AtomEntry
    export symbols: []SymbolEntry
    export shapes: []ShapeEntry
    export cells: []CellEntry
    export relocs: []FieldReloc
    export intrinsics: []EncodedValue
    export globals: []GlobalEntry
    /// Optional Section 8 app-snapshot code & metadata bundle (empty for pure 7-section boot snapshots).
    export code_bundle: []u8
}

/// Returns the WTF-8 byte slice of atom `id` inside `self.blob`.
export SnapshotData.AtomBytes(&self, id: u32): []u8 from self {
    e := self.atoms[Cast[int](id)]
    s := Cast[int](e.off)
    return self.blob[s..s + Cast[int](e.len)]
}

/// Returns the payload byte slice of cell `id` inside `self.blob`.
export SnapshotData.CellPayload(&self, id: u32): []u8 from self {
    e := self.cells[Cast[int](id)]
    s := Cast[int](e.payload_off)
    return self.blob[s..s + Cast[int](e.payload_len)]
}

/// Verified header and section summary returned by `VerifySnapshot` without allocating decoded tables.
export struct SnapshotInfo {
    export version: u32
    export flags: u32
    export abi_fingerprint: u64
    export total_bytes: u64
    export payload_bytes: u64
    export checksum: [32]u8
    export atom_count: u32
    export symbol_count: u32
    export shape_count: u32
    export cell_count: u32
    export reloc_count: u32
    export intrinsic_count: u32
    export global_count: u32
}

const BaseFpSecret: hash.Secret = hash.Secret(k0: 0x4F43_5449_4142_4931, k1: 0x534E_4150_5348_4F54)

/// Computes the heap-layer ABI/layout fingerprint covering cell header sizes, cage geometry, NaN-box tags, and
/// shape-table invariants (`IMG4` step 1). Higher layers mix in intrinsic counts, native table counts, and cluster flags.
export BaseAbiFingerprint(): u64 {
    var buf: [64]u8 = [0; 64]
    b := mut buf[0..64]
    _ = bits.WriteU32LE(b, 0, SnapshotVersion)
    _ = bits.WriteU32LE(b, 4, SnapshotExpectedFlags)
    _ = bits.WriteU64LE(b, 8, cage.CellHeaderBytes)
    _ = bits.WriteU64LE(b, 16, cage.ObjectHeaderBytes)
    _ = bits.WriteU64LE(b, 24, cage.BlockSize)
    _ = bits.WriteU64LE(b, 32, cage.ChunkSize)
    _ = bits.WriteU32LE(b, 40, trusted.FirstDynamicShapeId)
    _ = bits.WriteU32LE(b, 44, u32(trusted.MaxFixedInternalWords))
    _ = bits.WriteU64LE(b, 48, word.Undefined)
    _ = bits.WriteU64LE(b, 56, word.Null)
    return hash.Sip13Bytes64(buf[0..64], BaseFpSecret)
}

/// Combines a base ABI fingerprint with an extra 64-bit domain word deterministically.
export MixFingerprint(acc: u64, word_val: u64): u64 {
    var buf: [16]u8 = [0; 16]
    b := mut buf[0..16]
    _ = bits.WriteU64LE(b, 0, acc)
    _ = bits.WriteU64LE(b, 8, word_val)
    return hash.Sip13Bytes64(buf[0..16], BaseFpSecret)
}
