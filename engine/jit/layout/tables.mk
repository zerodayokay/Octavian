import oct_exec.ic
import oct_front.lumen
import oct_heap.trusted
import std.atomic
import std.mem

// Trusted-space tables generated code indexes (11-contracts.md CT7, CT8; 12-jit.md 2.4, 4.5, 8.1; 03-execution.md
// 2.1, 2.7). An entry size that is not 1, 2, 4 or 8 bytes is not a SIB scale (12-jit.md 3.3), so each table also
// has its shift: an index is scaled by `shl` (or folded into a `lea`) before it is added to the base.

/// The stack probe addresses each page by adding its signed offset directly to the original RSP (J17).
export const StackProbeAddressBias: int = 0

/// Start of the shim addresses in the region-owned chunk (12-jit.md 2.2).
export const RegionShimTableOffset: int = 64

// ----- Code-table entries (CT8.1, 12-jit.md 2.4; oct_heap.trusted's CodeTableEntry). -----

/// Bytes of a code-table entry, function entry or code-object entry alike (16).
export const CodeEntryBytes: int = trusted.CodeTableEntrySize

/// log2 of `CodeEntryBytes` (4).
export const CodeEntryShift: int = 4

/// The kind word: kind in bits 3..0, code-object index in bits 31..4, A in bits 47..32, R in bits 63..48 (0).
export const CodeEntryKindWord: int = trusted.OffCodeKindWord

/// The aligned u32 selector in a prepared table (0). Acquire it before reading A, R or the address.
export const CodeEntrySelector: int = trusted.OffCodeSelector

/// The readiness bit in a prepared Ray or native selector. Compiled selectors use all 28 index bits.
export const CodeEntryAdapterReady: u32 = trusted.CodeAdapterReady

/// The immutable address (8) of a prepared code object or ready adapter.
export const CodeEntryPayload: int = trusted.OffCodePayload

/// The entry address in the legacy staged table (8).
export const CodeEntryAddr: int = trusted.OffCodeAddr

/// A, the declared parameter count, a u16: bits 47..32 of the little-endian kind word (4; 12-jit.md 3.8's frame
/// reservation reads it from the entry it loads anyway). oct_jit.rt's layout test checks it against
/// `trusted.PackCodeKindWord`.
export const CodeEntryArity: int = trusted.OffCodeArity

/// R, the register count, a u16: bits 63..48 of the kind word (6).
export const CodeEntryRegs: int = trusted.OffCodeRegs

// ----- Tier-budget entries (12-jit.md 2.4, 8.1; , ), reached from `cx.tier_budget`. -----

/// Bytes of a tier-budget entry (16).
export const BudgetEntryBytes: int = trusted.BudgetEntryBytes

/// log2 of `BudgetEntryBytes` (4).
export const BudgetEntryShift: int = 4

/// The function's budget, an i32, decremented by `sub dword [entry], weight` (0).
export const BudgetValue: int = trusted.OffBudget

/// Ray's `quick_fails`, a u16 in the spare bytes after the budget (4; 03 4.1.4, ).
export const BudgetQuickFails: int = trusted.OffQuickFails

/// The agent-local overlay word: this agent's code address for the function, or 0 (8; 12-jit.md 2.4, ).
export const BudgetOverlay: int = trusted.OffOverlay

// ----- The code record's trusted image (03 2.1, 2.7; oct_front.lumen's image.mk, (2)). -----
// The image is what a function state record's code pointer names and what `cx.code` points into, so generated code
// and the compilers read A, R and the flags from it. Each offset is image.mk's own export, the one its writer and
// reader use; oct_jit.rt's layout test reads a written image back at each.

/// The function kind, a u8 (0).
export const ImageKind: int = lumen.ImageOffKind

/// The flags, a u16 (2).
export const ImageFlags: int = lumen.ImageOffFlags

/// A, the declared parameter count, a u16 (4).
export const ImageParams: int = lumen.ImageOffParams

/// The local count, a u16 (6).
export const ImageLocals: int = lumen.ImageOffLocals

/// R, the register count, a u16 (8).
export const ImageRegs: int = lumen.ImageOffRegs

/// `Function.prototype.length`, a u16 (10).
export const ImageLength: int = lumen.ImageOffLength

/// The name atom, a u32 (12).
export const ImageNameAtom: int = lumen.ImageOffName

/// The source start, a u32 (16).
export const ImageSourceStart: int = lumen.ImageOffSourceStart

/// The source length, a u32 (20).
export const ImageSourceLen: int = lumen.ImageOffSourceLen

/// The section directory: per section an offset (u32) and a count (u32) (24).
export const ImageDir: int = lumen.ImageDirOffset

/// The instruction bytes: `cx.code` is the image's address plus this (112; ).
export const ImageCode: int = lumen.ImageCodeOffset

// ----- IC entries and stub records (CT7.1, CT7.4 to CT7.7; 12-jit.md 4.5). -----
// OCT: provisional layout, : the stub record is oct_exec.ic's (IC1, its Q1 open), so these are its consts and
// move with a re-layout. An IC entry is the head word of a site's chain, an `atomic.Atomic[u32]` the code record's
// IC table holds per site (where that table lives is L3-29's, Q7).

/// Bytes of an IC entry (4).
export const IcEntryBytes: int = SizeOf[atomic.Atomic[u32]]()

/// log2 of `IcEntryBytes` (2): `lea r9, [r9 + site * 4]` (12-jit.md 4.5 step 1).
export const IcEntryShift: int = 2

/// The chain's head record index, read with acquire order, a plain load on x86-64 (0; CT7.7).
export const IcEntryHead: int = 0

/// Bytes of a stub record (64): one cache line holds everything a hit reads.
export const StubRecordBytes: int = ic.StubRecordSize

/// log2 of `StubRecordBytes` (6).
export const StubRecordShift: int = 6

/// The next record of the chain, a u32 (0).
export const StubNext: int = ic.OffStubNext

/// The record's machine template's code-table index, a u32 (4; 12-jit.md 4.5 step 3).
export const StubTemplate: int = ic.OffStubTemplate

/// The op list's offset in the kind's op pool, a u32 (8).
export const StubOps: int = ic.OffStubOps

/// The IC case id, a u16 (12).
export const StubCaseId: int = ic.OffStubCaseId

/// The stub kind, a u8 (14).
export const StubKind: int = ic.OffStubKind

/// The op count, a u8 (15).
export const StubOpCount: int = ic.OffStubOpCount

/// The param count, a u8 (16).
export const StubParamCount: int = ic.OffStubParamCount

/// The chain length from this record, a u8 (17).
export const StubChainLen: int = ic.OffStubChainLen

/// Param 0, a u64; param i is at StubParams + StubParamBytes i, `[r10 + field]` in a template (24; 4.5 step 5).
export const StubParams: int = ic.OffStubParams

/// Bytes of one stub param (8).
export const StubParamBytes: int = SizeOf[u64]()

// ----- 2-way Megamorphic Property Cache (`oct_exec.ic.MegaPropEntry`, reached from `cx.mega_prop_table`; ). -----

/// Bytes of one 2-way megamorphic property cache entry (32; `align(8)` padded so 2 ways = 1 64-byte cache line).
export const MegaEntryBytes: int = SizeOf[ic.MegaPropEntry]()

/// Bytes of one 2-way megamorphic cache set (64 = 2 * 32).
export const MegaSetBytes: int = MegaEntryBytes * 2

/// log2 of `MegaSetBytes` (6): `shl r, 6` scales a set index (`0..2047`) into its byte offset.
export const MegaSetShift: u8 = 6

/// Set-index bitmask (`MegaPropSets - 1` = 2047).
export const MegaSetMask: int = Cast[int](ic.MegaPropSetMask)

/// Byte offset of `MegaPropEntry.shape_id` (0, u32).
export const MegaOffShapeId: int = mem.OffsetOf[ic.MegaPropEntry]("shape_id")

/// Byte offset of `MegaPropEntry.key_atom` (4, u32).
export const MegaOffKeyAtom: int = mem.OffsetOf[ic.MegaPropEntry]("key_atom")

/// Byte offset of `MegaPropEntry.realm_id` (8, u32).
export const MegaOffRealmId: int = mem.OffsetOf[ic.MegaPropEntry]("realm_id")

/// Byte offset of `MegaPropEntry.kind` (12, u8).
export const MegaOffKind: int = mem.OffsetOf[ic.MegaPropEntry]("kind")

/// Byte offset of `MegaPropEntry.byte_off` (20, u32).
export const MegaOffByteOff: int = mem.OffsetOf[ic.MegaPropEntry]("byte_off")

/// Byte offset of `MegaPropEntry.overflow_idx` (24, u32).
export const MegaOffOverflowIdx: int = mem.OffsetOf[ic.MegaPropEntry]("overflow_idx")
