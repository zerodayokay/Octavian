// Why: Exports trusted-space table strides, shifts, and field offsets indexed by generated JIT code.
// What: `StackProbeAddressBias`, `RegionShimTableOffset`, code-table constants (`CodeEntryBytes`..`CodeEntryRegs`), tier-budget constants (`BudgetEntryBytes`..`BudgetOverlay`), code-image offsets (`ImageKind`..`ImageCode`), and IC/stub-record constants (`IcEntryBytes`..`StubParamBytes`).
// How: Pairs non-power-of-two or 16/64-byte entry sizes with explicit log2 shift constants and derives field offsets directly from owner packages (`oct_heap.trusted`, `oct_front.lumen`, `oct_exec.ic`).

import oct_exec.ic
import oct_front.lumen
import oct_heap.trusted
import std.atomic

/// The stack probe addresses each page by adding its signed offset directly to the original RSP.
export const StackProbeAddressBias: int = 0

/// Start of the shim addresses in the region-owned chunk.
export const RegionShimTableOffset: int = 64

// ----- Code-table entries (`oct_heap.trusted.CodeTableEntry`). -----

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

/// A, the declared parameter count, a u16: bits 47..32 of the little-endian kind word (4).
/// `oct_jit.rt`'s layout test checks it against `trusted.PackCodeKindWord`.
export const CodeEntryArity: int = trusted.OffCodeArity

/// R, the register count, a u16: bits 63..48 of the kind word (6).
export const CodeEntryRegs: int = trusted.OffCodeRegs

// ----- Tier-budget entries, reached from `cx.tier_budget`. -----

/// Bytes of a tier-budget entry (16).
export const BudgetEntryBytes: int = trusted.BudgetEntryBytes

/// log2 of `BudgetEntryBytes` (4).
export const BudgetEntryShift: int = 4

/// The function's budget, an i32, decremented by `sub dword [entry], weight` (0).
export const BudgetValue: int = trusted.OffBudget

/// Ray's `quick_fails`, a u16 in the spare bytes after the budget (4).
export const BudgetQuickFails: int = trusted.OffQuickFails

/// The agent-local overlay word: this agent's code address for the function, or 0 (8).
export const BudgetOverlay: int = trusted.OffOverlay

// ----- The code record's trusted image (`oct_front.lumen`). -----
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

/// The instruction bytes: `cx.code` is the image's address plus this (112).
export const ImageCode: int = lumen.ImageCodeOffset

// ----- IC entries and stub records. -----
// OCT: provisional layout: the stub record belongs to `oct_exec.ic`, so these mirror its constants and
// move with any re-layout. An IC entry is the head word of a site's chain, an `atomic.Atomic[u32]` held
// per site in the code record's IC table.

/// Bytes of an IC entry (4).
export const IcEntryBytes: int = SizeOf[atomic.Atomic[u32]]()

/// log2 of `IcEntryBytes` (2): `lea r9, [r9 + site * 4]`.
export const IcEntryShift: int = 2

/// The chain's head record index, read with acquire order, a plain load on x86-64 (0).
export const IcEntryHead: int = 0

/// Bytes of a stub record (64): one cache line holds everything a hit reads.
export const StubRecordBytes: int = ic.StubRecordSize

/// log2 of `StubRecordBytes` (6).
export const StubRecordShift: int = 6

/// The next record of the chain, a u32 (0).
export const StubNext: int = ic.OffStubNext

/// The record's machine template's code-table index, a u32 (4).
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

/// Param 0, a u64; param i is at StubParams + StubParamBytes * i, `[r10 + field]` in a template (24).
export const StubParams: int = ic.OffStubParams

/// Bytes of one stub param (8).
export const StubParamBytes: int = SizeOf[u64]()
