// Why: JS execution needs a per-agent VM stack in trusted space whose cell reads/writes are branchlessly bounded inside a power-of-two virtual reservation.
// What: `Layer`, frame/cell constants (`DefaultVmStackReserveBytes`..`FrameTagArgsOnly`), `LumenFrameHeader`, `ScanRange`, `VmStack`, and `ComputeScanRange`.
// How: reserves power-of-two VM stack virtual memory registered in the fault claim table, commits pages explicitly via `CommitNextBlock`/`GrowCommit`, and masks byte offsets modulo the reservation.

import cage
import cx
import oct_base.bits
import oct_platform.fault
import oct_platform.vm
import std.math
import std.raw
import trusted
import word

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + cage.Layer() + cx.Layer() + fault.Layer() + vm.Layer() + trusted.Layer()
}

/// Default per-agent VM stack reservation size in bytes (4 MiB, power of two).
export const DefaultVmStackReserveBytes: u64 = 4_194_304

/// Default initial committed VM stack size in bytes (32 KiB, power of two).
export const DefaultVmStackInitCommitBytes: u64 = 32_768

/// Size of one VM stack cell in bytes (one 64-bit value word, CT1).
export const VmStackCellBytes: u64 = 8

/// Lumen frame cell 0: caller's vm_sp byte offset from cx.vm_base (untraced, CT1).
export const CellCallerVmSp: u64 = 0

/// Lumen frame cell 1: tagged function index carrying native-marker and args-only bits (untraced, CT1, CT1.1, CT1.2).
export const CellCodeRecord: u64 = 1

/// Lumen frame cell 2 holds the caller bytecode PC in the low word.
/// A native marker alone uses this cell for the entry record (CT1).
export const CellReturnState: u64 = 2

/// An OSR continuation sits above a native marker and the suspended
/// copy of its own Ray activation. Only one is a logical JS frame.
export const ReturnOsrCopy: u64 = 1 << 32

/// Lumen frame cell 3: actual argument count argc, untagged (untraced, CT1).
export const CellArgc: u64 = 3

/// Lumen frame cell 4: caller's realm index, untagged (untraced, CT1, CT12.5).
export const CellCallerRealm: u64 = 4

/// Lumen frame cell 5: callee function closure value (traced, CT1.1).
export const CellCallee: u64 = 5

/// Lumen frame cell 6: new.target value (traced, CT1.1).
export const CellNewTarget: u64 = 6

/// Lumen frame cell 7: `this` value, unified register 0 (traced).
export const CellThis: u64 = 7

/// Lumen frame cell 8: first declared argument cell (cells 8..7+A, traced, CT1.1).
export const CellArgsBase: u64 = 8

/// Number of leading untagged header cells skipped by GC (cells 0..4, CT1.1).
export const LumenHeaderUntracedCells: u64 = 5

/// Number of fixed header + receiver cells before declared arguments (cells 0..7, CT1).
export const LumenHeaderFixedCells: u64 = 8

/// Number of untagged cells in a native marker frame (cells 0..2, CT1.2).
export const NativeMarkerCells: u64 = 3

/// Cell 1 tag bit 32: identifies a 3-cell native marker frame rather than a Lumen frame (CT1.2).
export const FrameTagNativeMarker: u64 = 1 << 32

/// Cell 1 tag bit 33: args-only bit set by caller until callee prologue finishes move/fill (CT1.1, A-09).
export const FrameTagArgsOnly: u64 = 1 << 33

/// Encodes a Lumen frame's cell 1 from its function index and args-only state (CT1, CT1.1, CT8.1).
export EncodeLumenCodeCell(fn_index: u32, args_only: bool): u64 {
    tag := if args_only { FrameTagArgsOnly } else { 0 }
    return u64(fn_index) | tag
}

/// Encodes cell 1 of a native marker frame (CT1.2).
export EncodeNativeMarkerCell(): u64 {
    return FrameTagNativeMarker
}

/// Extracts the 32-bit function index from a Lumen frame's cell 1.
export DecodeFrameFnIndex(cell1: u64): u32 {
    return Trunc[u32](cell1 & 0xFFFF_FFFF)
}

/// Returns true iff cell 1 identifies a native marker frame (CT1.2).
export IsNativeMarkerCell(cell1: u64): bool {
    return (cell1 & FrameTagNativeMarker) != 0
}

/// Returns true iff cell 1 has the args-only bit set (CT1.1).
export IsArgsOnlyCell(cell1: u64): bool {
    return (cell1 & FrameTagArgsOnly) != 0
}

/// Returns cell 1 with the args-only bit cleared (called at the end of callee prologue move/fill, CT1).
export ClearArgsOnlyBit(cell1: u64): u64 {
    return cell1 & (0xFFFF_FFFF_FFFF_FFFF ^ FrameTagArgsOnly)
}

SaturatingAddU64(a: u64, b: u64): u64 {
    r := math.AddOverflow[u64](a, b)
    return if r.overflow { 0xFFFF_FFFF_FFFF_FFFF } else { r.value }
}

/// Computes the full Lumen frame byte reservation `8 * (8 + R + max(argc, A))`.
/// Saturates to u64 max on overflow so a corrupted argc can never wrap to a small byte count and bypass vm_limit.
export LumenFrameBytes(arity: u16, regs: u16, argc: u64): u64 {
    a := u64(arity)
    max_args := if argc > a { argc } else { a }
    cells := SaturatingAddU64(LumenHeaderFixedCells +% u64(regs), max_args)
    mul := math.MulOverflow[u64](VmStackCellBytes, cells)
    return if mul.overflow { 0xFFFF_FFFF_FFFF_FFFF } else { mul.value }
}

/// Decoded untagged header of a Lumen frame (cells 0..4, CT1).
export struct LumenFrameHeader {
    /// Cell 0: caller's vm_sp byte offset from cx.vm_base.
    export caller_vm_sp: u64
    /// Cell 1: raw tagged code-record word (function index + native-marker / args-only bits).
    export code_cell: u64
    /// Cell 2: Ray call bytecode offset or native exit/entry record address.
    export return_state: u64
    /// Cell 3: the actual argument count; in a native-kind frame, its arguments then its reserved temporaries.
    export argc: u64
    /// Cell 4: caller's realm index (CT12.5).
    export caller_realm: u64
}

/// Precise GC root scan range for a single VM-stack frame (CT1.1, CT1.2).
/// Traced cells are the half-open interval `[first_cell, end_cell)` relative to the frame's base `fp`.
export struct ScanRange {
    /// Inclusive first traced cell index within the frame (5 for Lumen frames, 0 for native markers).
    export first_cell: u64
    /// Exclusive end cell index within the frame (so traced cell count is end_cell - first_cell).
    export end_cell: u64
    /// True iff this frame is a 3-cell native marker frame with zero traced cells (CT1.2).
    export is_native_marker: bool
    /// True iff this Lumen frame had cell 1's args-only bit set (CT1.1).
    export args_only: bool
}

/// Returns the number of traced value cells in this scan range.
export ScanRange.TracedCount(&self): u64 {
    if self.end_cell <= self.first_cell {
        return 0
    }
    return self.end_cell -% self.first_cell
}

/// Per-agent VM stack in trusted space: power-of-two reservation with masked 8-byte cell access.
/// Every byte offset is masked to the reservation's power-of-two size and 8-byte aligned (one `and`, no branch):
/// LV4 and CT1.7's vm_limit push check keep verified code inside committed blocks, while a corrupted offset into
/// `[committed, reserve)` faults cleanly inside the uncommitted reservation and never escapes.
export linear struct VmStack {
    reservation: vm.Reservation
    vs_base: u64
    vs_reserve: u64
    vs_committed: u64
}

/// Reserves a power-of-two VM stack of `reserve_bytes` (>= 64 KiB) and commits `init_commit_bytes`
/// (page-aligned multiple in `[4 KiB, reserve_bytes]`, committed explicitly and never on touch).
export VmStack.New(reserve_bytes: u64, init_commit_bytes: u64): vm.Error!VmStack {
    if !bits.IsPowerOfTwo(reserve_bytes) || reserve_bytes < vm.GranuleAlign {
        fail vm.Misaligned
    }
    if init_commit_bytes < vm.PageBytes || init_commit_bytes > reserve_bytes || (init_commit_bytes & (vm.PageBytes -% 1)) != 0 {
        fail vm.Misaligned
    }
    res := try vm.Reservation.ReserveRegion(reserve_bytes)
    res.Commit(0, init_commit_bytes) else err {
        res.Release()
        fail err
    }
    base := res.Base()
    // The reservation joins the fault filter's claim table, so a corrupted offset
    // that reaches its uncommitted part ends the process with status 71 (SX29); its agent is set by `Own`.
    if !fault.Claim(base, reserve_bytes, fault.ClaimKind.VmStack, 0, fault.NoAgent) {
        res.Release()
        fail OutOfMemory
    }
    return VmStack(
        reservation: res,
        vs_base: base,
        vs_reserve: reserve_bytes,
        vs_committed: init_commit_bytes,
    )
}

/// Names the cluster and agent that own this VM stack in the claim table, for the fault diagnostic (07 14.2 rule 2).
export VmStack.Own(&self, cluster: u32, agent: u32) {
    _ = fault.Reown(self.vs_base, cluster, agent)
}

/// Returns the base virtual address of the VM stack (stored in cx.vm_base).
export VmStack.Base(&self): u64 {
    return self.vs_base
}

/// Returns the total power-of-two reserved size in bytes.
export VmStack.ReserveBytes(&self): u64 {
    return self.vs_reserve
}

/// Returns the current committed size in bytes.
export VmStack.CommittedBytes(&self): u64 {
    return self.vs_committed
}

/// Computes `cx.vm_limit` as `committed - reserve_margin`, saturated at 0.
export VmStack.VmLimit(&self, reserve_margin: u64): u64 {
    if self.vs_committed <= reserve_margin {
        return 0
    }
    return self.vs_committed -% reserve_margin
}

/// Commits the next `block_bytes` (page-aligned, clamped to remaining reservation) and returns the new committed size.
/// Fails with OutOfMemory once the entire reservation is committed.
export VmStack.CommitNextBlock(mut self, block_bytes: u64): vm.Error!u64 {
    if block_bytes == 0 || (block_bytes & (vm.PageBytes -% 1)) != 0 {
        fail vm.Misaligned
    }
    if self.vs_committed >= self.vs_reserve {
        fail OutOfMemory
    }
    rem := self.vs_reserve -% self.vs_committed
    delta := if block_bytes > rem { rem } else { block_bytes }
    try self.reservation.Commit(self.vs_committed, delta)
    self.vs_committed = self.vs_committed +% delta
    return self.vs_committed
}

/// Doubles the committed size (clamped to `reserve_bytes`), committing the newly covered pages.
export VmStack.GrowCommit(mut self): vm.Error!u64 {
    if self.vs_committed >= self.vs_reserve {
        fail OutOfMemory
    }
    rem := self.vs_reserve -% self.vs_committed
    delta := if self.vs_committed > rem { rem } else { self.vs_committed }
    try self.reservation.Commit(self.vs_committed, delta)
    self.vs_committed = self.vs_committed +% delta
    return self.vs_committed
}

/// Masks `byte_off` to the reservation's power-of-two size and aligns it down to an 8-byte cell boundary.
export VmStack.MaskByteOffset(&self, byte_off: u64): u64 {
    return (byte_off & (self.vs_reserve -% 1)) & 0xFFFF_FFFF_FFFF_FFF8
}

/// Reads the 64-bit cell at reservation-masked byte offset `byte_off` (one `and`, no branch).
/// Precondition: caller keeps live accesses under `vm_limit <= CommittedBytes()` (LV4, CT1.7); an uncommitted
/// offset faults cleanly inside the VM-stack reservation and never escapes.
export VmStack.ReadCell(&self, byte_off: u64): u64 {
    masked := self.MaskByteOffset(byte_off)
    addr := self.vs_base +% masked
    unsafe "invariant: masked is 8-byte aligned and masked + 8 <= self.vs_reserve inside self.reservation, and caller keeps live accesses within committed pages below vm_limit; established by: MaskByteOffset, power-of-two vs_reserve >= 64 KiB, and LV4/CT1.7" {
        return raw.Read[u64](raw.FromAddr[u64](Trunc[uint](addr)))
    }
}

/// Writes `val` to the 64-bit cell at reservation-masked byte offset `byte_off` (one `and`, no branch).
/// Precondition: caller holds exclusive `mut self` and keeps live accesses under `vm_limit <= CommittedBytes()` (LV4, CT1.7).
export VmStack.WriteCell(mut self, byte_off: u64, val: u64) {
    masked := self.MaskByteOffset(byte_off)
    addr := self.vs_base +% masked
    unsafe "invariant: masked is 8-byte aligned and masked + 8 <= self.vs_reserve inside self.reservation, exclusive mut self prevents data races, and caller keeps live accesses within committed pages below vm_limit; established by: MaskByteOffset, power-of-two vs_reserve >= 64 KiB, mut self, and LV4/CT1.7" {
        raw.Write[u64](raw.FromAddr[u64](Trunc[uint](addr)), val)
    }
}

/// Reads cell `cell_index` relative to frame base byte offset `fp`.
export VmStack.ReadFrameCell(&self, fp: u64, cell_index: u64): u64 {
    return self.ReadCell(fp +% (cell_index *% VmStackCellBytes))
}

/// Writes `val` to cell `cell_index` relative to frame base byte offset `fp`.
export VmStack.WriteFrameCell(mut self, fp: u64, cell_index: u64, val: u64) {
    self.WriteCell(fp +% (cell_index *% VmStackCellBytes), val)
}

/// Reads unified Lumen register `reg` relative to frame base `fp` (0 = `this` at cell 7, 1..A = args, A+1..A+R = locals).
export VmStack.ReadReg(&self, fp: u64, reg: u32): word.Value {
    return self.ReadFrameCell(fp, CellThis +% u64(reg))
}

/// Writes unified Lumen register `reg` relative to frame base `fp` (0 = `this` at cell 7, 1..A = args, A+1..A+R = locals).
export VmStack.WriteReg(mut self, fp: u64, reg: u32, val: word.Value) {
    self.WriteFrameCell(fp, CellThis +% u64(reg), val)
}

/// Reads the 5 untagged Lumen frame header cells (cells 0..4) at frame base `fp` (CT1).
export VmStack.ReadFrameHeader(&self, fp: u64): LumenFrameHeader {
    return LumenFrameHeader(
        caller_vm_sp: self.ReadFrameCell(fp, CellCallerVmSp),
        code_cell: self.ReadFrameCell(fp, CellCodeRecord),
        return_state: self.ReadFrameCell(fp, CellReturnState),
        argc: self.ReadFrameCell(fp, CellArgc),
        caller_realm: self.ReadFrameCell(fp, CellCallerRealm),
    )
}

/// Writes the 5 untagged Lumen frame header cells (cells 0..4) at frame base `fp` (CT1).
export VmStack.WriteFrameHeader(mut self, fp: u64, hdr: LumenFrameHeader) {
    self.WriteFrameCell(fp, CellCallerVmSp, hdr.caller_vm_sp)
    self.WriteFrameCell(fp, CellCodeRecord, hdr.code_cell)
    self.WriteFrameCell(fp, CellReturnState, hdr.return_state)
    self.WriteFrameCell(fp, CellArgc, hdr.argc)
    self.WriteFrameCell(fp, CellCallerRealm, hdr.caller_realm)
}

/// Writes a 3-cell native marker frame (cells 0..2) at frame base `fp` (CT1.2).
export VmStack.WriteNativeMarker(mut self, fp: u64, caller_vm_sp: u64, entry_record_addr: u64) {
    self.WriteFrameCell(fp, CellCallerVmSp, caller_vm_sp)
    self.WriteFrameCell(fp, CellCodeRecord, EncodeNativeMarkerCell())
    self.WriteFrameCell(fp, CellReturnState, entry_record_addr)
}

/// Clears cell 1's args-only bit in the Lumen frame at `fp` once the callee prologue finishes move and fill (CT1, CT1.1).
export VmStack.ClearFrameArgsOnly(mut self, fp: u64) {
    cell1 := self.ReadFrameCell(fp, CellCodeRecord)
    self.WriteFrameCell(fp, CellCodeRecord, ClearArgsOnlyBit(cell1))
}

/// Computes CT1.1's precise GC root scan range for the frame at `fp`, reading A and R from `code_table` via CT8.1.
/// - Native marker frame (CT1.2): `[0, 0)` (0 traced cells).
/// - Args-only Lumen frame (cell 1 args-only bit set): cells `5..=7+argc`, i.e. `[5, 8 + argc)`.
/// - Full Lumen frame (args-only bit clear): cells `5..=7+R+max(argc, A)`, i.e. `[5, 8 + R + max(argc, A))`.
/// Skips cells 0..4 in every case, verifies function-entry kind via `CodeTable.GetFunction`, and saturates on u64 overflow.
export ComputeScanRange(s: &VmStack, fp: u64, code_table: &trusted.CodeTable): ScanRange {
    cell1 := s.ReadFrameCell(fp, CellCodeRecord)
    if IsNativeMarkerCell(cell1) {
        return ScanRange(first_cell: 0, end_cell: 0, is_native_marker: true, args_only: false)
    }
    argc := s.ReadFrameCell(fp, CellArgc)
    if IsArgsOnlyCell(cell1) {
        return ScanRange(
            first_cell: LumenHeaderUntracedCells,
            end_cell: SaturatingAddU64(LumenHeaderFixedCells, argc),
            is_native_marker: false,
            args_only: true,
        )
    }
    fn_idx := DecodeFrameFnIndex(cell1)
    var a: u64 = 0
    var r: u64 = 0
    if entry := code_table.GetFunction(fn_idx) {
        a = u64(entry.Arity())
        r = u64(entry.Regs())
    }
    max_args := if argc > a { argc } else { a }
    return ScanRange(
        first_cell: LumenHeaderUntracedCells,
        end_cell: SaturatingAddU64(LumenHeaderFixedCells +% r, max_args),
        is_native_marker: false,
        args_only: false,
    )
}

/// Releases the VM stack's underlying reservation back to the OS.
export VmStack.Release(self) {
    VmStack(reservation, vs_base, vs_reserve, vs_committed) := self
    _ = vs_reserve
    _ = vs_committed
    // Unclaimed before release, so an address reused after it is never claimed for this stack.
    _ = fault.Unclaim(vs_base)
    reservation.Release()
}
