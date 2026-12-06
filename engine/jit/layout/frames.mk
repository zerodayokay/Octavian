// Why: Exports byte offsets, bit positions, and frame-descriptor layouts for Lumen frames, native JIT frames, and C-to-JIT entry records.
// What: Lumen frame constants (`LumenCellBytes`..`LumenNativeMarkerBit`), native frame constants (`FrameWordBytes`..`FrameKindWasm`), Glint/Helios fixed slots (`GlintLumenOffset`..`HeliosFastSpillReserve`), and `EntryRecordWin64`/`EntryRecordSysV` with offsets.
// How: Derives Lumen and entry-prefix offsets from `oct_heap.stack` and owns the callee-saved register save area layouts aligned to 16 bytes for Win64 XMM stores.

import oct_heap.stack
import oct_heap.trusted
import std.mem

// ----- The Lumen frame, from `oct_heap.stack`'s cell numbers. -----

/// Bytes of one Lumen cell, a full value word.
export const LumenCellBytes: int = Cast[int](stack.VmStackCellBytes)

/// Cell 0: the caller's `vm_sp`, a byte offset from `cx.vm_base` (0).
export const LumenCallerVmSp: int = Cast[int](stack.CellCallerVmSp * stack.VmStackCellBytes)

/// Cell 1: the tagged function index, with the native-marker and args-only tag bits (8).
export const LumenCodeRecord: int = Cast[int](stack.CellCodeRecord * stack.VmStackCellBytes)

/// Cell 2: the return state, the pc of the frame below or a generated caller's exit/entry record address (16).
export const LumenReturnState: int = Cast[int](stack.CellReturnState * stack.VmStackCellBytes)

/// Native-marker cell 2, relative to the immediately following Lumen frame's base.
export const NativeMarkerReturnFromLumen: int = LumenReturnState - Cast[int](stack.NativeMarkerCells) * LumenCellBytes

/// Cell 3: `argc`, untagged (24); in a native-kind frame, its scanned value cells.
export const LumenArgc: int = Cast[int](stack.CellArgc * stack.VmStackCellBytes)

/// Cell 4: `caller_realm`, a trusted-space realm index, untagged (32).
export const LumenCallerRealm: int = Cast[int](stack.CellCallerRealm * stack.VmStackCellBytes)

/// Cell 5: `callee`, the closure being run (40).
export const LumenCallee: int = Cast[int](stack.CellCallee * stack.VmStackCellBytes)

/// Cell 6: `new_target` (48).
export const LumenNewTarget: int = Cast[int](stack.CellNewTarget * stack.VmStackCellBytes)

/// Cell 7: `this` (56).
export const LumenThis: int = Cast[int](stack.CellThis * stack.VmStackCellBytes)

/// Cell 8: the first declared argument; argument i is at LumenArgs + 8 i, register j at LumenArgs + 8 (A + j) (64).
export const LumenArgs: int = Cast[int](stack.CellArgsBase * stack.VmStackCellBytes)

/// Bytes of the fixed header and `this`, cells 0 to 7, before the arguments (64).
export const LumenHeaderBytes: int = Cast[int](stack.LumenHeaderFixedCells * stack.VmStackCellBytes)

/// The byte offset of a value word's high half from the word's address (4): the half tag tests read,
/// little-endian on every target, so a tag test on a cell is one
/// `cmp dword [rbx + disp + ValueHighHalf], hi` and a boxed Int32 is stored straight into a cell.
export const ValueHighHalf: int = SizeOf[u32]()

/// Bit number of cell 1's args-only tag (33), so Glint's prologue clears it with one `btr qword [rbx + 8], 33`;
/// `stack.FrameTagArgsOnly` is its mask.
export const LumenArgsOnlyBit: int = 33

/// Bit number of cell 1's native-marker tag (32); `stack.FrameTagNativeMarker` is its mask.
export const LumenNativeMarkerBit: int = 32

// ----- The native JIT frame. -----
// This layout has no Mk type: Mk code reads these words only through the frame walker. Each value
// below is the table's, and the layout test checks the relations between them (contiguous 8-byte words, the reserve
// of Helios's fast entry).

/// Bytes of one native frame word.
export const FrameWordBytes: int = 8

/// `[rbp + 8]`: the return address the caller's `call` pushed.
export const FrameReturnAddr: int = 8

/// `[rbp + 0]`: the caller's `rbp`, the frame-pointer chain.
export const FrameCallerRbp: int = 0

/// `[rbp - 8]`: the 32-bit frame descriptor, pushed by `push imm32`.
export const FrameDescriptor: int = -8

/// The descriptor's code-object index field, bits 27..0 (the code table's 2^28 cap).
export const DescriptorIndexMask: u32 = trusted.CodeIndexMask

/// The descriptor's frame-kind field starts at bit 28 (bits 30..28; bit 31 is zero).
export const DescriptorKindShift: int = 28

/// The frame-kind field's mask after the shift (three bits).
export const DescriptorKindMask: u32 = 7

// The frame kinds: kind 0 is no frame, so a
// descriptor slot that holds zero (never pushed, or reached through a corrupt `rbp` chain) is never walked as one;
// 7 is spare.

/// The kind field of no frame: a walker refuses a descriptor of this kind.
export const FrameKindInvalid: u32 = 0
/// Descriptor kind of a Glint frame.
export const FrameKindGlint: u32 = 1
/// Descriptor kind of a Helios frame (`O1` and `O2`, OSR code included).
export const FrameKindHelios: u32 = 2
/// Descriptor kind of an exit stub's frame.
export const FrameKindExitStub: u32 = 3
/// Descriptor kind of a `SharedStubs` stub frame: the IC stubs and the entry adapters.
export const FrameKindStub: u32 = 4
/// Descriptor kind of a regex frame.
export const FrameKindRegex: u32 = 5
/// Descriptor kind of a WebAssembly frame.
export const FrameKindWasm: u32 = 6

// Glint's fixed slots below the descriptor.

/// `[rbp - 16]`: the Lumen frame's offset from `cx.vm_base`, stored to `cx.lumen_fp` before each collecting call.
export const GlintLumenOffset: int = -16

/// `[rbp - 24]`: the code record's IC table address from its `Abs64Record` pool entry, or zero when none.
export const GlintIcTable: int = -24

/// `[rbp - 32]`: IC stub register r4; r5 to r7 follow, 8 bytes lower each. Present only when the
/// code has an IC site.
export const GlintStubR4: int = -32

/// `[rbp - 40]`: IC stub register r5.
export const GlintStubR5: int = -40

/// `[rbp - 48]`: IC stub register r6.
export const GlintStubR6: int = -48

/// `[rbp - 56]`: IC stub register r7, the lowest fixed slot.
export const GlintStubR7: int = -56

/// `[rbp - 64]`: Glint's first scratch slot when the code has an IC site; scratch slot k is 8 k lower.
export const GlintScratch: int = -64

// Helios's fixed slots below the descriptor.

/// `[rbp - 16]`: the activation's Lumen frame offset, or `cx.lumen_fp` at a fast entry with bit 63 set.
export const HeliosLumenOffset: int = -16

/// Bit 63 of `[rbp - 16]`: set when the slot holds an ancestor's `cx.lumen_fp` (a fast entry).
export const HeliosNotOwnLumenBit: int = 63

/// `[rbp - 24]`: the closure, named by every Helios stack map.
export const HeliosClosure: int = -24

/// `[rbp - 32]`: the fast entry's slow-path spill of `rdi` (`this`); the five register arguments `rsi`, `rdx`,
/// `rcx`, `r8` and `r9` follow at -40 to -72.
export const HeliosFastThis: int = -32

/// `[rbp - 40]`: the spill of `rsi`, the first argument.
export const HeliosFastArg0: int = -40

/// `[rbp - 48]`: the spill of `rdx`, the second argument.
export const HeliosFastArg1: int = -48

/// `[rbp - 56]`: the spill of `rcx`, the third argument.
export const HeliosFastArg2: int = -56

/// `[rbp - 64]`: the spill of `r8`, the fourth argument.
export const HeliosFastArg3: int = -64

/// `[rbp - 72]`: the spill of `r9`, the fifth argument, the lowest of the seven slots.
export const HeliosFastArg4: int = -72

/// Bytes `limit_slow` of a fast entry reserves below the descriptor (`sub rsp, 104`): the seven slots, the 32-byte
/// shadow space and `rsp` 16-byte aligned.
export const HeliosFastSpillReserve: int = 104

// ----- The entry record. -----
// The prefix is `oct_heap.stack`'s `EntryRecord`; the callee-saved registers follow it in ABI order, an area this
// module owns as the two structs below. Win64 saves `rbx`, `rbp`, `rdi`, `rsi`, `r12` to `r15` and `xmm6` to
// `xmm15`; SysV `rbx`, `rbp`, `r12` to `r15`. Each record is a multiple of 16 bytes and the Win64 xmm area starts
// 16-aligned in it, so a record the entry stub places 16-aligned saves the xmm registers with aligned stores.

/// The Win64 entry record: the prefix, then Win64 callee-saved registers.
export struct EntryRecordWin64 {
    export prefix: stack.EntryRecord
    export rbx: u64
    export rbp: u64
    export rdi: u64
    export rsi: u64
    export r12: u64
    export r13: u64
    export r14: u64
    export r15: u64
    pad_xmm: u64
    /// `xmm6` to `xmm15`, 16 bytes each, low quadword first.
    export xmm: [20]u64
}

/// The SysV entry record: the prefix, then SysV callee-saved registers.
export struct EntryRecordSysV {
    export prefix: stack.EntryRecord
    export rbx: u64
    export rbp: u64
    export r12: u64
    export r13: u64
    export r14: u64
    export r15: u64
    pad_end: u64
}

/// The caller's `vm_sp` (0).
export const EntryCallerVmSp: int = mem.OffsetOf[stack.EntryRecord]("caller_vm_sp")
/// The previous `cx.entry_top` (8).
export const EntryPrevEntryTop: int = mem.OffsetOf[stack.EntryRecord]("prev_entry_top")
/// The previous `cx.exit_fp` (16).
export const EntryPrevExitFp: int = mem.OffsetOf[stack.EntryRecord]("prev_exit_fp")
/// The previous `cx.exit_pc` (24).
export const EntryPrevExitPc: int = mem.OffsetOf[stack.EntryRecord]("prev_exit_pc")
/// The caller's `cx.realm` (32).
export const EntryCallerRealm: int = mem.OffsetOf[stack.EntryRecord]("caller_realm")
/// The activation's starting `rbp`, where a walk of its frames stops (40).
export const EntryStartRbp: int = mem.OffsetOf[stack.EntryRecord]("start_rbp")

/// The Env address lent by the Mk caller (48).
export const EntryEnv: int = mem.OffsetOf[stack.EntryRecord]("env")

/// Bytes of the Win64 entry record (288).
export const EntryWin64Bytes: int = SizeOf[EntryRecordWin64]()
/// Saved `rbx` in a Win64 record (56).
export const EntryWin64Rbx: int = mem.OffsetOf[EntryRecordWin64]("rbx")
/// Saved `rbp` in a Win64 record (64).
export const EntryWin64Rbp: int = mem.OffsetOf[EntryRecordWin64]("rbp")
/// Saved `rdi` in a Win64 record (72).
export const EntryWin64Rdi: int = mem.OffsetOf[EntryRecordWin64]("rdi")
/// Saved `rsi` in a Win64 record (80).
export const EntryWin64Rsi: int = mem.OffsetOf[EntryRecordWin64]("rsi")
/// Saved `r12` in a Win64 record (88).
export const EntryWin64R12: int = mem.OffsetOf[EntryRecordWin64]("r12")
/// Saved `r13` in a Win64 record (96).
export const EntryWin64R13: int = mem.OffsetOf[EntryRecordWin64]("r13")
/// Saved `r14` in a Win64 record (104).
export const EntryWin64R14: int = mem.OffsetOf[EntryRecordWin64]("r14")
/// Saved `r15` in a Win64 record (112).
export const EntryWin64R15: int = mem.OffsetOf[EntryRecordWin64]("r15")
/// Saved `xmm6` in a Win64 record (128); `xmm6 + k` is `EntryXmmBytes` k higher.
export const EntryWin64Xmm6: int = mem.OffsetOf[EntryRecordWin64]("xmm")
/// Bytes of one saved xmm register.
export const EntryXmmBytes: int = 2 * SizeOf[u64]()

/// Bytes of the SysV entry record (112).
export const EntrySysVBytes: int = SizeOf[EntryRecordSysV]()
/// Saved `rbx` in a SysV record (56).
export const EntrySysVRbx: int = mem.OffsetOf[EntryRecordSysV]("rbx")
/// Saved `rbp` in a SysV record (64).
export const EntrySysVRbp: int = mem.OffsetOf[EntryRecordSysV]("rbp")
/// Saved `r12` in a SysV record (72).
export const EntrySysVR12: int = mem.OffsetOf[EntryRecordSysV]("r12")
/// Saved `r13` in a SysV record (80).
export const EntrySysVR13: int = mem.OffsetOf[EntryRecordSysV]("r13")
/// Saved `r14` in a SysV record (88).
export const EntrySysVR14: int = mem.OffsetOf[EntryRecordSysV]("r14")
/// Saved `r15` in a SysV record (96).
export const EntrySysVR15: int = mem.OffsetOf[EntryRecordSysV]("r15")
