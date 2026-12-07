// Frozen native ABI for Octavian WebAssembly Tier 1 (`Glint-Wasm`), Tier 2 (`Helios-Wasm O2`), and `W1I` runtime.
// 100% pure safe Mk (zero unsafe); all structure displacements are exported named constants verified via `mem.OffsetOf`.

import layout
import masm_x64
import oct_front.wasm
import std.mem

// --- Hardware/Software Trap Codes (mirroring `oct_platform.fault.TrapKind`) ---

/// No trap (normal completion).
export const TrapNone: u8 = 0

/// Out-of-bounds linear memory access (`TrapKind.OutOfBounds`).
export const TrapOutOfBounds: u8 = 1

/// Executed `unreachable` instruction (`TrapKind.Unreachable`).
export const TrapUnreachable: u8 = 2

/// Integer divide or remainder by zero (`TrapKind.IntDivByZero`).
export const TrapIntDivByZero: u8 = 3

/// Signed integer division overflow or float-to-int range overflow (`TrapKind.IntOverflow`).
export const TrapIntOverflow: u8 = 4

/// Invalid float-to-int conversion (NaN) (`TrapKind.InvalidConversion`).
export const TrapInvalidConversion: u8 = 5

/// `call_indirect` signature mismatch (`TrapKind.IndirectCallTypeMismatch`).
export const TrapIndirectCallTypeMismatch: u8 = 6

/// `call_indirect` on null table entry (`TrapKind.IndirectCallNull`).
export const TrapIndirectCallNull: u8 = 7

/// Native call stack overflow (`TrapKind.StackOverflow`).
export const TrapStackOverflow: u8 = 8

/// Out-of-bounds table access (`TrapKind.TableOutOfBounds`).
export const TrapTableOutOfBounds: u8 = 9

// --- Pinned & Allocatable Registers (Zero Conflict with JS CT1/CT2) ---

/// Pinned agent context `cx` register (`r15`, preserved across all Wasm code).
export const RegCx: masm_x64.Gpr = masm_x64.Gpr.R15

/// Pinned Object Cage base register (`r14`, preserved across all Wasm code).
export const RegCageBase: masm_x64.Gpr = masm_x64.Gpr.R14

/// Pinned native frame pointer (`rbp`, 16-byte aligned, `[rbp - 8]` carries `FrameKindWasm`).
export const RegFp: masm_x64.Gpr = masm_x64.Gpr.Rbp

/// Pinned Wasm instance context pointer `WasmVmCtx*` (`r12`, reserved by CT2 `A-12`, `L-181`).
export const RegVmCtx: masm_x64.Gpr = masm_x64.Gpr.R12

/// Pinned cached linear memory 0 base pointer (`rbx`, reloaded after `memory.grow` and calls).
export const RegMem0Base: masm_x64.Gpr = masm_x64.Gpr.Rbx

/// Dedicated GPR scratch register (`r11`, never allocated to virtual stack slots).
export const RegScratch: masm_x64.Gpr = masm_x64.Gpr.R11

/// Wasm callee-saved general-purpose register (`r13`, preserved across all Wasm calls, C-ABI helpers, and Liftoff).
export const RegCalleeSaved: masm_x64.Gpr = masm_x64.Gpr.R13

/// Dedicated XMM scratch register (`xmm15`, never allocated to virtual stack slots).
export const XmmScratch: masm_x64.Xmm = masm_x64.Xmm.X15

/// Secondary XMM scratch register (`xmm14`, reserved for multi-temp vector sequences when needed).
export const XmmScratch2: masm_x64.Xmm = masm_x64.Xmm.X14

/// The 8 caller-saved general-purpose registers allocated by Tier 1 `Glint-Wasm` Liftoff
/// (excludes callee-saved `r13` so Liftoff preserves `r13` with zero prologue/epilogue overhead).
export const LiftoffAllocGprs: [8]masm_x64.Gpr = [
    masm_x64.Gpr.Rax,
    masm_x64.Gpr.Rcx,
    masm_x64.Gpr.Rdx,
    masm_x64.Gpr.Rsi,
    masm_x64.Gpr.Rdi,
    masm_x64.Gpr.R8,
    masm_x64.Gpr.R9,
    masm_x64.Gpr.R10,
]

/// The 9 base allocatable general-purpose registers (`r13` at slot 8 is callee-saved).
export const AllocGprs: [9]masm_x64.Gpr = [
    masm_x64.Gpr.Rax,
    masm_x64.Gpr.Rcx,
    masm_x64.Gpr.Rdx,
    masm_x64.Gpr.Rsi,
    masm_x64.Gpr.Rdi,
    masm_x64.Gpr.R8,
    masm_x64.Gpr.R9,
    masm_x64.Gpr.R10,
    masm_x64.Gpr.R13,
]

/// The 12 allocatable general-purpose registers for Tier 2 `Helios-Wasm O2`:
/// slots `0..7` are caller-saved, slot `8` (`r13`) is always callee-saved, slot `9` (`rbx`) is
/// callee-saved in memory-free modules with safe call targets, and slots `10..11` (`r14`/`r15`)
/// are callee-saved in pure leaf functions only (saved/restored across normal returns and traps).
export const O2AllocGprs: [12]masm_x64.Gpr = [
    masm_x64.Gpr.Rax,
    masm_x64.Gpr.Rcx,
    masm_x64.Gpr.Rdx,
    masm_x64.Gpr.Rsi,
    masm_x64.Gpr.Rdi,
    masm_x64.Gpr.R8,
    masm_x64.Gpr.R9,
    masm_x64.Gpr.R10,
    masm_x64.Gpr.R13,
    masm_x64.Gpr.Rbx,
    masm_x64.Gpr.R14,
    masm_x64.Gpr.R15,
]

/// The 15 allocatable XMM registers (`xmm0..xmm14`; `xmm15` is reserved as `XmmScratch`).
export const AllocXmms: [15]masm_x64.Xmm = [
    masm_x64.Xmm.X0,
    masm_x64.Xmm.X1,
    masm_x64.Xmm.X2,
    masm_x64.Xmm.X3,
    masm_x64.Xmm.X4,
    masm_x64.Xmm.X5,
    masm_x64.Xmm.X6,
    masm_x64.Xmm.X7,
    masm_x64.Xmm.X8,
    masm_x64.Xmm.X9,
    masm_x64.Xmm.X10,
    masm_x64.Xmm.X11,
    masm_x64.Xmm.X12,
    masm_x64.Xmm.X13,
    masm_x64.Xmm.X14,
]

/// Direct Wasm-to-Wasm integer/reference parameter registers (6).
export const WasmParamGprs: [6]masm_x64.Gpr = [
    masm_x64.Gpr.Rdi,
    masm_x64.Gpr.Rsi,
    masm_x64.Gpr.Rdx,
    masm_x64.Gpr.Rcx,
    masm_x64.Gpr.R8,
    masm_x64.Gpr.R9,
]

/// Direct Wasm-to-Wasm FP/V128 parameter registers (8).
export const WasmParamXmms: [8]masm_x64.Xmm = [
    masm_x64.Xmm.X0,
    masm_x64.Xmm.X1,
    masm_x64.Xmm.X2,
    masm_x64.Xmm.X3,
    masm_x64.Xmm.X4,
    masm_x64.Xmm.X5,
    masm_x64.Xmm.X6,
    masm_x64.Xmm.X7,
]

/// Direct Wasm-to-Wasm integer/reference return registers (4).
export const WasmRetGprs: [4]masm_x64.Gpr = [
    masm_x64.Gpr.Rax,
    masm_x64.Gpr.Rdx,
    masm_x64.Gpr.Rcx,
    masm_x64.Gpr.Rsi,
]

/// Direct Wasm-to-Wasm FP/V128 return registers (4).
export const WasmRetXmms: [4]masm_x64.Xmm = [
    masm_x64.Xmm.X0,
    masm_x64.Xmm.X1,
    masm_x64.Xmm.X2,
    masm_x64.Xmm.X3,
]

// --- Frozen `WasmVmCtx` (128 bytes, 8-byte aligned) ---

/// Frozen per-instance execution context pinned in `r12` during native Wasm execution (128 bytes).
export struct WasmVmCtx {
    /// Base pointer of linear memory 0 (cached in `rbx`, reloaded after `memory.grow` or calls).
    export mem0_base: u64
    /// Current byte length of linear memory 0.
    export mem0_size: u64
    /// Pointer to `[]u64` of pointers to 16-byte global value slots `{lo, hi}`.
    export globals_ptr: u64
    /// Pointer to `[]u64` of RX entry PCs for functions `0..total_funcs - 1`.
    export func_table_ptr: u64
    /// Pointer to `[]u64` of callee `WasmVmCtx*` per function `0..total_funcs - 1`.
    export func_ctx_ptr: u64
    /// Pointer to `[]WasmTableSlot` (32 bytes per slot) for table 0.
    export table0_base: u64
    /// Current element count of table 0.
    export table0_len: u64
    /// Pointer to `[]i32` countdown tier-up budgets per defined function (0 = disabled).
    export tier_budgets_ptr: u64
    /// Pointer to `WasmHelperTable` of C-ABI helper function addresses.
    export helpers_ptr: u64
    /// Native `rsp` floor for stack-overflow checks (0 = disabled).
    export stack_limit: u64
    /// Out-slot written with non-zero `TrapKind` before returning on trap.
    export trap_code: u64
    /// Low 32 bits = `instance_id`; bit 32 = `guarded_mem0` flag.
    export instance_id_flags: u64
    /// Live `*runtime.Env` address for Wasm-to-JS import bridges and `memory.grow`.
    export env_ptr: u64
    /// Pointer to scratch 16-byte-slot multi-value/trampoline I/O buffer (`[]WasmArgSlot`).
    export ret_buf: u64
    /// Optional multi-memory descriptor table pointer (0 in Core 2.0 single-memory mode).
    export mem_table_ptr: u64
    /// Reserved for future Wasm extensions (must be 0).
    export reserved120: u64
}

/// Byte size of `WasmVmCtx` (128).
export const WasmVmCtxBytes: i32 = Trunc[i32](SizeOf[WasmVmCtx]())

/// Byte offset of `WasmVmCtx.mem0_base` (0).
export const OffVmMem0Base: i32 = Trunc[i32](mem.OffsetOf[WasmVmCtx]("mem0_base"))

/// Byte offset of `WasmVmCtx.mem0_size` (8).
export const OffVmMem0Size: i32 = Trunc[i32](mem.OffsetOf[WasmVmCtx]("mem0_size"))

/// Byte offset of `WasmVmCtx.globals_ptr` (16).
export const OffVmGlobalsPtr: i32 = Trunc[i32](mem.OffsetOf[WasmVmCtx]("globals_ptr"))

/// Byte offset of `WasmVmCtx.func_table_ptr` (24).
export const OffVmFuncTablePtr: i32 = Trunc[i32](mem.OffsetOf[WasmVmCtx]("func_table_ptr"))

/// Byte offset of `WasmVmCtx.func_ctx_ptr` (32).
export const OffVmFuncCtxPtr: i32 = Trunc[i32](mem.OffsetOf[WasmVmCtx]("func_ctx_ptr"))

/// Byte offset of `WasmVmCtx.table0_base` (40).
export const OffVmTable0Base: i32 = Trunc[i32](mem.OffsetOf[WasmVmCtx]("table0_base"))

/// Byte offset of `WasmVmCtx.table0_len` (48).
export const OffVmTable0Len: i32 = Trunc[i32](mem.OffsetOf[WasmVmCtx]("table0_len"))

/// Byte offset of `WasmVmCtx.tier_budgets_ptr` (56).
export const OffVmTierBudgets: i32 = Trunc[i32](mem.OffsetOf[WasmVmCtx]("tier_budgets_ptr"))

/// Byte offset of `WasmVmCtx.helpers_ptr` (64).
export const OffVmHelpersPtr: i32 = Trunc[i32](mem.OffsetOf[WasmVmCtx]("helpers_ptr"))

/// Byte offset of `WasmVmCtx.stack_limit` (72).
export const OffVmStackLimit: i32 = Trunc[i32](mem.OffsetOf[WasmVmCtx]("stack_limit"))

/// Byte offset of `WasmVmCtx.trap_code` (80).
export const OffVmTrapCode: i32 = Trunc[i32](mem.OffsetOf[WasmVmCtx]("trap_code"))

/// Byte offset of `WasmVmCtx.instance_id_flags` (88).
export const OffVmInstanceId: i32 = Trunc[i32](mem.OffsetOf[WasmVmCtx]("instance_id_flags"))

/// Byte offset of `WasmVmCtx.env_ptr` (96).
export const OffVmEnvPtr: i32 = Trunc[i32](mem.OffsetOf[WasmVmCtx]("env_ptr"))

/// Byte offset of `WasmVmCtx.ret_buf` (104).
export const OffVmRetBuf: i32 = Trunc[i32](mem.OffsetOf[WasmVmCtx]("ret_buf"))

/// Byte offset of `WasmVmCtx.mem_table_ptr` (112).
export const OffVmMemTablePtr: i32 = Trunc[i32](mem.OffsetOf[WasmVmCtx]("mem_table_ptr"))

/// Byte offset of `WasmVmCtx.reserved120` (120).
export const OffVmReserved120: i32 = Trunc[i32](mem.OffsetOf[WasmVmCtx]("reserved120"))

// --- Frozen `WasmTableSlot` (32 bytes) ---

/// One entry in a native Wasm indirect-call table (`table0_base`, 32 bytes).
export struct WasmTableSlot {
    /// Canonical structural signature id (0 = null/empty slot; non-zero matches callee `FuncType`).
    export sig_id: u64
    /// RX entry PC of the target Wasm function (0 if null).
    export target_pc: u64
    /// Callee `WasmVmCtx*` pointer for the target function instance.
    export target_ctx: u64
    /// Tagged JS/Wasm reference word (`funcref` / `externref` handle).
    export ref_word: u64
}

/// Byte size of one `WasmTableSlot` (32).
export const WasmTableSlotBytes: i32 = Trunc[i32](SizeOf[WasmTableSlot]())

/// Byte offset of `WasmTableSlot.sig_id` (0).
export const OffSlotSigId: i32 = Trunc[i32](mem.OffsetOf[WasmTableSlot]("sig_id"))

/// Byte offset of `WasmTableSlot.target_pc` (8).
export const OffSlotTargetPc: i32 = Trunc[i32](mem.OffsetOf[WasmTableSlot]("target_pc"))

/// Byte offset of `WasmTableSlot.target_ctx` (16).
export const OffSlotTargetCtx: i32 = Trunc[i32](mem.OffsetOf[WasmTableSlot]("target_ctx"))

/// Byte offset of `WasmTableSlot.ref_word` (24).
export const OffSlotRefWord: i32 = Trunc[i32](mem.OffsetOf[WasmTableSlot]("ref_word"))

// --- Frozen 16-byte Flat Value / Argument / Global Slot ---

/// Flat 16-byte value slot used for `WasmArgBuf`, `ret_buf`, and global value homes (`{lo, hi}`).
export struct WasmArgSlot {
    /// Low 64 bits (holds `i32` zero-extended, `i64`, `f32` bits, `f64` bits, ref word, or low 64b of `v128`).
    export lo: u64
    /// High 64 bits (holds high 64b of `v128`; 0 for scalar and reference types).
    export hi: u64
}

/// Byte size of one `WasmArgSlot` (16).
export const WasmArgSlotBytes: i32 = Trunc[i32](SizeOf[WasmArgSlot]())

/// Byte offset of `WasmArgSlot.lo` (0).
export const OffValLo: i32 = Trunc[i32](mem.OffsetOf[WasmArgSlot]("lo"))

/// Byte offset of `WasmArgSlot.hi` (8).
export const OffValHi: i32 = Trunc[i32](mem.OffsetOf[WasmArgSlot]("hi"))

// --- Frozen `WasmHelperTable` (17 C-ABI helper function pointers) ---

/// Table of C-ABI helper entry points addressed via `[r12 + OffVmHelpersPtr]`.
export struct WasmHelperTable {
    /// `(ctx, mem_idx, delta_pages) -> prev_pages_or_neg1: i32`
    export mem_grow: u64
    /// `(ctx, dst_mem, src_mem, dst, src, len) -> void` (sets `ctx.trap_code` on OOB)
    export mem_copy: u64
    /// `(ctx, mem_idx, dst, val, len) -> void`
    export mem_fill: u64
    /// `(ctx, mem_idx, data_idx, dst, src, len) -> void`
    export mem_init: u64
    /// `(ctx, data_idx) -> void`
    export data_drop: u64
    /// `(ctx, table_idx, elem_idx) -> ref_word: u64`
    export table_get: u64
    /// `(ctx, table_idx, elem_idx, ref_word) -> void`
    export table_set: u64
    /// `(ctx, table_idx) -> size: u32`
    export table_size: u64
    /// `(ctx, table_idx, init_ref, delta) -> prev_size_or_neg1: i32`
    export table_grow: u64
    /// `(ctx, table_idx, dst, val_ref, len) -> void`
    export table_fill: u64
    /// `(ctx, dst_table, src_table, dst, src, len) -> void`
    export table_copy: u64
    /// `(ctx, table_idx, elem_idx, dst, src, len) -> void`
    export table_init: u64
    /// `(ctx, elem_idx) -> void`
    export elem_drop: u64
    /// `(ctx, defined_func_idx) -> void` (requests Helios-Wasm O2 tier-up)
    export tier_up: u64
    /// `(ctx, import_idx, arg_buf, ret_buf) -> void` (invokes JS/host import)
    export call_import: u64
    /// `(ctx, trap_kind) -> void` (optional trap hook/telemetry)
    export trap_report: u64
    /// `(ctx, func_idx) -> ref_word: u64` (materializes `funcref` handle for `ref.func`)
    export ref_func: u64
}

/// Byte size of `WasmHelperTable` (136).
export const WasmHelperTableBytes: i32 = Trunc[i32](SizeOf[WasmHelperTable]())

/// Byte offset of `WasmHelperTable.mem_grow` (0).
export const OffHelperMemGrow: i32 = Trunc[i32](mem.OffsetOf[WasmHelperTable]("mem_grow"))

/// Byte offset of `WasmHelperTable.mem_copy` (8).
export const OffHelperMemCopy: i32 = Trunc[i32](mem.OffsetOf[WasmHelperTable]("mem_copy"))

/// Byte offset of `WasmHelperTable.mem_fill` (16).
export const OffHelperMemFill: i32 = Trunc[i32](mem.OffsetOf[WasmHelperTable]("mem_fill"))

/// Byte offset of `WasmHelperTable.mem_init` (24).
export const OffHelperMemInit: i32 = Trunc[i32](mem.OffsetOf[WasmHelperTable]("mem_init"))

/// Byte offset of `WasmHelperTable.data_drop` (32).
export const OffHelperDataDrop: i32 = Trunc[i32](mem.OffsetOf[WasmHelperTable]("data_drop"))

/// Byte offset of `WasmHelperTable.table_get` (40).
export const OffHelperTableGet: i32 = Trunc[i32](mem.OffsetOf[WasmHelperTable]("table_get"))

/// Byte offset of `WasmHelperTable.table_set` (48).
export const OffHelperTableSet: i32 = Trunc[i32](mem.OffsetOf[WasmHelperTable]("table_set"))

/// Byte offset of `WasmHelperTable.table_size` (56).
export const OffHelperTableSize: i32 = Trunc[i32](mem.OffsetOf[WasmHelperTable]("table_size"))

/// Byte offset of `WasmHelperTable.table_grow` (64).
export const OffHelperTableGrow: i32 = Trunc[i32](mem.OffsetOf[WasmHelperTable]("table_grow"))

/// Byte offset of `WasmHelperTable.table_fill` (72).
export const OffHelperTableFill: i32 = Trunc[i32](mem.OffsetOf[WasmHelperTable]("table_fill"))

/// Byte offset of `WasmHelperTable.table_copy` (80).
export const OffHelperTableCopy: i32 = Trunc[i32](mem.OffsetOf[WasmHelperTable]("table_copy"))

/// Byte offset of `WasmHelperTable.table_init` (88).
export const OffHelperTableInit: i32 = Trunc[i32](mem.OffsetOf[WasmHelperTable]("table_init"))

/// Byte offset of `WasmHelperTable.elem_drop` (96).
export const OffHelperElemDrop: i32 = Trunc[i32](mem.OffsetOf[WasmHelperTable]("elem_drop"))

/// Byte offset of `WasmHelperTable.tier_up` (104).
export const OffHelperTierUp: i32 = Trunc[i32](mem.OffsetOf[WasmHelperTable]("tier_up"))

/// Byte offset of `WasmHelperTable.call_import` (112).
export const OffHelperCallImport: i32 = Trunc[i32](mem.OffsetOf[WasmHelperTable]("call_import"))

/// Byte offset of `WasmHelperTable.trap_report` (120).
export const OffHelperTrapReport: i32 = Trunc[i32](mem.OffsetOf[WasmHelperTable]("trap_report"))

/// Byte offset of `WasmHelperTable.ref_func` (128).
export const OffHelperRefFunc: i32 = Trunc[i32](mem.OffsetOf[WasmHelperTable]("ref_func"))

// --- Fixed Wasm Native Frame Displacements (relative to `rbp`, all named for J4 `jit-disp`) ---

/// Zero displacement constant for `Mem.Indexed` calls without bare integer literals (J4).
export const OffZero: i32 = 0

/// Caller stack overflow argument base (`[rbp + 16]`, immediately above saved `rbp` and return PC).
export const OffCallerOverflowBase: i32 = Trunc[i32](2 * layout.FrameWordBytes)

/// Fixed saved caller `WasmVmCtx*` slot (`[rbp - 16]`, below `FrameKindWasm` descriptor at `[rbp - 8]`).
export const OffFrameSavedCtx: i32 = -16

/// First 16-byte aligned scratch slot in a Wasm frame (`[rbp - 32]`).
export const OffFrameTempA: i32 = -32

/// Second 16-byte aligned scratch slot in a Wasm frame (`[rbp - 48]`).
export const OffFrameTempB: i32 = -48

/// Third 16-byte aligned scratch slot in a Wasm frame (`[rbp - 64]`).
export const OffFrameTempC: i32 = -64

/// Starting `rbp`-relative offset for local variable slots (`[rbp - 64]` downward).
export const OffFrameLocalsStart: i32 = -64

/// Minimum outgoing call reserve at `[rsp + 0..]` when a function makes calls (Win64 32B shadow + 4 stack args = 64B).
export const MinCallOutgoingBytes: i32 = 64

/// Windows guard-page probe stride (4 KiB).
export const WasmProbePageBytes: i32 = 4096

/// Offset of the 5th Win64 C-ABI stack argument (`[rsp + 32]`).
export const OffWin64Arg4: i32 = 32

/// Offset of the 6th Win64 C-ABI stack argument (`[rsp + 40]`).
export const OffWin64Arg5: i32 = 40

/// Offset of the 7th Win64 C-ABI stack argument (`[rsp + 48]`).
export const OffWin64Arg6: i32 = 48

/// Offset of the 8th Win64 C-ABI stack argument (`[rsp + 56]`).
export const OffWin64Arg7: i32 = 56

// --- Calling Convention ABI Location Descriptor ---

/// Location of a single Wasm parameter or return value under the frozen direct Wasm-to-Wasm ABI.
export enum AbiLocKind: u8 {
    /// Passed or returned in a general-purpose register (`gpr`).
    Gpr
    /// Passed or returned in an XMM register (`xmm`).
    Xmm
    /// Passed on the caller stack at `[rbp + OffCallerOverflowBase + slot * 16]` (params)
    /// or returned via `[r12 + OffVmRetBuf] + slot * 16` (returns).
    Overflow
}

/// Assigned ABI location for one Wasm parameter or result.
export struct AbiLoc {
    /// Value type of the parameter or result.
    export val_type: wasm.ValType
    /// Storage kind (GPR, XMM, or overflow slot).
    export kind: AbiLocKind
    /// GPR when `kind == AbiLocKind.Gpr` (otherwise `Rax`).
    export gpr: masm_x64.Gpr
    /// XMM when `kind == AbiLocKind.Xmm` (otherwise `X0`).
    export xmm: masm_x64.Xmm
    /// Zero-based 16-byte overflow slot index when `kind == AbiLocKind.Overflow` (0 otherwise).
    export overflow_idx: u32
}

/// Complete direct Wasm-to-Wasm ABI assignment for one `FuncType`.
export struct FuncAbi {
    /// Parameter locations in declaration order.
    export params: []AbiLoc
    /// Return value locations in declaration order.
    export results: []AbiLoc
    /// Number of 16-byte caller-stack overflow parameter slots.
    export param_overflow_slots: u32
    /// Number of 16-byte `ret_buf` overflow return slots.
    export result_overflow_slots: u32
}

/// Returns true iff `vt` is passed/held in an XMM register (`f32`, `f64`, or `v128`).
export IsXmmValType(vt: wasm.ValType): bool {
    return vt == wasm.ValType.F32 || vt == wasm.ValType.F64 || vt == wasm.ValType.V128
}

/// Computes the frozen direct Wasm-to-Wasm register + overflow ABI layout for `params` and `results`.
export ComputeFuncAbi(a: &Arena, params: []wasm.ValType, results: []wasm.ValType): OutOfMemory!FuncAbi from a {
    var p_locs := List[AbiLoc].New(a)
    var r_locs := List[AbiLoc].New(a)
    var gpr_i := 0
    var xmm_i := 0
    var p_ovf: u32 = 0
    for vt in params {
        if IsXmmValType(vt) {
            if xmm_i < WasmParamXmms.Len() {
                try p_locs.Push(AbiLoc(
                    val_type: vt,
                    kind: AbiLocKind.Xmm,
                    gpr: masm_x64.Gpr.Rax,
                    xmm: WasmParamXmms[xmm_i],
                    overflow_idx: 0,
                ))
                xmm_i += 1
            } else {
                try p_locs.Push(AbiLoc(
                    val_type: vt,
                    kind: AbiLocKind.Overflow,
                    gpr: masm_x64.Gpr.Rax,
                    xmm: masm_x64.Xmm.X0,
                    overflow_idx: p_ovf,
                ))
                p_ovf = p_ovf +% 1
            }
        } else {
            if gpr_i < WasmParamGprs.Len() {
                try p_locs.Push(AbiLoc(
                    val_type: vt,
                    kind: AbiLocKind.Gpr,
                    gpr: WasmParamGprs[gpr_i],
                    xmm: masm_x64.Xmm.X0,
                    overflow_idx: 0,
                ))
                gpr_i += 1
            } else {
                try p_locs.Push(AbiLoc(
                    val_type: vt,
                    kind: AbiLocKind.Overflow,
                    gpr: masm_x64.Gpr.Rax,
                    xmm: masm_x64.Xmm.X0,
                    overflow_idx: p_ovf,
                ))
                p_ovf = p_ovf +% 1
            }
        }
    }
    var rg_i := 0
    var rx_i := 0
    var r_ovf: u32 = 0
    for vt in results {
        if IsXmmValType(vt) {
            if rx_i < WasmRetXmms.Len() {
                try r_locs.Push(AbiLoc(
                    val_type: vt,
                    kind: AbiLocKind.Xmm,
                    gpr: masm_x64.Gpr.Rax,
                    xmm: WasmRetXmms[rx_i],
                    overflow_idx: 0,
                ))
                rx_i += 1
            } else {
                try r_locs.Push(AbiLoc(
                    val_type: vt,
                    kind: AbiLocKind.Overflow,
                    gpr: masm_x64.Gpr.Rax,
                    xmm: masm_x64.Xmm.X0,
                    overflow_idx: r_ovf,
                ))
                r_ovf = r_ovf +% 1
            }
        } else {
            if rg_i < WasmRetGprs.Len() {
                try r_locs.Push(AbiLoc(
                    val_type: vt,
                    kind: AbiLocKind.Gpr,
                    gpr: WasmRetGprs[rg_i],
                    xmm: masm_x64.Xmm.X0,
                    overflow_idx: 0,
                ))
                rg_i += 1
            } else {
                try r_locs.Push(AbiLoc(
                    val_type: vt,
                    kind: AbiLocKind.Overflow,
                    gpr: masm_x64.Gpr.Rax,
                    xmm: masm_x64.Xmm.X0,
                    overflow_idx: r_ovf,
                ))
                r_ovf = r_ovf +% 1
            }
        }
    }
    return FuncAbi(
        params: p_locs.Done()[..],
        results: r_locs.Done()[..],
        param_overflow_slots: p_ovf,
        result_overflow_slots: r_ovf,
    )
}

/// Computes a deterministic 64-bit non-zero structural signature hash for `ft` (used for `call_indirect` checks).
export CanonicalSigId(ft: &wasm.FuncType): u64 {
    // FNV-1a 64-bit over param count, param types, result count, result types; never returns 0 (0 = null slot).
    var h: u64 = 0xCBF2_9CE4_8422_2325
    prime: u64 = 0x0000_0100_0000_01B3
    p_len := Cast[u64](ft.params.Len())
    h = (h ^ p_len) *% prime
    for vt in ft.params.Items() {
        h = (h ^ u64(vt.ToByte())) *% prime
    }
    h = (h ^ 0xFF) *% prime
    r_len := Cast[u64](ft.results.Len())
    h = (h ^ r_len) *% prime
    for vt in ft.results.Items() {
        h = (h ^ u64(vt.ToByte())) *% prime
    }
    return if h == 0 { 1 } else { h }
}

/// Builds a `[base + off]` memory operand with a named/variable displacement (J4 `jit-disp` clean).
export MemOff(base: masm_x64.Gpr, off: i32): masm_x64.Mem {
    return masm_x64.Mem.Plus(base, off)
}

/// Builds a `[base + index * scale + off]` memory operand with a named/variable displacement (J4 `jit-disp` clean).
export MemIdx(base: masm_x64.Gpr, index: masm_x64.Gpr, scale: masm_x64.Scale, off: i32): masm_x64.Mem {
    return masm_x64.Mem.Indexed(base, index, scale, off)
}
