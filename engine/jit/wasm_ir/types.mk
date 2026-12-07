// Core types, dense IDs, 128-bit constants, trap/condition codes, flags, errors, and options
// for the Helios-Wasm O2 SSA IR (`oct_jit.wasm_ir`).

import layout
import oct_front.wasm

/// Dense SSA value identifier (index into `Func.values`).
export type ValId = u32

/// Dense instruction identifier (index into `Func.insts`).
export type InstId = u32

/// Dense basic-block identifier (index into `Func.blocks`). Block 0 is the function entry block.
export type BlockId = u32

/// Dense 128-bit constant pool identifier (index into `Func.consts128`).
export type Const128Id = u32

/// Dense jump-table identifier (index into `Func.jump_tables`).
export type JumpTableId = u32

/// Sentinel indicating an absent or unset `ValId`.
export const NoVal: ValId = 0xFFFF_FFFF

/// Sentinel indicating an absent `InstId` (e.g., block parameter definition or linked-list end).
export const NoInst: InstId = 0xFFFF_FFFF

/// Sentinel indicating an absent or unassigned `BlockId`.
export const NoBlock: BlockId = 0xFFFF_FFFF

/// Function entry block ID (always block 0).
export const EntryBlock: BlockId = 0

/// Sentinel indicating an unnumbered RPO/dominator-tree index (unreachable block).
export const NoIndex: u32 = 0xFFFF_FFFF

/// Empty `ValId` slice constant for zero-operand builders and terminators.
export const NoVals: []ValId = []

/// Default per-function instruction budget cap for DoS protection.
export const DefaultMaxInsts: u32 = 262_144

/// Default per-function basic-block budget cap for DoS protection.
export const DefaultMaxBlocks: u32 = 65_536

// --- WebAssembly Trap Kinds (matching W1A/W1F/W1H fault/trap codes) ---

/// Trap code: `unreachable` instruction executed.
export const TrapUnreachable: u8 = 0

/// Trap code: integer division or remainder by zero.
export const TrapIntDivByZero: u8 = 1

/// Trap code: signed integer division overflow (`INT_MIN / -1`) or float-to-int range overflow.
export const TrapIntOverflow: u8 = 2

/// Trap code: invalid conversion to integer (NaN passed to trapping `trunc`).
export const TrapInvalidConvToInt: u8 = 3

/// Trap code: linear memory access out of bounds.
export const TrapMemOutOfBounds: u8 = 4

/// Trap code: table access out of bounds.
export const TrapTableOutOfBounds: u8 = 5

/// Trap code: `call_indirect` through a null table entry.
export const TrapIndirectCallNull: u8 = 6

/// Trap code: `call_indirect` dynamic function signature mismatch.
export const TrapIndirectCallSigMismatch: u8 = 7

/// Trap code: call stack exhausted.
export const TrapStackOverflow: u8 = 8

// --- Integer Comparison Condition Codes for Fused `BrCmpI32` / `BrCmpI64` ---

/// Condition code: equal (`==`).
export const CmpEq: u8 = 0

/// Condition code: not equal (`!=`).
export const CmpNe: u8 = 1

/// Condition code: signed less than (`<s`).
export const CmpLtS: u8 = 2

/// Condition code: unsigned less than (`<u`).
export const CmpLtU: u8 = 3

/// Condition code: signed greater than (`>s`).
export const CmpGtS: u8 = 4

/// Condition code: unsigned greater than (`>u`).
export const CmpGtU: u8 = 5

/// Condition code: signed less than or equal (`<=s`).
export const CmpLeS: u8 = 6

/// Condition code: unsigned less than or equal (`<=u`).
export const CmpLeU: u8 = 7

/// Condition code: signed greater than or equal (`>=s`).
export const CmpGeS: u8 = 8

/// Condition code: unsigned greater than or equal (`>=u`).
export const CmpGeU: u8 = 9

/// Returns the logical negation of integer condition code `cc` (`!(a cc b) == (a inv(cc) b)`).
export InvertCmpCC(cc: u8): u8 {
    return match cc {
        0 { CmpNe }
        1 { CmpEq }
        2 { CmpGeS }
        3 { CmpGeU }
        4 { CmpLeS }
        5 { CmpLeU }
        6 { CmpGtS }
        7 { CmpGtU }
        8 { CmpLtS }
        _ { CmpLtU }
    }
}

/// Returns the operand-swapped condition code of `cc` (`(a cc b) == (b swap(cc) a)`).
export SwapCmpCC(cc: u8): u8 {
    return match cc {
        0 { CmpEq }
        1 { CmpNe }
        2 { CmpGtS }
        3 { CmpGtU }
        4 { CmpLtS }
        5 { CmpLtU }
        6 { CmpGeS }
        7 { CmpGeU }
        8 { CmpLeS }
        _ { CmpLeU }
    }
}

// --- Instruction Effect & Optimization Flags (`Inst.flags: u16`) ---

/// Instruction is pure (no side effects, no memory/mutable-global read, never traps): freely CSE/LICM/DCE-able.
export const InstFlagPure: u16 = 0x0001

/// Instruction may trap at runtime (cannot be dropped by DCE or speculatively hoisted).
export const InstFlagMayTrap: u16 = 0x0002

/// Instruction may grow linear memory (invalidates cached `LoadMemBase` / `LoadMemSize`).
export const InstFlagMayGrowMem: u16 = 0x0004

/// Instruction has observable side effects (writes memory, globals, tables, or invokes calls).
export const InstFlagSideEffect: u16 = 0x0008

/// Instruction reads linear memory.
export const InstFlagReadsMem: u16 = 0x0010

/// Instruction reads a Wasm global variable.
export const InstFlagReadsGlobal: u16 = 0x0020

/// Instruction reads an immutable Wasm global (invariant for the lifetime of the instance).
export const InstFlagImmGlobal: u16 = 0x0040

/// Memory access is protected by the 10 GiB guard-region reservation (zero explicit bounds check).
export const InstFlagGuardedMem: u16 = 0x0080

/// Bounds check was proven redundant/safe by BCE and requires no runtime trap check.
export const InstFlagNoBoundsCheck: u16 = 0x0100

/// Instruction has been removed/killed and unlinked from its basic block.
export const InstFlagDead: u16 = 0x0200

// --- Wasm IR Value Types ---

/// Compact 1-byte SSA value type covering all WebAssembly Core 2.0 + SIMD128 values.
export enum IrType: u8 {
    /// Void (no value produced).
    Void
    /// 32-bit integer.
    I32
    /// 64-bit integer (also used for raw linear-memory base/size pointers).
    I64
    /// 32-bit IEEE 754 float.
    F32
    /// 64-bit IEEE 754 float.
    F64
    /// 128-bit SIMD vector (`v128`).
    V128
    /// 64-bit reference handle (`funcref` or `externref`).
    Ref
}

/// Converts a frontend `wasm.ValType` into its `IrType`.
export IrType.FromValType(vt: wasm.ValType): IrType {
    return match vt {
        .I32 { IrType.I32 }
        .I64 { IrType.I64 }
        .F32 { IrType.F32 }
        .F64 { IrType.F64 }
        .V128 { IrType.V128 }
        .FuncRef { IrType.Ref }
        .ExternRef { IrType.Ref }
    }
}

/// Returns the storage size in bytes for `self` (0 for `Void`, 4 for `I32`/`F32`, 8 for `I64`/`F64`/`Ref`, 16 for `V128`).
export IrType.ByteSize(self): u32 {
    return match self {
        .Void { 0 }
        .I32 { 4 }
        .I64 { 8 }
        .F32 { 4 }
        .F64 { 8 }
        .V128 { 16 }
        .Ref { 8 }
    }
}

/// Returns a stable compact tag `0..6` for hashing and table indexing.
export IrType.Tag(self): u8 {
    return match self {
        .Void { 0 }
        .I32 { 1 }
        .I64 { 2 }
        .F32 { 3 }
        .F64 { 4 }
        .V128 { 5 }
        .Ref { 6 }
    }
}

/// Returns true iff `self` is `I32` or `I64`.
export IrType.IsInt(self): bool {
    return self == IrType.I32 || self == IrType.I64
}

/// Returns true iff `self` is `F32` or `F64`.
export IrType.IsFloat(self): bool {
    return self == IrType.F32 || self == IrType.F64
}

/// Returns true iff `self` is `V128`.
export IrType.IsVec(self): bool {
    return self == IrType.V128
}

/// Returns true iff `self` is `Ref`.
export IrType.IsRef(self): bool {
    return self == IrType.Ref
}

// --- 128-bit Constant Pool Entry ---

/// Little-endian 128-bit constant payload (`v128.const` value or `i8x16.shuffle` 16-byte lane mask).
export struct Const128 {
    /// Low 64 bits (bytes 0..7 in little-endian order).
    export lo: u64
    /// High 64 bits (bytes 8..15 in little-endian order).
    export hi: u64
}

/// Constructs a `Const128` from 16 raw little-endian bytes.
export Const128.FromBytes(bs: [16]u8): Const128 {
    var lo: u64 = 0
    var hi: u64 = 0
    for i in 0..8 {
        lo = lo | (u64(bs[i]) << (Trunc[u64](i) * 8))
        hi = hi | (u64(bs[i + 8]) << (Trunc[u64](i) * 8))
    }
    return Const128(lo: lo, hi: hi)
}

/// Unpacks `self` into 16 raw little-endian bytes.
export Const128.ToBytes(self): [16]u8 {
    var out: [16]u8 = [0; 16]
    for i in 0..8 {
        sh := Trunc[u64](i) * 8
        out[i] = Trunc[u8](self.lo >> sh)
        out[i + 8] = Trunc[u8](self.hi >> sh)
    }
    return out
}

/// Returns true iff `self` and `other` have identical 128-bit payloads.
export Const128.Equals(self, other: Const128): bool {
    return self.lo == other.lo && self.hi == other.hi
}

// --- Errors (G1 Panic-Freedom) ---

/// Categorized failure kinds returned by `oct_jit.wasm_ir` APIs.
export enum WasmIrErrorKind {
    /// Failed while decoding function bytecode immediates.
    Decode
    /// Module metadata or function index is invalid/inconsistent.
    InvalidModule
    /// Function index is out of bounds of `WasmModule.codes`.
    InvalidFuncIdx
    /// Constructed or mutated IR is malformed.
    MalformedIr
    /// `VerifyFunc` detected an SSA, CFG, dominance, or typing violation.
    VerifyFailed
    /// Per-function compile limit (`max_insts`, `max_blocks`, nesting cap) exceeded.
    Limit
    /// Compile arena exhausted.
    OutOfMemory
}

/// Typed non-panicking error returned by Wasm SSA IR construction, verification, and optimization.
export error WasmIrError(
    kind: WasmIrErrorKind,
    block: BlockId,
    inst: InstId,
    message: str,
)

/// Creates an `OutOfMemory` error when the compile arena cannot satisfy an allocation.
export WasmIrError.Oom(): WasmIrError {
    return WasmIrError(kind: WasmIrErrorKind.OutOfMemory, block: NoBlock, inst: NoInst, message: "compile arena exhausted")
}

/// Converts a `WasmIrError` into `layout.CompileError` for `oct_jit.wasm` / `oct_jit.rt` integration.
export WasmIrError.ToCompileError(&self): layout.CompileError {
    return match self.kind {
        .VerifyFailed { layout.CompileError.Verify() }
        .Limit | .OutOfMemory { layout.CompileError(kind: layout.CompileErrorKind.Limit) }
        _ { layout.CompileError.Internal() }
    }
}

// --- Builder & Optimizer Options ---

/// Configuration options for `BuildFunc` Wasm->SSA IR construction.
export struct BuildOptions {
    /// True when linear memory 0 uses the 10 GiB guard region (omits explicit `BoundsCheck` ops).
    export guarded_memory: bool
    /// Maximum declared/configured pages for memory 0 (used for bounds hints).
    export mem0_max_pages: u32
    /// Enables recording lightweight inline hints during IR construction.
    export enable_inline_hints: bool
    /// Maximum allowed IR instructions before failing with `WasmIrErrorKind.Limit`.
    export max_insts: u32
    /// Maximum allowed basic blocks before failing with `WasmIrErrorKind.Limit`.
    export max_blocks: u32
}

/// Returns default `BuildOptions` for `guarded_memory` mode.
export BuildOptions.Default(guarded_memory: bool): BuildOptions {
    return BuildOptions(
        guarded_memory: guarded_memory,
        mem0_max_pages: 65_536,
        enable_inline_hints: true,
        max_insts: DefaultMaxInsts,
        max_blocks: DefaultMaxBlocks,
    )
}

/// Configuration options for the `OptimizeO2` optimization pipeline.
export struct OptOptions {
    /// Enable constant folding and algebraic simplification.
    export enable_fold: bool
    /// Enable strength reduction (`mul` -> `shl`/`lea`, unsigned const `div`/`rem` -> magic multiply).
    export enable_strength_red: bool
    /// Enable safe non-wrapping memory address-mode folding (`Load(Add/Shl)` -> offset/`LoadIndexed`).
    export enable_addr_fold: bool
    /// Enable compare-and-branch fusion (`BrIf(Cmp)` -> `BrCmpI32`/`BrCmpI64`).
    export enable_br_cmp_fusion: bool
    /// Enable scoped dominator-tree GVN and `LoadMemBase`/`LoadMemSize`/`GlobalGet` CSE.
    export enable_gvn: bool
    /// Enable loop-invariant code motion into loop preheaders.
    export enable_licm: bool
    /// Enable bounds-check elimination (effective in non-guarded `Compact` mode).
    export enable_bce: bool
    /// Enable small intra-module Wasm callee inlining.
    export enable_inline: bool
    /// Enable pure triangle/diamond if-conversion to branchless GPR `Select`.
    export enable_ifconv: bool
    /// Enable exact 2x unrolling of small single-block and two-block loops.
    export enable_unroll: bool
    /// Enable dead code elimination and trivial/unused block-parameter cleanup.
    export enable_dce: bool
    /// Known minimum guaranteed byte length of linear memory 0 (e.g., `mem0.limits.min * 65536`).
    export mem0_min_bytes: u64
    /// Maximum live IR instructions in a callee eligible for inlining (default: 40).
    export max_inline_insts: u32
    /// Maximum live basic blocks in a callee eligible for inlining (default: 8).
    export max_inline_blocks: u32
    /// Maximum recursive inlining expansion depth (default: 4).
    export max_inline_depth: u32
    /// Maximum bounded self-recursion inlining rounds for tiny acyclic recursive functions (default: 3).
    export max_self_inline_depth: u32
    /// Maximum live IR instructions in a self-recursive function eligible for self-inlining (default: 24).
    export max_self_inline_insts: u32
    /// Maximum live basic blocks in a self-recursive function eligible for self-inlining (default: 5).
    export max_self_inline_blocks: u32
    /// Maximum caller instruction ceiling after bounded self-recursion expansion (default: 160).
    export max_self_inline_total_insts: u32
    /// Maximum caller instruction count after inlining (default: 16,384).
    export max_func_insts: u32
    /// Run `VerifyFunc` after every pass (useful in tests and checked builds).
    export verify_each_pass: bool
}

/// Returns default peak O2 optimization options with all passes enabled.
export OptOptions.Default(): OptOptions {
    return OptOptions(
        enable_fold: true,
        enable_strength_red: true,
        enable_addr_fold: true,
        enable_br_cmp_fusion: true,
        enable_gvn: true,
        enable_licm: true,
        enable_bce: true,
        enable_inline: true,
        enable_ifconv: true,
        enable_unroll: true,
        enable_dce: true,
        mem0_min_bytes: 0,
        max_inline_insts: 40,
        max_inline_blocks: 8,
        max_inline_depth: 4,
        max_self_inline_depth: 3,
        max_self_inline_insts: 24,
        max_self_inline_blocks: 5,
        max_self_inline_total_insts: 160,
        max_func_insts: 16_384,
        verify_each_pass: false,
    )
}
