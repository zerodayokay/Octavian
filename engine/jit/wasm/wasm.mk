// Octavian WebAssembly Native JIT (`oct_jit.wasm`, Layer 6):
// Tier 1 `Glint-Wasm` single-pass Liftoff baseline compiler, frozen `WasmVmCtx` ABI,
// guard-page trap-site emission, and Win64/SysV JS<->Wasm trampolines (`plan/W1.md`, `L-677`).
// 100% pure safe Mk (zero unsafe).

import layout
import masm
import masm_x64
import oct_exec.runtime
import oct_exec_wasm = oct_exec.wasm
import oct_front.wasm
import oct_heap.cx
import oct_heap.word
import oct_platform.cpu
import wasm_ir

/// Layer witness for workspace dependency checks (`oct_jit.wasm`, Layer 6).
export Layer(): int {
    return 1 + layout.Layer() + masm.Layer() + masm_x64.Layer() + runtime.Layer() + oct_exec_wasm.Layer() + wasm.Layer() + cx.Layer() + word.Layer() + cpu.Layer() + wasm_ir.Layer()
}

/// Host operating system calling convention target for C-ABI helper calls and entry/import trampolines.
export enum TargetOs: u8 {
    /// Windows x64 ABI (`rcx, rdx, r8, r9`, 32-byte shadow space, callee-saved `rbx, rbp, rdi, rsi, r12..r15, xmm6..xmm15`).
    Windows
    /// System V AMD64 ABI (`rdi, rsi, rdx, rcx, r8, r9`, callee-saved `rbx, rbp, r12..r15`).
    Linux
}

/// Returns the `TargetOs` matching the current host compilation target.
export HostTargetOs(): TargetOs {
    return if Target.os == Os.Windows { TargetOs.Windows } else { TargetOs.Linux }
}

/// Native WebAssembly execution tier producing a `CompiledWasmFunc`.
export enum WasmTier: u8 {
    /// Tier 1 `Glint-Wasm` single-pass Liftoff baseline JIT.
    Liftoff
    /// Tier 2 `Helios-Wasm O2` optimizing SSA JIT.
    HeliosO2
}

/// Non-panicking error set returned by Wasm native compilation and trampoline emission.
export error WasmCompileError(kind: WasmCompileErrorKind, message: str)

/// Classification of `WasmCompileError` failures.
export enum WasmCompileErrorKind: u8 {
    /// Arena or heap allocation failed during compilation.
    OutOfMemory
    /// Invalid function index, malformed bytecode, or unexpected validation invariant failure.
    InvalidModule
    /// Internal assembler fault (`masm_x64.Fault` / `Finish` failure).
    Internal
    /// Required native stack frame exceeded safety limits.
    FrameTooLarge
    /// Unsupported feature or signature shape (e.g., fast wrapper arity > 4).
    Unsupported
}

/// One hardware-trap redirect offset relative to `CompiledWasmFunc.code[0]`.
/// `W1I` adds the installed RX base address and registers directly into `oct_platform.fault.RegisterTrapSites`.
export struct TrapSiteOffset {
    /// Byte offset of the trapping load/store instruction from `code[0]`.
    export fault_off: u32
    /// Byte offset of the in-function recovery handler from `code[0]`.
    export handler_off: u32
    /// Non-zero `TrapKind` code (`TrapOutOfBounds`, etc.) delivered in `rax`.
    export kind: u8
}

/// Compilation options controlling `CompileLiftoff`.
export struct CompileOptions {
    /// Host/target CPU feature set (`Baseline`, `V2`, or `V3`).
    export features: cpu.FeatureSet
    /// Target OS C-ABI (`Windows` or `Linux`) for helper calls.
    export target_os: TargetOs
    /// Code-table index encoded into `[rbp - 8]` with `FrameKindWasm = 6`.
    export code_index: u32
    /// True to emit 0-branch guard-page memory loads/stores with `trap_sites`; false for explicit bounds checks.
    export guarded_mem0: bool
    /// True to emit per-function tier-up budget countdown check in the prologue.
    export emit_tier_budget: bool
    /// True to emit native `rsp` floor check against `[r12 + OffVmStackLimit]`.
    export emit_stack_check: bool
}

/// Returns default `CompileOptions` for the given CPU feature set and target OS.
export CompileOptions.Default(features: cpu.FeatureSet, target_os: TargetOs): CompileOptions {
    return CompileOptions(
        features: features,
        target_os: target_os,
        code_index: 0,
        guarded_mem0: true,
        emit_tier_budget: true,
        emit_stack_check: true,
    )
}

/// Options controlling entry, import-bridge, and fast JS-to-Wasm trampoline generation.
export struct StubOptions {
    /// Host/target CPU feature set.
    export features: cpu.FeatureSet
    /// Target OS C-ABI (`Windows` or `Linux`).
    export target_os: TargetOs
    /// Code-table index encoded into `FrameKindWasm` descriptor for import bridges.
    export code_index: u32
}

/// Finalized native x86-64 machine code object emitted by `CompileLiftoff` or a trampoline emitter.
export struct CompiledWasmFunc {
    /// Finalized x86-64 machine code (executable bytes followed by any constant pool and jump tables).
    export code: []u8
    /// Length of the executable instruction prefix before the constant pool/jump tables.
    export code_len: u32
    /// Hardware trap sites relative to `code[0]` (empty in explicit-bounds mode and trampolines).
    export trap_sites: []TrapSiteOffset
    /// Exact stack frame allocation in bytes below `[rbp - 8]` (always `8 mod 16` for Wasm functions).
    export frame_bytes: u32
    /// Module-level function index (or import index for import bridges; 0 for generic entry stubs).
    export func_idx: u32
    /// Compiler tier that produced this artifact.
    export tier: WasmTier
    /// Relocation records produced by `masm_x64` (including the `Imm32CodeObject` descriptor site).
    export relocs: []masm_x64.Reloc
}

/// Compiles defined function `defined_func_idx` of validated module `m` to native x86-64 machine code
/// using the Tier 1 `Glint-Wasm` single-pass Liftoff baseline JIT.
export CompileLiftoff(
    a: &Arena,
    m: &wasm.WasmModule,
    defined_func_idx: u32,
    opts: CompileOptions,
): WasmCompileError!CompiledWasmFunc from a {
    return try CompileLiftoffImpl(a, m, defined_func_idx, opts)
}

/// Compiles defined function `defined_func_idx` of validated module `m` to peak native x86-64 machine code
/// using the Tier 2 `Helios-Wasm O2` optimizing SSA pipeline (`wasm_ir.BuildAndOptimizeO2` -> `AllocateRegsO2` -> x86-64).
export CompileHeliosO2(
    a: &Arena,
    m: &wasm.WasmModule,
    defined_func_idx: u32,
    opts: CompileOptions,
): WasmCompileError!CompiledWasmFunc from a {
    return try CompileHeliosO2Impl(a, m, defined_func_idx, opts)
}

/// Compiles a pre-built/pre-optimized `wasm_ir.Func` directly through `AllocateRegsO2` and the Tier 2
/// `Helios-Wasm O2` x86-64 code generator.
export CompileHeliosO2FromIr(
    a: &Arena,
    m: &wasm.WasmModule,
    f: &wasm_ir.Func,
    defined_func_idx: u32,
    opts: CompileOptions,
): WasmCompileError!CompiledWasmFunc from a {
    return try CompileHeliosO2FromIrImpl(a, m, f, defined_func_idx, opts)
}
