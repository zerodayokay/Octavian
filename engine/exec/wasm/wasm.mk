// WebAssembly Core 2.0 + SIMD128 runtime types, value representation, traps, and host interface (`oct_exec.wasm`).
// 100% pure safe Mk (zero unsafe); strict CS41 separation (never imports `oct_jit`).

import builtins
import builtins.buffer
import builtins.errors
import builtins.object
import builtins.promise
import oct_base.bits
import front_wasm = oct_front.wasm
import oct_heap.cage
import oct_heap.data
import oct_heap.shared_mem
import oct_heap.trusted
import oct_heap.word
import oct_object.bigint
import oct_object.cell
import oct_object.elements
import oct_object.realm
import oct_object.string
import oct_object.value
import oct_platform.vm
import runtime

/// Layer witness for workspace dependency checks (`oct_exec.wasm`).
export Layer(): int {
    return 1 + builtins.Layer() + buffer.Layer() + errors.Layer() + object.Layer() + promise.Layer() + bits.Layer() + front_wasm.Layer() + cage.Layer() + data.Layer() + shared_mem.Layer() + trusted.Layer() + word.Layer() + bigint.Layer() + cell.Layer() + elements.Layer() + realm.Layer() + string.Layer() + value.Layer() + vm.Layer() + runtime.Layer()
}

/// Default maximum WebAssembly call recursion depth before trapping with `CallStackExhausted`.
export const MaxCallDepth: u32 = 1024

/// Implementation cap on WebAssembly table element count (prevents OOM DoS on `table.grow`).
export const MaxTableSize: u32 = 10_000_000

/// Canonical 32-bit quiet NaN bit pattern.
export const CanonNanF32Bits: u32 = 0x7FC0_0000

/// Canonical 64-bit quiet NaN bit pattern.
export const CanonNanF64Bits: u64 = 0x7FF8_0000_0000_0000

/// Tagged WebAssembly Core 2.0 + SIMD128 runtime value (`i32`, `i64`, `f32`, `f64`, `v128`, `funcref`, `externref`).
/// For reference types: `hi == 0` encodes `ref.null`; `hi == 1` encodes a non-null handle/address in `lo`.
export struct WasmVal {
    /// WebAssembly value type tag.
    export kind: front_wasm.ValType
    /// Low 64 bits (scalar bits, low v128 lane half, or non-null ref address/slot).
    export lo: u64
    /// High 64 bits (high v128 lane half, or 0/1 nullability tag for reference types).
    export hi: u64
}

/// Constructs an `i32` `WasmVal`.
export WasmVal.I32(v: i32): WasmVal {
    return WasmVal(kind: front_wasm.ValType.I32, lo: u64(Trunc[u32](v)), hi: 0)
}

/// Constructs an `i32` `WasmVal` from an unsigned 32-bit bit pattern.
export WasmVal.U32(v: u32): WasmVal {
    return WasmVal(kind: front_wasm.ValType.I32, lo: u64(v), hi: 0)
}

/// Constructs an `i64` `WasmVal`.
export WasmVal.I64(v: i64): WasmVal {
    return WasmVal(kind: front_wasm.ValType.I64, lo: Trunc[u64](v), hi: 0)
}

/// Constructs an `i64` `WasmVal` from an unsigned 64-bit bit pattern.
export WasmVal.U64(v: u64): WasmVal {
    return WasmVal(kind: front_wasm.ValType.I64, lo: v, hi: 0)
}

/// Constructs an `f32` `WasmVal` from exact IEEE 754 bit pattern `bits`.
export WasmVal.F32Bits(bits: u32): WasmVal {
    return WasmVal(kind: front_wasm.ValType.F32, lo: u64(bits), hi: 0)
}

/// Constructs an `f32` `WasmVal` from an `f32` float.
export WasmVal.F32(v: f32): WasmVal {
    return WasmVal(kind: front_wasm.ValType.F32, lo: u64(v.Bits()), hi: 0)
}

/// Constructs an `f64` `WasmVal` from exact IEEE 754 bit pattern `bits`.
export WasmVal.F64Bits(bits: u64): WasmVal {
    return WasmVal(kind: front_wasm.ValType.F64, lo: bits, hi: 0)
}

/// Constructs an `f64` `WasmVal` from an `f64` float.
export WasmVal.F64(v: f64): WasmVal {
    return WasmVal(kind: front_wasm.ValType.F64, lo: v.Bits(), hi: 0)
}

/// Constructs a `v128` `WasmVal` from little-endian low and high 64-bit halves.
export WasmVal.V128(lo: u64, hi: u64): WasmVal {
    return WasmVal(kind: front_wasm.ValType.V128, lo: lo, hi: hi)
}

/// Constructs a `v128` `WasmVal` from 16 raw little-endian lane bytes.
export WasmVal.V128Bytes(bs: [16]u8): WasmVal {
    var lo: u64 = 0
    var hi: u64 = 0
    for i in 0..8 {
        lo = lo | (u64(bs[i]) << (Cast[u64](i) << 3))
        hi = hi | (u64(bs[i + 8]) << (Cast[u64](i) << 3))
    }
    return WasmVal(kind: front_wasm.ValType.V128, lo: lo, hi: hi)
}

/// Constructs a `ref.null funcref` value.
export WasmVal.NullFuncRef(): WasmVal {
    return WasmVal(kind: front_wasm.ValType.FuncRef, lo: 0, hi: 0)
}

/// Constructs a non-null `funcref` value referencing `addr`.
export WasmVal.FuncRef(addr: u64): WasmVal {
    return WasmVal(kind: front_wasm.ValType.FuncRef, lo: addr, hi: 1)
}

/// Constructs a `ref.null externref` value.
export WasmVal.NullExternRef(): WasmVal {
    return WasmVal(kind: front_wasm.ValType.ExternRef, lo: 0, hi: 0)
}

/// Constructs a non-null `externref` value holding host handle `id`.
export WasmVal.ExternRef(id: u64): WasmVal {
    return WasmVal(kind: front_wasm.ValType.ExternRef, lo: id, hi: 1)
}

/// Returns the WebAssembly Core 2.0 default zero/null value for value type `ty`.
export WasmVal.DefaultFor(ty: front_wasm.ValType): WasmVal {
    return WasmVal(kind: ty, lo: 0, hi: 0)
}

/// Returns the signed 32-bit integer value of an `i32` `WasmVal`.
export WasmVal.AsI32(self): i32 {
    return Trunc[i32](self.lo)
}

/// Returns the unsigned 32-bit integer value of an `i32` `WasmVal`.
export WasmVal.AsU32(self): u32 {
    return Trunc[u32](self.lo)
}

/// Returns the signed 64-bit integer value of an `i64` `WasmVal`.
export WasmVal.AsI64(self): i64 {
    return Trunc[i64](self.lo)
}

/// Returns the unsigned 64-bit integer value of an `i64` `WasmVal`.
export WasmVal.AsU64(self): u64 {
    return self.lo
}

/// Returns the raw IEEE 754 bit pattern of an `f32` `WasmVal`.
export WasmVal.AsF32Bits(self): u32 {
    return Trunc[u32](self.lo)
}

/// Returns the `f32` value of an `f32` `WasmVal`.
export WasmVal.AsF32(self): f32 {
    return f32.FromBits(Trunc[u32](self.lo))
}

/// Returns the raw IEEE 754 bit pattern of an `f64` `WasmVal`.
export WasmVal.AsF64Bits(self): u64 {
    return self.lo
}

/// Returns the `f64` value of an `f64` `WasmVal`.
export WasmVal.AsF64(self): f64 {
    return f64.FromBits(self.lo)
}

/// Returns true iff `self` is a null reference (`ref.null func` or `ref.null extern`).
export WasmVal.IsNullRef(self): bool {
    return self.hi == 0
}

/// Returns the non-null function address/slot of a `funcref`, or `none` if null.
export WasmVal.FuncRefAddr(self): ?u64 {
    if self.kind != front_wasm.ValType.FuncRef || self.hi == 0 {
        return none
    }
    return some(self.lo)
}

/// Returns the non-null external handle/slot of an `externref`, or `none` if null.
export WasmVal.ExternRefId(self): ?u64 {
    if self.kind != front_wasm.ValType.ExternRef || self.hi == 0 {
        return none
    }
    return some(self.lo)
}

/// Returns true iff `self` and `other` have identical type tags and bit patterns.
export WasmVal.BitEq(self, other: WasmVal): bool {
    return self.kind == other.kind && self.lo == other.lo && self.hi == other.hi
}

/// WebAssembly runtime trap reasons (Core 2.0 Section 4 + JS API embedding statuses).
export enum WasmTrap {
    /// Executed `unreachable` (`0x00`).
    Unreachable
    /// Linear memory load/store/copy/fill/init exceeded live memory bounds.
    OutOfBoundsMemory
    /// Table get/set/copy/fill/init or `call_indirect` index exceeded live table bounds.
    OutOfBoundsTable
    /// Integer division or remainder by zero.
    IntDivByZero
    /// Signed integer division overflow (`INT_MIN / -1`) or float-to-int truncation out of range.
    IntOverflow
    /// Trapping float-to-int truncation of NaN.
    InvalidConversion
    /// `call_indirect` / `return_call_indirect` targeted a null table element.
    IndirectCallNull
    /// `call_indirect` / `return_call_indirect` callee signature did not match expected type.
    IndirectCallTypeMismatch
    /// Exceeded maximum WebAssembly call recursion depth.
    CallStackExhausted
    /// Imported host/JS function threw an exception (pending on `runtime.Env`).
    HostError
    /// Execution was interrupted by agent termination (`word.Term`).
    Terminated
    /// Backing memory allocation exhausted during interpretation.
    OutOfMemory
}

/// Returns a human-readable diagnostic message for `self` (used when constructing `WebAssembly.RuntimeError`).
export WasmTrap.Message(self): str {
    return match self {
        .Unreachable { "unreachable" }
        .OutOfBoundsMemory { "memory access out of bounds" }
        .OutOfBoundsTable { "table access out of bounds" }
        .IntDivByZero { "integer divide by zero" }
        .IntOverflow { "integer overflow" }
        .InvalidConversion { "invalid conversion to integer" }
        .IndirectCallNull { "uninitialized element" }
        .IndirectCallTypeMismatch { "indirect call type mismatch" }
        .CallStackExhausted { "Maximum call stack size exceeded" }
        .HostError { "host function error" }
        .Terminated { "execution terminated" }
        .OutOfMemory { "out of memory" }
    }
}

/// Error returned when WebAssembly execution traps.
export error WasmTrapError(trap: WasmTrap)

/// Error returned when WebAssembly module import linking fails (`WebAssembly.LinkError`).
export error WasmLinkError(message: str)

/// Error returned when WebAssembly binary decoding/validation fails (`WebAssembly.CompileError`).
export error WasmDecodeFail(offset: u32, message: str)

/// Combined error union returned by `WasmStore` operations.
export type WasmExecError = WasmTrapError | WasmLinkError | WasmDecodeFail | OutOfMemory

/// Kind of an external WebAssembly entity (import or export).
export enum WasmExternalKind {
    /// Function entity.
    Func
    /// Table entity.
    Table
    /// Linear memory entity.
    Memory
    /// Global variable entity.
    Global
}

/// Resolved external import binding passed to `WasmStore.Instantiate`.
export struct WasmImportVal {
    /// External kind of the import.
    export kind: WasmExternalKind
    /// Store address of the imported entity.
    export addr: u32
}

/// Resolved external export binding returned by `WasmStore.FindExport`.
export struct WasmExportVal {
    /// External kind of the export.
    export kind: WasmExternalKind
    /// Store address of the exported entity.
    export addr: u32
}

/// Returns true iff two `FuncType` signatures have identical parameter and result `ValType` lists.
export FuncTypesEqual(a: &front_wasm.FuncType, b: &front_wasm.FuncType): bool {
    if a.params.Len() != b.params.Len() || a.results.Len() != b.results.Len() {
        return false
    }
    for i in 0..a.params.Len() {
        if a.params[i] != b.params[i] {
            return false
        }
    }
    for i in 0..a.results.Len() {
        if a.results[i] != b.results[i] {
            return false
        }
    }
    return true
}

/// Returns true iff actual entity limits `(actual_min, actual_max)` satisfy imported `required` limits (Core 2.0 4.5.3).
export LimitsMatch(actual_min: u32, actual_max: ?u32, required: front_wasm.Limits): bool {
    if actual_min < required.min {
        return false
    }
    if req_max := required.max {
        act_max := actual_max else {
            return false
        }
        return act_max <= req_max
    }
    return true
}

/// Classification of a direct or indirect call target returned by `WasmHost.ClassifyCall`.
export enum CallDispatch {
    /// Defined function inside the currently executing instance (reuses `&WasmModule` and `cmaps` with zero re-decode).
    SameInstance(def_idx: u32, type_idx: u32)
    /// Defined function in another instance or host JS/native function (invoked through `WasmHost.InvokeExternal`).
    External(ref_id: u64, param_count: u32, result_count: u32)
    /// Invalid or unresolvable target (traps with `IndirectCallNull`).
    Invalid
}

/// Host store interface shared by standalone `WasmStore` (guarded `WasmLinearRegion`) and JS `builtins/wasm` (`JsWasmHost`).
/// Allows one single bit-exact Tier 0 Core 2.0 + SIMD128 interpreter to drive both lockdown JS execution and oracle tests.
export interface WasmHost {
    /// Returns the current page count of memory `mem_idx` in instance `inst_id`.
    MemSize(mut self, inst_id: u32, mem_idx: u32): u32
    /// Grows memory `mem_idx` in instance `inst_id` by `delta` pages; returns previous page count or `-1` on failure.
    MemGrow(mut self, inst_id: u32, mem_idx: u32, delta: u32): i32
    /// Bounds-checked 1-byte load from memory `mem_idx` at effective byte address `addr`.
    MemLoadU8(mut self, inst_id: u32, mem_idx: u32, addr: u64): ?u8
    /// Bounds-checked little-endian 2-byte load from memory `mem_idx` at `addr`.
    MemLoadU16(mut self, inst_id: u32, mem_idx: u32, addr: u64): ?u16
    /// Bounds-checked little-endian 4-byte load from memory `mem_idx` at `addr`.
    MemLoadU32(mut self, inst_id: u32, mem_idx: u32, addr: u64): ?u32
    /// Bounds-checked little-endian 8-byte load from memory `mem_idx` at `addr`.
    MemLoadU64(mut self, inst_id: u32, mem_idx: u32, addr: u64): ?u64
    /// Bounds-checked little-endian 16-byte SIMD128 load from memory `mem_idx` at `addr`.
    MemLoadV128(mut self, inst_id: u32, mem_idx: u32, addr: u64): ?(lo: u64, hi: u64)
    /// Bounds-checked 1-byte store to memory `mem_idx` at `addr`.
    MemStoreU8(mut self, inst_id: u32, mem_idx: u32, addr: u64, v: u8): bool
    /// Bounds-checked little-endian 2-byte store to memory `mem_idx` at `addr`.
    MemStoreU16(mut self, inst_id: u32, mem_idx: u32, addr: u64, v: u16): bool
    /// Bounds-checked little-endian 4-byte store to memory `mem_idx` at `addr`.
    MemStoreU32(mut self, inst_id: u32, mem_idx: u32, addr: u64, v: u32): bool
    /// Bounds-checked little-endian 8-byte store to memory `mem_idx` at `addr`.
    MemStoreU64(mut self, inst_id: u32, mem_idx: u32, addr: u64, v: u64): bool
    /// Bounds-checked little-endian 16-byte SIMD128 store to memory `mem_idx` at `addr`.
    MemStoreV128(mut self, inst_id: u32, mem_idx: u32, addr: u64, lo: u64, hi: u64): bool
    /// Overlap-safe bulk memory copy (`memory.copy`) from `src_mem[src..src+len]` to `dst_mem[dst..dst+len]`.
    MemCopy(mut self, inst_id: u32, dst_mem: u32, src_mem: u32, dst: u64, src: u64, len: u64): bool
    /// Bulk memory fill (`memory.fill`) of `mem_idx[dst..dst+len]` with byte `val`.
    MemFill(mut self, inst_id: u32, mem_idx: u32, dst: u64, val: u8, len: u64): bool
    /// Copies `len` bytes from data segment `data_idx` at `src` into `mem_idx` at `dst` (`memory.init`).
    MemInit(mut self, inst_id: u32, mem_idx: u32, data_idx: u32, dst: u64, src: u64, len: u64): bool
    /// Drops data segment `data_idx` in instance `inst_id` (`data.drop`).
    DataDrop(mut self, inst_id: u32, data_idx: u32): void

    /// Returns the current element count of table `tbl_idx` in instance `inst_id`.
    TableSize(mut self, inst_id: u32, tbl_idx: u32): u32
    /// Reads element `idx` from table `tbl_idx` (`table.get`); returns `none` if out of bounds.
    TableGet(mut self, inst_id: u32, tbl_idx: u32, idx: u32): ?WasmVal
    /// Writes `val` to element `idx` of table `tbl_idx` (`table.set`); returns false if out of bounds.
    TableSet(mut self, inst_id: u32, tbl_idx: u32, idx: u32, val: WasmVal): bool
    /// Grows table `tbl_idx` by `delta` elements initialized to `init` (`table.grow`); returns old size or `-1`.
    TableGrow(mut self, inst_id: u32, tbl_idx: u32, delta: u32, init: WasmVal): i32
    /// Fills `n` elements of table `tbl_idx` starting at `dst` with `val` (`table.fill`).
    TableFill(mut self, inst_id: u32, tbl_idx: u32, dst: u32, val: WasmVal, n: u32): bool
    /// Overlap-safe copy of `n` elements from `src_tbl[src..]` to `dst_tbl[dst..]` (`table.copy`).
    TableCopy(mut self, inst_id: u32, dst_tbl: u32, src_tbl: u32, dst: u32, src: u32, n: u32): bool
    /// Initializes `n` elements of `tbl_idx[dst..]` from element segment `elem_idx[src..]` (`table.init`).
    TableInit(mut self, inst_id: u32, tbl_idx: u32, elem_idx: u32, dst: u32, src: u32, n: u32): bool
    /// Drops element segment `elem_idx` in instance `inst_id` (`elem.drop`).
    ElemDrop(mut self, inst_id: u32, elem_idx: u32): void

    /// Reads the current value of global `glob_idx` in instance `inst_id`.
    GlobalGet(mut self, inst_id: u32, glob_idx: u32): WasmVal
    /// Writes `val` to mutable global `glob_idx` in instance `inst_id`.
    GlobalSet(mut self, inst_id: u32, glob_idx: u32, val: WasmVal): void

    /// Returns a `funcref` `WasmVal` representing function `func_idx` in instance `inst_id` (`ref.func`).
    MakeFuncRef(mut self, inst_id: u32, func_idx: u32): WasmVal
    /// Classifies direct call to `func_idx` inside `inst_id` (same-instance fast path vs external dispatch).
    ClassifyDirectCall(mut self, inst_id: u32, func_idx: u32): CallDispatch
    /// Resolves and type-checks an indirect call (`table[elem_idx]` against `type_idx`) in `inst_id`.
    ResolveIndirectCall(mut self, inst_id: u32, table_idx: u32, type_idx: u32, elem_idx: u32): WasmTrapError!CallDispatch
    /// Invokes an external (cross-instance or host JS/native) function `ref_id` at recursion depth `depth`.
    InvokeExternal(mut self, alloc: &Alloc, ref_id: u64, args: []WasmVal, results: mut []WasmVal, depth: u32): ?WasmTrap

    /// Polls for agent interruption/termination (`BI3`); returns true iff execution should terminate immediately.
    PollInterrupt(mut self): bool
}
