// Why: interpreter, baseline JIT, and optimizing JIT need a single source of truth for Atomics
// operations, x86-64 lowering shapes, and SharedStruct/SharedArray overloads.
//
// What: Layer, AtomicsOp, AtomicsOpCount, AtomicsX64Form, SharedStructAtomicKind,
// SharedArrayAtomicKind, AtomicsIntrinsicBase, AtomicsSpec, AtomicsSpecs, and helper functions
// (AtomicsSpecOf, LookupAtomicsSpec, PackAtomicImm, UnpackAtomicImm, RecordAtomicsSem).
//
// How: tabulates all 14 Atomics operations with widths, RMW flags, and fallback names, and emits Sem
// definitions backed by runtime fallbacks.

import oct_object.elements
import spectrum.defs
import spectrum.ops
import spectrum.sem

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + defs.Layer() + ops.Layer() + elements.Layer()
}

/// Canonical `Atomics` operations (ECMA-262 25.4 + `Atomics.pause` + SharedStruct overloads).
export enum AtomicsOp: u8 {
    /// `Atomics.load(typedArray, index)` / `Atomics.load(sharedStruct, field)`
    Load = 0
    /// `Atomics.store(typedArray, index, value)` / `Atomics.store(sharedStruct, field, value)`
    Store = 1
    /// `Atomics.exchange(typedArray, index, value)` / `Atomics.exchange(sharedStruct, field, value)`
    Exchange = 2
    /// `Atomics.compareExchange(typedArray, index, expected, replacement)` / shared-struct overload
    CompareExchange = 3
    /// `Atomics.add(typedArray, index, value)`
    Add = 4
    /// `Atomics.sub(typedArray, index, value)`
    Sub = 5
    /// `Atomics.and(typedArray, index, value)`
    And = 6
    /// `Atomics.or(typedArray, index, value)`
    Or = 7
    /// `Atomics.xor(typedArray, index, value)`
    Xor = 8
    /// `Atomics.isLockFree(size)`
    IsLockFree = 9
    /// `Atomics.pause(iterationCount?)`
    Pause = 10
    /// `Atomics.wait(typedArray, index, value, timeout?)`
    Wait = 11
    /// `Atomics.notify(typedArray, index, count?)`
    Notify = 12
    /// `Atomics.waitAsync(typedArray, index, value, timeout?)`
    WaitAsync = 13
}

/// Total number of `AtomicsOp` variants.
export const AtomicsOpCount: int = 14

/// x86-64 lowering instruction shape for atomic operations.
export enum AtomicsX64Form: u8 {
    /// Seq-cst load: aligned `mov` of exact element width (`1/2/4/8`).
    Mov
    /// Seq-cst store or exchange: aligned `xchg` of exact element width (`1/2/4/8`).
    Xchg
    /// Seq-cst CAS: aligned `lock cmpxchg` of exact element width (`1/2/4/8`).
    LockCmpxchg
    /// Seq-cst add/sub: aligned `lock xadd` (`neg` + `lock xadd` for `sub`) of exact width (`1/2/4/8`).
    LockXadd
    /// Seq-cst bitwise RMW: `lock and`/`or`/`xor` when result is unused, else `lock cmpxchg` loop of exact width.
    LockBitwiseOrCasLoop
    /// Runtime / non-inline builtin helper (`isLockFree`, `pause`, `wait`, `notify`, `waitAsync`).
    RuntimeHelper
}

/// Sentinel kind code encoded into `helios_ir.Op.Atomic` `imm[7:0]` for shared-struct field overloads.
export const SharedStructAtomicKind: u8 = 0x30

/// Sentinel kind code encoded into `helios_ir.Op.Atomic` `imm[7:0]` for `SharedArray` indexed accesses.
export const SharedArrayAtomicKind: u8 = 0x31

/// Base `CallIntrinsic` operand ID for `Atomics.<op>` fast-path intrinsics (`AtomicsIntrinsicBase + u32(op)`, `O12A`).
export const AtomicsIntrinsicBase: u32 = 0x1000

/// Encodes `op` into its canonical `CallIntrinsic` operand ID.
export AtomicsIntrinsicId(op: AtomicsOp): u32 {
    return AtomicsIntrinsicBase +% u32(u8(op))
}

/// Decodes a `CallIntrinsic` operand ID into an `AtomicsOp`, or `none` if outside the `Atomics` intrinsic range.
export AtomicsOpFromIntrinsic(intr_id: u32): ?AtomicsOp {
    if intr_id < AtomicsIntrinsicBase {
        return none
    }
    raw := intr_id -% AtomicsIntrinsicBase
    if raw >= u32(AtomicsOpCount) {
        return none
    }
    return some(Cast[AtomicsOp](Trunc[u8](raw)))
}

/// Returns true iff `imm` is a packed `SharedStruct` atomic immediate (`kind == SharedStructAtomicKind`).
export IsSharedStructAtomicImm(imm: u64): bool {
    dec := UnpackAtomicImm(imm) else { return false }
    return dec.kind == SharedStructAtomicKind
}

/// Returns true iff `imm` is a packed `SharedArray` atomic immediate (`kind == SharedArrayAtomicKind`).
export IsSharedArrayAtomicImm(imm: u64): bool {
    dec := UnpackAtomicImm(imm) else { return false }
    return dec.kind == SharedArrayAtomicKind
}

/// Returns true iff `op` writes a JS value word into a `SharedStruct`/`SharedArray` slot (requiring shared-value validation).
export AtomicsOpWritesSharedStruct(op: AtomicsOp): bool {
    return op == AtomicsOp.Store || op == AtomicsOp.Exchange || op == AtomicsOp.CompareExchange
}

/// Static Spectrum specification row for one `Atomics` operation.
export struct AtomicsSpec {
    /// Operation tag (`0..13`).
    export op: AtomicsOp
    /// JavaScript property name on `%Atomics%`.
    export name: str
    /// Minimum JavaScript argument count (ECMA-262 25.4 `.length`).
    export js_length: u8
    /// Number of IR inputs for `helios_ir.Op.Atomic` (`base, idx[, expected][, value]`), or `0` for runtime-only ops.
    export ir_inputs: u8
    /// Required x86-64 lowering shape.
    export x64_form: AtomicsX64Form
    /// True for inline TypedArray seq-cst memory ops (`load`, `store`, `exchange`, `compareExchange`, `add`, `sub`, `and`, `or`, `xor`).
    export is_typed_array_inline: bool
    /// True when the operation is a read-modify-write.
    export is_rmw: bool
    /// True when overloaded on `SharedStruct` fields (`load`, `store`, `exchange`, `compareExchange`).
    export supports_shared_struct: bool
    /// Generic fallback handler name.
    export fallback_name: str
}

/// Canonical table of all 14 `Atomics` operations in tag order.
export const AtomicsSpecs: [AtomicsOpCount]AtomicsSpec = [
    AtomicsSpec(op: AtomicsOp.Load, name: "load", js_length: 2, ir_inputs: 2, x64_form: AtomicsX64Form.Mov, is_typed_array_inline: true, is_rmw: false, supports_shared_struct: true, fallback_name: "GenericCallIntrinsic"),
    AtomicsSpec(op: AtomicsOp.Store, name: "store", js_length: 3, ir_inputs: 3, x64_form: AtomicsX64Form.Xchg, is_typed_array_inline: true, is_rmw: false, supports_shared_struct: true, fallback_name: "GenericCallIntrinsic"),
    AtomicsSpec(op: AtomicsOp.Exchange, name: "exchange", js_length: 3, ir_inputs: 3, x64_form: AtomicsX64Form.Xchg, is_typed_array_inline: true, is_rmw: true, supports_shared_struct: true, fallback_name: "GenericCallIntrinsic"),
    AtomicsSpec(op: AtomicsOp.CompareExchange, name: "compareExchange", js_length: 4, ir_inputs: 4, x64_form: AtomicsX64Form.LockCmpxchg, is_typed_array_inline: true, is_rmw: true, supports_shared_struct: true, fallback_name: "GenericCallIntrinsic"),
    AtomicsSpec(op: AtomicsOp.Add, name: "add", js_length: 3, ir_inputs: 3, x64_form: AtomicsX64Form.LockXadd, is_typed_array_inline: true, is_rmw: true, supports_shared_struct: false, fallback_name: "GenericCallIntrinsic"),
    AtomicsSpec(op: AtomicsOp.Sub, name: "sub", js_length: 3, ir_inputs: 3, x64_form: AtomicsX64Form.LockXadd, is_typed_array_inline: true, is_rmw: true, supports_shared_struct: false, fallback_name: "GenericCallIntrinsic"),
    AtomicsSpec(op: AtomicsOp.And, name: "and", js_length: 3, ir_inputs: 3, x64_form: AtomicsX64Form.LockBitwiseOrCasLoop, is_typed_array_inline: true, is_rmw: true, supports_shared_struct: false, fallback_name: "GenericCallIntrinsic"),
    AtomicsSpec(op: AtomicsOp.Or, name: "or", js_length: 3, ir_inputs: 3, x64_form: AtomicsX64Form.LockBitwiseOrCasLoop, is_typed_array_inline: true, is_rmw: true, supports_shared_struct: false, fallback_name: "GenericCallIntrinsic"),
    AtomicsSpec(op: AtomicsOp.Xor, name: "xor", js_length: 3, ir_inputs: 3, x64_form: AtomicsX64Form.LockBitwiseOrCasLoop, is_typed_array_inline: true, is_rmw: true, supports_shared_struct: false, fallback_name: "GenericCallIntrinsic"),
    AtomicsSpec(op: AtomicsOp.IsLockFree, name: "isLockFree", js_length: 1, ir_inputs: 0, x64_form: AtomicsX64Form.RuntimeHelper, is_typed_array_inline: false, is_rmw: false, supports_shared_struct: false, fallback_name: "GenericCallIntrinsic"),
    AtomicsSpec(op: AtomicsOp.Pause, name: "pause", js_length: 0, ir_inputs: 0, x64_form: AtomicsX64Form.RuntimeHelper, is_typed_array_inline: false, is_rmw: false, supports_shared_struct: false, fallback_name: "GenericCallIntrinsic"),
    AtomicsSpec(op: AtomicsOp.Wait, name: "wait", js_length: 4, ir_inputs: 0, x64_form: AtomicsX64Form.RuntimeHelper, is_typed_array_inline: false, is_rmw: false, supports_shared_struct: false, fallback_name: "GenericCallIntrinsic"),
    AtomicsSpec(op: AtomicsOp.Notify, name: "notify", js_length: 3, ir_inputs: 0, x64_form: AtomicsX64Form.RuntimeHelper, is_typed_array_inline: false, is_rmw: false, supports_shared_struct: false, fallback_name: "GenericCallIntrinsic"),
    AtomicsSpec(op: AtomicsOp.WaitAsync, name: "waitAsync", js_length: 4, ir_inputs: 0, x64_form: AtomicsX64Form.RuntimeHelper, is_typed_array_inline: false, is_rmw: false, supports_shared_struct: false, fallback_name: "GenericCallIntrinsic"),
]

/// Returns the canonical `AtomicsSpec` for `op`.
export AtomicsSpecOf(op: AtomicsOp): AtomicsSpec {
    return AtomicsSpecs[Cast[int](u8(op))]
}

/// Looks up an `AtomicsSpec` by JS property name (`"load"`, `"store"`, ...), or `none`.
export LookupAtomicsSpec(name: str): ?AtomicsSpec {
    for row in AtomicsSpecs {
        if row.name == name {
            return some(row)
        }
    }
    return none
}

/// Returns the byte width (`1`, `2`, `4`, or `8`) for TypedArray elements kind `kind` when valid for `Atomics`
/// (ECMA-262 25.4.3.1: `Int8`, `Uint8`, `Int16`, `Uint16`, `Int32`, `Uint32`, `BigInt64`, `BigUint64`), or `none`
/// for `Uint8Clamped` / `Float*` / non-typed kinds.
export AtomicsTypedWidth(kind: u8): ?u8 {
    return match kind {
        elements.KindTypedInt8 | elements.KindTypedUint8 { some(1) }
        elements.KindTypedInt16 | elements.KindTypedUint16 { some(2) }
        elements.KindTypedInt32 | elements.KindTypedUint32 { some(4) }
        elements.KindTypedBigInt64 | elements.KindTypedBigUint64 { some(8) }
        _ { none }
    }
}

/// Returns the byte width (`1`, `2`, `4`, or `8`) for any TypedArray unordered access (`Float16` unsupported, returns `2`
/// only when explicitly handled; here returns `none` for `Float16`), or `none` otherwise.
export TypedArrayAccessWidth(kind: u8): ?u8 {
    return match kind {
        elements.KindTypedInt8 | elements.KindTypedUint8 | elements.KindTypedUint8Clamped { some(1) }
        elements.KindTypedInt16 | elements.KindTypedUint16 { some(2) }
        elements.KindTypedInt32 | elements.KindTypedUint32 | elements.KindTypedFloat32 { some(4) }
        elements.KindTypedFloat64 | elements.KindTypedBigInt64 | elements.KindTypedBigUint64 { some(8) }
        _ { none }
    }
}

/// Returns `true` when `kind` is a signed integer TypedArray (`Int8`, `Int16`, `Int32`, `BigInt64`).
export IsSignedTypedKind(kind: u8): bool {
    return kind == elements.KindTypedInt8 ||
        kind == elements.KindTypedInt16 ||
        kind == elements.KindTypedInt32 ||
        kind == elements.KindTypedBigInt64
}

/// Returns `true` when `kind` is a 64-bit BigInt TypedArray (`BigInt64` or `BigUint64`).
export IsBigIntTypedKind(kind: u8): bool {
    return kind == elements.KindTypedBigInt64 || kind == elements.KindTypedBigUint64
}

/// Packs `(op, kind, result_unused)` into the `u64` immediate of `helios_ir.Op.Atomic`.
export PackAtomicImm(op: AtomicsOp, kind: u8, result_unused: bool): u64 {
    unused_bit: u64 = if result_unused { u64(1) << 16 } else { 0 }
    return u64(kind) | (u64(u8(op)) << 8) | unused_bit
}

/// Decodes `helios_ir.Op.Atomic`'s `u64` immediate into `(op, kind, result_unused)`, or `none` if out of range.
export UnpackAtomicImm(imm: u64): ?(op: AtomicsOp, kind: u8, result_unused: bool) {
    op_raw := (imm >> 8) & 0xFF
    if op_raw >= u64(AtomicsOpCount) {
        return none
    }
    if (imm & ~u64(0x1_FFFF)) != 0 {
        return none
    }
    return some((
        op: Cast[AtomicsOp](Trunc[u8](op_raw)),
        kind: Trunc[u8](imm & 0xFF),
        result_unused: (imm & (u64(1) << 16)) != 0,
    ))
}

/// Records a Spectrum `Sem` specification for `Atomics.<op>` using `CallIntrinsic`'s Lumen operand layout
/// (`d, a, b, argc`: destination register `0`, intrinsic id `1`, base register `2`, argument count `3`).
/// Glint's fast emitters lower from these specifications with an unconditional runtime fallback.
export RecordAtomicsSem(s: mut sem.Sem, op: AtomicsOp) {
    spec := AtomicsSpecOf(op)
    s.Begin(Cast[int](ops.OpCode(ops.Op.CallIntrinsic)))
    _ = s.Operand(0)
    _ = s.Operand(1)
    arg_ta := s.Operand(2)
    _ = s.Operand(3)
    if spec.op == AtomicsOp.IsLockFree {
        c_i32 := s.Case("atomics-islockfree-int32", sem.FbInt32)
        n := s.GuardInt32(c_i32, arg_ta)
        // Only widths 1, 2, 4, 8 are lock-free on x86-64. Check n == 4 || n == 8 || n == 2 || n == 1.
        _ = n
        s.Otherwise(spec.fallback_name)
        return
    }
    if spec.is_typed_array_inline {
        c_ta := s.Case(spec.name, sem.FbPoly)
        _ = s.GuardObject(c_ta, arg_ta)
        // Return the guarded receiver placeholder in the case's typed skeleton; concrete lowering lowers `Op.Atomic`.
        s.Return(c_ta, arg_ta)
    }
    s.Otherwise(spec.fallback_name)
}
