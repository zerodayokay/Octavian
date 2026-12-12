import builtins.bigint
import builtins.buffer
import builtins.object
import oct_base.bits
import oct_heap.cage
import oct_heap.shared_mem
import oct_heap.word
import oct_object.exotic
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_object.value
import obj_bigint = oct_object.bigint
import runtime
import std.math

// TypedArray element conversions, backing-store read/write, BigInt equality/comparison, BI3 polling,
// and symbol/constructor helpers (ECMA-262 7.1.11, 10.4.5.17, 10.4.5.18, 23.2.4).

/// Converts `len` (`u64`) to a JS Number word (`Int32` when in `[0, 2^31 - 1]`, else `Double`).
export LenWord(n: u64): word.Value {
    return value.FromNumber(Cast[f64](n))
}

/// BI3 poll every 4,096 iterations: returns `word.Term` when termination is pending, else `word.Undefined`.
export Poll(env: mut runtime.Env, i: u64): word.Value {
    if (i & PollMask) != PollMask {
        return word.Undefined
    }
    if runtime.TermPending(&*env) {
        return word.Term
    }
    return word.Undefined
}

/// Clamps relative index `rel` against `len` (`0`..`len`).
export RelativeIndex(rel: f64, len: u64): u64 {
    if rel != rel {
        return 0
    }
    if rel < 0.0 {
        r := Cast[f64](len) + rel
        return if r <= 0.0 { 0 } else { Cast[u64](r) }
    }
    f_len := Cast[f64](len)
    return if rel >= f_len { len } else { Cast[u64](rel) }
}

/// Converts `arg` via `ToIntegerOrInfinity` (`dflt` when `undefined`) and clamps to `[0, len]`.
export RelativeArg(env: mut runtime.Env, arg: word.Value, len: u64, dflt: u64): ?u64 {
    if word.IsUndefined(arg) {
        return some(dflt)
    }
    rel := runtime.ToIntegerOrInfinity(env, arg) else {
        return none
    }
    return some(RelativeIndex(rel, len))
}

/// Resolves argument `arg_idx` relative to `len` (`fallback` when undefined).
export RelativeArgAt(env: mut runtime.Env, fp: u64, arg_idx: u32, len: u64, fallback: u64): ?u64 {
    return RelativeArg(env, runtime.Arg(&*env, fp, arg_idx), len, fallback)
}

// ECMA-262 7.2.3 IsCallable (sec-iscallable)
/// True when `v` is an object with `[[Call]]`.
export IsCallable(env: &runtime.Env, v: word.Value): bool {
    if !word.IsObject(v) {
        return false
    }
    sid := env.s.bt.CellLoadShapeId(env.s.c, word.RefIndex(v), cage.ObjectHeaderBytes)
    return (env.ss.GetShape(sid).flags & shape.ShapeFlagCallable) != 0
}

// ECMA-262 7.2.4 IsConstructor (sec-isconstructor)
/// True when `v` is an object with `[[Construct]]`.
export IsConstructor(env: &runtime.Env, v: word.Value): bool {
    if !word.IsObject(v) {
        return false
    }
    sid := env.s.bt.CellLoadShapeId(env.s.c, word.RefIndex(v), cage.ObjectHeaderBytes)
    return (env.ss.GetShape(sid).flags & shape.ShapeFlagConstructor) != 0
}

/// Interns `name` into `env.atoms`, returning `none` with an internal error pending on OOM.
export Atom(env: mut runtime.Env, name: str): ?u32 {
    atom := env.s.InternBytes(env.atoms, name.AsBytes()) else {
        _ = runtime.InternalIn(env)
        return none
    }
    return some(atom)
}

// ECMA-262 7.1.14 ToUint8Clamp (sec-touint8clamp)
/// Converts JS Number `n` to clamped unsigned 8-bit integer.
export ToUint8Clamp(n: f64): u8 {
    // 2. If number is NaN, return +0. 3. If number <= 0, return +0. 4. If number >= 255, return 255.
    if math.IsNan(n) || n <= 0.0 {
        return 0
    }
    if n >= 255.0 {
        return 255
    }
    // 5-9. Round half to even.
    f := math.Floor(n)
    b := Cast[u8](f)
    if f + 0.5 < n {
        return b +% 1
    }
    if n < f + 0.5 {
        return b
    }
    if (b & 1) != 0 {
        return b +% 1
    }
    return b
}

/// Backing store handle for an unshared `ArrayBuffer` (Heap, DataCage DataStore, or ExternalMem) or `SharedArrayBuffer`.
export struct StoreRef {
    export is_shared: bool
    export store_idx: u32
    export store_size: u64
    export shared_off: u64
    export backing_kind: u8
    export data_len: u64
    export wasm_mem_id: u32
}

const StoreKindHeap: u8 = 0
const StoreKindShared: u8 = 1
const StoreKindDataStore: u8 = 2
const StoreKindExternalMem: u8 = 3
const StoreKindHostExt: u8 = 4

StoreExtRead(env: &runtime.Env, sr: &StoreRef, pos: u64, dst: mut []u8): bool {
    if sr.backing_kind == StoreKindHostExt {
        return env.HostExtRead(sr.wasm_mem_id, pos, dst)
    }
    hooks := env.WasmHooks() else {
        return false
    }
    return hooks.MemRead(sr.wasm_mem_id, pos, dst)
}

StoreExtWrite(env: &runtime.Env, sr: &StoreRef, pos: u64, src: []u8): bool {
    if sr.backing_kind == StoreKindHostExt {
        return env.HostExtWrite(sr.wasm_mem_id, pos, src)
    }
    hooks := env.WasmHooks() else {
        return false
    }
    return hooks.MemWrite(sr.wasm_mem_id, pos, src)
}

/// Opens a `StoreRef` for buffer cell `buf_idx` (ArrayBuffer or SharedArrayBuffer), or `none` if empty/unbacked.
export OpenStoreRef(env: &runtime.Env, buf_idx: u32): ?StoreRef {
    if buffer.IsSharedArrayBufferCell(env, buf_idx) {
        sv := buffer.SharedBufferView(env, buf_idx)
        return some(StoreRef(
            is_shared: true,
            store_idx: 0,
            store_size: 0,
            shared_off: sv.offset,
            backing_kind: StoreKindShared,
            data_len: sv.byte_len,
            wasm_mem_id: 0,
        ))
    }
    ext := buffer.ReadBufferExt(env, buf_idx)
    if (ext & buffer.FlagBufferDataStore) != 0 {
        sv := env.realm.SharedStoreView(buffer.BufferDataStoreIdx(env, buf_idx))
        return some(StoreRef(
            is_shared: false,
            store_idx: 0,
            store_size: 0,
            shared_off: sv.offset,
            backing_kind: StoreKindDataStore,
            data_len: sv.byte_len,
            wasm_mem_id: 0,
        ))
    }
    if (ext & buffer.FlagBufferExternalMem) != 0 {
        kind := if (ext & buffer.FlagBufferHostExt) != 0 { StoreKindHostExt } else { StoreKindExternalMem }
        return some(StoreRef(
            is_shared: false,
            store_idx: 0,
            store_size: 0,
            shared_off: 0,
            backing_kind: kind,
            data_len: buffer.ArrayBufferByteLength(env, buf_idx),
            wasm_mem_id: buffer.BufferExternalMemId(env, buf_idx),
        ))
    }
    store_idx := buffer.BufferStoreIdx(env, buf_idx)
    if store_idx == 0 {
        return none
    }
    return some(StoreRef(
        is_shared: false,
        store_idx: store_idx,
        store_size: buffer.BufferStoreSize(env, store_idx),
        shared_off: 0,
        backing_kind: StoreKindHeap,
        data_len: 0,
        wasm_mem_id: 0,
    ))
}

/// Reads a byte at offset `pos` from `sr` (routing Shared, DataStore, ExternalMem, and Heap cleanly).
export StoreReadByte(env: &runtime.Env, sr: &StoreRef, pos: u64): u8 {
    if sr.backing_kind == StoreKindShared {
        return buffer.ReadSharedByte(env, sr.shared_off, pos)
    }
    if sr.backing_kind == StoreKindDataStore {
        if pos >= sr.data_len {
            return 0
        }
        return env.s.c.DataLoad8(sr.shared_off +% pos)
    }
    if sr.backing_kind == StoreKindExternalMem || sr.backing_kind == StoreKindHostExt {
        var b: [1]u8 = [0]
        if !StoreExtRead(env, sr, pos, mut b) {
            return 0
        }
        return b[0]
    }
    return buffer.ReadByte(env, sr.store_idx, sr.store_size, pos)
}

/// Writes a byte at offset `pos` to `sr` (routing Shared, DataStore, ExternalMem, and Heap cleanly).
export StoreWriteByte(env: &runtime.Env, sr: &StoreRef, pos: u64, b: u8): bool {
    if sr.backing_kind == StoreKindShared {
        buffer.WriteSharedByte(env, sr.shared_off, pos, b)
        return true
    }
    if sr.backing_kind == StoreKindDataStore {
        if pos >= sr.data_len {
            return false
        }
        env.s.c.DataStore8(sr.shared_off +% pos, b)
        return true
    }
    if sr.backing_kind == StoreKindExternalMem || sr.backing_kind == StoreKindHostExt {
        src: [1]u8 = [b]
        return StoreExtWrite(env, sr, pos, &src)
    }
    return buffer.WriteByte(env, sr.store_idx, sr.store_size, pos, b)
}

/// Reads a little-endian `u16` at offset `pos` from `sr`.
export StoreReadU16(env: &runtime.Env, sr: &StoreRef, pos: u64): u16 {
    if sr.backing_kind == StoreKindShared {
        return buffer.ReadSharedU16(env, sr.shared_off, pos, true)
    }
    if sr.backing_kind == StoreKindDataStore {
        if pos > sr.data_len || 2 > (sr.data_len -% pos) {
            return 0
        }
        return env.s.c.DataLoad16(sr.shared_off +% pos)
    }
    if sr.backing_kind == StoreKindExternalMem || sr.backing_kind == StoreKindHostExt {
        var b: [2]u8 = [0; 2]
        if !StoreExtRead(env, sr, pos, mut b) {
            return 0
        }
        return u16(b[0]) | (u16(b[1]) << 8)
    }
    return buffer.ReadU16(env, sr.store_idx, sr.store_size, pos, true)
}

/// Writes a little-endian `u16` at offset `pos` to `sr`.
export StoreWriteU16(env: &runtime.Env, sr: &StoreRef, pos: u64, v: u16): bool {
    if sr.backing_kind == StoreKindShared {
        buffer.WriteSharedU16(env, sr.shared_off, pos, v, true)
        return true
    }
    if sr.backing_kind == StoreKindDataStore {
        if pos > sr.data_len || 2 > (sr.data_len -% pos) {
            return false
        }
        env.s.c.DataStore16(sr.shared_off +% pos, v)
        return true
    }
    if sr.backing_kind == StoreKindExternalMem || sr.backing_kind == StoreKindHostExt {
        src: [2]u8 = [Trunc[u8](v & 0xFF), Trunc[u8]((v >> 8) & 0xFF)]
        return StoreExtWrite(env, sr, pos, &src)
    }
    return buffer.WriteU16(env, sr.store_idx, sr.store_size, pos, v, true)
}

/// Reads a little-endian `u32` at offset `pos` from `sr`.
export StoreReadU32(env: &runtime.Env, sr: &StoreRef, pos: u64): u32 {
    if sr.backing_kind == StoreKindShared {
        return buffer.ReadSharedU32(env, sr.shared_off, pos, true)
    }
    if sr.backing_kind == StoreKindDataStore {
        if pos > sr.data_len || 4 > (sr.data_len -% pos) {
            return 0
        }
        return env.s.c.DataLoad32(sr.shared_off +% pos)
    }
    if sr.backing_kind == StoreKindExternalMem || sr.backing_kind == StoreKindHostExt {
        var b: [4]u8 = [0; 4]
        if !StoreExtRead(env, sr, pos, mut b) {
            return 0
        }
        return u32(b[0]) | (u32(b[1]) << 8) | (u32(b[2]) << 16) | (u32(b[3]) << 24)
    }
    return buffer.ReadU32(env, sr.store_idx, sr.store_size, pos, true)
}

/// Writes a little-endian `u32` at offset `pos` to `sr`.
export StoreWriteU32(env: &runtime.Env, sr: &StoreRef, pos: u64, v: u32): bool {
    if sr.backing_kind == StoreKindShared {
        buffer.WriteSharedU32(env, sr.shared_off, pos, v, true)
        return true
    }
    if sr.backing_kind == StoreKindDataStore {
        if pos > sr.data_len || 4 > (sr.data_len -% pos) {
            return false
        }
        env.s.c.DataStore32(sr.shared_off +% pos, v)
        return true
    }
    if sr.backing_kind == StoreKindExternalMem || sr.backing_kind == StoreKindHostExt {
        src: [4]u8 = [
            Trunc[u8](v & 0xFF),
            Trunc[u8]((v >> 8) & 0xFF),
            Trunc[u8]((v >> 16) & 0xFF),
            Trunc[u8]((v >> 24) & 0xFF),
        ]
        return StoreExtWrite(env, sr, pos, &src)
    }
    return buffer.WriteU32(env, sr.store_idx, sr.store_size, pos, v, true)
}

/// Reads a little-endian `u64` at offset `pos` from `sr`.
export StoreReadU64(env: &runtime.Env, sr: &StoreRef, pos: u64): u64 {
    if sr.backing_kind == StoreKindShared {
        return buffer.ReadSharedU64(env, sr.shared_off, pos, true)
    }
    if sr.backing_kind == StoreKindDataStore {
        if pos > sr.data_len || 8 > (sr.data_len -% pos) {
            return 0
        }
        return env.s.c.DataLoad64(sr.shared_off +% pos)
    }
    if sr.backing_kind == StoreKindExternalMem || sr.backing_kind == StoreKindHostExt {
        var b: [8]u8 = [0; 8]
        if !StoreExtRead(env, sr, pos, mut b) {
            return 0
        }
        var out: u64 = 0
        for k in 0..8 {
            out = out | (u64(b[k]) << (Cast[u64](k) << 3))
        }
        return out
    }
    return buffer.ReadU64(env, sr.store_idx, sr.store_size, pos, true)
}

/// Writes a little-endian `u64` at offset `pos` to `sr`.
export StoreWriteU64(env: &runtime.Env, sr: &StoreRef, pos: u64, v: u64): bool {
    if sr.backing_kind == StoreKindShared {
        buffer.WriteSharedU64(env, sr.shared_off, pos, v, true)
        return true
    }
    if sr.backing_kind == StoreKindDataStore {
        if pos > sr.data_len || 8 > (sr.data_len -% pos) {
            return false
        }
        env.s.c.DataStore64(sr.shared_off +% pos, v)
        return true
    }
    if sr.backing_kind == StoreKindExternalMem || sr.backing_kind == StoreKindHostExt {
        var src: [8]u8 = [0; 8]
        for k in 0..8 {
            src[k] = Trunc[u8]((v >> (Cast[u64](k) << 3)) & 0xFF)
        }
        return StoreExtWrite(env, sr, pos, &src)
    }
    return buffer.WriteU64(env, sr.store_idx, sr.store_size, pos, v, true)
}

/// Reads a numeric (`!is_bigint`) TypedArray element at `pos` as `f64` without allocating or collecting.
export ReadNumberElementFromStore(
    env: &runtime.Env,
    sr: &StoreRef,
    pos: u64,
    kind: TypedArrayKind,
): f64 {
    return match kind {
        TypedArrayKind.Int8 { f64(Trunc[i8](StoreReadByte(env, sr, pos))) }
        TypedArrayKind.Uint8 | TypedArrayKind.Uint8Clamped { f64(StoreReadByte(env, sr, pos)) }
        TypedArrayKind.Int16 { f64(Trunc[i16](StoreReadU16(env, sr, pos))) }
        TypedArrayKind.Uint16 { f64(StoreReadU16(env, sr, pos)) }
        TypedArrayKind.Int32 { f64(bits.U32AsI32(StoreReadU32(env, sr, pos))) }
        TypedArrayKind.Uint32 { f64(StoreReadU32(env, sr, pos)) }
        TypedArrayKind.Float16 { buffer.Float16ToF64(StoreReadU16(env, sr, pos)) }
        TypedArrayKind.Float32 { f64(f32.FromBits(StoreReadU32(env, sr, pos))) }
        TypedArrayKind.Float64 { f64.FromBits(StoreReadU64(env, sr, pos)) }
        TypedArrayKind.BigInt64 | TypedArrayKind.BigUint64 { 0.0 }
    }
}

/// Reads one TypedArray element of `kind` at byte offset `pos` from `sr` (host little-endian).
/// Note: allocates a BigInt cell for `BigInt64` / `BigUint64`.
export ReadTypedElementFromStore(
    env: mut runtime.Env,
    sr: &StoreRef,
    pos: u64,
    kind: TypedArrayKind,
): word.Value {
    return match kind {
        TypedArrayKind.Int8 {
            b := StoreReadByte(&*env, sr, pos)
            word.BoxInt32(i32(Trunc[i8](b)))
        }
        TypedArrayKind.Uint8 | TypedArrayKind.Uint8Clamped {
            b := StoreReadByte(&*env, sr, pos)
            word.BoxInt32(i32(b))
        }
        TypedArrayKind.Int16 {
            u := StoreReadU16(&*env, sr, pos)
            word.BoxInt32(i32(Trunc[i16](u)))
        }
        TypedArrayKind.Uint16 {
            u := StoreReadU16(&*env, sr, pos)
            word.BoxInt32(i32(u))
        }
        TypedArrayKind.Int32 {
            u := StoreReadU32(&*env, sr, pos)
            word.BoxInt32(bits.U32AsI32(u))
        }
        TypedArrayKind.Uint32 {
            u := StoreReadU32(&*env, sr, pos)
            value.FromNumber(f64(u))
        }
        TypedArrayKind.Float16 {
            u := StoreReadU16(&*env, sr, pos)
            word.Box(buffer.Float16ToF64(u))
        }
        TypedArrayKind.Float32 {
            u := StoreReadU32(&*env, sr, pos)
            word.Box(f64(f32.FromBits(u)))
        }
        TypedArrayKind.Float64 {
            u := StoreReadU64(&*env, sr, pos)
            word.Box(f64.FromBits(u))
        }
        TypedArrayKind.BigInt64 {
            u := StoreReadU64(&*env, sr, pos)
            bigint.FromInt64(env, Trunc[i64](u))
        }
        TypedArrayKind.BigUint64 {
            u := StoreReadU64(&*env, sr, pos)
            bigint.FromUint64(env, u)
        }
    }
}

/// Writes one converted TypedArray element `(num_val, bi_bits)` of `kind` at byte offset `pos` in `sr`.
export WriteTypedElementToStore(
    env: &runtime.Env,
    sr: &StoreRef,
    pos: u64,
    kind: TypedArrayKind,
    num_val: f64,
    bi_bits: u64,
): bool {
    return match kind {
        TypedArrayKind.Int8 {
            StoreWriteByte(env, sr, pos, Trunc[u8](object.Int32Of(num_val)))
        }
        TypedArrayKind.Uint8 {
            StoreWriteByte(env, sr, pos, Trunc[u8](object.Uint32Of(num_val)))
        }
        TypedArrayKind.Uint8Clamped {
            StoreWriteByte(env, sr, pos, ToUint8Clamp(num_val))
        }
        TypedArrayKind.Int16 {
            StoreWriteU16(env, sr, pos, Trunc[u16](object.Int32Of(num_val)))
        }
        TypedArrayKind.Uint16 {
            StoreWriteU16(env, sr, pos, Trunc[u16](object.Uint32Of(num_val)))
        }
        TypedArrayKind.Int32 {
            StoreWriteU32(env, sr, pos, bits.I32Bits(object.Int32Of(num_val)))
        }
        TypedArrayKind.Uint32 {
            StoreWriteU32(env, sr, pos, object.Uint32Of(num_val))
        }
        TypedArrayKind.Float16 {
            StoreWriteU16(env, sr, pos, buffer.F64ToFloat16(num_val))
        }
        TypedArrayKind.Float32 {
            StoreWriteU32(env, sr, pos, buffer.F64ToF32Bits(num_val))
        }
        TypedArrayKind.Float64 {
            StoreWriteU64(env, sr, pos, num_val.Bits())
        }
        TypedArrayKind.BigInt64 | TypedArrayKind.BigUint64 {
            StoreWriteU64(env, sr, pos, bi_bits)
        }
    }
}

/// Fills `[start_idx, end_idx)` of a SharedArrayBuffer-backed TypedArray using `oct_heap.shared_mem.Fill*`
/// in 4,096-element chunks with BI3 `TermPending` polling (`04-agents.md` 14.5).
export SharedFillElements(
    env: &runtime.Env,
    buf_idx: u32,
    byte_offset: u64,
    start_idx: u64,
    end_idx: u64,
    kind: TypedArrayKind,
    num_val: f64,
    bi_bits: u64,
): word.Value {
    if start_idx >= end_idx {
        return word.True
    }
    spec := SpecOf(kind)
    count := end_idx -% start_idx
    sv := buffer.SharedBufferView(env, buf_idx)
    base := sv.offset +% byte_offset +% (start_idx << spec.elem_shift)
    var i: u64 = 0
    for i < count {
        if i != 0 && runtime.TermPending(env) {
            return word.Term
        }
        rem := count -% i
        step := if rem > 4096 { u64(4096) } else { rem }
        dst := base +% (i << spec.elem_shift)
        match kind {
            TypedArrayKind.Int8 {
                shared_mem.Fill8(env.s.c, dst, Trunc[u8](object.Int32Of(num_val)), step)
            }
            TypedArrayKind.Uint8 {
                shared_mem.Fill8(env.s.c, dst, Trunc[u8](object.Uint32Of(num_val)), step)
            }
            TypedArrayKind.Uint8Clamped {
                shared_mem.Fill8(env.s.c, dst, ToUint8Clamp(num_val), step)
            }
            TypedArrayKind.Int16 {
                shared_mem.Fill16(env.s.c, dst, Trunc[u16](object.Int32Of(num_val)), step)
            }
            TypedArrayKind.Uint16 {
                shared_mem.Fill16(env.s.c, dst, Trunc[u16](object.Uint32Of(num_val)), step)
            }
            TypedArrayKind.Float16 {
                shared_mem.Fill16(env.s.c, dst, buffer.F64ToFloat16(num_val), step)
            }
            TypedArrayKind.Int32 {
                shared_mem.Fill32(env.s.c, dst, bits.I32Bits(object.Int32Of(num_val)), step)
            }
            TypedArrayKind.Uint32 {
                shared_mem.Fill32(env.s.c, dst, object.Uint32Of(num_val), step)
            }
            TypedArrayKind.Float32 {
                shared_mem.Fill32(env.s.c, dst, buffer.F64ToF32Bits(num_val), step)
            }
            TypedArrayKind.Float64 {
                shared_mem.Fill64(env.s.c, dst, num_val.Bits(), step)
            }
            TypedArrayKind.BigInt64 | TypedArrayKind.BigUint64 {
                shared_mem.Fill64(env.s.c, dst, bi_bits, step)
            }
        }
        i = i +% step
    }
    return word.True
}

/// True when `a_buf` and `b_buf` reference the same underlying buffer, shared store, DataStore, or external Wasm memory.
export AreSameUnderlyingBuffer(env: &runtime.Env, a_buf: u32, b_buf: u32): bool {
    if a_buf == b_buf {
        return true
    }
    a_sh := buffer.IsSharedArrayBufferCell(env, a_buf)
    b_sh := buffer.IsSharedArrayBufferCell(env, b_buf)
    if a_sh && b_sh {
        return buffer.SharedBufferStoreIdx(env, a_buf).raw == buffer.SharedBufferStoreIdx(env, b_buf).raw
    }
    if !a_sh && !b_sh {
        if buffer.IsDataStoreBuffer(env, a_buf) && buffer.IsDataStoreBuffer(env, b_buf) {
            return buffer.BufferDataStoreIdx(env, a_buf).raw == buffer.BufferDataStoreIdx(env, b_buf).raw
        }
        if buffer.IsExternalMemBuffer(env, a_buf) && buffer.IsExternalMemBuffer(env, b_buf) {
            return buffer.IsHostExtBuffer(env, a_buf) == buffer.IsHostExtBuffer(env, b_buf) &&
                buffer.BufferExternalMemId(env, a_buf) == buffer.BufferExternalMemId(env, b_buf)
        }
    }
    return false
}

SharedCopyChunk(env: &runtime.Env, dst: u64, src: u64, step: u64, elem_shift: u64) {
    if elem_shift == 0 {
        shared_mem.Copy8(env.s.c, dst, src, step)
    } else if elem_shift == 1 {
        shared_mem.Copy16(env.s.c, dst, src, step)
    } else if elem_shift == 2 {
        shared_mem.Copy32(env.s.c, dst, src, step)
    } else {
        shared_mem.Copy64(env.s.c, dst, src, step)
    }
}

/// Copies `count` elements from SharedArrayBuffer `src_buf` to `dst_buf` using `oct_heap.shared_mem.Copy*`
/// at element width in 4,096-element chunks with overlap-preserving direction and BI3 polling (`04-agents.md` 14.5).
export SharedCopyBetweenBuffers(
    env: &runtime.Env,
    dst_buf: u32,
    dst_byte_off: u64,
    src_buf: u32,
    src_byte_off: u64,
    count: u64,
    elem_shift: u64,
): word.Value {
    if count == 0 {
        return word.True
    }
    dst_sv := buffer.SharedBufferView(env, dst_buf)
    src_sv := buffer.SharedBufferView(env, src_buf)
    dst_abs := dst_sv.offset +% dst_byte_off
    src_abs := src_sv.offset +% src_byte_off
    if dst_abs == src_abs {
        return word.True
    }
    byte_count := count << elem_shift
    if dst_abs > src_abs && (dst_abs -% src_abs) < byte_count {
        var rem := count
        for rem > 0 {
            if rem < count && runtime.TermPending(env) {
                return word.Term
            }
            step := if rem > 4096 { u64(4096) } else { rem }
            idx := rem -% step
            SharedCopyChunk(env, dst_abs +% (idx << elem_shift), src_abs +% (idx << elem_shift), step, elem_shift)
            rem = idx
        }
        return word.True
    }
    var i: u64 = 0
    for i < count {
        if i != 0 && runtime.TermPending(env) {
            return word.Term
        }
        rem := count -% i
        step := if rem > 4096 { u64(4096) } else { rem }
        SharedCopyChunk(env, dst_abs +% (i << elem_shift), src_abs +% (i << elem_shift), step, elem_shift)
        i = i +% step
    }
    return word.True
}

/// Copies `count` elements inside a SharedArrayBuffer using `oct_heap.shared_mem.Copy*` at element width
/// in 4,096-element chunks with overlap-preserving direction and BI3 `TermPending` polling (`04-agents.md` 14.5).
export SharedCopyByteOffsets(
    env: &runtime.Env,
    buf_idx: u32,
    dst_byte_off: u64,
    src_byte_off: u64,
    count: u64,
    elem_shift: u64,
): word.Value {
    return SharedCopyBetweenBuffers(env, buf_idx, dst_byte_off, buf_idx, src_byte_off, count, elem_shift)
}

/// Copies `elem_count` same-kind TypedArray elements between distinct buffers (or distinct shared slices),
/// routing any SharedArrayBuffer side exclusively through element-width `shared_mem` stubs (`04-agents.md` 14.3/14.5).
export CopyTypedElements(
    env: &runtime.Env,
    dst_buf: u32,
    dst_byte_off: u64,
    src_buf: u32,
    src_byte_off: u64,
    elem_count: u64,
    elem_shift: u64,
): word.Value {
    if elem_count == 0 {
        return word.True
    }
    dst_shared := buffer.IsSharedArrayBufferCell(env, dst_buf)
    src_shared := buffer.IsSharedArrayBufferCell(env, src_buf)
    if dst_shared && src_shared {
        return SharedCopyBetweenBuffers(env, dst_buf, dst_byte_off, src_buf, src_byte_off, elem_count, elem_shift)
    }
    if dst_shared || src_shared {
        src_sr := OpenStoreRef(env, src_buf) else {
            return word.Exc
        }
        dst_sr := OpenStoreRef(env, dst_buf) else {
            return word.Exc
        }
        var i: u64 = 0
        for i < elem_count {
            if (i & PollMask) == PollMask && runtime.TermPending(env) {
                return word.Term
            }
            off := i << elem_shift
            ok := if elem_shift == 0 {
                StoreWriteByte(env, &dst_sr, dst_byte_off +% off, StoreReadByte(env, &src_sr, src_byte_off +% off))
            } else if elem_shift == 1 {
                StoreWriteU16(env, &dst_sr, dst_byte_off +% off, StoreReadU16(env, &src_sr, src_byte_off +% off))
            } else if elem_shift == 2 {
                StoreWriteU32(env, &dst_sr, dst_byte_off +% off, StoreReadU32(env, &src_sr, src_byte_off +% off))
            } else {
                StoreWriteU64(env, &dst_sr, dst_byte_off +% off, StoreReadU64(env, &src_sr, src_byte_off +% off))
            }
            if !ok {
                return word.Exc
            }
            i = i +% 1
        }
        return word.True
    }
    return buffer.CopyBufferBytes(env, dst_buf, dst_byte_off, src_buf, src_byte_off, elem_count << elem_shift)
}

/// Converts JS value `arg_idx` of frame `fp` (`ToBigInt`/`ToNumber`) without holding a raw Value local.
export ConvertArgValue(env: mut runtime.Env, fp: u64, arg_idx: u32, kind: TypedArrayKind): ?(num: f64, bi: u64) {
    return ConvertElementValue(env, kind, runtime.Arg(&*env, fp, arg_idx))
}

/// Converts JS value `v` to the numeric payload (`ToBigInt` for BigInt64/BigUint64, `ToNumber` otherwise).
/// Returns `none` with an exception or termination pending.
export ConvertElementValue(env: mut runtime.Env, kind: TypedArrayKind, v: word.Value): ?(num: f64, bi: u64) {
    if SpecOf(kind).is_bigint {
        u := bigint.ToBigUint64(env, v) else {
            return none
        }
        return some((num: 0.0, bi: u))
    }
    n := object.ToNumber(env, v) else {
        return none
    }
    return some((num: n, bi: 0))
}

// ECMA-262 10.4.5.17 TypedArrayGetElement (sec-typedarraygetelement)
/// Reads element `index` of TypedArray witnessed by `w`, returning `word.Undefined` when detached/OOB or out of range.
export TypedArrayGetElement(env: mut runtime.Env, w: &TypedArrayWitness, index: u64): word.Value {
    // 1. If IsValidIntegerIndex(O, index) is false, return undefined.
    if IsTypedArrayOutOfBounds(w) || index >= TypedArrayLength(w) {
        return word.Undefined
    }
    // 2-5. Compute byte offset and read from buffer backing store.
    spec := SpecOf(w.kind)
    pos := w.byte_offset +% (index << spec.elem_shift)
    sr := OpenStoreRef(&*env, w.buf_idx) else {
        return word.Undefined
    }
    return ReadTypedElementFromStore(env, &sr, pos, w.kind)
}

/// Reads element `index` of the TypedArray currently rooted in `t[ta_slot]`, re-witnessing its buffer.
export ReadRootedElement(env: mut runtime.Env, t: &runtime.Temps, ta_slot: u64, index: u64): word.Value {
    ta_val := t.Load(&*env.vs, ta_slot)
    kind := TypedArrayKindOf(&*env, ta_val) else {
        return word.Undefined
    }
    w := MakeTypedArrayWithBufferWitnessRecord(&*env, word.RefIndex(ta_val), kind)
    return TypedArrayGetElement(env, &w, index)
}

// ECMA-262 10.4.5.18 TypedArraySetElement (sec-typedarraysetelement)
/// Converts `v` FIRST (`ToBigInt`/`ToNumber`), then re-witnesses `t[ta_slot]` and writes `index` if still in bounds.
/// Returns `false` only if value conversion threw / terminated (with pending set).
export TypedArraySetElement(env: mut runtime.Env, t: &runtime.Temps, ta_slot: u64, index: u64, v: word.Value): bool {
    kind0 := TypedArrayKindOf(&*env, t.Load(&*env.vs, ta_slot)) else {
        return true
    }
    // 1-2. Convert value to numValue before checking IsValidIntegerIndex (user-observable valueOf/toPrimitive runs first).
    conv := ConvertElementValue(env, kind0, v) else {
        return false
    }
    // 3. Re-witness O after conversion and check IsValidIntegerIndex.
    ta_idx := word.RefIndex(t.Load(&*env.vs, ta_slot))
    kind := TypedArrayKindOf(&*env, t.Load(&*env.vs, ta_slot)) else {
        return true
    }
    w := MakeTypedArrayWithBufferWitnessRecord(&*env, ta_idx, kind)
    if IsTypedArrayOutOfBounds(&w) || index >= TypedArrayLength(&w) {
        return true
    }
    spec := SpecOf(kind)
    pos := w.byte_offset +% (index << spec.elem_shift)
    sr := OpenStoreRef(&*env, w.buf_idx) else {
        _ = runtime.InternalIn(env)
        return false
    }
    if !WriteTypedElementToStore(&*env, &sr, pos, kind, conv.num, conv.bi) {
        _ = runtime.InternalIn(env)
        return false
    }
    return true
}

/// Signed comparison of two BigInt value words `a` and `b`: `-1` if `a < b`, `0` if `a == b`, `1` if `a > b`.
export CompareBigInts(env: &runtime.Env, a: word.Value, b: word.Value): i32 {
    if a == b {
        return 0
    }
    cl := obj_bigint.Cells(c: env.s.c, bt: &*env.s.bt)
    ia := word.RefIndex(a)
    ib := word.RefIndex(b)
    na := cl.LimbCount(ia)
    nb := cl.LimbCount(ib)
    if na == 0 && nb == 0 {
        return 0
    }
    neg_a := na > 0 && cl.IsNegative(ia)
    neg_b := nb > 0 && cl.IsNegative(ib)
    if neg_a != neg_b {
        return if neg_a { -1 } else { 1 }
    }
    var mag_cmp: i32 = 0
    if na != nb {
        mag_cmp = if na < nb { -1 } else { 1 }
    } else {
        var i := na
        for i > 0 {
            i -= 1
            la := cl.Limb(ia, na, i)
            lb := cl.Limb(ib, nb, i)
            if la != lb {
                mag_cmp = if la < lb { -1 } else { 1 }
                break
            }
        }
    }
    return if neg_a { -mag_cmp } else { mag_cmp }
}

/// `SameValueZero` (`same_zero == true`) or `IsStrictlyEqual` (`same_zero == false`) supporting BigInt value equality.
export EqualValue(env: mut runtime.Env, x: word.Value, y: word.Value, same_zero: bool): word.Value {
    if word.IsInt32(x) && word.IsInt32(y) {
        return word.BoxBool(x == y)
    }
    if word.IsBigInt(x) && word.IsBigInt(y) {
        return word.BoxBool(CompareBigInts(&*env, x, y) == 0)
    }
    return if same_zero { runtime.SameValueZero(env, x, y) } else { runtime.IsStrictlyEqual(env, x, y) }
}

// ECMA-262 23.2.4.8 CompareTypedArrayElements (sec-comparetypedarrayelements)
/// Default numeric ordering (no comparator) or `comparator(x, y)` comparison: `-1`, `0`, `1`, or `none` on throw/term.
export CompareTypedArrayElements(
    env: mut runtime.Env,
    x: word.Value,
    y: word.Value,
    comparator: word.Value,
): ?i32 {
    // 2. If comparator is not undefined:
    if !word.IsUndefined(comparator) {
        args := [x, y]
        r := runtime.Call(env, comparator, word.Undefined, &args)
        if word.IsSentinel(r) {
            return none
        }
        if word.IsInt32(r) {
            iv := word.UnboxInt32(r)
            return some(if iv < 0 { -1 } else if iv > 0 { 1 } else { 0 })
        }
        v := object.ToNumber(env, r) else {
            return none
        }
        if math.IsNan(v) || v == 0.0 {
            return some(0)
        }
        return some(if v < 0.0 { -1 } else { 1 })
    }
    // 3-4. Default order on two BigInts or two Numbers.
    if word.IsBigInt(x) && word.IsBigInt(y) {
        return some(CompareBigInts(&*env, x, y))
    }
    fx := value.NumberValue(x)
    fy := value.NumberValue(y)
    // 5-6. NaN sorts after all other Numbers; two NaNs are equal.
    nx := math.IsNan(fx)
    ny := math.IsNan(fy)
    if nx && ny {
        return some(0)
    }
    if nx {
        return some(1)
    }
    if ny {
        return some(-1)
    }
    // 7-8. Numeric comparison, then -0 sorts before +0.
    if fx < fy {
        return some(-1)
    }
    if fx > fy {
        return some(1)
    }
    if fx == 0.0 {
        neg_x := (fx.Bits() >> 63) != 0
        neg_y := (fy.Bits() >> 63) != 0
        if neg_x && !neg_y {
            return some(-1)
        }
        if !neg_x && neg_y {
            return some(1)
        }
    }
    return some(0)
}

/// Reads a hidden well-known symbol binding by key (`%Symbol.iterator%`, `%Symbol.species%`, etc.) if wired.
ReadHiddenSymbol(env: mut runtime.Env, name: str): ?u32 {
    atom := env.s.InternBytes(env.atoms, name.AsBytes()) else {
        return none
    }
    res := env.realm.GetGlobalBinding(atom)
    if res.status == exotic.GlobalReadStatus.Ok && word.IsSymbol(res.val) {
        return some(word.RefIndex(res.val))
    }
    return none
}

/// Returns `%Symbol.iterator%`'s cage index if wired, else `none`.
export SymbolIteratorIndex(env: mut runtime.Env): ?u32 {
    if env.names.iterator != 0 {
        return some(env.names.iterator)
    }
    return ReadHiddenSymbol(env, "%Symbol.iterator%")
}

/// Returns `%Symbol.species%`'s cage index if wired, else `none`.
export SymbolSpeciesIndex(env: mut runtime.Env): ?u32 {
    if env.names.species != 0 {
        return some(env.names.species)
    }
    return ReadHiddenSymbol(env, "%Symbol.species%")
}

/// Looks up symbol-keyed method `sym_idx` on `t[val_slot]` (`undefined`/`null` -> `undefined`; non-callable -> TypeError).
export GetMethodSymbol(env: mut runtime.Env, t: &runtime.Temps, val_slot: u64, sym_idx: u32, out_slot: u64): word.Value {
    key := prop.PropertyKey.Named(k: prop.SymbolPropertyKey(env.s.Cells(), sym_idx))
    if word.IsObject(t.Load(&*env.vs, val_slot)) {
        v_obj := t.Load(&*env.vs, val_slot)
        t.Store(mut *env.vs, out_slot, runtime.GetProperty(env, word.RefIndex(v_obj), key, v_obj))
    } else if word.IsString(t.Load(&*env.vs, val_slot)) {
        sp := env.realm.GetIntrinsic(realm.IntrinsicId.StringProto)
        if word.IsObject(sp) {
            t.Store(mut *env.vs, out_slot, runtime.GetProperty(env, word.RefIndex(sp), key, t.Load(&*env.vs, val_slot)))
        } else {
            t.Store(mut *env.vs, out_slot, word.Undefined)
        }
    } else if word.IsUndefinedOrNull(t.Load(&*env.vs, val_slot)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Cannot read properties of undefined or null")
    } else {
        t.Store(mut *env.vs, out_slot, word.Undefined)
    }
    fn_val := t.Load(&*env.vs, out_slot)
    if word.IsSentinel(fn_val) {
        return fn_val
    }
    if word.IsUndefinedOrNull(fn_val) {
        return word.Undefined
    }
    if !IsCallable(&*env, fn_val) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Symbol method is not a function")
    }
    return t.Load(&*env.vs, out_slot)
}
