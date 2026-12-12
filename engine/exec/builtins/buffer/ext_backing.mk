// Why: Unshared ArrayBuffers can live on the heap or in external memory.
// What: Backing descriptors, byte accessors and overlap-safe moves.
// How: Dispatch by descriptor and keep raw byte spans local to a single checked operation.

import oct_heap.cage
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.elements
import oct_object.realm
import runtime

// Non-moving backing storage support for `InstanceArrayBuffer` (W1D).
//
// `InstanceArrayBuffer` carries two raw 64-bit internal words (`ArrayBufferCellBytes = 32`):
// - word 2 (+16, `OffBufferMeta`): `byte_len` (bits 0..30), `FlagBufferDetached` (bit 31, preserved for Helios JIT),
//   `max_byte_len` (bits 32..62), `FlagBufferResizable` (bit 63).
// - word 3 (+24, `OffBufferExt`):
//   - `0`: normal GC-heap `LayoutInt32Store` in `OffElements` (zero overhead on existing JS buffers).
//   - non-zero: low 32 bits hold `trusted.StoreIndex.raw` (`FlagBufferDataStore`) or `wasm_mem_id`
//     (`FlagBufferExternalMem`); high 32 bits carry detach-key, Wasm-ownership, backing-kind, and page-scale flags.

/// Byte offset of the extended backing descriptor word inside `InstanceArrayBuffer` (word 3 raw, O9).
export const OffBufferExt: u64 = cage.ObjectHeaderBytes +% 8

/// Low 32-bit mask extracting `trusted.StoreIndex.raw` or `wasm_mem_id` from `OffBufferExt`.
export const BufferExtIdMask: u64 = 0xFFFF_FFFF

/// Flag bit 32 in `OffBufferExt`: non-undefined `[[ArrayBufferDetachKey]]` (rejects JS `transfer` / `structuredClone` transfer).
export const FlagBufferFixedDetachKey: u64 = u64(1) << 32

/// Flag bit 33 in `OffBufferExt`: underlying storage is owned by a Wasm linear memory (detaching never frees/decommits pages).
export const FlagBufferWasmOwned: u64 = u64(1) << 33

/// Flag bit 34 in `OffBufferExt`: bytes live in an external/guarded Wasm linear region accessed via `env.WasmHooks()`.
export const FlagBufferExternalMem: u64 = u64(1) << 34

/// Flag bit 35 in `OffBufferExt`: bytes live in an unshared `DataCage` `data.Stores` entry (`Cage.DataLoad*`/`DataStore*`).
export const FlagBufferDataStore: u64 = u64(1) << 35

/// Flag bit 36 in `OffBufferExt`: `OffBufferMeta` lengths are scaled in 64 KiB Wasm pages (`byte_len = raw << 16`).
export const FlagBufferLenInWasmPages: u64 = u64(1) << 36

/// Flag bit 37 in `OffBufferExt`: host-backed external memory dispatched via `Env.HostExtRead`/`HostExtWrite`.
export const FlagBufferHostExt: u64 = u64(1) << 37

/// Reads the `OffBufferExt` word (+24) of an `InstanceArrayBuffer` cell `buf_idx`.
export ReadBufferExt(env: &runtime.Env, buf_idx: u32): u64 {
    return env.s.bt.CellLoadValue(env.s.c, buf_idx, ArrayBufferCellBytes, OffBufferExt)
}

/// Writes the `OffBufferExt` word (+24) of an `InstanceArrayBuffer` cell `buf_idx`.
export WriteBufferExt(env: &runtime.Env, buf_idx: u32, ext: u64): bool {
    return env.s.bt.CellStoreValue(env.s.c, buf_idx, ArrayBufferCellBytes, OffBufferExt, ext)
}

/// True when `InstanceArrayBuffer` `buf_idx` has a fixed `[[ArrayBufferDetachKey]]` (rejecting standard detach/transfer).
export HasFixedDetachKey(env: &runtime.Env, buf_idx: u32): bool {
    return (ReadBufferExt(env, buf_idx) & FlagBufferFixedDetachKey) != 0
}

/// True when `InstanceArrayBuffer` `buf_idx` is owned by a Wasm linear memory (never freed/decommitted on detach).
export IsWasmOwnedBuffer(env: &runtime.Env, buf_idx: u32): bool {
    return (ReadBufferExt(env, buf_idx) & FlagBufferWasmOwned) != 0
}

/// True when `InstanceArrayBuffer` `buf_idx` is backed by a non-moving `DataCage` `data.Stores` entry.
export IsDataStoreBuffer(env: &runtime.Env, buf_idx: u32): bool {
    return (ReadBufferExt(env, buf_idx) & FlagBufferDataStore) != 0
}

/// True when `InstanceArrayBuffer` `buf_idx` is backed by an external memory region (Wasm linear memory or host `ExternalMem`).
export IsExternalMemBuffer(env: &runtime.Env, buf_idx: u32): bool {
    return (ReadBufferExt(env, buf_idx) & FlagBufferExternalMem) != 0
}

/// True when `InstanceArrayBuffer` `buf_idx` is backed by a zero-copy host external memory slot.
export IsHostExtBuffer(env: &runtime.Env, buf_idx: u32): bool {
    ext := ReadBufferExt(env, buf_idx)
    return (ext & FlagBufferExternalMem) != 0 && (ext & FlagBufferHostExt) != 0
}

/// Returns the `trusted.StoreIndex` stored in `OffBufferExt` of a DataStore-backed `ArrayBuffer`.
export BufferDataStoreIdx(env: &runtime.Env, buf_idx: u32): trusted.StoreIndex {
    return trusted.StoreIndex(raw: Trunc[u32](ReadBufferExt(env, buf_idx) & BufferExtIdMask))
}

/// Returns the Wasm linear memory id stored in `OffBufferExt` of an ExternalMem-backed `ArrayBuffer`.
export BufferExternalMemId(env: &runtime.Env, buf_idx: u32): u32 {
    return Trunc[u32](ReadBufferExt(env, buf_idx) & BufferExtIdMask)
}

/// Returns the effective `[[ArrayBufferMaxByteLength]]` (or `[[ArrayBufferByteLength]]` when fixed-length) of
/// non-detached `InstanceArrayBuffer` `buf_idx`, scaling page-encoded Wasm buffers cleanly.
export ArrayBufferMaxByteLength(env: &runtime.Env, buf_idx: u32): u64 {
    meta := ReadBufferMeta(env, buf_idx)
    if MetaDetached(meta) {
        return 0
    }
    ext := ReadBufferExt(env, buf_idx)
    raw := if MetaResizable(meta) { MetaMaxByteLen(meta) } else { MetaByteLen(meta) }
    return if (ext & FlagBufferLenInWasmPages) != 0 { raw << 16 } else { raw }
}

/// Encodes `(byte_len, max_byte_len)` for a non-moving `ArrayBuffer`, using 64 KiB Wasm-page scaling when either
/// length exceeds the 31-bit byte field (`0x7FFF_FFFF`). Returns `none` with `RangeError` pending if unrepresentable.
EncodeExtLengths(
    env: mut runtime.Env,
    byte_len: u64,
    max_byte_len: u64,
): ?(meta: u64, page_flag: u64) {
    resizable := max_byte_len > byte_len
    effective_max := if resizable { max_byte_len } else { byte_len }
    if byte_len <= BufferLenMask && effective_max <= BufferLenMask {
        return some((meta: PackBufferMeta(byte_len, effective_max, false, resizable), page_flag: 0))
    }
    if (byte_len & 0xFFFF) != 0 || (effective_max & 0xFFFF) != 0 {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "ArrayBuffer byte length exceeds inline limit")
        return none
    }
    len_pages := byte_len >> 16
    max_pages := effective_max >> 16
    if len_pages > BufferLenMask || max_pages > BufferLenMask {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "ArrayBuffer byte length exceeds maximum")
        return none
    }
    return some((meta: PackBufferMeta(len_pages, max_pages, false, resizable), page_flag: FlagBufferLenInWasmPages))
}

/// Allocates an unshared `ArrayBuffer` backed directly by non-moving `DataCage` store `store_idx` (W1D).
/// Pass `max_byte_len == byte_len` (or `0`) for a fixed-length Wasm `.buffer`, or `max_byte_len > byte_len`
/// for a resizable buffer. Sets `FlagBufferFixedDetachKey` when `fixed_detach_key` is true and
/// `FlagBufferWasmOwned` when `wasm_owned` is true.
export NewDataStoreArrayBuffer(
    env: mut runtime.Env,
    store_idx: trusted.StoreIndex,
    byte_len: u64,
    max_byte_len: u64,
    fixed_detach_key: bool,
    wasm_owned: bool,
): word.Value {
    enc := EncodeExtLengths(env, byte_len, max_byte_len) else {
        return word.Exc
    }
    t := runtime.ReserveTop(env, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 1, word.Undefined)
    if !AllocWithProto(env, &t, 0, 1, cell.InstanceArrayBuffer, 2, realm.IntrinsicId.ArrayBufferProto) {
        return word.Exc
    }
    var ext := u64(store_idx.raw) | FlagBufferDataStore | enc.page_flag
    if fixed_detach_key {
        ext = ext | FlagBufferFixedDetachKey
    }
    if wasm_owned {
        ext = ext | FlagBufferWasmOwned
    }
    buf_idx := word.RefIndex(t.Load(&*env.vs, 0))
    if !WriteBufferMeta(&*env, buf_idx, enc.meta) || !WriteBufferExt(&*env, buf_idx, ext) {
        return runtime.InternalIn(env)
    }
    return t.Load(&*env.vs, 0)
}

/// Allocates an unshared Wasm-owned `ArrayBuffer` backed by external/guarded linear memory `wasm_mem_id`,
/// delegating byte reads/writes through `env.WasmHooks()` (`FlagBufferExternalMem | FlagBufferFixedDetachKey | FlagBufferWasmOwned`).
export NewExternalWasmArrayBuffer(
    env: mut runtime.Env,
    wasm_mem_id: u32,
    byte_len: u64,
    max_byte_len: u64,
): word.Value {
    enc := EncodeExtLengths(env, byte_len, max_byte_len) else {
        return word.Exc
    }
    t := runtime.ReserveTop(env, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 1, word.Undefined)
    if !AllocWithProto(env, &t, 0, 1, cell.InstanceArrayBuffer, 2, realm.IntrinsicId.ArrayBufferProto) {
        return word.Exc
    }
    ext := u64(wasm_mem_id) | FlagBufferExternalMem | FlagBufferFixedDetachKey | FlagBufferWasmOwned | enc.page_flag
    buf_idx := word.RefIndex(t.Load(&*env.vs, 0))
    if !WriteBufferMeta(&*env, buf_idx, enc.meta) || !WriteBufferExt(&*env, buf_idx, ext) {
        return runtime.InternalIn(env)
    }
    return t.Load(&*env.vs, 0)
}

/// Allocates an unshared, detachable host-backed `ArrayBuffer` backed by zero-copy external slot `ext_id`,
/// delegating byte reads/writes through `env.HostExtRead`/`HostExtWrite` (`FlagBufferExternalMem | FlagBufferHostExt`).
export NewHostExternalArrayBuffer(
    env: mut runtime.Env,
    ext_id: u32,
    byte_len: u64,
): word.Value {
    enc := EncodeExtLengths(env, byte_len, byte_len) else {
        return word.Exc
    }
    t := runtime.ReserveTop(env, 2) else {
        return word.Exc
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 1, word.Undefined)
    if !AllocWithProto(env, &t, 0, 1, cell.InstanceArrayBuffer, 2, realm.IntrinsicId.ArrayBufferProto) {
        return word.Exc
    }
    ext := u64(ext_id) | FlagBufferExternalMem | FlagBufferHostExt | enc.page_flag
    buf_idx := word.RefIndex(t.Load(&*env.vs, 0))
    if !WriteBufferMeta(&*env, buf_idx, enc.meta) || !WriteBufferExt(&*env, buf_idx, ext) {
        return runtime.InternalIn(env)
    }
    return t.Load(&*env.vs, 0)
}

ExtMemRead(env: &runtime.Env, ext: u64, pos: u64, dst: mut []u8): bool {
    mem_id := Trunc[u32](ext & BufferExtIdMask)
    if (ext & FlagBufferHostExt) != 0 {
        return env.HostExtRead(mem_id, pos, dst)
    }
    hooks := env.WasmHooks() else {
        return false
    }
    return hooks.MemRead(mem_id, pos, dst)
}

ExtMemWrite(env: &runtime.Env, ext: u64, pos: u64, src: []u8): bool {
    mem_id := Trunc[u32](ext & BufferExtIdMask)
    if (ext & FlagBufferHostExt) != 0 {
        return env.HostExtWrite(mem_id, pos, src)
    }
    hooks := env.WasmHooks() else {
        return false
    }
    return hooks.MemWrite(mem_id, pos, src)
}

/// Detaches a cached WebAssembly `ArrayBuffer` (e.g., on `WebAssembly.Memory.prototype.grow()`), immediately setting
/// `FlagBufferDetached` (bit 31), zeroing `byteLength`, and clearing `OffElements` and `OffBufferExt` WITHOUT freeing
/// or decommitting the underlying `data.Stores` or external Wasm linear memory pages (W1D).
export DetachWasmArrayBuffer(env: mut runtime.Env, ab_w: word.Value) {
    if !IsArrayBufferObj(&*env, ab_w) {
        return
    }
    buf_idx := word.RefIndex(ab_w)
    meta := ReadBufferMeta(&*env, buf_idx)
    if MetaDetached(meta) {
        return
    }
    next_meta := PackBufferMeta(0, MetaMaxByteLen(meta), true, MetaResizable(meta))
    _ = WriteBufferMeta(&*env, buf_idx, next_meta)
    _ = WriteBufferExt(&*env, buf_idx, 0)
    var h := runtime.HeapOf(mut *env.s)
    _ = h.StoreRef32(buf_idx, cage.ObjectHeaderBytes, cage.OffElements, 0)
}

// ---- Unified unshared ArrayBuffer accessors (Heap, DataCage DataStore, ExternalMem) ----

/// Reads 1 byte at offset `pos` from any attached unshared `InstanceArrayBuffer` `buf_idx`.
export ReadArrayBufferByte(env: &runtime.Env, buf_idx: u32, pos: u64): u8 {
    ext := ReadBufferExt(env, buf_idx)
    if (ext & FlagBufferDataStore) != 0 {
        sv := env.realm.SharedStoreView(trusted.StoreIndex(raw: Trunc[u32](ext & BufferExtIdMask)))
        if pos >= sv.byte_len {
            return 0
        }
        return env.s.c.DataLoad8(sv.offset +% pos)
    }
    if (ext & FlagBufferExternalMem) != 0 {
        var b: [1]u8 = [0]
        if !ExtMemRead(env, ext, pos, mut b) {
            return 0
        }
        return b[0]
    }
    store_idx := BufferStoreIdx(env, buf_idx)
    if store_idx == 0 {
        return 0
    }
    return ReadByte(env, store_idx, BufferStoreSize(env, store_idx), pos)
}

/// Writes 1 byte `b` at offset `pos` into any attached unshared `InstanceArrayBuffer` `buf_idx`.
export WriteArrayBufferByte(env: &runtime.Env, buf_idx: u32, pos: u64, b: u8): bool {
    ext := ReadBufferExt(env, buf_idx)
    if (ext & FlagBufferDataStore) != 0 {
        sv := env.realm.SharedStoreView(trusted.StoreIndex(raw: Trunc[u32](ext & BufferExtIdMask)))
        if pos >= sv.byte_len {
            return false
        }
        env.s.c.DataStore8(sv.offset +% pos, b)
        return true
    }
    if (ext & FlagBufferExternalMem) != 0 {
        src: [1]u8 = [b]
        return ExtMemWrite(env, ext, pos, &src)
    }
    store_idx := BufferStoreIdx(env, buf_idx)
    if store_idx == 0 {
        return false
    }
    return WriteByte(env, store_idx, BufferStoreSize(env, store_idx), pos, b)
}

/// Reads an unsigned 16-bit integer at offset `pos` from any attached unshared `InstanceArrayBuffer` `buf_idx`.
export ReadArrayBufferU16(env: &runtime.Env, buf_idx: u32, pos: u64, little_endian: bool): u16 {
    ext := ReadBufferExt(env, buf_idx)
    if (ext & FlagBufferDataStore) != 0 {
        sv := env.realm.SharedStoreView(trusted.StoreIndex(raw: Trunc[u32](ext & BufferExtIdMask)))
        if pos > sv.byte_len || 2 > (sv.byte_len -% pos) {
            return 0
        }
        w := env.s.c.DataLoad16(sv.offset +% pos)
        return if little_endian { w } else { Swap16(w) }
    }
    if (ext & FlagBufferExternalMem) != 0 {
        var b: [2]u8 = [0; 2]
        if !ExtMemRead(env, ext, pos, mut b) {
            return 0
        }
        return if little_endian { u16(b[0]) | (u16(b[1]) << 8) } else { (u16(b[0]) << 8) | u16(b[1]) }
    }
    store_idx := BufferStoreIdx(env, buf_idx)
    if store_idx == 0 {
        return 0
    }
    return ReadU16(env, store_idx, BufferStoreSize(env, store_idx), pos, little_endian)
}

/// Writes an unsigned 16-bit integer `v` at offset `pos` into any attached unshared `InstanceArrayBuffer` `buf_idx`.
export WriteArrayBufferU16(env: &runtime.Env, buf_idx: u32, pos: u64, v: u16, little_endian: bool): bool {
    ext := ReadBufferExt(env, buf_idx)
    if (ext & FlagBufferDataStore) != 0 {
        sv := env.realm.SharedStoreView(trusted.StoreIndex(raw: Trunc[u32](ext & BufferExtIdMask)))
        if pos > sv.byte_len || 2 > (sv.byte_len -% pos) {
            return false
        }
        w := if little_endian { v } else { Swap16(v) }
        env.s.c.DataStore16(sv.offset +% pos, w)
        return true
    }
    if (ext & FlagBufferExternalMem) != 0 {
        b0 := Trunc[u8](v & 0xFF)
        b1 := Trunc[u8]((v >> 8) & 0xFF)
        src: [2]u8 = if little_endian { [b0, b1] } else { [b1, b0] }
        return ExtMemWrite(env, ext, pos, &src)
    }
    store_idx := BufferStoreIdx(env, buf_idx)
    if store_idx == 0 {
        return false
    }
    return WriteU16(env, store_idx, BufferStoreSize(env, store_idx), pos, v, little_endian)
}

/// Reads an unsigned 32-bit integer at offset `pos` from any attached unshared `InstanceArrayBuffer` `buf_idx`.
export ReadArrayBufferU32(env: &runtime.Env, buf_idx: u32, pos: u64, little_endian: bool): u32 {
    ext := ReadBufferExt(env, buf_idx)
    if (ext & FlagBufferDataStore) != 0 {
        sv := env.realm.SharedStoreView(trusted.StoreIndex(raw: Trunc[u32](ext & BufferExtIdMask)))
        if pos > sv.byte_len || 4 > (sv.byte_len -% pos) {
            return 0
        }
        w := env.s.c.DataLoad32(sv.offset +% pos)
        return if little_endian { w } else { Swap32(w) }
    }
    if (ext & FlagBufferExternalMem) != 0 {
        var b: [4]u8 = [0; 4]
        if !ExtMemRead(env, ext, pos, mut b) {
            return 0
        }
        if little_endian {
            return u32(b[0]) | (u32(b[1]) << 8) | (u32(b[2]) << 16) | (u32(b[3]) << 24)
        }
        return (u32(b[0]) << 24) | (u32(b[1]) << 16) | (u32(b[2]) << 8) | u32(b[3])
    }
    store_idx := BufferStoreIdx(env, buf_idx)
    if store_idx == 0 {
        return 0
    }
    return ReadU32(env, store_idx, BufferStoreSize(env, store_idx), pos, little_endian)
}

/// Writes an unsigned 32-bit integer `v` at offset `pos` into any attached unshared `InstanceArrayBuffer` `buf_idx`.
export WriteArrayBufferU32(env: &runtime.Env, buf_idx: u32, pos: u64, v: u32, little_endian: bool): bool {
    ext := ReadBufferExt(env, buf_idx)
    if (ext & FlagBufferDataStore) != 0 {
        sv := env.realm.SharedStoreView(trusted.StoreIndex(raw: Trunc[u32](ext & BufferExtIdMask)))
        if pos > sv.byte_len || 4 > (sv.byte_len -% pos) {
            return false
        }
        w := if little_endian { v } else { Swap32(v) }
        env.s.c.DataStore32(sv.offset +% pos, w)
        return true
    }
    if (ext & FlagBufferExternalMem) != 0 {
        b0 := Trunc[u8](v & 0xFF)
        b1 := Trunc[u8]((v >> 8) & 0xFF)
        b2 := Trunc[u8]((v >> 16) & 0xFF)
        b3 := Trunc[u8]((v >> 24) & 0xFF)
        src: [4]u8 = if little_endian { [b0, b1, b2, b3] } else { [b3, b2, b1, b0] }
        return ExtMemWrite(env, ext, pos, &src)
    }
    store_idx := BufferStoreIdx(env, buf_idx)
    if store_idx == 0 {
        return false
    }
    return WriteU32(env, store_idx, BufferStoreSize(env, store_idx), pos, v, little_endian)
}

/// Reads an unsigned 64-bit integer at offset `pos` from any attached unshared `InstanceArrayBuffer` `buf_idx`.
export ReadArrayBufferU64(env: &runtime.Env, buf_idx: u32, pos: u64, little_endian: bool): u64 {
    ext := ReadBufferExt(env, buf_idx)
    if (ext & FlagBufferDataStore) != 0 {
        sv := env.realm.SharedStoreView(trusted.StoreIndex(raw: Trunc[u32](ext & BufferExtIdMask)))
        if pos > sv.byte_len || 8 > (sv.byte_len -% pos) {
            return 0
        }
        w := env.s.c.DataLoad64(sv.offset +% pos)
        return if little_endian { w } else { Swap64(w) }
    }
    if (ext & FlagBufferExternalMem) != 0 {
        var b: [8]u8 = [0; 8]
        if !ExtMemRead(env, ext, pos, mut b) {
            return 0
        }
        var out: u64 = 0
        for k in 0..8 {
            bk := u64(b[k])
            if little_endian {
                out = out | (bk << (Cast[u64](k) << 3))
            } else {
                out = (out << 8) | bk
            }
        }
        return out
    }
    store_idx := BufferStoreIdx(env, buf_idx)
    if store_idx == 0 {
        return 0
    }
    return ReadU64(env, store_idx, BufferStoreSize(env, store_idx), pos, little_endian)
}

/// Writes an unsigned 64-bit integer `v` at offset `pos` into any attached unshared `InstanceArrayBuffer` `buf_idx`.
export WriteArrayBufferU64(env: &runtime.Env, buf_idx: u32, pos: u64, v: u64, little_endian: bool): bool {
    ext := ReadBufferExt(env, buf_idx)
    if (ext & FlagBufferDataStore) != 0 {
        sv := env.realm.SharedStoreView(trusted.StoreIndex(raw: Trunc[u32](ext & BufferExtIdMask)))
        if pos > sv.byte_len || 8 > (sv.byte_len -% pos) {
            return false
        }
        w := if little_endian { v } else { Swap64(v) }
        env.s.c.DataStore64(sv.offset +% pos, w)
        return true
    }
    if (ext & FlagBufferExternalMem) != 0 {
        var src: [8]u8 = [0; 8]
        for k in 0..8 {
            sh := if little_endian { Cast[u64](k) << 3 } else { (7 -% Cast[u64](k)) << 3 }
            src[k] = Trunc[u8]((v >> sh) & 0xFF)
        }
        return ExtMemWrite(env, ext, pos, &src)
    }
    store_idx := BufferStoreIdx(env, buf_idx)
    if store_idx == 0 {
        return false
    }
    return WriteU64(env, store_idx, BufferStoreSize(env, store_idx), pos, v, little_endian)
}

/// Copies `dst.Len()` bytes starting at `pos` from unshared `InstanceArrayBuffer` `buf_idx` into `dst`.
export ReadArrayBufferSlice(env: &runtime.Env, buf_idx: u32, pos: u64, dst: mut []u8): bool {
    n := Cast[u64](dst.Len())
    if !BufferRangeFits(ArrayBufferByteLength(env, buf_idx), pos, n) {
        return false
    }
    if n == 0 {
        return true
    }
    ext := ReadBufferExt(env, buf_idx)
    if (ext & FlagBufferDataStore) != 0 {
        sv := env.realm.SharedStoreView(trusted.StoreIndex(raw: Trunc[u32](ext & BufferExtIdMask)))
        if pos > sv.byte_len || n > (sv.byte_len -% pos) {
            return false
        }
        return env.s.c.DataCopyOut(dst, sv.offset +% pos)
    }
    if (ext & FlagBufferExternalMem) != 0 {
        return ExtMemRead(env, ext, pos, dst)
    }
    store_idx := BufferStoreIdx(env, buf_idx)
    if store_idx == 0 {
        return false
    }
    store_size := BufferStoreSize(env, store_idx)
    if store_size < elements.StoreHeaderBytes || !BufferRangeFits(store_size -% elements.StoreHeaderBytes, pos, n) {
        return false
    }
    bytes := env.s.bt.CellBytes(env.s.c, store_idx, store_size, elements.StoreHeaderBytes +% pos, n) else {
        return false
    }
    dst.CopyFrom(bytes)
    return true
}

/// Copies `src` into unshared `InstanceArrayBuffer` `buf_idx` starting at byte offset `pos`.
export WriteArrayBufferSlice(env: &runtime.Env, buf_idx: u32, pos: u64, src: []u8): bool {
    n := Cast[u64](src.Len())
    if !BufferRangeFits(ArrayBufferByteLength(env, buf_idx), pos, n) {
        return false
    }
    if n == 0 {
        return true
    }
    ext := ReadBufferExt(env, buf_idx)
    if (ext & FlagBufferDataStore) != 0 {
        sv := env.realm.SharedStoreView(trusted.StoreIndex(raw: Trunc[u32](ext & BufferExtIdMask)))
        if pos > sv.byte_len || n > (sv.byte_len -% pos) {
            return false
        }
        return env.s.c.DataCopyIn(sv.offset +% pos, src)
    }
    if (ext & FlagBufferExternalMem) != 0 {
        return ExtMemWrite(env, ext, pos, src)
    }
    store_idx := BufferStoreIdx(env, buf_idx)
    if store_idx == 0 {
        return false
    }
    store_size := BufferStoreSize(env, store_idx)
    return env.s.bt.WriteBufferBytes(env.s.c, store_idx, store_size, elements.StoreHeaderBytes +% pos, src)
}

/// Moves `count` bytes within unshared `InstanceArrayBuffer` `buf_idx` from `src_off` to `dst_off`
/// (overlap-safe across Heap, DataStore, and ExternalMem backing modes) with BI3 `TermPending` polling.
export MoveArrayBufferBytes(env: &runtime.Env, buf_idx: u32, dst_off: u64, src_off: u64, count: u64): word.Value {
    length := ArrayBufferByteLength(env, buf_idx)
    if !BufferRangeFits(length, src_off, count) || !BufferRangeFits(length, dst_off, count) {
        return word.Exc
    }
    if count == 0 || dst_off == src_off {
        return word.True
    }
    ext := ReadBufferExt(env, buf_idx)
    if (ext & FlagBufferDataStore) != 0 {
        sv := env.realm.SharedStoreView(trusted.StoreIndex(raw: Trunc[u32](ext & BufferExtIdMask)))
        if dst_off > sv.byte_len || count > (sv.byte_len -% dst_off) || src_off > sv.byte_len || count > (sv.byte_len -% src_off) {
            return word.Exc
        }
        if !env.s.c.DataCopy(sv.offset +% dst_off, sv.offset +% src_off, count) {
            return word.Exc
        }
        return word.True
    }
    if (ext & FlagBufferExternalMem) != 0 {
        var tmp: [256]u8 = [0; 256]
        if dst_off > src_off && (dst_off -% src_off) < count {
            var rem := count
            for rem > 0 {
                if rem < count && ((count -% rem) & PollMask) == 0 && runtime.TermPending(env) {
                    return word.Term
                }
                step := if rem > 256 { u64(256) } else { rem }
                off := rem -% step
                n := Cast[int](step)
                if !ExtMemRead(env, ext, src_off +% off, mut tmp[0..n]) || !ExtMemWrite(env, ext, dst_off +% off, tmp[0..n]) {
                    return word.Exc
                }
                rem = off
            }
            return word.True
        }
        var done: u64 = 0
        for done < count {
            if done != 0 && (done & PollMask) == 0 && runtime.TermPending(env) {
                return word.Term
            }
            rem := count -% done
            step := if rem > 256 { u64(256) } else { rem }
            n := Cast[int](step)
            if !ExtMemRead(env, ext, src_off +% done, mut tmp[0..n]) || !ExtMemWrite(env, ext, dst_off +% done, tmp[0..n]) {
                return word.Exc
            }
            done = done +% step
        }
        return word.True
    }
    store_idx := BufferStoreIdx(env, buf_idx)
    if store_idx == 0 {
        return word.Exc
    }
    store_size := BufferStoreSize(env, store_idx)
    return MoveHeapBytes(env, store_idx, store_size, dst_off, store_idx, store_size, src_off, count)
}

/// Chunked copy helper for `CopyBufferBytes` whenever either unshared endpoint uses DataStore or ExternalMem backing.
CopyExtBufferBytes(env: &runtime.Env, dst_buf: u32, dst_off: u64, src_buf: u32, src_off: u64, count: u64): word.Value {
    var tmp: [256]u8 = [0; 256]
    var done: u64 = 0
    for done < count {
        if done != 0 && (done & PollMask) == 0 && runtime.TermPending(env) {
            return word.Term
        }
        rem := count -% done
        step := if rem > 256 { u64(256) } else { rem }
        n := Cast[int](step)
        if !ReadArrayBufferSlice(env, src_buf, src_off +% done, mut tmp[0..n]) {
            return word.Exc
        }
        if !WriteArrayBufferSlice(env, dst_buf, dst_off +% done, tmp[0..n]) {
            return word.Exc
        }
        done = done +% step
    }
    return word.True
}
