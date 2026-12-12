// Why: ArrayBuffer and DataView operations need checked access to several backing stores.
// What: Cell metadata, scalar conversions, shared reads and writes, and bulk byte copies.
// How: Check agent-local byte spans in chunks and route shared data through shared_mem.

// The ArrayBuffer and DataView family of builtins (13-builtins.md section 12; ECMA-262 25.1, 25.3):
// ArrayBuffer(length, options), ArrayBuffer.isView, ArrayBuffer.prototype.{byteLength, detached,
// maxByteLength, resizable, resize, slice, transfer, transferToFixedLength}, and DataView with all
// typed element getters/setters (Int8..BigUint64 including Float16).
//
// Backing storage (safe Mk, zero unsafe): each non-empty ArrayBuffer owns a `LayoutInt32Store` cell
// (`KindPackedInt32`, `VarRaw`) referenced via `OffElements` (+8, traced and rewritten by Halo GC,
// checked by HV1 `walk.Walk` and `elements.CheckO4`). Word 2 (+16, `OffBufferMeta`, `FieldKindRaw`)
// packs `byte_len` (bits 0..30), `FlagBufferDetached` (bit 31), `max_byte_len` (bits 32..62), and
// `FlagBufferResizable` (bit 63).

import builtins
import oct_heap.cage
import oct_heap.shared_mem
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.elements
import runtime
import std.math

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + builtins.Layer()
}

/// Byte offset of the packed metadata word inside an `InstanceArrayBuffer` / `InstanceSharedArrayBuffer` cell (word 2 raw, O9).
export const OffBufferMeta: u64 = cage.ObjectHeaderBytes

/// Fixed byte size of an `InstanceSharedArrayBuffer` cell (24 bytes: header + 1 raw internal word).
export const SharedArrayBufferCellBytes: u64 = cage.ObjectHeaderBytes +% 8

/// Fixed byte size of an `InstanceArrayBuffer` cell (32 bytes: header + 2 raw internal words: `OffBufferMeta`, `OffBufferExt`).
export const ArrayBufferCellBytes: u64 = cage.ObjectHeaderBytes +% 16

/// Maximum supported ArrayBuffer byte length in safe `LayoutInt32Store` backing (1 GiB: `2^28` u32 words).
export const MaxBufferBytes: u64 = 0x4000_0000

/// Mask for the 31-bit byte length and max byte length fields inside `OffBufferMeta`.
const BufferLenMask: u64 = 0x7FFF_FFFF

/// Flag bit 31 in `OffBufferMeta`: buffer is detached.
export const FlagBufferDetached: u64 = u64(1) << 31

/// Flag bit 63 in `OffBufferMeta`: buffer is resizable (`[[ArrayBufferMaxByteLength]]` present).
export const FlagBufferResizable: u64 = runtime.FlagBufferResizable

/// Poll cadence mask for byte-copy loops (13-builtins.md section 1.4, BI3).
const PollMask: u64 = 4095

/// Packs ArrayBuffer metadata fields into the 64-bit `OffBufferMeta` word.
export PackBufferMeta(byte_len: u64, max_byte_len: u64, detached: bool, resizable: bool): u64 {
    var w := (byte_len & BufferLenMask) | ((max_byte_len & BufferLenMask) << 32)
    if detached {
        w = w | FlagBufferDetached
    }
    if resizable {
        w = w | FlagBufferResizable
    }
    return w
}

/// Extracts `byte_len` from a packed `OffBufferMeta` word.
export MetaByteLen(meta: u64): u64 {
    return meta & BufferLenMask
}

/// Extracts `max_byte_len` from a packed `OffBufferMeta` word.
export MetaMaxByteLen(meta: u64): u64 {
    return (meta >> 32) & BufferLenMask
}

/// Returns true if `FlagBufferDetached` is set in `meta`.
export MetaDetached(meta: u64): bool {
    return (meta & FlagBufferDetached) != 0
}

/// Returns true if `FlagBufferResizable` is set in `meta`.
export MetaResizable(meta: u64): bool {
    return (meta & FlagBufferResizable) != 0
}

/// Reads the `OffBufferMeta` word of `InstanceArrayBuffer` or `InstanceSharedArrayBuffer` cell `buf_idx`.
export ReadBufferMeta(env: &runtime.Env, buf_idx: u32): u64 {
    return env.s.bt.CellLoadValue(env.s.c, buf_idx, SharedArrayBufferCellBytes, OffBufferMeta)
}

/// Writes the `OffBufferMeta` word of `InstanceArrayBuffer` or `InstanceSharedArrayBuffer` cell `buf_idx`.
export WriteBufferMeta(env: &runtime.Env, buf_idx: u32, meta: u64): bool {
    return env.s.bt.CellStoreValue(env.s.c, buf_idx, SharedArrayBufferCellBytes, OffBufferMeta, meta)
}

/// Reads the `OffElements` backing `LayoutInt32Store` index of `InstanceArrayBuffer` cell `buf_idx` (0 when empty/detached).
export BufferStoreIdx(env: &runtime.Env, buf_idx: u32): u32 {
    return env.s.bt.CellLoadRef32(env.s.c, buf_idx, cage.ObjectHeaderBytes, cage.OffElements)
}

/// Number of `u32` words needed to hold `bytes` bytes (`ceil(bytes / 4)`).
export BufferStoreWords(bytes: u64): u32 {
    return Trunc[u32]((bytes +% 3) >> 2)
}

/// Byte size of `LayoutInt32Store` cell `store_idx`, computed from its capacity word (O1, CS20).
export BufferStoreSize(env: &runtime.Env, store_idx: u32): u64 {
    cap := env.s.bt.CellLoadRef32(env.s.c, store_idx, elements.StoreHeaderBytes, elements.OffStoreCapacity)
    return elements.LatticeStoreBytes(elements.KindPackedInt32, cap)
}

/// True when `v` is an object of instance type `InstanceArrayBuffer`.
export IsArrayBufferObj(env: &runtime.Env, v: word.Value): bool {
    if !word.IsObject(v) {
        return false
    }
    idx := word.RefIndex(v)
    sid := env.s.bt.CellLoadShapeId(env.s.c, idx, cage.ObjectHeaderBytes)
    return env.ss.GetShape(sid).instance_type == cell.InstanceArrayBuffer
}

/// True when `v` is an object of instance type `InstanceSharedArrayBuffer`.
export IsSharedArrayBufferObj(env: &runtime.Env, v: word.Value): bool {
    if !word.IsObject(v) {
        return false
    }
    idx := word.RefIndex(v)
    sid := env.s.bt.CellLoadShapeId(env.s.c, idx, cage.ObjectHeaderBytes)
    return env.ss.GetShape(sid).instance_type == cell.InstanceSharedArrayBuffer
}

/// True when `v` is either `InstanceArrayBuffer` or `InstanceSharedArrayBuffer`.
export IsAnyBufferObj(env: &runtime.Env, v: word.Value): bool {
    if !word.IsObject(v) {
        return false
    }
    idx := word.RefIndex(v)
    sid := env.s.bt.CellLoadShapeId(env.s.c, idx, cage.ObjectHeaderBytes)
    inst := env.ss.GetShape(sid).instance_type
    return inst == cell.InstanceArrayBuffer || inst == cell.InstanceSharedArrayBuffer
}

/// True when cell `buf_idx` has instance type `InstanceSharedArrayBuffer`.
export IsSharedArrayBufferCell(env: &runtime.Env, buf_idx: u32): bool {
    sid := env.s.bt.CellLoadShapeId(env.s.c, buf_idx, cage.ObjectHeaderBytes)
    return env.ss.GetShape(sid).instance_type == cell.InstanceSharedArrayBuffer
}

/// True when `v` is an object of instance type `InstanceDataView`.
export IsDataViewObj(env: &runtime.Env, v: word.Value): bool {
    if !word.IsObject(v) {
        return false
    }
    idx := word.RefIndex(v)
    sid := env.s.bt.CellLoadShapeId(env.s.c, idx, cage.ObjectHeaderBytes)
    return env.ss.GetShape(sid).instance_type == cell.InstanceDataView
}

/// Checks `RequireInternalSlot(v, [[ArrayBufferData]])` for unshared `ArrayBuffer`, returning its cage index or `none` with TypeError pending.
export RequireArrayBuffer(env: mut runtime.Env, v: word.Value, msg: str): ?u32 {
    if !IsArrayBufferObj(&*env, v) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, msg)
        return none
    }
    return some(word.RefIndex(v))
}

/// Checks `RequireInternalSlot(v, [[ArrayBufferData]])` for `SharedArrayBuffer`, returning its cage index or `none` with TypeError pending.
export RequireSharedArrayBuffer(env: mut runtime.Env, v: word.Value, msg: str): ?u32 {
    if !IsSharedArrayBufferObj(&*env, v) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, msg)
        return none
    }
    return some(word.RefIndex(v))
}

/// Reads the `trusted.StoreIndex` packed into word 2 (`OffBufferMeta`) of `InstanceSharedArrayBuffer` `sab_idx`.
export SharedBufferStoreIdx(env: &runtime.Env, sab_idx: u32): trusted.StoreIndex {
    raw := ReadBufferMeta(env, sab_idx)
    return trusted.StoreIndex(raw: Trunc[u32](raw & 0xFFFF_FFFF))
}

/// Stores `idx` into word 2 (`OffBufferMeta`) of `InstanceSharedArrayBuffer` `sab_idx`.
export WriteSharedBufferStoreIdx(env: &runtime.Env, sab_idx: u32, idx: trusted.StoreIndex): bool {
    return WriteBufferMeta(env, sab_idx, u64(idx.raw))
}

/// Returns the current byte length of `SharedArrayBuffer` `sab_idx` via SeqCst load (`04 14.6`, `13 12`).
export SharedBufferByteLength(env: &runtime.Env, sab_idx: u32): u64 {
    return env.realm.SharedStoreByteLength(SharedBufferStoreIdx(env, sab_idx))
}

/// Returns the `StoreView` (Relaxed offset, Acquire byte_len) of `SharedArrayBuffer` `sab_idx` (`04 14.3`).
export SharedBufferView(env: &runtime.Env, sab_idx: u32): trusted.StoreView {
    return env.realm.SharedStoreView(SharedBufferStoreIdx(env, sab_idx))
}

/// Returns the maximum byte length of `SharedArrayBuffer` `sab_idx`.
export SharedBufferMaxByteLength(env: &runtime.Env, sab_idx: u32): u64 {
    return env.realm.SharedStoreMaxByteLength(SharedBufferStoreIdx(env, sab_idx))
}

// ECMA-262 25.2.2.3 IsGrowableSharedArrayBuffer (sec-isgrowablesharedarraybuffer)
/// True when `SharedArrayBuffer` `sab_idx` is growable (`StoreFlagResizable` set).
export IsGrowableSharedArrayBuffer(env: &runtime.Env, sab_idx: u32): bool {
    flags := env.realm.SharedStoreFlags(SharedBufferStoreIdx(env, sab_idx))
    return (flags & trusted.StoreFlagResizable) != 0
}

/// Returns true when either an ArrayBuffer or SharedArrayBuffer is detached (always false for SharedArrayBuffer).
export IsAnyBufferDetached(env: &runtime.Env, buf_idx: u32): bool {
    if IsSharedArrayBufferCell(env, buf_idx) {
        return false
    }
    return IsDetachedBuffer(env, buf_idx)
}

/// Returns the current byte length of either an ArrayBuffer or SharedArrayBuffer (SeqCst for SAB).
export AnyBufferByteLength(env: &runtime.Env, buf_idx: u32): u64 {
    if IsSharedArrayBufferCell(env, buf_idx) {
        return SharedBufferByteLength(env, buf_idx)
    }
    return ArrayBufferByteLength(env, buf_idx)
}

/// Returns true when `buf_idx` (ArrayBuffer or SharedArrayBuffer) is fixed-length (not resizable / not growable).
export IsFixedLengthAnyBuffer(env: &runtime.Env, buf_idx: u32): bool {
    if IsSharedArrayBufferCell(env, buf_idx) {
        return !IsGrowableSharedArrayBuffer(env, buf_idx)
    }
    return IsFixedLengthArrayBuffer(env, buf_idx)
}

// ECMA-262 25.1.3.4 IsDetachedBuffer (sec-isdetachedbuffer)
/// Returns true when ArrayBuffer `buf_idx` is detached (`[[ArrayBufferData]]` is null).
export IsDetachedBuffer(env: &runtime.Env, buf_idx: u32): bool {
    // 1. If arrayBuffer.[[ArrayBufferData]] is null, return true. 2. Return false.
    return MetaDetached(ReadBufferMeta(env, buf_idx))
}

// ECMA-262 25.1.3.9 IsFixedLengthArrayBuffer (sec-isfixedlengtharraybuffer)
/// Returns true when ArrayBuffer `buf_idx` has no `[[ArrayBufferMaxByteLength]]` slot.
export IsFixedLengthArrayBuffer(env: &runtime.Env, buf_idx: u32): bool {
    // 1. If arrayBuffer has an [[ArrayBufferMaxByteLength]] internal slot, return false. 2. Return true.
    return !MetaResizable(ReadBufferMeta(env, buf_idx))
}

// ECMA-262 25.1.3.2 ArrayBufferByteLength (sec-arraybufferbytelength)
/// Returns the current `[[ArrayBufferByteLength]]` of non-detached ArrayBuffer `buf_idx`.
export ArrayBufferByteLength(env: &runtime.Env, buf_idx: u32): u64 {
    // 1-2. Return arrayBuffer.[[ArrayBufferByteLength]].
    meta := ReadBufferMeta(env, buf_idx)
    if MetaDetached(meta) {
        return 0
    }
    raw := MetaByteLen(meta)
    ext := ReadBufferExt(env, buf_idx)
    return if (ext & FlagBufferLenInWasmPages) != 0 { raw << 16 } else { raw }
}

// ECMA-262 25.1.3.5 DetachArrayBuffer (sec-detacharraybuffer)
/// Detaches ArrayBuffer `buf_idx`, clearing its backing store reference and setting length to 0.
/// Refuses (`return false`) if `[[ArrayBufferDetachKey]]` (`FlagBufferFixedDetachKey`) is set.
export DetachArrayBuffer(env: mut runtime.Env, buf_idx: u32): bool {
    // 1. If key is not present (undefined) and [[ArrayBufferDetachKey]] is fixed, refuse detach.
    if HasFixedDetachKey(&*env, buf_idx) {
        return false
    }
    // 2. Set arrayBuffer.[[ArrayBufferData]] to null and [[ArrayBufferByteLength]] to 0.
    meta := ReadBufferMeta(&*env, buf_idx)
    if MetaDetached(meta) {
        return true
    }
    next_meta := PackBufferMeta(0, MetaMaxByteLen(meta), true, MetaResizable(meta))
    if !WriteBufferMeta(&*env, buf_idx, next_meta) {
        return false
    }
    if !WriteBufferExt(&*env, buf_idx, 0) {
        return false
    }
    var h := runtime.HeapOf(mut *env.s)
    return h.StoreRef32(buf_idx, cage.ObjectHeaderBytes, cage.OffElements, 0)
}

/// Resizes resizable ArrayBuffer `buf_idx` in place to `new_len` (`0 <= new_len <= max_byte_len`).
export ResizeBufferInPlace(env: mut runtime.Env, buf_idx: u32, new_len: u64): bool {
    meta := ReadBufferMeta(&*env, buf_idx)
    ext := ReadBufferExt(&*env, buf_idx)
    if MetaDetached(meta) || !MetaResizable(meta) {
        return false
    }
    if (ext & FlagBufferWasmOwned) != 0 {
        return false
    }
    old_len := ArrayBufferByteLength(&*env, buf_idx)
    max_len := ArrayBufferMaxByteLength(&*env, buf_idx)
    if new_len > max_len {
        return false
    }
    if (ext & FlagBufferDataStore) != 0 {
        sv := env.realm.SharedStoreView(trusted.StoreIndex(raw: Trunc[u32](ext & BufferExtIdMask)))
        if new_len > sv.byte_len {
            return false
        }
        if new_len < old_len {
            _ = env.s.c.DataFill(sv.offset +% new_len, 0, old_len -% new_len)
        }
        if (ext & FlagBufferLenInWasmPages) != 0 {
            if (new_len & 0xFFFF) != 0 {
                return false
            }
            return WriteBufferMeta(&*env, buf_idx, PackBufferMeta(new_len >> 16, max_len >> 16, false, true))
        }
        return WriteBufferMeta(&*env, buf_idx, PackBufferMeta(new_len, max_len, false, true))
    }
    if (ext & FlagBufferExternalMem) != 0 {
        return false
    }
    store_idx := BufferStoreIdx(&*env, buf_idx)
    if store_idx != 0 {
        store_size := BufferStoreSize(&*env, store_idx)
        old_words := BufferStoreWords(old_len)
        new_words := BufferStoreWords(new_len)
        if new_len < old_len {
            // Zero any exposed tail bytes in the new last word before shrinking so a future grow reads zeros.
            rem := new_len & 3
            if rem != 0 && new_words > 0 {
                last_off := elements.StoreHeaderBytes +% (u64(new_words -% 1) << 2)
                keep_mask := (u32(1) << (rem << 3)) -% 1
                w := env.s.bt.CellLoadRef32(env.s.c, store_idx, store_size, last_off)
                if !env.s.bt.CellStoreRef32(env.s.c, store_idx, store_size, last_off, w & keep_mask) {
                    return false
                }
            }
            // AL7 requires every slot >= store length to be 0 before lowering OffStoreLength.
            var wi := new_words
            for wi < old_words {
                off := elements.StoreHeaderBytes +% (u64(wi) << 2)
                if !env.s.bt.CellStoreRef32(env.s.c, store_idx, store_size, off, 0) {
                    return false
                }
                wi = wi +% 1
            }
        }
        if !env.s.bt.CellStoreRef32(env.s.c, store_idx, elements.StoreHeaderBytes, elements.OffStoreLength, new_words) {
            return false
        }
    }
    return WriteBufferMeta(&*env, buf_idx, PackBufferMeta(new_len, max_len, false, true))
}

/// Reads 1 byte at byte offset `pos` from `LayoutInt32Store` `store_idx`.
export ReadByte(env: &runtime.Env, store_idx: u32, store_size: u64, pos: u64): u8 {
    off := elements.StoreHeaderBytes +% ((pos >> 2) << 2)
    w := env.s.bt.CellLoadRef32(env.s.c, store_idx, store_size, off)
    shift := (pos & 3) << 3
    return Trunc[u8]((w >> shift) & 0xFF)
}

/// Writes 1 byte `b` at byte offset `pos` into `LayoutInt32Store` `store_idx`.
export WriteByte(env: &runtime.Env, store_idx: u32, store_size: u64, pos: u64, b: u8): bool {
    off := elements.StoreHeaderBytes +% ((pos >> 2) << 2)
    shift := (pos & 3) << 3
    old := env.s.bt.CellLoadRef32(env.s.c, store_idx, store_size, off)
    next := (old & ~(u32(0xFF) << shift)) | (u32(b) << shift)
    return env.s.bt.CellStoreRef32(env.s.c, store_idx, store_size, off, next)
}

/// Reads an unsigned 16-bit value at `pos` from `store_idx` in little- or big-endian byte order.
export ReadU16(env: &runtime.Env, store_idx: u32, store_size: u64, pos: u64, little_endian: bool): u16 {
    b0 := u16(ReadByte(env, store_idx, store_size, pos))
    b1 := u16(ReadByte(env, store_idx, store_size, pos +% 1))
    if little_endian {
        return b0 | (b1 << 8)
    }
    return (b0 << 8) | b1
}

/// Writes an unsigned 16-bit value `v` at `pos` into `store_idx` in little- or big-endian byte order.
export WriteU16(env: &runtime.Env, store_idx: u32, store_size: u64, pos: u64, v: u16, little_endian: bool): bool {
    b0 := Trunc[u8](v & 0xFF)
    b1 := Trunc[u8]((v >> 8) & 0xFF)
    if little_endian {
        return WriteByte(env, store_idx, store_size, pos, b0) && WriteByte(env, store_idx, store_size, pos +% 1, b1)
    }
    return WriteByte(env, store_idx, store_size, pos, b1) && WriteByte(env, store_idx, store_size, pos +% 1, b0)
}

/// Byte-swaps a 32-bit unsigned integer between little- and big-endian.
Swap32(v: u32): u32 {
    return ((v & 0xFF) << 24) | ((v & 0xFF00) << 8) | ((v >> 8) & 0xFF00) | ((v >> 24) & 0xFF)
}

/// Reads an unsigned 32-bit value at `pos` from `store_idx` in little- or big-endian byte order.
export ReadU32(env: &runtime.Env, store_idx: u32, store_size: u64, pos: u64, little_endian: bool): u32 {
    if (pos & 3) == 0 {
        w := env.s.bt.CellLoadRef32(env.s.c, store_idx, store_size, elements.StoreHeaderBytes +% pos)
        return if little_endian { w } else { Swap32(w) }
    }
    b0 := u32(ReadByte(env, store_idx, store_size, pos))
    b1 := u32(ReadByte(env, store_idx, store_size, pos +% 1))
    b2 := u32(ReadByte(env, store_idx, store_size, pos +% 2))
    b3 := u32(ReadByte(env, store_idx, store_size, pos +% 3))
    if little_endian {
        return b0 | (b1 << 8) | (b2 << 16) | (b3 << 24)
    }
    return (b0 << 24) | (b1 << 16) | (b2 << 8) | b3
}

/// Writes an unsigned 32-bit value `v` at `pos` into `store_idx` in little- or big-endian byte order.
export WriteU32(env: &runtime.Env, store_idx: u32, store_size: u64, pos: u64, v: u32, little_endian: bool): bool {
    if (pos & 3) == 0 {
        w := if little_endian { v } else { Swap32(v) }
        return env.s.bt.CellStoreRef32(env.s.c, store_idx, store_size, elements.StoreHeaderBytes +% pos, w)
    }
    b0 := Trunc[u8](v & 0xFF)
    b1 := Trunc[u8]((v >> 8) & 0xFF)
    b2 := Trunc[u8]((v >> 16) & 0xFF)
    b3 := Trunc[u8]((v >> 24) & 0xFF)
    if little_endian {
        return WriteByte(env, store_idx, store_size, pos, b0) && WriteByte(env, store_idx, store_size, pos +% 1, b1) && WriteByte(env, store_idx, store_size, pos +% 2, b2) && WriteByte(env, store_idx, store_size, pos +% 3, b3)
    }
    return WriteByte(env, store_idx, store_size, pos, b3) && WriteByte(env, store_idx, store_size, pos +% 1, b2) && WriteByte(env, store_idx, store_size, pos +% 2, b1) && WriteByte(env, store_idx, store_size, pos +% 3, b0)
}

/// Reads an unsigned 64-bit value at `pos` from `store_idx` in little- or big-endian byte order.
export ReadU64(env: &runtime.Env, store_idx: u32, store_size: u64, pos: u64, little_endian: bool): u64 {
    lo := u64(ReadU32(env, store_idx, store_size, pos, little_endian))
    hi := u64(ReadU32(env, store_idx, store_size, pos +% 4, little_endian))
    if little_endian {
        return lo | (hi << 32)
    }
    return (lo << 32) | hi
}

/// Writes an unsigned 64-bit value `v` at `pos` into `store_idx` in little- or big-endian byte order.
export WriteU64(env: &runtime.Env, store_idx: u32, store_size: u64, pos: u64, v: u64, little_endian: bool): bool {
    lo := Trunc[u32](v & 0xFFFF_FFFF)
    hi := Trunc[u32]((v >> 32) & 0xFFFF_FFFF)
    if little_endian {
        return WriteU32(env, store_idx, store_size, pos, lo, true) && WriteU32(env, store_idx, store_size, pos +% 4, hi, true)
    }
    return WriteU32(env, store_idx, store_size, pos, hi, false) && WriteU32(env, store_idx, store_size, pos +% 4, lo, false)
}

Swap16(v: u16): u16 {
    return ((v & 0xFF) << 8) | ((v >> 8) & 0xFF)
}

Swap64(v: u64): u64 {
    return ((v & 0x0000_0000_0000_00FF) << 56) |
        ((v & 0x0000_0000_0000_FF00) << 40) |
        ((v & 0x0000_0000_00FF_0000) << 24) |
        ((v & 0x0000_0000_FF00_0000) << 8) |
        ((v >> 8) & 0x0000_0000_FF00_0000) |
        ((v >> 24) & 0x0000_0000_00FF_0000) |
        ((v >> 40) & 0x0000_0000_0000_FF00) |
        ((v >> 56) & 0x0000_0000_0000_00FF)
}

/// Reads 1 byte from a SharedArrayBuffer at data-cage byte offset `base_off + pos` via `shared_mem` (`04 14.3`).
export ReadSharedByte(env: &runtime.Env, base_off: u64, pos: u64): u8 {
    return shared_mem.Load8(env.s.c, base_off +% pos)
}

/// Writes 1 byte into a SharedArrayBuffer at data-cage byte offset `base_off + pos` via `shared_mem` (`04 14.3`).
export WriteSharedByte(env: &runtime.Env, base_off: u64, pos: u64, b: u8) {
    shared_mem.Store8(env.s.c, base_off +% pos, b)
}

/// Reads 16 bits from a SharedArrayBuffer via `shared_mem` (2-byte stub when aligned, 1-byte stubs otherwise; `04 14.3`).
export ReadSharedU16(env: &runtime.Env, base_off: u64, pos: u64, little_endian: bool): u16 {
    abs := base_off +% pos
    if (abs & 1) == 0 {
        w := shared_mem.Load16(env.s.c, abs)
        return if little_endian { w } else { Swap16(w) }
    }
    b0 := u16(shared_mem.Load8(env.s.c, abs))
    b1 := u16(shared_mem.Load8(env.s.c, abs +% 1))
    return if little_endian { b0 | (b1 << 8) } else { (b0 << 8) | b1 }
}

/// Writes 16 bits into a SharedArrayBuffer via `shared_mem` (2-byte stub when aligned, 1-byte stubs otherwise; `04 14.3`).
export WriteSharedU16(env: &runtime.Env, base_off: u64, pos: u64, v: u16, little_endian: bool) {
    abs := base_off +% pos
    if (abs & 1) == 0 {
        w := if little_endian { v } else { Swap16(v) }
        shared_mem.Store16(env.s.c, abs, w)
        return
    }
    b0 := Trunc[u8](v & 0xFF)
    b1 := Trunc[u8]((v >> 8) & 0xFF)
    if little_endian {
        shared_mem.Store8(env.s.c, abs, b0)
        shared_mem.Store8(env.s.c, abs +% 1, b1)
    } else {
        shared_mem.Store8(env.s.c, abs, b1)
        shared_mem.Store8(env.s.c, abs +% 1, b0)
    }
}

/// Reads 32 bits from a SharedArrayBuffer via `shared_mem` (4-byte stub when aligned, 1-byte stubs otherwise; `04 14.3`).
export ReadSharedU32(env: &runtime.Env, base_off: u64, pos: u64, little_endian: bool): u32 {
    abs := base_off +% pos
    if (abs & 3) == 0 {
        w := shared_mem.Load32(env.s.c, abs)
        return if little_endian { w } else { Swap32(w) }
    }
    b0 := u32(shared_mem.Load8(env.s.c, abs))
    b1 := u32(shared_mem.Load8(env.s.c, abs +% 1))
    b2 := u32(shared_mem.Load8(env.s.c, abs +% 2))
    b3 := u32(shared_mem.Load8(env.s.c, abs +% 3))
    if little_endian {
        return b0 | (b1 << 8) | (b2 << 16) | (b3 << 24)
    }
    return (b0 << 24) | (b1 << 16) | (b2 << 8) | b3
}

/// Writes 32 bits into a SharedArrayBuffer via `shared_mem` (4-byte stub when aligned, 1-byte stubs otherwise; `04 14.3`).
export WriteSharedU32(env: &runtime.Env, base_off: u64, pos: u64, v: u32, little_endian: bool) {
    abs := base_off +% pos
    if (abs & 3) == 0 {
        w := if little_endian { v } else { Swap32(v) }
        shared_mem.Store32(env.s.c, abs, w)
        return
    }
    b0 := Trunc[u8](v & 0xFF)
    b1 := Trunc[u8]((v >> 8) & 0xFF)
    b2 := Trunc[u8]((v >> 16) & 0xFF)
    b3 := Trunc[u8]((v >> 24) & 0xFF)
    if little_endian {
        shared_mem.Store8(env.s.c, abs, b0)
        shared_mem.Store8(env.s.c, abs +% 1, b1)
        shared_mem.Store8(env.s.c, abs +% 2, b2)
        shared_mem.Store8(env.s.c, abs +% 3, b3)
    } else {
        shared_mem.Store8(env.s.c, abs, b3)
        shared_mem.Store8(env.s.c, abs +% 1, b2)
        shared_mem.Store8(env.s.c, abs +% 2, b1)
        shared_mem.Store8(env.s.c, abs +% 3, b0)
    }
}

/// Reads 64 bits from a SharedArrayBuffer via `shared_mem` (8-byte stub when aligned, 1-byte stubs otherwise; `04 14.3`).
export ReadSharedU64(env: &runtime.Env, base_off: u64, pos: u64, little_endian: bool): u64 {
    abs := base_off +% pos
    if (abs & 7) == 0 {
        w := shared_mem.Load64(env.s.c, abs)
        return if little_endian { w } else { Swap64(w) }
    }
    var out: u64 = 0
    var k: u64 = 0
    for k < 8 {
        b := u64(shared_mem.Load8(env.s.c, abs +% k))
        if little_endian {
            out = out | (b << (k << 3))
        } else {
            out = (out << 8) | b
        }
        k = k +% 1
    }
    return out
}

/// Writes 64 bits into a SharedArrayBuffer via `shared_mem` (8-byte stub when aligned, 1-byte stubs otherwise; `04 14.3`).
export WriteSharedU64(env: &runtime.Env, base_off: u64, pos: u64, v: u64, little_endian: bool) {
    abs := base_off +% pos
    if (abs & 7) == 0 {
        w := if little_endian { v } else { Swap64(v) }
        shared_mem.Store64(env.s.c, abs, w)
        return
    }
    var k: u64 = 0
    for k < 8 {
        b := if little_endian {
            Trunc[u8]((v >> (k << 3)) & 0xFF)
        } else {
            Trunc[u8]((v >> ((7 -% k) << 3)) & 0xFF)
        }
        shared_mem.Store8(env.s.c, abs +% k, b)
        k = k +% 1
    }
}

// Range checks use the live byte length. The backing store can include spare
// capacity, alignment padding and bytes held for a future resize.
BufferRangeFits(length: u64, pos: u64, count: u64): bool {
    return pos <= length && count <= length -% pos
}

/// Copies `count` bytes from `src_buf[src_off..src_off+count]` to `dst_buf[dst_off..dst_off+count]` with BI3 polling.
/// Routes all SharedArrayBuffer reads/writes strictly through `oct_heap.shared_mem` (`04 14.3`, `14.5`).
export CopyBufferBytes(env: &runtime.Env, dst_buf: u32, dst_off: u64, src_buf: u32, src_off: u64, count: u64): word.Value {
    if count == 0 {
        return word.True
    }
    if !BufferRangeFits(AnyBufferByteLength(env, src_buf), src_off, count) ||
        !BufferRangeFits(AnyBufferByteLength(env, dst_buf), dst_off, count) {
        return word.Exc
    }
    dst_shared := IsSharedArrayBufferCell(env, dst_buf)
    src_shared := IsSharedArrayBufferCell(env, src_buf)
    if dst_shared && src_shared {
        dst_view := SharedBufferView(env, dst_buf)
        src_view := SharedBufferView(env, src_buf)
        dst_abs := dst_view.offset +% dst_off
        src_abs := src_view.offset +% src_off
        if dst_abs == src_abs {
            return word.True
        }
        if dst_abs > src_abs && (dst_abs -% src_abs) < count {
            var rem := count
            for rem > 0 {
                if rem < count && runtime.TermPending(env) {
                    return word.Term
                }
                step := if rem > 4096 { u64(4096) } else { rem }
                idx := rem -% step
                shared_mem.Copy8(env.s.c, dst_abs +% idx, src_abs +% idx, step)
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
            shared_mem.Copy8(env.s.c, dst_abs +% i, src_abs +% i, step)
            i = i +% step
        }
        return word.True
    }
    if dst_shared {
        dst_view := SharedBufferView(env, dst_buf)
        var i: u64 = 0
        for i < count {
            if (i & PollMask) == PollMask && runtime.TermPending(env) {
                return word.Term
            }
            b := ReadArrayBufferByte(env, src_buf, src_off +% i)
            shared_mem.Store8(env.s.c, dst_view.offset +% dst_off +% i, b)
            i = i +% 1
        }
        return word.True
    }
    if src_shared {
        src_view := SharedBufferView(env, src_buf)
        var i: u64 = 0
        for i < count {
            if (i & PollMask) == PollMask && runtime.TermPending(env) {
                return word.Term
            }
            b := shared_mem.Load8(env.s.c, src_view.offset +% src_off +% i)
            if !WriteArrayBufferByte(env, dst_buf, dst_off +% i, b) {
                return word.Exc
            }
            i = i +% 1
        }
        return word.True
    }
    if (ReadBufferExt(env, dst_buf) & (FlagBufferDataStore | FlagBufferExternalMem)) != 0 ||
        (ReadBufferExt(env, src_buf) & (FlagBufferDataStore | FlagBufferExternalMem)) != 0 {
        return CopyExtBufferBytes(env, dst_buf, dst_off, src_buf, src_off, count)
    }
    dst_store := BufferStoreIdx(env, dst_buf)
    src_store := BufferStoreIdx(env, src_buf)
    if dst_store == 0 || src_store == 0 {
        return word.Exc
    }
    dst_size := BufferStoreSize(env, dst_store)
    src_size := BufferStoreSize(env, src_store)
    return MoveHeapBytes(env, dst_store, dst_size, dst_off, src_store, src_size, src_off, count)
}

/// Copy untraced payload bytes in checked chunks. Choose direction across chunks as well
/// as within each move, so an overlapping set or copyWithin never clobbers unread bytes.
MoveHeapBytes(
    env: &runtime.Env,
    dst: u32,
    dst_size: u64,
    dst_off: u64,
    src: u32,
    src_size: u64,
    src_off: u64,
    count: u64,
): word.Value {
    if dst_off > dst_size || count > dst_size -% dst_off || src_off > src_size || count > src_size -% src_off {
        return word.Exc
    }
    backward := dst == src && dst_off > src_off && dst_off -% src_off < count
    var done: u64 = 0
    for done < count {
        rem := count -% done
        step := if rem > PollMask { PollMask +% 1 } else { rem }
        if step > PollMask && runtime.TermPending(env) {
            return word.Term
        }
        off := if backward { rem -% step } else { done }
        if !env.s.bt.MoveBufferBytes(env.s.c, dst, dst_size, elements.StoreHeaderBytes +% dst_off +% off,
            src, src_size, elements.StoreHeaderBytes +% src_off +% off, step) {
            return word.Exc
        }
        done = done +% step
    }
    return word.True
}

/// Decodes IEEE 754 binary16 `h` to `f64` (exact for every value; NaNs preserve NaN-ness for `word.Box`).
export Float16ToF64(h: u16): f64 {
    sign := u64((h >> 15) & 1) << 63
    exp := u64((h >> 10) & 0x1F)
    mant := u64(h & 0x3FF)
    if exp == 0 {
        if mant == 0 {
            return f64.FromBits(sign)
        }
        var m := mant
        var e: u64 = 1009
        for (m & 0x400) == 0 {
            m = m << 1
            e = e -% 1
        }
        return f64.FromBits(sign | (e << 52) | ((m & 0x3FF) << 42))
    }
    if exp == 31 {
        if mant == 0 {
            return f64.FromBits(sign | 0x7FF0_0000_0000_0000)
        }
        return math.Nan
    }
    return f64.FromBits(sign | ((exp +% 1008) << 52) | (mant << 42))
}

/// Encodes `f64` `x` to IEEE 754 binary16 with roundTiesToEven directly from binary64 bits (no double-rounding).
export F64ToFloat16(x: f64): u16 {
    b := x.Bits()
    sign := Trunc[u16]((b >> 48) & 0x8000)
    exp := Cast[int]((b >> 52) & 0x7FF)
    mant := b & 0x000F_FFFF_FFFF_FFFF
    if exp == 0x7FF {
        if mant != 0 {
            return 0x7E00
        }
        return sign | 0x7C00
    }
    if exp == 0 {
        return sign
    }
    unbiased := exp - 1023
    if unbiased < -25 {
        return sign
    }
    if unbiased > 15 {
        return sign | 0x7C00
    }
    sig53 := (u64(1) << 52) | mant
    if unbiased >= -14 {
        half_bit := u64(1) << 41
        rem := sig53 & ((u64(1) << 42) -% 1)
        var q := sig53 >> 42
        if rem > half_bit || (rem == half_bit && (q & 1) != 0) {
            q = q +% 1
        }
        var out_exp := unbiased + 15
        if q == 2048 {
            q = 1024
            out_exp += 1
        }
        if out_exp >= 31 {
            return sign | 0x7C00
        }
        return sign | (Trunc[u16](out_exp) << 10) | Trunc[u16](q & 0x3FF)
    }
    // Subnormal or underflow range: unbiased in [-25, -15].
    shift := 28 - unbiased
    q_sub := sig53 >> shift
    mask := (u64(1) << shift) -% 1
    rem_sub := sig53 & mask
    half_sub := u64(1) << (shift - 1)
    var rounded := q_sub
    if rem_sub > half_sub || (rem_sub == half_sub && (rounded & 1) != 0) {
        rounded = rounded +% 1
    }
    return sign | Trunc[u16](rounded)
}

/// Encodes `f64` `x` to IEEE 754 binary32 bits with canonical quiet NaN and overflow-to-infinity (no Cast panic).
export F64ToF32Bits(x: f64): u32 {
    if math.IsNan(x) {
        return 0x7FC0_0000
    }
    sign_bit := Trunc[u32]((x.Bits() >> 32) & 0x8000_0000)
    if x == 0.0 {
        return sign_bit
    }
    if math.IsInf(x) || math.Abs(x) >= f64.FromBits(0x47EF_FFFF_F000_0000) {
        return sign_bit | 0x7F80_0000
    }
    return Cast[f32](x).Bits()
}
