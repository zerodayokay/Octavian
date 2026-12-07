import oct_platform.vm
import std.raw

// Standalone non-moving WebAssembly linear memory backing (`plan/W1.md`, `L-677`).
// Reserves either a 10 GiB guard-page virtual region (`guarded: true`, `vm.WasmGuardBytes`, for zero-branch
// bounds-checked JIT loads/stores via the fault trap table) or an exact `max(1, max_pages) * 64 KiB` virtual
// region (`guarded: false`, for explicit-bounds mode). Commits `[0 .. pages * 64 KiB)` as `ReadWrite` and
// leaves `[byte_len .. reserved_bytes)` uncommitted `NoAccess`. All memory accesses reuse `cage_raw.mk`'s
// audited primitives so this file adds zero `unsafe` blocks (`L-570`).

/// WebAssembly linear-memory page size in bytes (64 KiB, Core 2.0 spec).
export const WasmPageBytes: u64 = 65_536

/// Maximum 32-bit WebAssembly linear-memory size in 64 KiB pages (65,536 pages = 4 GiB).
export const WasmMaxPages: u32 = 65_536

/// Non-moving WebAssembly linear memory reservation with in-place page growth and bounds-checked accessors.
/// Linear: must be ended with `Release()`, which returns the underlying OS virtual reservation.
export linear struct WasmLinearRegion {
    reservation: ?vm.Reservation
    base_addr: u64
    byte_len: u64
    pages: u32
    max_pages: u32
    reserved_bytes: u64
    guarded: bool
}

/// Reserves a standalone non-moving Wasm linear memory with `initial_pages` committed and growth up to `max_pages`
/// (`0 <= initial_pages <= max_pages <= WasmMaxPages`). When `guarded` is true, reserves 10 GiB (`vm.WasmGuardBytes`)
/// via `vm.Reservation.ReserveNative`; otherwise reserves `max(1, max_pages) * 65536` bytes via `vm.Reservation.ReserveRegion`.
/// Fails with `vm.RangeError` on invalid page limits or OS error on reservation/commit failure; never panics.
export NewWasmLinearRegion(initial_pages: u32, max_pages: u32, guarded: bool): vm.Error!WasmLinearRegion {
    if max_pages > WasmMaxPages || initial_pages > max_pages {
        fail vm.RangeError
    }
    res := if guarded {
        try vm.Reservation.ReserveNative(vm.WasmGuardBytes)
    } else {
        reserve_pages := if max_pages == 0 { u32(1) } else { max_pages }
        try vm.Reservation.ReserveRegion(u64(reserve_pages) *% WasmPageBytes)
    }
    init_bytes := u64(initial_pages) *% WasmPageBytes
    if init_bytes > 0 {
        res.Commit(0, init_bytes) else err {
            res.Release()
            fail err
        }
    }
    base := res.Base()
    reserved := res.Size()
    return WasmLinearRegion(
        reservation: some(res),
        base_addr: base,
        byte_len: init_bytes,
        pages: initial_pages,
        max_pages: max_pages,
        reserved_bytes: reserved,
        guarded: guarded,
    )
}

/// Releases the virtual reservation early in place (idempotent). Subsequent accesses return `none`/`false`
/// and `Grow` returns `none`; the linear wrapper still finishes cleanly via `Release()`.
export WasmLinearRegion.ReleaseBacking(mut self) {
    var empty: ?vm.Reservation = none
    Swap(mut self.reservation, mut empty)
    if r := empty {
        r.Release()
    }
    self.base_addr = 0
    self.byte_len = 0
    self.pages = 0
    self.reserved_bytes = 0
}

/// Releases the virtual reservation back to the OS, consuming this linear `WasmLinearRegion`.
export WasmLinearRegion.Release(self) {
    WasmLinearRegion(reservation, base_addr, byte_len, pages, max_pages, reserved_bytes, guarded) := self
    _ = base_addr
    _ = byte_len
    _ = pages
    _ = max_pages
    _ = reserved_bytes
    _ = guarded
    if r := reservation {
        r.Release()
    }
}

/// Returns the fixed 64 KiB-aligned base address of the linear memory, or 0 if backing was released.
export WasmLinearRegion.Base(&self): uint {
    return Trunc[uint](self.base_addr)
}

/// Returns the currently committed linear-memory byte length (`Pages() * 65536`).
export WasmLinearRegion.ByteLen(&self): u64 {
    return self.byte_len
}

/// Returns the current linear-memory size in 64 KiB Wasm pages (`0..=65536`).
export WasmLinearRegion.Pages(&self): u32 {
    return self.pages
}

/// Returns the maximum configured linear-memory size in 64 KiB Wasm pages (`0..=65536`).
export WasmLinearRegion.MaxPages(&self): u32 {
    return self.max_pages
}

/// Returns true iff this region holds a 10 GiB hardware-guarded reservation.
export WasmLinearRegion.IsGuarded(&self): bool {
    return self.guarded
}

/// Returns the total virtual reservation size in bytes (10 GiB when guarded, else `max(1, max_pages) * 65536`).
export WasmLinearRegion.ReservedBytes(&self): u64 {
    return self.reserved_bytes
}

/// Grows committed linear memory in place by `delta_pages` 64 KiB pages without moving `Base()`.
/// Newly committed pages are zero-filled by the OS and existing bytes remain intact.
/// Returns `some(old_pages)` on success, or `none` if growth exceeds `max_pages` / `WasmMaxPages` or OS commit fails.
export WasmLinearRegion.Grow(mut self, delta_pages: u32): ?u32 {
    if self.reservation.IsNone() {
        return none
    }
    old_pages := self.pages
    if delta_pages > self.max_pages -% old_pages {
        return none
    }
    if delta_pages == 0 {
        return some(old_pages)
    }
    old_bytes := self.byte_len
    add_bytes := u64(delta_pages) *% WasmPageBytes
    if old_bytes > self.reserved_bytes || add_bytes > (self.reserved_bytes -% old_bytes) {
        return none
    }
    if r := &self.reservation {
        r.Commit(old_bytes, add_bytes) else {
            return none
        }
    } else {
        return none
    }
    self.pages = old_pages +% delta_pages
    self.byte_len = old_bytes +% add_bytes
    return some(old_pages)
}

// Returns the virtual address of `[off, off + len)` if it lies within the live committed `byte_len`, else `none`.
WasmLinearRegion.CheckedAddr(&self, off: u64, len: u64): ?uint {
    if self.reservation.IsNone() || self.base_addr == 0 {
        return none
    }
    if off > self.byte_len || len > (self.byte_len -% off) {
        return none
    }
    return some(Trunc[uint](self.base_addr +% off))
}

/// Bounds-checked 1-byte load from `off`; returns `none` if out of bounds.
export WasmLinearRegion.LoadU8(&self, off: u64): ?u8 {
    addr := self.CheckedAddr(off, 1) else {
        return none
    }
    return some(Trunc[u8](CageReadData(addr, 1)))
}

/// Bounds-checked little-endian 2-byte load at arbitrary alignment from `off`; returns `none` if out of bounds.
export WasmLinearRegion.LoadU16(&self, off: u64): ?u16 {
    addr := self.CheckedAddr(off, 2) else {
        return none
    }
    return some(Trunc[u16](CageReadData(addr, 2)))
}

/// Bounds-checked little-endian 4-byte load at arbitrary alignment from `off`; returns `none` if out of bounds.
export WasmLinearRegion.LoadU32(&self, off: u64): ?u32 {
    addr := self.CheckedAddr(off, 4) else {
        return none
    }
    return some(Trunc[u32](CageReadData(addr, 4)))
}

/// Bounds-checked little-endian 8-byte load at arbitrary alignment from `off`; returns `none` if out of bounds.
export WasmLinearRegion.LoadU64(&self, off: u64): ?u64 {
    addr := self.CheckedAddr(off, 8) else {
        return none
    }
    return some(CageReadData(addr, 8))
}

/// Bounds-checked 1-byte store to `off`; returns `false` without writing if out of bounds.
export WasmLinearRegion.StoreU8(mut self, off: u64, val: u8): bool {
    addr := self.CheckedAddr(off, 1) else {
        return false
    }
    CageWriteData(addr, 1, u64(val))
    return true
}

/// Bounds-checked little-endian 2-byte store at arbitrary alignment to `off`; returns `false` if out of bounds.
export WasmLinearRegion.StoreU16(mut self, off: u64, val: u16): bool {
    addr := self.CheckedAddr(off, 2) else {
        return false
    }
    CageWriteData(addr, 2, u64(val))
    return true
}

/// Bounds-checked little-endian 4-byte store at arbitrary alignment to `off`; returns `false` if out of bounds.
export WasmLinearRegion.StoreU32(mut self, off: u64, val: u32): bool {
    addr := self.CheckedAddr(off, 4) else {
        return false
    }
    CageWriteData(addr, 4, u64(val))
    return true
}

/// Bounds-checked little-endian 8-byte store at arbitrary alignment to `off`; returns `false` if out of bounds.
export WasmLinearRegion.StoreU64(mut self, off: u64, val: u64): bool {
    addr := self.CheckedAddr(off, 8) else {
        return false
    }
    CageWriteData(addr, 8, val)
    return true
}

/// Bounds-checked copy from `src` into `[dst_off, dst_off + src.Len())`; returns `false` if out of bounds.
export WasmLinearRegion.CopyFromSlice(mut self, dst_off: u64, src: []u8): bool {
    n := Cast[u64](src.Len())
    dst := self.CheckedAddr(dst_off, n) else {
        return false
    }
    if n == 0 {
        return true
    }
    CageMoveBytes(dst, raw.Addr(raw.Data(src)), src.Len())
    return true
}

/// Bounds-checked copy from `[src_off, src_off + dst.Len())` into `dst`; returns `false` if out of bounds.
export WasmLinearRegion.CopyToSlice(&self, src_off: u64, dst: mut []u8): bool {
    n := Cast[u64](dst.Len())
    src := self.CheckedAddr(src_off, n) else {
        return false
    }
    if n == 0 {
        return true
    }
    CageMoveBytes(raw.Addr(raw.DataMut(dst)), src, dst.Len())
    return true
}

/// Bounds-checked overlap-safe copy (`memory.copy`) of `len` bytes from `src_off` to `dst_off`; returns `false` if out of bounds.
export WasmLinearRegion.CopyWithin(mut self, dst_off: u64, src_off: u64, len: u64): bool {
    dst := self.CheckedAddr(dst_off, len) else {
        return false
    }
    src := self.CheckedAddr(src_off, len) else {
        return false
    }
    if len == 0 {
        return true
    }
    CageMoveBytes(dst, src, Cast[int](len))
    return true
}

/// Bounds-checked byte fill (`memory.fill`) of `len` bytes at `dst_off` with `val`; returns `false` if out of bounds.
export WasmLinearRegion.Fill(mut self, dst_off: u64, val: u8, len: u64): bool {
    dst := self.CheckedAddr(dst_off, len) else {
        return false
    }
    if len == 0 {
        return true
    }
    CageFillBytes(dst, val, Cast[int](len))
    return true
}

/// Bounds-checked little-endian 16-byte SIMD128 load (`v128.load`) from `off` as `(lo, hi)`; returns `none` if out of bounds.
export WasmLinearRegion.LoadV128(&self, off: u64): ?(lo: u64, hi: u64) {
    addr := self.CheckedAddr(off, 16) else {
        return none
    }
    lo := CageReadData(addr, 8)
    hi := CageReadData(addr +% 8, 8)
    return some((lo: lo, hi: hi))
}

/// Bounds-checked little-endian 16-byte SIMD128 store (`v128.store`) of `(lo, hi)` to `off`; returns `false` if out of bounds.
export WasmLinearRegion.StoreV128(mut self, off: u64, lo: u64, hi: u64): bool {
    addr := self.CheckedAddr(off, 16) else {
        return false
    }
    CageWriteData(addr, 8, lo)
    CageWriteData(addr +% 8, 8, hi)
    return true
}
