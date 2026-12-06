// Why: non-shared ArrayBuffer, TypedArray, and DataView operations need fast element and bulk accessors inside the data cage without risking out-of-cage memory access.
// What: `Cage` data-cage accessors `DataLoad8`..`DataLoadF64`, `DataStore8`..`DataStoreF64`, `DataCopy`, `DataFill`, `DataRepeat`, `DataCopyIn`, and `DataCopyOut`.
// How: element accesses mask offsets into the power-of-two usable cage with a 64 KiB tail guard; bulk operations validate the full masked span against the usable cage and reject shared stores.

import std.math
import std.raw

// Element accesses use one masked load or store at `data_base + (offset & mask)`. Because the mask is one
// below the power-of-two usable size and the reservation extends 64 KiB past it, any access of w <= 8 bytes
// covers [a, a + w) inside the reservation (usable data cage or 64 KiB tail guard). Uncommitted or guard
// pages fault cleanly to status 71 via the fault filter. Multi-byte values are little-endian on every target.
// Bulk accessors verify the whole masked range against the usable data cage and return false outside it.
// The address of data-cage offset `off`, masked into the data cage.
Cage.DataAddr(&self, off: u64): uint {
    return Trunc[uint](self.data_addr +% (off & self.d_mask))
}

// ---- loads ----

/// Loads the byte at data-cage offset `off`.
export Cage.DataLoad8(&self, off: u64): u8 {
    return Trunc[u8](CageReadData(self.DataAddr(off), 1))
}

/// Loads the 2 bytes at data-cage offset `off`, little-endian, at any alignment.
export Cage.DataLoad16(&self, off: u64): u16 {
    return Trunc[u16](CageReadData(self.DataAddr(off), 2))
}

/// Loads the 4 bytes at data-cage offset `off`, little-endian, at any alignment (C9).
export Cage.DataLoad32(&self, off: u64): u32 {
    return Trunc[u32](CageReadData(self.DataAddr(off), 4))
}

/// Loads the 8 bytes at data-cage offset `off`, little-endian, at any alignment (C9).
export Cage.DataLoad64(&self, off: u64): u64 {
    return CageReadData(self.DataAddr(off), 8)
}

/// Loads the Float32 at data-cage offset `off` (C9; boxing canonicalizes NaNs, 01 TA5).
export Cage.DataLoadF32(&self, off: u64): f32 {
    return raw.F32From(self.DataLoad32(off))
}

/// Loads the Float64 at data-cage offset `off` (C9; boxing canonicalizes NaNs, 01 TA5).
export Cage.DataLoadF64(&self, off: u64): f64 {
    return raw.F64From(self.DataLoad64(off))
}

// ---- stores ----

/// Stores `v` into the byte at data-cage offset `off` (C9).
export Cage.DataStore8(&self, off: u64, v: u8) {
    CageWriteData(self.DataAddr(off), 1, u64(v))
}

/// Stores `v` into the 2 bytes at data-cage offset `off`, little-endian, at any alignment (C9).
export Cage.DataStore16(&self, off: u64, v: u16) {
    CageWriteData(self.DataAddr(off), 2, u64(v))
}

/// Stores `v` into the 4 bytes at data-cage offset `off`, little-endian, at any alignment (C9).
export Cage.DataStore32(&self, off: u64, v: u32) {
    CageWriteData(self.DataAddr(off), 4, u64(v))
}

/// Stores `v` into the 8 bytes at data-cage offset `off`, little-endian, at any alignment (C9).
export Cage.DataStore64(&self, off: u64, v: u64) {
    CageWriteData(self.DataAddr(off), 8, v)
}

/// Stores the Float32 `v`'s bits at data-cage offset `off` (C9; the caller canonicalizes a NaN, 01 TA5).
export Cage.DataStoreF32(&self, off: u64, v: f32) {
    self.DataStore32(off, raw.F32Bits(v))
}

/// Stores the Float64 `v`'s bits at data-cage offset `off` (C9; the caller canonicalizes a NaN, 01 TA5).
export Cage.DataStoreF64(&self, off: u64, v: f64) {
    self.DataStore64(off, raw.F64Bits(v))
}

// ---- bulk ----

// The address of the masked range [off, off + n) if it lies in the usable data cage and its length fits an int,
// else none (C9). Only the start is masked; the length is checked against what is left of the usable cage, so no
// offset or length, wrapping or not, reaches the tail guard. `start > d_usable` and the int bound cannot hold for
// Reserve's presets (start <= d_mask < d_usable <= 2^40); they keep the bound and the Cast local.
Cage.DataRange(&self, off: u64, n: u64): ?uint {
    start := off & self.d_mask
    if start > self.d_usable || n > (self.d_usable -% start) || n > 0x7FFF_FFFF_FFFF_FFFF {
        return none
    }
    return some(Trunc[uint](self.data_addr +% start))
}

/// Copies `n` bytes from data-cage offset `src` to `dst`, overlapping ranges as memmove does (`copyWithin`, `set`,
/// `slice`); false, copying nothing, when either masked range leaves the usable data cage (C9).
export Cage.DataCopy(&self, dst: u64, src: u64, n: u64): bool {
    d := self.DataRange(dst, n) else {
        return false
    }
    s := self.DataRange(src, n) else {
        return false
    }
    CageMoveBytes(d, s, Cast[int](n))
    return true
}

/// Stores `b` into `n` bytes from data-cage offset `dst` (`fill` of a 1-byte element, zeroing); false, writing
/// nothing, when the masked range leaves the usable data cage (C9).
export Cage.DataFill(&self, dst: u64, b: u8, n: u64): bool {
    d := self.DataRange(dst, n) else {
        return false
    }
    CageFillBytes(d, b, Cast[int](n))
    return true
}

// The longest copy DataRepeat makes (a multiple of every element width). Past it the pattern is copied from its first
// RepeatChunkBytes, which stay in L1/L2, instead of reading back half of what was written: a fill past the caches would
// otherwise move as many bytes from memory as it writes.
const RepeatChunkBytes: u64 = 65536

/// Stores the `width`-byte element at data-cage offset `dst` into the `count - 1` elements after it (`fill` of a
/// 2-, 4- or 8-byte element: the caller stores the first with DataStore16/32/64), by copies that double up to
/// RepeatChunkBytes, so a fill is O(log RepeatChunkBytes + n / RepeatChunkBytes) memcpy kernels. False, writing
/// nothing, for another width or when the masked range leaves the usable data cage (C9).
export Cage.DataRepeat(&self, dst: u64, width: u64, count: u64): bool {
    if width != 2 && width != 4 && width != 8 {
        return false
    }
    total := math.MulOverflow[u64](width, count)
    if total.overflow {
        return false
    }
    d := self.DataRange(dst, total.value) else {
        return false
    }
    var done := width
    for done < total.value {
        // chunk <= done, so source and destination are disjoint; done, the cap and the rest are multiples of width, so
        // each copy continues the pattern with whole elements.
        var chunk := if done < RepeatChunkBytes { done } else { RepeatChunkBytes }
        if chunk > total.value -% done {
            chunk = total.value -% done
        }
        CageMoveBytes(d +% Trunc[uint](done), d, Cast[int](chunk))
        done = done +% chunk
    }
    return true
}

/// Copies `src` into the data cage at offset `dst` (a host buffer's bytes copied in, XM6; the builtins' encoders);
/// false, copying nothing, when the masked range leaves the usable data cage (C9).
export Cage.DataCopyIn(&self, dst: u64, src: []u8): bool {
    n := Cast[u64](src.Len())
    if n == 0 {
        return true
    }
    d := self.DataRange(dst, n) else {
        return false
    }
    CageMoveBytes(d, raw.Addr(raw.Data(src)), src.Len())
    return true
}

/// Copies `dst.Len()` bytes from the data cage at offset `src` into `dst`; false, copying nothing, when the masked
/// range leaves the usable data cage (C9).
export Cage.DataCopyOut(&self, dst: mut []u8, src: u64): bool {
    n := Cast[u64](dst.Len())
    if n == 0 {
        return true
    }
    s := self.DataRange(src, n) else {
        return false
    }
    CageMoveBytes(raw.Addr(raw.DataMut(dst)), s, dst.Len())
    return true
}
