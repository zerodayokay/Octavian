// Why: all `SharedArrayBuffer` byte accesses must funnel through one audited module that enforces element alignment, cage bounds, and tear-free semantics.
// What: `Layer` and module-private helpers `Aligned`, `ElemOff`, `SpanOff`, `Fits`, and `DataView`.
// How: wraps the usable data cage in `std.atomic.SharedBytes` so mixed-width atomic operations avoid typed `Atomic[T]` aliasing while checking alignment and bounds first.

import cage
import std.atomic
import std.raw

/// Stub layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + cage.Layer()
}

// Aligned reports whether `addr` is a multiple of `width`, a power of two (A30).
Aligned(addr: u64, width: int): bool {
    return addr & (Cast[u64](width) - 1) == 0
}

// DataView forms the single audited `SharedBytes` view over `c`'s usable data cage.
// Backing with `[]atomic.Atomic[u8]` preserves shared interior mutability without aliasing `mut []u8`.
DataView(c: &cage.Cage): atomic.SharedBytes from c {
    unsafe "invariant: c.DataBase()..+c.DataUsableSize() is the usable data-cage range of this live linear Cage, kept alive by the from-c loan; every access is bounds- and alignment-checked by ElemOff/SpanOff and std.atomic.SharedBytes (A30, A31, C9); established by: Cage's private reservation fields and DataUsableSize" {
        bytes := raw.Slice[atomic.Atomic[u8]](raw.FromAddr[atomic.Atomic[u8]](Trunc[uint](c.DataBase())), Cast[int](c.DataUsableSize()))
        return atomic.SharedBytes.FromAtomic(bytes)
    }
}

// ElemOff masks `off` into the usable data cage (C9) and asserts A30 alignment to `width`.
// Because DataMask == DataUsableSize - 1, any aligned element of width <= 8 at `masked` stays inside the usable cage.
ElemOff(c: &cage.Cage, off: u64, width: int): int {
    masked := off & c.DataMask()
    // A typed array's byte offset is a multiple of its element size (ECMA-262 refuses others with a RangeError) and a
    // shared block starts on a page.
    // INVARIANT A30: so every element offset the builtins pass is aligned to width.
    Assert(Aligned(c.DataBase() +% masked, width))
    return Cast[int](masked)
}

// SpanOff masks `off` into the usable data cage, checks that `n` elements of `width` bytes fit inside the usable cage
// without overflow (C9, 14.5), and asserts A30 alignment.
SpanOff(c: &cage.Cage, off: u64, width: int, n: u64): int {
    masked := off & c.DataMask()
    // The builtins check a bulk range against the buffer's length before they call, and a buffer lies in the usable
    // data cage.
    // INVARIANT C9: so the range never runs past the usable data cage.
    Assert(Fits(masked, n, width, c.DataUsableSize()))
    // INVARIANT A30: every element offset is aligned to width.
    Assert(Aligned(c.DataBase() +% masked, width))
    return Cast[int](masked)
}

// Fits reports whether `n` elements of `width` bytes from cage offset `start` end at or before `usable`, without
// overflowing.
Fits(start: u64, n: u64, width: int, usable: u64): bool {
    return start <= usable && n <= (usable - start) / Cast[u64](width)
}
