// Why: SharedArrayBuffer and Atomics single-element operations require tear-free aligned reads, stores, and sequentially consistent RMWs across 1-, 2-, 4-, and 8-byte widths.
// What: `Load{8,16,32,64}`, `Store{8,16,32,64}`, `LoadSeqCst{8,16,32,64}`, `StoreSeqCst{8,16,32,64}`, `Exchange{8,16,32,64}`, `Add{8,16,32,64}`, `Sub{8,16,32,64}`, `And{8,16,32,64}`, `Or{8,16,32,64}`, `Xor{8,16,32,64}`, and `CompareExchange{8,16,32,64}`.
// How: validates alignment and cage bounds through `ElemOff` and delegates every operation to `std.atomic.SharedBytes` with zero `unsafe` blocks in this file.

import cage
import std.atomic

// ---- 1-byte elements ----

/// Unordered load of the 1-byte element at `off` (`ta[i]` get, 14.3).
export Load8(c: &cage.Cage, off: u64): u8 {
    // unordered; ECMA-262 29.11 tear-free shared typed-array read
    return DataView(c).Load8(ElemOff(c, off, 1), atomic.Unordered)
}

/// Unordered store of `v` into the 1-byte element at `off` (`ta[i]` set, 14.3).
export Store8(c: &cage.Cage, off: u64, v: u8) {
    // unordered; ECMA-262 29.11 tear-free shared typed-array write
    DataView(c).Store8(ElemOff(c, off, 1), v, atomic.Unordered)
}

/// `Atomics.load` of the 1-byte element at `off` (seq-cst, A32).
export LoadSeqCst8(c: &cage.Cage, off: u64): u8 {
    // seq_cst; pairs with seq_cst Atomics operations on the same shared bytes
    return DataView(c).Load8(ElemOff(c, off, 1), atomic.SeqCst)
}

/// `Atomics.store` of `v` into the 1-byte element at `off` (seq-cst, A32).
export StoreSeqCst8(c: &cage.Cage, off: u64, v: u8) {
    // seq_cst; pairs with seq_cst Atomics operations on the same shared bytes
    DataView(c).Store8(ElemOff(c, off, 1), v, atomic.SeqCst)
}

/// `Atomics.exchange`: stores `v` into the 1-byte element at `off` and returns the old value.
export Exchange8(c: &cage.Cage, off: u64, v: u8): u8 {
    return DataView(c).Swap8(ElemOff(c, off, 1), v)
}

/// `Atomics.add` on the 1-byte element at `off`: seq-cst read-modify-write; returns the old value.
export Add8(c: &cage.Cage, off: u64, v: u8): u8 {
    return DataView(c).FetchAdd8(ElemOff(c, off, 1), v)
}

/// `Atomics.sub` on the 1-byte element at `off`: seq-cst read-modify-write; returns the old value.
export Sub8(c: &cage.Cage, off: u64, v: u8): u8 {
    return DataView(c).FetchSub8(ElemOff(c, off, 1), v)
}

/// `Atomics.and` on the 1-byte element at `off`: seq-cst read-modify-write; returns the old value.
export And8(c: &cage.Cage, off: u64, v: u8): u8 {
    return DataView(c).FetchAnd8(ElemOff(c, off, 1), v)
}

/// `Atomics.or` on the 1-byte element at `off`: seq-cst read-modify-write; returns the old value.
export Or8(c: &cage.Cage, off: u64, v: u8): u8 {
    return DataView(c).FetchOr8(ElemOff(c, off, 1), v)
}

/// `Atomics.xor` on the 1-byte element at `off`: seq-cst read-modify-write; returns the old value.
export Xor8(c: &cage.Cage, off: u64, v: u8): u8 {
    return DataView(c).FetchXor8(ElemOff(c, off, 1), v)
}

/// `Atomics.compareExchange` on the 1-byte element at `off`: stores `replacement` if it holds `expected`; returns the old value.
export CompareExchange8(c: &cage.Cage, off: u64, expected: u8, replacement: u8): u8 {
    return DataView(c).CompareExchange8(ElemOff(c, off, 1), expected, replacement).value
}

// ---- 2-byte elements ----

/// Unordered load of the 2-byte element at `off` (`ta[i]` get, 14.3).
export Load16(c: &cage.Cage, off: u64): u16 {
    // unordered; ECMA-262 29.11 tear-free shared typed-array read
    return DataView(c).Load16(ElemOff(c, off, 2), atomic.Unordered)
}

/// Unordered store of `v` into the 2-byte element at `off` (`ta[i]` set, 14.3).
export Store16(c: &cage.Cage, off: u64, v: u16) {
    // unordered; ECMA-262 29.11 tear-free shared typed-array write
    DataView(c).Store16(ElemOff(c, off, 2), v, atomic.Unordered)
}

/// `Atomics.load` of the 2-byte element at `off` (seq-cst, A32).
export LoadSeqCst16(c: &cage.Cage, off: u64): u16 {
    // seq_cst; pairs with seq_cst Atomics operations on the same shared bytes
    return DataView(c).Load16(ElemOff(c, off, 2), atomic.SeqCst)
}

/// `Atomics.store` of `v` into the 2-byte element at `off` (seq-cst, A32).
export StoreSeqCst16(c: &cage.Cage, off: u64, v: u16) {
    // seq_cst; pairs with seq_cst Atomics operations on the same shared bytes
    DataView(c).Store16(ElemOff(c, off, 2), v, atomic.SeqCst)
}

/// `Atomics.exchange`: stores `v` into the 2-byte element at `off` and returns the old value.
export Exchange16(c: &cage.Cage, off: u64, v: u16): u16 {
    return DataView(c).Swap16(ElemOff(c, off, 2), v)
}

/// `Atomics.add` on the 2-byte element at `off`: seq-cst read-modify-write; returns the old value.
export Add16(c: &cage.Cage, off: u64, v: u16): u16 {
    return DataView(c).FetchAdd16(ElemOff(c, off, 2), v)
}

/// `Atomics.sub` on the 2-byte element at `off`: seq-cst read-modify-write; returns the old value.
export Sub16(c: &cage.Cage, off: u64, v: u16): u16 {
    return DataView(c).FetchSub16(ElemOff(c, off, 2), v)
}

/// `Atomics.and` on the 2-byte element at `off`: seq-cst read-modify-write; returns the old value.
export And16(c: &cage.Cage, off: u64, v: u16): u16 {
    return DataView(c).FetchAnd16(ElemOff(c, off, 2), v)
}

/// `Atomics.or` on the 2-byte element at `off`: seq-cst read-modify-write; returns the old value.
export Or16(c: &cage.Cage, off: u64, v: u16): u16 {
    return DataView(c).FetchOr16(ElemOff(c, off, 2), v)
}

/// `Atomics.xor` on the 2-byte element at `off`: seq-cst read-modify-write; returns the old value.
export Xor16(c: &cage.Cage, off: u64, v: u16): u16 {
    return DataView(c).FetchXor16(ElemOff(c, off, 2), v)
}

/// `Atomics.compareExchange` on the 2-byte element at `off`: stores `replacement` if it holds `expected`; returns the old value.
export CompareExchange16(c: &cage.Cage, off: u64, expected: u16, replacement: u16): u16 {
    return DataView(c).CompareExchange16(ElemOff(c, off, 2), expected, replacement).value
}

// ---- 4-byte elements ----

/// Unordered load of the 4-byte element at `off` (`ta[i]` get, 14.3).
export Load32(c: &cage.Cage, off: u64): u32 {
    // unordered; ECMA-262 29.11 tear-free shared typed-array read
    return DataView(c).Load32(ElemOff(c, off, 4), atomic.Unordered)
}

/// Unordered store of `v` into the 4-byte element at `off` (`ta[i]` set, 14.3).
export Store32(c: &cage.Cage, off: u64, v: u32) {
    // unordered; ECMA-262 29.11 tear-free shared typed-array write
    DataView(c).Store32(ElemOff(c, off, 4), v, atomic.Unordered)
}

/// `Atomics.load` of the 4-byte element at `off` (seq-cst, A32).
export LoadSeqCst32(c: &cage.Cage, off: u64): u32 {
    // seq_cst; pairs with seq_cst Atomics operations on the same shared bytes
    return DataView(c).Load32(ElemOff(c, off, 4), atomic.SeqCst)
}

/// `Atomics.store` of `v` into the 4-byte element at `off` (seq-cst, A32).
export StoreSeqCst32(c: &cage.Cage, off: u64, v: u32) {
    // seq_cst; pairs with seq_cst Atomics operations on the same shared bytes
    DataView(c).Store32(ElemOff(c, off, 4), v, atomic.SeqCst)
}

/// `Atomics.exchange`: stores `v` into the 4-byte element at `off` and returns the old value.
export Exchange32(c: &cage.Cage, off: u64, v: u32): u32 {
    return DataView(c).Swap32(ElemOff(c, off, 4), v)
}

/// `Atomics.add` on the 4-byte element at `off`: seq-cst read-modify-write; returns the old value.
export Add32(c: &cage.Cage, off: u64, v: u32): u32 {
    return DataView(c).FetchAdd32(ElemOff(c, off, 4), v)
}

/// `Atomics.sub` on the 4-byte element at `off`: seq-cst read-modify-write; returns the old value.
export Sub32(c: &cage.Cage, off: u64, v: u32): u32 {
    return DataView(c).FetchSub32(ElemOff(c, off, 4), v)
}

/// `Atomics.and` on the 4-byte element at `off`: seq-cst read-modify-write; returns the old value.
export And32(c: &cage.Cage, off: u64, v: u32): u32 {
    return DataView(c).FetchAnd32(ElemOff(c, off, 4), v)
}

/// `Atomics.or` on the 4-byte element at `off`: seq-cst read-modify-write; returns the old value.
export Or32(c: &cage.Cage, off: u64, v: u32): u32 {
    return DataView(c).FetchOr32(ElemOff(c, off, 4), v)
}

/// `Atomics.xor` on the 4-byte element at `off`: seq-cst read-modify-write; returns the old value.
export Xor32(c: &cage.Cage, off: u64, v: u32): u32 {
    return DataView(c).FetchXor32(ElemOff(c, off, 4), v)
}

/// `Atomics.compareExchange` on the 4-byte element at `off`: stores `replacement` if it holds `expected`; returns the old value.
export CompareExchange32(c: &cage.Cage, off: u64, expected: u32, replacement: u32): u32 {
    return DataView(c).CompareExchange32(ElemOff(c, off, 4), expected, replacement).value
}

// ---- 8-byte elements ----

/// Unordered load of the 8-byte element at `off` (`ta[i]` get, 14.3).
export Load64(c: &cage.Cage, off: u64): u64 {
    // unordered; ECMA-262 29.11 tear-free shared typed-array read
    return DataView(c).Load64(ElemOff(c, off, 8), atomic.Unordered)
}

/// Unordered store of `v` into the 8-byte element at `off` (`ta[i]` set, 14.3).
export Store64(c: &cage.Cage, off: u64, v: u64) {
    // unordered; ECMA-262 29.11 tear-free shared typed-array write
    DataView(c).Store64(ElemOff(c, off, 8), v, atomic.Unordered)
}

/// `Atomics.load` of the 8-byte element at `off` (seq-cst, A32).
export LoadSeqCst64(c: &cage.Cage, off: u64): u64 {
    // seq_cst; pairs with seq_cst Atomics operations on the same shared bytes
    return DataView(c).Load64(ElemOff(c, off, 8), atomic.SeqCst)
}

/// `Atomics.store` of `v` into the 8-byte element at `off` (seq-cst, A32).
export StoreSeqCst64(c: &cage.Cage, off: u64, v: u64) {
    // seq_cst; pairs with seq_cst Atomics operations on the same shared bytes
    DataView(c).Store64(ElemOff(c, off, 8), v, atomic.SeqCst)
}

/// `Atomics.exchange`: stores `v` into the 8-byte element at `off` and returns the old value.
export Exchange64(c: &cage.Cage, off: u64, v: u64): u64 {
    return DataView(c).Swap64(ElemOff(c, off, 8), v)
}

/// `Atomics.add` on the 8-byte element at `off`: seq-cst read-modify-write; returns the old value.
export Add64(c: &cage.Cage, off: u64, v: u64): u64 {
    return DataView(c).FetchAdd64(ElemOff(c, off, 8), v)
}

/// `Atomics.sub` on the 8-byte element at `off`: seq-cst read-modify-write; returns the old value.
export Sub64(c: &cage.Cage, off: u64, v: u64): u64 {
    return DataView(c).FetchSub64(ElemOff(c, off, 8), v)
}

/// `Atomics.and` on the 8-byte element at `off`: seq-cst read-modify-write; returns the old value.
export And64(c: &cage.Cage, off: u64, v: u64): u64 {
    return DataView(c).FetchAnd64(ElemOff(c, off, 8), v)
}

/// `Atomics.or` on the 8-byte element at `off`: seq-cst read-modify-write; returns the old value.
export Or64(c: &cage.Cage, off: u64, v: u64): u64 {
    return DataView(c).FetchOr64(ElemOff(c, off, 8), v)
}

/// `Atomics.xor` on the 8-byte element at `off`: seq-cst read-modify-write; returns the old value.
export Xor64(c: &cage.Cage, off: u64, v: u64): u64 {
    return DataView(c).FetchXor64(ElemOff(c, off, 8), v)
}

/// `Atomics.compareExchange` on the 8-byte element at `off`: stores `replacement` if it holds `expected`; returns the old value.
export CompareExchange64(c: &cage.Cage, off: u64, expected: u64, replacement: u64): u64 {
    return DataView(c).CompareExchange64(ElemOff(c, off, 8), expected, replacement).value
}
