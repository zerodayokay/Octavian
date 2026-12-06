// Why: bulk copy and fill on shared buffers must read and write each element whole at its natural width without touching neighboring bytes.
// What: `Copy8`, `Fill8`, `Copy16`, `Fill16`, `Copy32`, `Fill32`, `Copy64`, and `Fill64`.
// How: validates span alignment and usable data-cage bounds via `SpanOff` and delegates memmove-safe element copies and fills to `std.atomic.SharedBytes`.

import cage

/// Copies `n` 1-byte elements from data-cage offset `src` to `dst`; overlapping ranges move as memmove does (14.5).
export Copy8(c: &cage.Cage, dst: u64, src: u64, n: u64) {
    d := SpanOff(c, dst, 1, n)
    s := SpanOff(c, src, 1, n)
    v := DataView(c)
    v.Copy8(d, &v, s, Cast[int](n))
}

/// Stores `v` into `n` 1-byte elements from data-cage offset `dst` (`fill`, 14.5).
export Fill8(c: &cage.Cage, dst: u64, v: u8, n: u64) {
    d := SpanOff(c, dst, 1, n)
    DataView(c).Fill8(d, v, Cast[int](n))
}

/// Copies `n` 2-byte elements from data-cage offset `src` to `dst`; overlapping ranges move as memmove does (14.5).
export Copy16(c: &cage.Cage, dst: u64, src: u64, n: u64) {
    d := SpanOff(c, dst, 2, n)
    s := SpanOff(c, src, 2, n)
    v := DataView(c)
    v.Copy16(d, &v, s, Cast[int](n))
}

/// Stores `v` into `n` 2-byte elements from data-cage offset `dst` (`fill`, 14.5).
export Fill16(c: &cage.Cage, dst: u64, v: u16, n: u64) {
    d := SpanOff(c, dst, 2, n)
    DataView(c).Fill16(d, v, Cast[int](n))
}

/// Copies `n` 4-byte elements from data-cage offset `src` to `dst`; overlapping ranges move as memmove does (14.5).
export Copy32(c: &cage.Cage, dst: u64, src: u64, n: u64) {
    d := SpanOff(c, dst, 4, n)
    s := SpanOff(c, src, 4, n)
    v := DataView(c)
    v.Copy32(d, &v, s, Cast[int](n))
}

/// Stores `v` into `n` 4-byte elements from data-cage offset `dst` (`fill`, 14.5).
export Fill32(c: &cage.Cage, dst: u64, v: u32, n: u64) {
    d := SpanOff(c, dst, 4, n)
    DataView(c).Fill32(d, v, Cast[int](n))
}

/// Copies `n` 8-byte elements from data-cage offset `src` to `dst`; overlapping ranges move as memmove does (14.5).
export Copy64(c: &cage.Cage, dst: u64, src: u64, n: u64) {
    d := SpanOff(c, dst, 8, n)
    s := SpanOff(c, src, 8, n)
    v := DataView(c)
    v.Copy64(d, &v, s, Cast[int](n))
}

/// Stores `v` into `n` 8-byte elements from data-cage offset `dst` (`fill`, 14.5).
export Fill64(c: &cage.Cage, dst: u64, v: u64, n: u64) {
    d := SpanOff(c, dst, 8, n)
    DataView(c).Fill64(d, v, Cast[int](n))
}
