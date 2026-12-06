// Why: the verifier needs dynamically resizable u64 word bitsets that reuse scratch capacity across
// records.
//
// What: Refill, WordsFor, WordBitset, and SetWordBit/HasWordBit/CopyWords/OrWords/AndWords/EqualWords
// helpers.
//
// How: stores packed 64-bit words in List[u64] buffers and provides exact word-count sizing and
// bitwise set operations.

import std.math

// Resets `l` to `n` copies of `val`, keeping its capacity: the verifier's scratch bitsets and arrays, sized afresh
// for each record. `n` is never negative (List.Resize panics on it): every caller passes a list length, a bit count,
// a widened unsigned field, or sums and products of those.
Refill[T: Plain](l: mut List[T], n: int, val: T into l): OutOfMemory!void {
    l.Clear()
    try l.Resize(n, val)
}

// The number of 64-bit words that hold `bits` bits.
WordsFor(bits: int): int {
    return (bits + 63) / 64
}

// Whether bit `i` of `w` is set; `i` must be below 64 * w.Len().
HasBit(w: []u64, i: int): bool {
    return (w[i >> 6] >> (i & 63)) & 1 != 0
}

// Sets bit `i` of `w`; `i` must be below 64 * w.Len().
SetBit(w: mut []u64, i: int) {
    w[i >> 6] = w[i >> 6] | (u64(1) << (i & 63))
}

// Clears bit `i` of `w`; `i` must be below 64 * w.Len().
ClearBit(w: mut []u64, i: int) {
    w[i >> 6] = w[i >> 6] & ~(u64(1) << (i & 63))
}

// Whether any bit in [lo, hi) of `w` is set; hi must be at most 64 * w.Len(). O((hi - lo) / 64).
AnyInRange(w: []u64, lo: int, hi: int): bool {
    if lo >= hi {
        return false
    }
    first := lo >> 6
    last := (hi - 1) >> 6
    lo_mask := ~u64(0) << (lo & 63)
    hi_mask := ~u64(0) >> (63 - ((hi - 1) & 63))
    if first == last {
        return w[first] & lo_mask & hi_mask != 0
    }
    if w[first] & lo_mask != 0 || w[last] & hi_mask != 0 {
        return true
    }
    for k in (first + 1)..last {
        if w[k] != 0 {
            return true
        }
    }
    return false
}

// ORs `src` into `dst` word by word; returns whether `dst` gained a bit. Equal lengths.
OrInto(dst: mut []u64, src: []u64): bool {
    var grew := false
    for k in 0..dst.Len() {
        merged := dst[k] | src[k]
        if merged != dst[k] {
            dst[k] = merged
            grew = true
        }
    }
    return grew
}

// The number of set bits of `w` below bit `i`, from `rank`, the per-word prefix counts.
RankOf(w: []u64, rank: []u32, i: int): int {
    below := w[i >> 6] & ((u64(1) << (i & 63)) - 1)
    return int(rank[i >> 6]) + math.OnesCount64(below)
}

// Fills `rank` with the set bits of `w` before each word.
BuildRank(w: []u64, rank: mut List[u32]): OutOfMemory!void {
    rank.Clear()
    var total: u32 = 0
    for word in w {
        try rank.Push(total)
        total += Trunc[u32](math.OnesCount64(word))
    }
}

// The number of set bits of `w`.
CountBits(w: []u64): int {
    var total := 0
    for word in w {
        total += math.OnesCount64(word)
    }
    return total
}
