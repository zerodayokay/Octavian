// Why: Helios native frames contain both tagged JS values and raw `u32` cage indices at safepoints that GC must locate without per-safepoint heap allocation.
// What: `MapSlot`, `EncodeMapSlot`, `DecodeMapSlot`, `StackMaps`, and `StackMap`.
// How: lays out sorted return-PC offsets separately from map-index words and biased `(rbp_units << 1) | tagged` slot words for cache-friendly binary search.

// Table layout in the code object's trusted-space header (u32 words):
//   word 0          N, the number of safepoints
//   words 1..N      each safepoint's return-pc offset from code start, strictly ascending
//   words N+1..2N   each safepoint's map word index; identical maps share one entry
//   maps            slot count followed by slot words: ((rbp_units + 2^30) << 1) | tagged_bit
/// The bias added to a slot's offset in 8-byte units, so the 31-bit field holds offsets of -2^30 .. 2^30 - 1 units.
const SlotUnitBias: i64 = 0x4000_0000

/// One stack-map slot: where a live reference sits in a native JIT frame at a safepoint (CT3.2, CT3.3).
export struct MapSlot {
    /// The slot's byte offset from the frame base `rbp`, a multiple of 8 (negative for spill slots, A-11).
    export rbp_offset: i64
    /// True when the slot holds a tagged value word; false when it holds a bare u32 cage index (CT3.3).
    export tagged: bool
}

/// Encodes a slot word, or none when `rbp_offset` is not a multiple of 8 or lies outside the field's range.
export EncodeMapSlot(rbp_offset: i64, tagged: bool): ?u32 {
    if (rbp_offset & 7) != 0 {
        return none
    }
    biased := (rbp_offset >> 3) + SlotUnitBias
    if biased < 0 || biased >= 2 * SlotUnitBias {
        return none
    }
    tag: u32 = if tagged { 1 } else { 0 }
    return some((Cast[u32](biased) << 1) | tag)
}

/// Decodes a slot word.
export DecodeMapSlot(w: u32): MapSlot {
    return MapSlot(rbp_offset: (i64(w >> 1) - SlotUnitBias) << 3, tagged: (w & 1) != 0)
}

/// A code object's stack-map table over its words. Every read is bounded by the words' length, so a malformed table
/// yields no map, never a panic (G1).
export view struct StackMaps {
    words: []u32
}

/// The table over `words`.
export StackMaps.Of(words: []u32): StackMaps from words {
    return StackMaps(words: words)
}

/// The number of safepoints the table names: N, or 0 when the words cannot hold N pcs and N map indexes.
export StackMaps.Count(&self): int {
    if self.words.Len() == 0 {
        return 0
    }
    n := Cast[int](self.words[0])
    return if n <= (self.words.Len() - 1) >> 1 { n } else { 0 }
}

/// Returns the map of the safepoint whose return pc is `pc_offset` from the code object's start (CT1.5, CT3.2), or
/// none when no safepoint has that pc or the table is malformed: a binary search over the pc words, O(log N).
export StackMaps.Lookup(&self, pc_offset: u32): ?StackMap from self {
    n := self.Count()
    var lo := 0
    var hi := n
    for lo < hi {
        mid := lo + ((hi - lo) >> 1)
        at := self.words[1 + mid]
        if at == pc_offset {
            return self.MapAt(Cast[int](self.words[1 + n + mid]))
        }
        if at < pc_offset {
            lo = mid + 1
        } else {
            hi = mid
        }
    }
    return none
}

// The map whose count word is at index `m`, or none when it or its slots lie outside the table.
StackMaps.MapAt(&self, m: int): ?StackMap from self {
    len := self.words.Len()
    if m >= len {
        return none
    }
    first := m + 1
    count := Cast[int](self.words[m])
    if count > len - first {
        return none
    }
    return some(StackMap(slots: self.words[first..first + count]))
}

/// One safepoint's map: the slots holding live references (CT3.2).
export view struct StackMap {
    slots: []u32
}

/// The number of slots in the map.
export StackMap.Len(&self): int {
    return self.slots.Len()
}

/// Slot `i`, for `i` below Len().
export StackMap.Slot(&self, i: int): MapSlot {
    return DecodeMapSlot(self.slots[i])
}
