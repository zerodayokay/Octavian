// Why: Defines the immutable, sorted code-range snapshot used to map a JIT program counter back to its cluster and code object.
// What: `CodeRange` and `CodeMapSnapshot` (`Of`, `Len`, `Lookup`).
// How: Validates sorted, non-empty, non-overlapping `[start, end)` ranges once in `Of`, enabling allocation-free `O(log n)` binary search in `Lookup`.

/// One code object's range in the code map: generated code in `[start, end)`, its code-object index, and the
/// id of the cluster that owns it.
export struct CodeRange {
    /// First byte of the code object's machine code.
    export start: u64
    /// One past its last byte.
    export end: u64
    /// Its code-object index in the cluster's code table.
    export code_index: u32
    /// The cluster whose code table names it.
    export cluster_id: u32
}

/// A code-map snapshot: a view over ranges sorted by `start`, each non-empty and none overlapping the next, so a pc
/// lies in at most one of them. Built only by `CodeMapSnapshot.Of`, which checks that order once, so a lookup is a
/// binary search with no further checks.
export view struct CodeMapSnapshot {
    ranges: []CodeRange
}

/// Returns the snapshot over `ranges`, or none unless every range is non-empty and ends at or before the next one's
/// start. O(n), once per published snapshot.
export CodeMapSnapshot.Of(ranges: []CodeRange): ?CodeMapSnapshot from ranges {
    n := ranges.Len()
    for i in 0..n {
        r := ranges[i]
        if r.start >= r.end {
            return none
        }
        if i + 1 < n && r.end > ranges[i + 1].start {
            return none
        }
    }
    return some(CodeMapSnapshot(ranges: ranges))
}

/// Returns the number of ranges in the snapshot.
export CodeMapSnapshot.Len(&self): int {
    return self.ranges.Len()
}

/// Returns the range holding `pc`, or none when `pc` is in no code object: a binary search for the last range
/// starting at or below `pc`, then one compare with its end. O(log n), no allocation.
export CodeMapSnapshot.Lookup(&self, pc: u64): ?CodeRange {
    var lo := 0
    var hi := self.ranges.Len()
    for lo < hi {
        mid := lo + ((hi - lo) >> 1)
        if self.ranges[mid].start <= pc {
            lo = mid + 1
        } else {
            hi = mid
        }
    }
    if lo == 0 {
        return none
    }
    r := self.ranges[lo - 1]
    if pc < r.end {
        return some(r)
    }
    return none
}
