import oct_heap.trusted

/// A guard cannot be zero-filled by `Arena.Slice` either: no slice of forged counts (C1u review; E0701).
export ZeroCounts(a: &Arena): OutOfMemory!int {
    cs := try a.Slice[trusted.UserCount](1)
    return cs.Len()
}
