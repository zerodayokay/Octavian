import oct_heap.trusted

/// A module other than oct_heap.trusted cannot take a VerifyCap apart to rebind it (LB7, E0204).
export Peek(cap: trusted.VerifyCap): u64 {
    trusted.VerifyCap(base) := cap
    return base
}
