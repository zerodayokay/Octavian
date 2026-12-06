import oct_heap.trusted

/// A holder of `&VerifyCap` (the verifier) cannot keep a token of its own beyond the loan (LB7, E0409).
export Keep(cap: &trusted.VerifyCap): trusted.VerifyCap {
    return *cap
}
