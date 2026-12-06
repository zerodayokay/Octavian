import oct_heap.trusted

/// A poke token cannot be zero-filled (it holds references, so it is not zero-valid): `Arena.Slice` here, and
/// `mem.Zeroed` from Mk cc2eefa1 on, refuse it (review F3; E0701).
export ZeroToken(a: &Arena): OutOfMemory!int {
    toks := try a.Slice[trusted.AgentPoke](1)
    return toks.Len()
}
