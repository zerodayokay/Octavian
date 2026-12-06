import oct_heap.trusted

/// A VerifyCap cannot be zero-filled out of an arena: it is linear, so not zero-valid (LB7, E0701).
export Zeroed(a: &Arena): OutOfMemory!int {
    caps := try a.Slice[trusted.VerifyCap](1)
    return caps.Len()
}
