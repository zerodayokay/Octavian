import oct_heap.trusted

/// An agent block cannot be zero-filled (it is linear, so not zero-valid; K4, K5; review F3; E0701).
export ZeroBlock(a: &Arena): OutOfMemory!int {
    bs := try a.Slice[trusted.AgentBlock](1)
    return bs.Len()
}
