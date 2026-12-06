import oct_heap.trusted

/// The agent's views cannot be zero-filled (they hold references, so they are not zero-valid; K4; review F3; E0701).
export ZeroViews(a: &Arena): OutOfMemory!int {
    vs := try a.Slice[trusted.Agent](1)
    return vs.Len()
}
