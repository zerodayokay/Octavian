import oct_heap.roots

/// A Heap cannot be zero-filled (it holds references and a `Cell`, so it is not zero-valid; K1; review F3; E0701).
export ZeroHeap(a: &Arena): OutOfMemory!int {
    hs := try a.Slice[roots.Heap](1)
    return hs.Len()
}
