import oct_heap.trusted

/// A reader of the backing-store table (typed arrays, DataView, JIT glue) holds it by `&` and cannot write a length:
/// SetByteLength and Update take the writers' `mut` (01 TA3; H12 perimeter review R4).
export Enlarge(t: &trusted.BackingStoreTable, idx: trusted.StoreIndex, len: u64): bool {
    return t.SetByteLength(idx, len)
}
