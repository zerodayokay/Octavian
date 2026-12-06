import oct_heap.trusted

/// A page run is a plain value: a copy kept past its free names the run that takes those pages next, a cluster slab of
/// live verified images among them. Safe code cannot free one, so it cannot decommit what it does not own (verify-cap
/// review V10; E0204).
export FreeStaleCopy(pool: &trusted.TrustedPool, stale: trusted.PageRun): bool {
    pool.FreePages(stale) else {
        return false
    }
    return true
}
