import oct_heap.trusted

/// Retiring is the owning structure's step for a run it replaced (L-215): a stranger retiring a live run of another
/// structure would strand it, so safe code cannot call it (verify-cap review V10; E0204).
export RetireOthers(pool: &trusted.TrustedPool, run: trusted.PageRun): bool {
    pool.RetireRun(run) else {
        return false
    }
    return true
}
