import oct_heap.trusted

/// The space's retire is the pool's, one level down: safe code cannot retire a run it does not own (verify-cap review
/// V10; E0204).
export RetireOthers(ts: mut trusted.TrustedSpace, run: trusted.PageRun): bool {
    ts.RetireRun(run) else {
        return false
    }
    return true
}
