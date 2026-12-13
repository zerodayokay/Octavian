// Why: An exception or profiler sample can contain many frames from
// the same source, and offsets count bytes rather than JS code units.
// What: One lazy source index shared by all frames of a script.
// How: Build on demand in the formatter's arena, never on every call,
// with raw WTF-8 source so even eval strings containing surrogates work.

import oct_front.prism

/// Per-script `prism.LineTable` cache eliminating repeated `O(S)` source scans per sample during profile
/// resolution. Keyed by `JobQueue.FnBodyEntryOf(fn_index).span_idx` so all functions in the same script share one
/// precomputed `LineTable` and resolve `(line, col)` in `O(log L)`.
export view struct LineTableCache {
    a: &Arena
    by_span: Map[int, prism.LineTable]
    builds: u64
    hits: u64
}

/// Creates an empty `LineTableCache` backed by `a`.
export LineTableCache.New(a: &Arena): LineTableCache from a {
    return LineTableCache(
        a: a,
        by_span: Map[int, prism.LineTable].New(a),
        builds: 0,
        hits: 0,
    )
}

/// Number of `prism.LineTable.FromBytes` builds performed (one per distinct script span).
export LineTableCache.Builds(&self): u64 {
    return self.builds
}

/// Number of cached `LineTable` hits.
export LineTableCache.Hits(&self): u64 {
    return self.hits
}

/// Resolves 1-based `(line, col)` for `src_off` in `fn_index`'s script source using cached `prism.LineTable` (`O(log L)`).
export LineTableCache.Lookup(
    mut self,
    jobs: &JobQueue,
    fn_index: u32,
    src_off: u32,
): OutOfMemory!?prism.LineCol {
    entry := jobs.FnBodyEntryOf(fn_index) else { return none }
    bytes := jobs.ScriptBytes(&entry) else { return none }
    span_idx := entry.span_idx
    if existing := self.by_span.Get(&span_idx) {
        self.hits = self.hits +% 1
        return some(existing.Lookup(bytes, src_off))
    }
    lt := try prism.LineTable.FromBytes(self.a, bytes)
    lc := lt.Lookup(bytes, src_off)
    try self.by_span.Set(span_idx, lt)
    self.builds = self.builds +% 1
    return some(lc)
}
