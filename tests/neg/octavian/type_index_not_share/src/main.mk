import octavian

Worker(index: &octavian.TypeSummaryIndex) {
    _ = index.Len()
}

/// A `TypeSummaryIndex` is a per-compile builder and is !Share, so tasks cannot use one together (E1002).
/// `Freeze` gives the `FrozenTypeSummaryIndex` they can share.
export BadShareTypeIndex(io: Io, a: &Arena) {
    var index := octavian.TypeSummaryIndex.New(a)
    scope s := io.Scope() {
        s.go Worker(&index)
    }
}
