import octavian

Worker(h: &octavian.Heap) {
    _ = h.Marker()
}

/// Pure `import octavian` host test: &octavian.Heap cannot cross a task boundary (06-embedding.md B5 -> E1002).
export BadHeapAcrossTask(io: Io, h: &octavian.Heap) {
    scope s := io.Scope() {
        s.go Worker(h)
    }
}
