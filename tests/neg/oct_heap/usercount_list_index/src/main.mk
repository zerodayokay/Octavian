import oct_heap.trusted

/// Indexing a borrowed slice cannot move a guard out of an owning list (E0409).
export TwiceByIndex(a: &Alloc, gate: &trusted.AgentGate into a, sig: u64) {
    c := gate.TryAcquireUser(sig) else {
        return
    }
    var l := HeapList[trusted.UserCount].New(a)
    l.Push(a, c) else {
        c.Release()
        l.FreeEmpty(a)
        return
    }
    x := l.Items()[0]
    x.Release()
    l.FreeEach(a, fn(held: trusted.UserCount) { held.Release() })
}
