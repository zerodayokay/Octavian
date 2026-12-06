import oct_heap.trusted

/// An owning list of guards must move as a whole (E0401).
export TwiceByCopy(a: &Alloc, gate: &trusted.AgentGate into a, sig: u64) {
    c := gate.TryAcquireUser(sig) else {
        return
    }
    var l := HeapList[trusted.UserCount].New(a)
    l.Push(a, c) else {
        c.Release()
        l.FreeEmpty(a)
        return
    }
    second := l
    l.FreeEach(a, fn(held: trusted.UserCount) { held.Release() })
    second.FreeEach(a, fn(held: trusted.UserCount) { held.Release() })
}
