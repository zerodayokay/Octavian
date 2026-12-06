import oct_heap.trusted

/// A shared lookup borrows a guard in an owning list (E0409).
export TwiceByGet(a: &Alloc, gate: &trusted.AgentGate into a, sig: u64) {
    c := gate.TryAcquireUser(sig) else {
        return
    }
    var l := HeapList[trusted.UserCount].New(a)
    l.Push(a, c) else {
        c.Release()
        l.FreeEmpty(a)
        return
    }
    if r := l.Get(0) {
        x := *r
        x.Release()
    }
    l.FreeEach(a, fn(held: trusted.UserCount) { held.Release() })
}
