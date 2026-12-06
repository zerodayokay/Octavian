import oct_heap.trusted

/// A by-value loop cannot move guards out of a borrowed slice (E0409).
export TwiceByLoop(a: &Alloc, gate: &trusted.AgentGate into a, sig: u64) {
    c := gate.TryAcquireUser(sig) else {
        return
    }
    var l := HeapList[trusted.UserCount].New(a)
    l.Push(a, c) else {
        c.Release()
        l.FreeEmpty(a)
        return
    }
    for x in l.Items() {
        x.Release()
    }
    l.FreeEach(a, fn(held: trusted.UserCount) { held.Release() })
}
