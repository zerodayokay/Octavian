import oct_heap.trusted
import std.coll

/// An owning deque of guards must move as a whole (E0401).
export TwiceByCopy(a: &Alloc, gate: &trusted.AgentGate into a, sig: u64) {
    c := gate.TryAcquireUser(sig) else {
        return
    }
    var d := coll.HeapDeque[trusted.UserCount].New(a)
    d.Push(a, c) else {
        c.Release()
        d.FreeEmpty(a)
        return
    }
    second := d
    d.FreeEach(a, fn(held: trusted.UserCount) { held.Release() })
    second.FreeEach(a, fn(held: trusted.UserCount) { held.Release() })
}
