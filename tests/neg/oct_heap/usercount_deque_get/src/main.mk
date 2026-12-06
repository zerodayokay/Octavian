import oct_heap.trusted
import std.coll

/// A shared lookup borrows a guard in an owning deque (E0409).
export TwiceByGet(a: &Alloc, gate: &trusted.AgentGate into a, sig: u64) {
    c := gate.TryAcquireUser(sig) else {
        return
    }
    var d := coll.HeapDeque[trusted.UserCount].New(a)
    d.Push(a, c) else {
        c.Release()
        d.FreeEmpty(a)
        return
    }
    if r := d.Get(0) {
        x := *r
        x.Release()
    }
    d.FreeEach(a, fn(held: trusted.UserCount) { held.Release() })
}
