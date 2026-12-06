import oct_heap.trusted
import std.coll

/// An arena container must refuse a linear guard (MKH-596, E0701).
export RejectArenaStore(a: &Arena, gate: &trusted.AgentGate into a, sig: u64) {
    var items := coll.Deque[trusted.UserCount].New(a)
    c := gate.TryAcquireUser(sig) else {
        return
    }
    items.Push(c) else {
        c.Release()
    }
}
