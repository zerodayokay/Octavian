import oct_heap.trusted

/// A boxed guard is not dropped by the box's `Free`: `Take` gives it back for its `Release` (C1u review; E0701).
export BoxCount(a: &Alloc, gate: &trusted.AgentGate, sig: u64): OutOfMemory!void {
    c := gate.TryAcquireUser(sig) else {
        return
    }
    b := try Box[trusted.UserCount].New(a, c)
    b.Free(a)
}
