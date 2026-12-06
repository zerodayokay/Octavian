import oct_heap.trusted

/// The agent's views are unique: binding them moves them, so no copy reaches the tail beside the original's Cx
/// (`trusted.LendAgent`; review F3; E0401).
export CopyViews(b: mut trusted.AgentBlock) {
    var ag := b.Split()
    var other := ag
    c := ag.CxMut()
    other.TailMut().MarkTerminated()
    c.vm_sp = 0
}
