import oct_heap.trusted

/// The views' tail held before their Cx is taken: either order is refused, so a `mut Cx` of a block never lives
/// beside the views' tail (`trusted.LendAgent`'s invariant; review F3; E0501).
export TailBeforeCx(b: mut trusted.AgentBlock) {
    var ag := b.Split()
    t := ag.TailMut()
    c := ag.CxMut()
    t.MarkTerminated()
    c.vm_sp = 0
}
