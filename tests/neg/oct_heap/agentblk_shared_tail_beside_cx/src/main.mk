import oct_heap.trusted

/// A shared reference to the views' tail cannot live beside their `mut Cx` either (`trusted.LendAgent`'s invariant;
/// review F3; E0501).
export SharedTailBesideCx(b: mut trusted.AgentBlock): bool {
    var ag := b.Split()
    t := ag.Tail()
    c := ag.CxMut()
    c.vm_sp = 0
    return t.Terminated()
}
