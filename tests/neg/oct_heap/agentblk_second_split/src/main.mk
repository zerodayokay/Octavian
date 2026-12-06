import oct_heap.trusted

/// One set of views at a time: a second Split while the first views live is rejected, so two `mut` Cx of one agent
/// never coexist (cx-poke-split C2; second_split; L-352; E0501).
export TwoViews(b: mut trusted.AgentBlock): u64 {
    var a1 := b.Split()
    a2 := b.Split()
    _ = a2.Pending()
    return a1.CxMut().vm_sp
}
