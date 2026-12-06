import oct_heap.trusted

/// The agent's views cannot be taken apart outside their module, which would hold the `mut Cx` beside the
/// `mut AgentTail` (K4; `trusted.LendAgent`; review F3; E0204).
export DestructureViews(b: mut trusted.AgentBlock) {
    trusted.Agent(c, p, t, sh, nosend) := b.Split()
    _ = p
    _ = sh
    _ = nosend
    t.MarkTerminated()
    c.vm_sp = 0
}
