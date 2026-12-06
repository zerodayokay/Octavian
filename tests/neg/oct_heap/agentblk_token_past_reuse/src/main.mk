import oct_heap.trusted

/// A poke token cannot outlive its block, so it never names the next occupant of the slot (K5's reuse): freeing the
/// block while the token lives is refused (review F3; E0503).
export TokenPastReuse(g: &trusted.AgentGate): bool {
    claim := g.Claim(7) else {
        return false
    }
    var blk := trusted.AgentBlock.New(claim)
    ag := blk.Split()
    tok := ag.AgentPoke()
    _ = blk.Free()
    again := g.Claim(9) else {
        return tok.Pending()
    }
    _ = again.Abandon()
    return tok.Pending()
}
