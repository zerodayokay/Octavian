import oct_heap.trusted

/// Views lent from a block's Cx cannot outlive the block: freeing it while they live is refused (`trusted.LendAgent`;
/// review F3; E0503).
export LendPastFree(b: trusted.AgentBlock): bool {
    var blk := b
    var ag := blk.Split()
    tok := ag.AgentPoke()
    lent := trusted.LendAgent(ag.CxMut(), tok) else {
        _ = blk.Free()
        return false
    }
    _ = blk.Free()
    return lent.Pending()
}
