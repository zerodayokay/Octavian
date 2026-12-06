import oct_heap.trusted

/// A poke token keeps its block borrowed exclusively: the block cannot be split again while it lives, so a token
/// never pairs with a later split's Cx (review F3; E0501).
export Resplit(b: mut trusted.AgentBlock): bool {
    first := b.Split()
    tok := first.AgentPoke()
    var second := b.Split()
    lent := trusted.LendAgent(second.CxMut(), tok) else {
        return false
    }
    return lent.Pending()
}
