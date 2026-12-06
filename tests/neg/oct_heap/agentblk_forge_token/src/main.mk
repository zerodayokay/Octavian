import oct_heap.trusted

/// A poke token is minted only by the views (`Agent.AgentPoke`): its fields are private, so safe code cannot write one
/// from a record and counts it found elsewhere (L-390; review F3; E0204).
export ForgeToken(p: &trusted.Poke, c: &trusted.PokeCounts): bool {
    tok := trusted.AgentPoke(p: p, sh: c)
    return tok.Pending()
}
