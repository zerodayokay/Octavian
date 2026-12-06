import oct_heap.roots
import oct_heap.trusted

/// A poke token copied out of the Heap borrows the agent's block: freeing the block while it lives is
/// rejected (own_poke_past_free; L-352; E0503).
export PokeAfterFree(b: trusted.AgentBlock): bool {
    var blk := b
    var ag := blk.Split()
    var h := roots.Heap.Of(mut ag)
    p := h.AgentPoke()
    _ = h.Marker()
    _ = blk.Free()
    return p.Pending()
}
