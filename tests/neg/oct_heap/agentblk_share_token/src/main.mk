import oct_heap.trusted

ReadToken(ap: &trusted.AgentPoke) {
    _ = ap.Pending()
}

/// The poke token is not Share (its `&Poke` is not, `Poke.ns`): a reference to it cannot reach another task (K2, K3,
/// L-390; review; E1002).
export ShareToken(io: Io, b: mut trusted.AgentBlock) {
    ag := b.Split()
    tok := ag.AgentPoke()
    scope s := io.Scope() {
        s.go ReadToken(&tok)
    }
}
