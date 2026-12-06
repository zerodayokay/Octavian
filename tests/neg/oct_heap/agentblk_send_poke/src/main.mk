import oct_base.sync
import oct_heap.trusted

UseToken(ap: trusted.AgentPoke) {
    if ap.Has(1) {
        var sy := sync.EngineSync.New()
        _ = ap.RaiseForTest(mut sy, 1)
    }
}

/// The poke record is read and raised only on the agent's own task, a poker reaching it only through
/// `AgentGate.Poke` (K2, K3, L-390): the token, the one handle on the record safe code holds, cannot cross to another
/// task (the `Poke` is not Share; E1001).
export SendPoke(io: Io, b: mut trusted.AgentBlock) {
    ag := b.Split()
    ap := ag.AgentPoke()
    scope s := io.Scope() {
        s.go UseToken(ap)
    }
}
