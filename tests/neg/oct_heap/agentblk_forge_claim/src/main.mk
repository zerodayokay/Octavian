import oct_heap.trusted
import oct_platform.vm

/// A spawn claim comes only from a free gate's `Claim` (K5, K8): safe code cannot build one naming a live slot's
/// gate (slot_hijack; L-352; E0204).
export ForgeClaim(r: vm.Reservation, g: &trusted.AgentGate): trusted.SpawnClaim from g {
    return trusted.SpawnClaim(res: r, base: 0x1000, gate: g)
}
