import oct_exec.agents
import oct_heap.trusted

Look(c: &trusted.UserCount) {
    _ = c
}

/// A slot's guard left unreleased is refused, as the gate's is (L-404 (1)).
export SlotDropCount(slot: &agents.AgentSlot, sig: u64): bool {
    c := slot.TryAcquireUser(sig) else {
        return false
    }
    Look(&c)
    return true
}
