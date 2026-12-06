import oct_exec.agents

/// `AgentSlot.ReleaseUser` is gone with the gate's (L-404 (1)): a slot's count is given back only by its guard.
export SlotReleaseWithoutGuard(slot: &agents.AgentSlot) {
    slot.ReleaseUser()
}
