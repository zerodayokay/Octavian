import oct_heap.trusted

/// Holding an agent's trusted allocator frees no block by address: a live `TrustedRecord` (the agent's object-state
/// record) is freed only by its owner, so safe code cannot free it and leave the owner writing decommitted memory
/// (heap-fixes review H1; E0204).
export FreeLiveRecord(ata: &trusted.AgentTrustedAlloc, rec: &trusted.TrustedRecord): bool {
    return ata.FreeBytes(rec.Addr(), 64, 8)
}
