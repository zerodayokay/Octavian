import oct_heap.trusted

/// Holding the trusted pool names no agent context by a raw address: the agent-block perimeter has no lookup from an
/// address to a poke record (heap-fixes review H2's `RemoteCx` is gone, L-352), so safe code cannot poke a verified
/// image's word through the pool (E0203).
export PokeWord(pool: &trusted.TrustedPool, addr: u64): bool {
    return pool.RemoteCx(addr).IsSome()
}
