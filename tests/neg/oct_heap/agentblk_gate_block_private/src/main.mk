import oct_heap.trusted
import std.atomic

/// A slot's gate names its agent's block by a private word: safe code cannot read the address to poke past the users
/// count (heap-fixes H2's RemoteCx class; L-352; E0204).
export BlockAddr(g: &trusted.AgentGate): u64 {
    return g.block.Load(atomic.Acquire)
}
