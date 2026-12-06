import oct_heap.trusted
import std.atomic

/// The poke record's words are private (K3): code holding a `&Poke` reads `Pending` and nothing else, so it can
/// neither take another agent's bits nor zero its `native_limit` (foreign_take; L-352; E0204).
export StealBits(p: &trusted.Poke): u32 {
    return p.interrupt.Swap(0, atomic.SeqCst)
}
