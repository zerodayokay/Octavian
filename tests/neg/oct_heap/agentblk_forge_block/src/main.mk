import oct_heap.trusted
import oct_platform.vm

/// An agent block is made only from a spawn claim or unpublished by its module (K5): safe code cannot build one over
/// a page it names, so no forged block reaches a Split's raw views (L-352; E0204).
export ForgeBlock(r: vm.Reservation): trusted.AgentBlock {
    return trusted.AgentBlock(res: r, base: 0x1000, gate: none)
}
