import oct_heap.roots
import oct_heap.trusted

/// A Heap polls its own agent's poke record (K1, L-390): `Heap.New` and `NewRunning` refuse a Cx and a token of two
/// blocks with none (the unit tests), and no safe code skips that check by writing the Heap itself (E0204).
export CrossPair(a: mut trusted.AgentBlock, b: mut trusted.AgentBlock) {
    var first := a.Split()
    second := b.Split()
    var h := roots.Heap(marker_cell: Cell.New(0), cx_ref: first.CxMut(), ap: second.AgentPoke(), code_table: none, ns: trusted.NoSend.New())
    h.CxMut().vm_sp = 0
}
