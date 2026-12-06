import oct_heap.trusted

/// The views' fields are private: their tail cannot be borrowed by field beside their Cx (K4; `trusted.LendAgent`;
/// review F3; E0204).
export TailFieldBesideCx(b: mut trusted.AgentBlock) {
    var ag := b.Split()
    t := mut ag.t
    c := ag.CxMut()
    t.MarkTerminated()
    c.vm_sp = 0
}
