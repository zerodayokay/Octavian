import oct_heap.trusted

/// One `mut Cx` lends one `Agent` at a time: a second lend from it while the first lives is refused, so no two
/// `mut AgentTail`s of one block live at once (`trusted.LendAgent`; review F3; E0501).
export LendTwice(b: mut trusted.AgentBlock) {
    var ag := b.Split()
    tok := ag.AgentPoke()
    var c := ag.CxMut()
    var first := trusted.LendAgent(mut *c, tok) else {
        return
    }
    var second := trusted.LendAgent(mut *c, tok) else {
        return
    }
    second.TailMut().MarkTerminated()
    first.TailMut().MarkTerminated()
}
