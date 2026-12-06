import oct_jit.masm

/// Glint's encoder and frame are private and no method returns them (ruling 6 of L3-MI1; 12-jit.md 3.1), so Glint's
/// emitters cannot write rsp, rbp or a pinned register past the macros. Each line is E0204.
export BadGlintAccess(a: &Arena): int {
    var g := masm.Glint.New(a)
    g.code.enc.Ret()
    g.frame.AdjustSp(mut g.code, -8192)
    return g.Offset()
}
