import oct_jit.masm_x64

/// A stub-mode encoder has none of the relative calls either (12-jit.md J21): not to a label, a shared stub, a shim
/// slot or another code object. Each line is E0203.
export BadStubCalls(a: &Arena): int {
    var e := masm_x64.Enc.NewStub(a)
    l := e.NewLabel()
    e.CallL(l)
    e.CallStub(1)
    e.CallShim(1)
    e.CallCode(1, 0)
    return e.Offset()
}
