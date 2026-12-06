import oct_jit.masm_x64

/// A stub-mode encoder has no call method (12-jit.md J21): an IC machine template contains no `call`.
export BadStubCall(a: &Arena): int {
    var e := masm_x64.Enc.NewStub(a)
    e.CallR(masm_x64.Gpr.Rax)
    return e.Offset()
}
