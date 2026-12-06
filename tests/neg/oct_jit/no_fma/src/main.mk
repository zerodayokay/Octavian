import oct_jit.masm_x64

/// The encoder has no fused multiply-add (12-jit.md J9, L-130): JavaScript rounds the multiply and the add once each.
export BadFma(a: &Arena): int {
    var e := masm_x64.Enc.New(a)
    e.Vfmadd231sd(masm_x64.Xmm.X0, masm_x64.Xmm.X1, masm_x64.Xmm.X2)
    return e.Offset()
}
