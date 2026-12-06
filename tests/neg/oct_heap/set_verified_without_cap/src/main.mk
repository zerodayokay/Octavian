import oct_heap.trusted

/// Holding the table sets no verified bit: the setter is the VerifyCap's alone (LB7, E0203).
export Bless(ct: &trusted.CodeTable, fn_index: u32, image: trusted.ImageRef): bool {
    return ct.States().SetVerified(fn_index, image)
}
