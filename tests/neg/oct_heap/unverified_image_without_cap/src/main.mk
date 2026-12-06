import oct_heap.trusted

/// Holding the table reads no unverified image: a reader outside oct_heap.trusted gets an image only through
/// FnStateTable.Verified or the VerifyCap (LB7, E0204).
export Peek(ct: &trusted.CodeTable, fn_index: u32): uint {
    st := ct.States().Get(fn_index) else {
        return 0
    }
    return st.Image().Addr()
}
