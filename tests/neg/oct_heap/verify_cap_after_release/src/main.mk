import oct_heap.trusted

/// Releasing the table ends its VerifyCap: no token outlives its table to meet a later one at the same address
/// (LB7, E0401).
export Outlive(
    ct: trusted.CodeTable,
    cap: trusted.VerifyCap,
    later: &trusted.CodeTable,
    fn_index: u32,
    image: trusted.ImageRef,
): bool {
    ct.ReleaseWithVerifyCap(cap)
    return cap.SetVerified(later.States(), fn_index, image)
}
