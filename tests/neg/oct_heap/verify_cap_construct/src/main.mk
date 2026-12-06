import oct_heap.trusted

/// A module other than oct_heap.trusted cannot build a VerifyCap: its field is private (LB7, E0204).
export Forge(ct: trusted.CodeTable, fn_index: u32, image: trusted.ImageRef): bool {
    cap := trusted.VerifyCap(base: 0)
    ok := cap.SetVerified(ct.States(), fn_index, image)
    ct.ReleaseWithVerifyCap(cap)
    return ok
}
