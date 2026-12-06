import oct_heap.trusted

/// A VerifyCap is not copied: binding it moves it, so the original names nothing (LB7, E0401).
export Twice(ct: trusted.CodeTable, cap: trusted.VerifyCap, fn_index: u32, image: trusted.ImageRef): bool {
    kept := cap
    ok := cap.SetVerified(ct.States(), fn_index, image)
    ct.ReleaseWithVerifyCap(kept)
    return ok
}
