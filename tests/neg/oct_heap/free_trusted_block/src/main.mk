import oct_heap.trusted

/// Holding the cluster's trusted allocator frees no block by address: a verified image or a shape table is freed only
/// by the structure that owns it, so safe code cannot free one live and have the next allocation reuse it (LB7,
/// verify-cap review V10; E0204).
export FreeVerifiedImage(store: &trusted.ClusterTrustedAlloc, image: trusted.ImageRef, n: u64): bool {
    return store.FreeBytes(Cast[u64](image.Addr()) -% 8, n +% 8, 8)
}
