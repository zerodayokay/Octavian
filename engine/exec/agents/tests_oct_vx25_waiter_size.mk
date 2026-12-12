// regression: a cluster WaiterTable's inline bucket storage stays a few hundred KiB.
// With 64 inline entries per bucket every table was MiB-scale and two were resident per cluster
// before any agent waited; overflow past the inline slots spills outside the lock
// (tests_mutex_cond.mk covers the spill).

import std.atomic

/// Resident budget for one table's buckets: a few hundred KiB, not MiB-scale.
const Vx25TableBudgetBytes: int = 512 * 1024

test "a WaiterTable's inline buckets fit a few hundred KiB" (sys: &System) {
    _ = sys
    bucket_bytes := SizeOf[atomic.Spin[WaiterBucket]]()
    Assert(bucket_bytes * WaiterBucketCount <= Vx25TableBudgetBytes)
    Assert(BucketCap >= 1)
}
