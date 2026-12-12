import cage
import trusted

/// Soft GC trigger fraction numerator (`3/4 = 75%` of `mem_limit_bytes`).
const MemLimitSoftNumer: u64 = 3

/// Soft GC trigger fraction denominator (`3/4 = 75%` of `mem_limit_bytes`).
const MemLimitSoftDenom: u64 = 4

/// Threshold below which soft GC triggers at 50% (`4 * 32 KiB = 128 KiB`).
const MemLimitSmallThreshold: u64 = cage.BlockSize * 4

/// Maximum representable 64-bit byte count for overflow-safe budget checks.
const MaxU64Bytes: u64 = 0xFFFF_FFFF_FFFF_FFFF

IsPrivateBlockState(state: u8): bool {
    return state == trusted.BlockStateNursery || state == trusted.BlockStateOldPrivate
}

/// Arms the hard post-bootstrap private Halo byte budget (`0` disables).
export ChunkPool.SetMemoryLimit(mut self, limit_bytes: u64, live_large_page_bytes: u64) {
    self.active_large_bytes = live_large_page_bytes
    self.baseline_bytes = self.active_block_bytes +% self.active_large_bytes
    self.mem_limit_bytes = limit_bytes
    self.sync_retry_armed = false
    self.gc_retry_requested = false
    self.gc_attempted_over_soft = false
    self.oom_triggered = false
}

/// Returns the configured hard private Halo byte budget (`0` = unlimited).
export ChunkPool.MemoryLimit(&self): u64 {
    return self.mem_limit_bytes
}

/// Returns current live private Halo bytes (`nursery + old` blocks + live private large pages).
export ChunkPool.ActivePrivateBytes(&self): u64 {
    return self.active_block_bytes +% self.active_large_bytes
}

/// Returns private Halo growth in bytes since `SetMemoryLimit` was armed.
export ChunkPool.CommittedSinceBaseline(&self): u64 {
    cur := self.ActivePrivateBytes()
    if cur <= self.baseline_bytes {
        return 0
    }
    return cur -% self.baseline_bytes
}

/// Syncs the current live private large-object page bytes from `LargeAllocator`.
export ChunkPool.SetLargeBytes(mut self, live_large_page_bytes: u64) {
    self.active_large_bytes = live_large_page_bytes
}

/// Syncs coupled external reserved bytes (Data-Cage SAB / guarded Wasm memory) into the shared budget (`[B-6]`).
export ChunkPool.SetExternalReservedBytes(mut self, reserved_bytes: u64) {
    self.external_reserved_bytes = reserved_bytes
}

/// Returns coupled external reserved bytes currently charged against this agent's shared `memory_limit` (`[B-6]`).
export ChunkPool.ExternalReservedBytes(&self): u64 {
    return self.external_reserved_bytes
}

/// Returns total combined budgeted bytes (`HaloCommittedSinceBaseline + ExternalReserved`; `[B-6]`).
export ChunkPool.TotalBudgetedBytes(&self): u64 {
    return self.CommittedSinceBaseline() +% self.external_reserved_bytes
}

/// Minimum Halo nursery headroom (1 block = 32 KiB) reserved when checking external SAB/Wasm reservations
/// so throwing and catching `RangeError` never starves Halo into an uncatchable hard OOM (`[B-6]`).
const ExternalHaloHeadroomBytes: u64 = cage.BlockSize

/// Checks whether reserving `add_bytes` of external memory (SAB / Data-Cage / Wasm) stays within `mem_limit_bytes` (`[B-6]`).
export ChunkPool.CanReserveExternal(&self, add_bytes: u64): bool {
    if self.mem_limit_bytes == 0 {
        return true
    }
    headroom := if self.mem_limit_bytes > ExternalHaloHeadroomBytes { ExternalHaloHeadroomBytes } else { u64(0) }
    usable_limit := self.mem_limit_bytes -% headroom
    if self.oom_triggered || add_bytes > usable_limit {
        return false
    }
    used := self.TotalBudgetedBytes()
    return used <= usable_limit -% add_bytes
}

/// Charges `add_bytes` of external memory (SAB / Data-Cage / Wasm) against the coupled `mem_limit_bytes` (`[B-6]`).
export ChunkPool.ChargeExternal(mut self, add_bytes: u64) {
    self.external_reserved_bytes = self.external_reserved_bytes +% add_bytes
}

/// Releases `sub_bytes` of external memory from the coupled `mem_limit_bytes` (`[B-6]`).
export ChunkPool.ReleaseExternal(mut self, sub_bytes: u64) {
    if self.external_reserved_bytes >= sub_bytes {
        self.external_reserved_bytes = self.external_reserved_bytes -% sub_bytes
    } else {
        self.external_reserved_bytes = 0
    }
}

/// Enters a GC reserve window so copying/evacuation can acquire to-space blocks before freeing from-space.
export ChunkPool.BeginGcReserve(mut self) {
    self.in_gc_reserve = self.in_gc_reserve +% 1
}

/// Leaves a GC reserve window.
export ChunkPool.EndGcReserve(mut self) {
    if self.in_gc_reserve > 0 {
        self.in_gc_reserve = self.in_gc_reserve -% 1
    }
}

/// Arms or disarms synchronous GC-and-retry mode around a single caller-retried allocation (`AllocBufferStore`).
export ChunkPool.SetSyncRetryArmed(mut self, armed: bool) {
    self.sync_retry_armed = armed
}

/// True when soft-threshold pressure asked for a full collection at the next safepoint.
export ChunkPool.GcRetryRequested(&self): bool {
    return self.gc_retry_requested
}

/// Explicitly requests a full GC + large free-run release at the next safepoint.
export ChunkPool.RequestGcRetry(mut self) {
    self.gc_retry_requested = true
}

/// Consumes a pending soft-threshold full-collection request.
export ChunkPool.TakeGcRetryRequest(mut self): bool {
    req := self.gc_retry_requested
    self.gc_retry_requested = false
    return req
}

/// True when hard `mem_limit_bytes` refused a private allocation.
export ChunkPool.OomTriggered(&self): bool {
    return self.oom_triggered
}

/// Explicitly marks hard Halo OOM after a synchronous GC retry still exceeded budget.
export ChunkPool.MarkOom(mut self) {
    self.oom_triggered = true
}

ChunkPool.SoftThreshold(&self): u64 {
    if self.mem_limit_bytes <= MemLimitSmallThreshold {
        return self.mem_limit_bytes >> 1
    }
    return (self.mem_limit_bytes / MemLimitSoftDenom) *% MemLimitSoftNumer
}

/// True when a hard `mem_limit_bytes` is armed and `TotalBudgetedBytes()` has reached `SoftThreshold()` (`[B-6]`).
export ChunkPool.OverSoftThreshold(&self): bool {
    return self.mem_limit_bytes != 0 && self.TotalBudgetedBytes() >= self.SoftThreshold()
}

/// True when a full GC already ran while over `SoftThreshold()` (`[B-6]` prevents GC thrashing under live SAB/Wasm).
export ChunkPool.GcAttemptedOverSoft(&self): bool {
    return self.gc_attempted_over_soft
}

/// Records completion of a full GC pass and updates whether post-GC usage stays above the soft threshold.
export ChunkPool.NoteGcCompleted(mut self, live_large_page_bytes: u64) {
    self.active_large_bytes = live_large_page_bytes
    self.gc_retry_requested = false
    if self.mem_limit_bytes == 0 {
        self.gc_attempted_over_soft = false
        return
    }
    self.gc_attempted_over_soft = self.TotalBudgetedBytes() >= self.SoftThreshold()
}

/// Enforces `mem_limit_bytes` for an incoming private allocation of `need_bytes`.
export ChunkPool.CheckPrivateBudget(mut self, need_bytes: u64): bool {
    if self.mem_limit_bytes == 0 || self.in_gc_reserve != 0 {
        return true
    }
    if self.oom_triggered {
        return false
    }
    cur_priv := self.ActivePrivateBytes()
    if need_bytes > MaxU64Bytes -% cur_priv {
        self.oom_triggered = true
        return false
    }
    after_priv := cur_priv +% need_bytes
    halo_since_base := if after_priv > self.baseline_bytes { after_priv -% self.baseline_bytes } else { u64(0) }
    if halo_since_base > MaxU64Bytes -% self.external_reserved_bytes {
        self.oom_triggered = true
        return false
    }
    next := halo_since_base +% self.external_reserved_bytes
    if next >= self.SoftThreshold() && !self.gc_attempted_over_soft {
        self.gc_retry_requested = true
    }
    if next > self.mem_limit_bytes {
        if self.sync_retry_armed && !self.gc_attempted_over_soft {
            self.gc_retry_requested = true
            return false
        }
        self.oom_triggered = true
        return false
    }
    return true
}
