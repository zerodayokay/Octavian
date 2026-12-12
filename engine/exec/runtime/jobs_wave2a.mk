import regex

// Wave 2A JobQueue extensions: per-agent regex step limit & ProgramCache
// and deterministic replay sequence / deferred Promise settlement queue.

/// One moving-GC-safe deferred `PromiseHandle` settlement held while `before_deliver` returns `Defer`.
export struct DeferredPromiseSettle {
    export fn_pin: u64
    export val_pin: u64
    export logical_id: u64
    export payload_hash: u64
    export is_reject: bool
}

/// Allocates a bounded per-agent `regex.ProgramCache` backed by freeable allocator `alloc`.
export NewRegexProgramCache(a: &Arena, alloc: &Alloc): regex.ProgramCache from a, alloc {
    return regex.ProgramCache.NewWithAlloc(a, alloc, regex.DefaultCacheCap, regex.DefaultCacheMaxBytes)
}

/// Sets this agent's active RegExp step limit (`0` disables the step limit).
export JobQueue.SetRegexStepLimit(mut self, limit: u64) {
    self.regex_step_limit = limit
}

/// Returns this agent's active RegExp step limit (`0` = unlimited).
export JobQueue.RegexStepLimit(&self): u64 {
    return self.regex_step_limit
}

/// Returns cumulative cache hits on this agent's `regex.ProgramCache`.
export JobQueue.RegexCacheHits(&self): u64 {
    if rc := &self.regex_cache {
        return rc.Hits()
    }
    return 0
}

/// Returns cumulative cache misses on this agent's `regex.ProgramCache`.
export JobQueue.RegexCacheMisses(&self): u64 {
    if rc := &self.regex_cache {
        return rc.Misses()
    }
    return 0
}

/// Returns cumulative LRU/byte-budget evictions on this agent's `regex.ProgramCache` (`[B-3]`).
export JobQueue.RegexCacheEvictions(&self): u64 {
    if rc := &self.regex_cache {
        return rc.Evictions()
    }
    return 0
}

/// Returns current resident bytes held by this agent's `regex.ProgramCache` (`[B-3]`).
export JobQueue.RegexCacheResidentBytes(&self): u64 {
    if rc := &self.regex_cache {
        return rc.ResidentBytes()
    }
    return 0
}

/// Allocates the next monotonic per-agent replay sequence number (`1, 2, ...`).
export JobQueue.NextReplaySeq(mut self): u64 {
    self.replay_seq = self.replay_seq +% 1
    return self.replay_seq
}

/// Allocates the next monotonic default logical ID for a host `PromiseHandle` (`1, 2, ...`).
export JobQueue.NextPromiseLogicalId(mut self): u64 {
    id := self.next_promise_logical_id
    self.next_promise_logical_id = self.next_promise_logical_id +% 1
    return id
}

/// Hard cap on simultaneously deferred replay `PromiseHandle` settlements.
export const MaxDeferredReplayPromises: int = 4096

/// Appends a deferred `PromiseHandle` settlement entry, failing with `OutOfMemory` if the queue cap is reached.
export JobQueue.PushDeferredPromise(mut self, entry: DeferredPromiseSettle): OutOfMemory!void {
    if self.deferred_promises.Len() >= MaxDeferredReplayPromises {
        fail OutOfMemory
    }
    try self.deferred_promises.Push(entry)
}

/// Counts active strong pinned job-root slots currently held in this `JobQueue` (`[B-5]` leak inspection).
export JobQueue.ActivePinnedRootCount(&self): int {
    var count := 0
    for active in self.pinned_active.Items() {
        if active {
            count += 1
        }
    }
    return count
}

/// Returns the number of deferred `PromiseHandle` settlements currently queued.
export JobQueue.DeferredPromiseCount(&self): int {
    return self.deferred_promises.Len()
}

/// Reads the deferred `PromiseHandle` settlement entry at index `idx`.
export JobQueue.DeferredPromiseAt(&self, idx: int): DeferredPromiseSettle {
    return self.deferred_promises.Items()[idx]
}

/// Removes and returns the deferred `PromiseHandle` settlement entry at index `idx`, preserving FIFO order.
export JobQueue.RemoveDeferredPromise(mut self, idx: int): DeferredPromiseSettle {
    return self.deferred_promises.Remove(idx)
}

/// Checks coupled Halo + Data-Cage/Wasm budget for `add_bytes`, running one full GC pass if Halo garbage can be reclaimed (`[B-6]`).
export TryReserveExternalMemory(env: mut Env, add_bytes: u64): bool {
    if !env.realm.CanReserveSab(add_bytes) {
        return false
    }
    if env.s.chunks.CanReserveExternal(add_bytes) {
        return true
    }
    ForceFullGcForMemoryLimit(env)
    return env.realm.CanReserveSab(add_bytes) && env.s.chunks.CanReserveExternal(add_bytes)
}

/// Records an external Data-Cage or guarded Wasm reservation against the coupled Halo budget (and `realm.sab_reserved` when `charge_realm`; `[B-6]`).
export ChargeExternalMemory(env: mut Env, add_bytes: u64, charge_realm: bool) {
    env.s.chunks.ChargeExternal(add_bytes)
    if charge_realm {
        env.realm.ChargeSabReserved(add_bytes)
    }
    if env.s.chunks.OverSoftThreshold() && !env.s.chunks.GcAttemptedOverSoft() {
        env.s.chunks.RequestGcRetry()
        env.s.agent_cx.collect_due = 1
    }
}

/// Releases a previously charged external reservation from the coupled budget (`[B-6]`).
export ReleaseExternalMemory(env: mut Env, sub_bytes: u64, release_realm: bool) {
    env.s.chunks.ReleaseExternal(sub_bytes)
    if release_realm {
        env.realm.ReleaseSabReserved(sub_bytes)
    }
}
