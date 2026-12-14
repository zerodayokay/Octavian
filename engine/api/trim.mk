// Release committed free memory between requests. The nursery and the
// evacuation slot list stay available for subsequent allocations.

import oct_exec.runtime
import oct_heap.cage

/// What `Inside.TrimIdle` did.
export struct TrimIdleStats {
    /// Whether the full collection ran (false inside a no-collect window, where only the decommits run).
    export collected: bool
    /// Free committed bytes held before the call (`Inside.IdleCommittedBytes`).
    export held_before: u64
    /// Free old-space blocks decommitted by the trim (after the collection).
    export decommitted_blocks: u32
    /// 4 KiB pages of the large-object cache decommitted by the call, the collection's release included.
    export large_pages_released: u64
    /// Free committed bytes held after the call: `0` unless a decommit failed.
    export held_after: u64
}

/// Free committed bytes the agent's heap holds and could give back: free old-space blocks the sweeper left committed
/// (OS12's idle list, each block once) plus the large-object cache's committed free private runs (W3C).
export Inside.IdleCommittedBytes(&self): OutOfMemory!u64 {
    var sc := try self.env.scratch.Sub()
    defer sc.Free()
    blocks := try self.env.cycle.IdleFreeBlocks(&sc, &*self.env.s.bt)
    return u64(blocks) *% cage.BlockSize +% self.env.s.large.CommittedFreeBytes()
}

/// Outside a no-collect window, runs a full collection first. Decommits free
/// large-object runs and returns unused
/// old-space blocks to the OS immediately. The next allocation may have to
/// recommit pages. Call this between requests when reducing the idle footprint
/// matters more than the latency of a full collection.
export Inside.TrimIdle(mut self): OutOfMemory!TrimIdleStats {
    held_before := try self.IdleCommittedBytes()
    collections := self.CollectionCount()
    pages_before := self.env.s.large.DecommittedPages()
    // A request armed before the call (allocation pressure) is not the trim's to clear.
    armed_before := self.env.s.chunks.GcRetryRequested()
    runtime.ForceFullGcForMemoryLimit(mut self.env)
    collected := self.CollectionCount() != collections
    // When no collection ran, the request is left as the call found it. A safepoint that returned early left the trim's
    // own request armed (cleared here: the trim does not defer a collection to later); one in a no-collect window took
    // the request without collecting (an earlier one is armed again for the next safepoint).
    if !collected {
        if armed_before {
            self.env.s.chunks.RequestGcRetry()
        } else {
            _ = self.env.s.chunks.TakeGcRetryRequest()
        }
    }
    // A no-op after the collection's own release; the one release when the collection could not run.
    _ = self.env.s.large.ReleaseUnused(self.env.s.c, self.env.s.tbl, mut *self.env.s.bt, none)
    _ = self.env.s.chunks.DecommitCachedBlocks(self.env.s.c, self.env.s.tbl, &*self.env.s.bt)
    self.env.s.chunks.SetLargeBytes(self.env.s.large.LivePageBytes())
    var sc := try self.env.scratch.Sub()
    defer sc.Free()
    blocks := try self.env.cycle.DecommitIdleNow(&sc, self.env.s.c, self.env.s.tbl, &*self.env.s.bt)
    return TrimIdleStats(
        collected: collected,
        held_before: held_before,
        decommitted_blocks: blocks,
        large_pages_released: self.env.s.large.DecommittedPages() -% pages_before,
        held_after: try self.IdleCommittedBytes(),
    )
}
