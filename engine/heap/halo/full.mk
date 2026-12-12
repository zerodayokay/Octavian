// Why: host-requested or memory-pressure full collections must finish any active cycle and run an unbudgeted scavenge, mark, evacuation, and sweep at the agent's safepoint.
// What: OldCycle request methods (AttachExternalRequests, ExternalRequests, RequestFull, RequestPressure, RequestExternalFull, RequestMemoryPressure, TakeFullRequest, FullRequested) and Nursery.FinishCycle, Nursery.FullCollection, Nursery.OldSpaceAtSafepoint.
// How: stores request bits atomically so any thread can request a collection while the agent drains and executes the full collection safely at the top of the frame loop.

import barrier
import std.atomic

// Full collection and old-space work at the frame loop's safepoint. `$262.gc()` only sets the cycle's request
// word; the agent's next safepoint takes it and runs the collection: the running cycle finished, then a nursery
// then a nursery collection promoting every survivor, marking to the end, every block under half live evacuated with
// no budget, and every block swept. It is the cycle's own code with the budgets lifted (OS11).

/// Request bits on `OldCycle.requests` and an attached external request word.
const RequestFull: u32 = 1
const RequestPressure: u32 = 2
const RequestMask: u32 = RequestFull | RequestPressure

/// Attaches a cluster-owned external request word to this cycle.
export OldCycle.AttachExternalRequests(mut self, req: &atomic.Atomic[u32] into self) {
    self.external_requests = some(req)
}

/// Returns the attached external request word, if any.
export OldCycle.ExternalRequests(&self): ?&atomic.Atomic[u32] from self {
    return self.external_requests
}

/// Asks for a full collection at the agent's next safepoint (OS11); any task may ask.
export OldCycle.RequestFull(&self) {
    // release; pairs with the acquire swap in `TakeFullRequest` at the agent's safepoint, so whatever the requester
    // wrote before asking is visible to the collection it asked for.
    _ = self.requests.FetchOr(RequestFull, atomic.Release)
}

/// Asks for a memory-pressure collection at the agent's next safepoint; any task may ask.
export OldCycle.RequestPressure(&self) {
    // release; pairs with the acquire swap in `TakeFullRequest` at the agent's safepoint.
    _ = self.requests.FetchOr(RequestPressure, atomic.Release)
}

/// Sets the full-collection request bit on an external atomic request word; any task may ask.
export OldCycle.RequestExternalFull(req: &atomic.Atomic[u32]) {
    // release; pairs with the acquire swap in `TakeFullRequest` at the agent's safepoint.
    _ = req.FetchOr(RequestFull, atomic.Release)
}

/// Sets the memory-pressure request bit on an external atomic request word; any task may ask.
export OldCycle.RequestMemoryPressure(req: &atomic.Atomic[u32]) {
    // release; pairs with the acquire swap in `TakeFullRequest` at the agent's safepoint.
    _ = req.FetchOr(RequestPressure, atomic.Release)
}

/// True when a full collection or memory-pressure collection was asked for since the last take; clears both request words.
export OldCycle.TakeFullRequest(&self): bool {
    // acquire; pairs with the release fetch-or in `RequestFull`, `RequestPressure`, `RequestExternalFull`, and `RequestMemoryPressure`.
    local := self.requests.Swap(0, atomic.Acquire)
    var ext_bits: u32 = 0
    if ext := self.external_requests {
        // acquire; pairs with the release fetch-or in `RequestExternalFull` and `RequestMemoryPressure`.
        ext_bits = ext.Swap(0, atomic.Acquire)
    }
    return ((local | ext_bits) & RequestMask) != 0
}

/// True while a request waits (a relaxed peek for the safepoint's fast check; the take orders).
export OldCycle.FullRequested(&self): bool {
    // relaxed; only a hint: `TakeFullRequest` is the ordered read.
    if (self.requests.Load(atomic.Relaxed) & RequestMask) != 0 {
        return true
    }
    if ext := self.external_requests {
        // relaxed; only a hint: `TakeFullRequest` is the ordered read.
        return (ext.Load(atomic.Relaxed) & RequestMask) != 0
    }
    return false
}

/// Ends the running cycle at once, whatever its phase: marking to the end and the final pause, every candidate
/// evacuated, every block swept. An idle cycle is left as it is.
export Nursery.FinishCycle[S: RootSource](mut self, a: &Arena, p: mut NurseryParts, r: mut NurseryRoots[S]) {
    if !barrier.MayCollect(&*p.agent_cx) {
        return
    }
    SyncPublicCycle(mut *p, mut *r)
    if p.cycle.phases.Current() == PhaseMarking {
        if !MarkStep(mut *p, Unbounded) || !FinishMarking(mut *p) {
            return
        }
    }
    if p.cycle.phases.Current() == PhaseWk7Wait {
        SyncPublicCycle(mut *p, mut *r)
        if p.cycle.phases.Current() == PhaseWk7Wait {
            return
        }
    }
    self.FinishEvacuation(a, mut *p, mut *r)
    if !Flagged(&*p.agent_cx) {
        FinishSweep(mut *p)
    }
}

/// OS11, the full collection: the running cycle finished, then a whole cycle in one pause with every movable block a
/// candidate and the final pause keeping those under half live, evacuated with no budget (walked, not recorded:
/// evac.mk), every block swept. False when the start pause could not run (a no-collect window, CT6.3, or a nursery
/// its collection could not empty), which the next safepoint retries. Called at the safepoint.
export Nursery.FullCollection[S: RootSource](mut self, a: &Arena, p: mut NurseryParts, r: mut NurseryRoots[S]): bool {
    p.chunks.BeginGcReserve()
    defer p.chunks.EndGcReserve()
    self.FinishCycle(a, mut *p, mut *r)
    if !barrier.MayCollect(&*p.agent_cx) || p.cycle.phases.Current() != PhaseIdle {
        return false
    }
    p.cycle.ev.full = true
    ok := self.RunOldCycle(a, mut *p, mut *r)
    p.cycle.ev.full = false
    if ok {
        p.bctx.ResetCards()
    }
    return ok
}

/// The old space's work at the agent's safepoint, the top of the frame loop: a requested full collection
/// (OS11), else an evacuation slice while the cycle evacuates (OS10), else the SATB drain while it marks (BR3). Returns
/// true when cells moved, so the caller rereads its cursors. A request that cannot run now is asked for again, so the
/// next safepoint retries it. Called at the safepoint.
export Nursery.OldSpaceAtSafepoint[S: RootSource](mut self, a: &Arena, p: mut NurseryParts, r: mut NurseryRoots[S]): bool {
    if !barrier.MayCollect(&*p.agent_cx) {
        return false
    }
    SyncPublicCycle(mut *p, mut *r)
    if p.cycle.FullRequested() && p.cycle.TakeFullRequest() {
        if self.FullCollection(a, mut *p, mut *r) {
            return true
        }
        p.cycle.RequestFull()
        return false
    }
    if p.cycle.phases.Current() == PhaseEvacuating {
        _ = self.EvacuateSlice(a, mut *p, mut *r, SliceBytes)
        return true
    }
    SafepointDrain(mut *p)
    return false
}
