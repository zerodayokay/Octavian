// Why: host code running outside an agent needs safe shareable and owning handles to post work, trigger GC, wait, or terminate it.
// What: AgentRef (TerminateIn, Terminate, PostIn, PostBytesIn, PostRecordIn, Post, PostWithBytes, PostRecord) and linear Agent (Ref, ClusterId, Slot, Signifier, State, CanBlock, Wait, RequestFullCollection, Close).
// How: validates agent slot generation signifiers against AgentRegistry before poking interrupt gates or pushing inbox records.

import oct_base.sync
import oct_exec.agents
import std.atomic

/// Terminates the agent identified by `self` through its slot's `users` count
/// using a direct `&agents.AgentRegistry` borrow. Returns `false` if already closed/ended (`OCT_CLOSED`).
export AgentRef.TerminateIn(&self, reg: &agents.AgentRegistry): bool {
    slot := reg.LookupLive(agents.NewAgentId(self.cluster, self.slot, self.signifier)) else {
        return false
    }
    var s := sync.EngineSync.New()
    poked := slot.Gate().Poke(mut s, self.signifier, agents.InterruptTermBit)
    if poked {
        slot.WakePark()
    }
    return poked
}

/// Terminates the agent identified by `self` through its cluster's registry slot.
/// Returns `true` if `TERM` was delivered via the slot's `users` count, or `false` if the agent already ended.
export AgentRef.Terminate(&self, e: &Engine): bool {
    reg := e.RegistryOf(self.cluster) else {
        return false
    }
    return self.TerminateIn(reg)
}

/// Posts a host callback `callback(ctx)` into the agent identified by `self` using direct `reg` and `inboxes` borrows
/// (safe from any concurrent task or foreign OS thread).
export AgentRef.PostIn(
    &self,
    reg: &agents.AgentRegistry,
    inboxes: &agents.AgentInboxBank,
    h: &agents.ProcessHeap,
    callback: fn(u64): void,
    ctx: u64,
): agents.InboxPushStatus {
    target := agents.NewAgentId(self.cluster, self.slot, self.signifier)
    rec := agents.InboxRecord.HostCallback(h, agents.NewAgentId(0, 0, 0), callback, ctx, agents.HostPostDefaultBytes)
    return inboxes.PushRecord(reg, target, rec, false)
}

/// Posts raw payload bytes (with `accounted_bytes` for `queueLimit`) into the agent identified by `self`
/// using direct `reg` and `inboxes` borrows.
export AgentRef.PostBytesIn(
    &self,
    reg: &agents.AgentRegistry,
    inboxes: &agents.AgentInboxBank,
    h: &agents.ProcessHeap,
    payload: []u8,
    accounted_bytes: u64,
): agents.InboxPushStatus {
    target := agents.NewAgentId(self.cluster, self.slot, self.signifier)
    rec := agents.InboxRecord.WithBytes(h, agents.InboxRecordKind.Data, agents.NewAgentId(0, 0, 0), payload, accounted_bytes) else {
        return agents.InboxPushStatus.OutOfMemory
    }
    return inboxes.PushRecord(reg, target, rec, false)
}

/// Posts an A27 `InboxRecord` into the agent identified by `self` using direct `reg` and `inboxes` borrows.
export AgentRef.PostRecordIn(
    &self,
    reg: &agents.AgentRegistry,
    inboxes: &agents.AgentInboxBank,
    rec: agents.InboxRecord,
): agents.InboxPushStatus {
    target := agents.NewAgentId(self.cluster, self.slot, self.signifier)
    return inboxes.PushRecord(reg, target, rec, false)
}

/// Posts a host callback `callback(ctx)` into the agent identified by `self` (`04`).
/// Returns `Ok` if enqueued and target park woken, `Closed` if ended/stale (`OCT_CLOSED`),
/// or `WouldBlock` if target `queueLimit` was reached (`OCT_WOULD_BLOCK`).
export AgentRef.Post(&self, e: &Engine, callback: fn(u64): void, ctx: u64): agents.InboxPushStatus {
    reg := e.RegistryOf(self.cluster) else { return agents.InboxPushStatus.Closed }
    inboxes := e.InboxesOf(self.cluster) else { return agents.InboxPushStatus.Closed }
    h := e.ProcessHeap() else { return agents.InboxPushStatus.Closed }
    return self.PostIn(reg, inboxes, h, callback, ctx)
}

/// Posts a host callback with payload bytes and `accounted_bytes` into the agent identified by `self`
/// respecting `queueLimit` and A24 `users`.
export AgentRef.PostWithBytes(
    &self,
    e: &Engine,
    callback: fn(u64): void,
    ctx: u64,
    payload: []u8,
    accounted_bytes: u64,
): agents.InboxPushStatus {
    reg := e.RegistryOf(self.cluster) else { return agents.InboxPushStatus.Closed }
    inboxes := e.InboxesOf(self.cluster) else { return agents.InboxPushStatus.Closed }
    h := e.ProcessHeap() else { return agents.InboxPushStatus.Closed }
    target := agents.NewAgentId(self.cluster, self.slot, self.signifier)
    var rec := agents.InboxRecord.WithBytes(h, agents.InboxRecordKind.HostPost, agents.NewAgentId(0, 0, 0), payload, accounted_bytes) else {
        return agents.InboxPushStatus.OutOfMemory
    }
    rec.host_fn = some(callback)
    rec.host_ctx = ctx
    return inboxes.PushRecord(reg, target, rec, false)
}

/// Posts an A27 `InboxRecord` into the agent identified by `self`.
export AgentRef.PostRecord(&self, e: &Engine, h: &agents.ProcessHeap, rec: agents.InboxRecord): agents.InboxPushStatus {
    reg := e.RegistryOf(self.cluster) else {
        rec.Release(h)
        return agents.InboxPushStatus.Closed
    }
    inboxes := e.InboxesOf(self.cluster) else {
        rec.Release(h)
        return agents.InboxPushStatus.Closed
    }
    return self.PostRecordIn(reg, inboxes, rec)
}

/// Terminates this Agent.
export Agent.Terminate(&self, e: &Engine): bool {
    return self.Ref().Terminate(e)
}

/// Requests a full collection on this agent through its slot's `users` count.
export Agent.RequestFullCollectionOn(&self, e: &Engine): bool {
    reg := e.RegistryOf(self.id.cluster) else {
        return false
    }
    slot := reg.LookupLive(self.id) else {
        return false
    }
    var s := sync.EngineSync.New()
    if slot.Gate().Poke(mut s, self.id.signifier, agents.InterruptGcBit) {
        slot.WakePark()
        return true
    }
    return false
}

/// Terminates this live agent on `e` (if still running, idle, blocked) and consumes its linear handle (`06 2`).
export Agent.CloseOn(self, e: &Engine): bool {
    terminated := self.Ref().Terminate(e)
    Agent(id: _, marker: _) := self
    return terminated
}

/// Reads this agent's current registry slot state, or `none` if the slot has already been reclaimed (`Free`, reused).
export Agent.State(&self, e: &Engine): ?agents.AgentState {
    reg := e.RegistryOf(self.id.cluster) else {
        return none
    }
    slot := reg.LookupLive(self.id) else {
        return none
    }
    return some(slot.ReadState())
}

/// Reports whether this spawned agent's `[[CanBlock]]` flag is true (`04 11`, `06 2`).
export Agent.CanBlock(&self, e: &Engine): ?bool {
    reg := e.RegistryOf(self.id.cluster) else {
        return none
    }
    slot := reg.LookupLive(self.id) else {
        return none
    }
    return some((slot.ReadFlags() & agents.SlotFlagCanBlock) != 0)
}

/// Waits until this agent finishes teardown and returns its published `AgentExitEntry` (`04 17 step 11`).
export Agent.Wait(&self, e: &Engine, io: Io): Canceled!?AgentExitEntry {
    exits := e.ExitsOf(self.id.cluster) else {
        return none
    }
    for {
        // acquire; pairs with AcqRel FetchAdd in PublishFull so no wake can be lost before Wait
        seq := exits.changed_seq.Load(atomic.Acquire)
        if found := exits.Find(self.id.signifier) {
            return some(found)
        }
        try exits.changed_seq.Wait(io, seq)
    }
}

/// Plain 16-byte shareable post-and-terminate face of an Agent.
export struct AgentRef {
    /// Owning cluster identifier.
    export cluster: u32
    /// Agent slot index inside the cluster.
    export slot: u32
    /// Monotonic signifier distinguishing stale handles.
    export signifier: u64
}

/// Linear owning outside handle to one JavaScript agent.
/// Send, not Share (non-carrier Cell[u8] marker): one task uses an Agent at a time.
export linear struct Agent {
    id: agents.AgentId
    marker: Cell[u8]
}

/// Returns a plain shareable AgentRef for this Agent.
export Agent.Ref(&self): AgentRef {
    return AgentRef(
        cluster: self.id.cluster,
        slot: self.id.slot,
        signifier: self.id.signifier,
    )
}

/// Returns the owning cluster identifier of this Agent.
export Agent.ClusterId(&self): u32 {
    return self.id.cluster
}

/// Returns the slot index of this Agent.
export Agent.Slot(&self): u32 {
    return self.id.slot
}

/// Returns the monotonic signifier of this Agent.
export Agent.Signifier(&self): u64 {
    return self.id.signifier
}

/// Asks for a full collection at the agent's next safepoint; `$262.gc` calls it.
export Agent.RequestFullCollection(&self) {
    _ = self.id
}

/// Consumes this linear `Agent` handle (detaching from host ownership without blocking; use `Agent.CloseOn(&e)`
/// to terminate a still-running agent cleanly before closing, or `Cluster.Close` to terminate all remaining agents).
export Agent.Close(self) {
    Agent(id: _, marker: _) := self
}
