// Why: speculative JIT code needs monotonic cluster failure ledgers and epoch-safe code reclamation.
//
// What: ClusterLedger (New, Release, Record, ReadWord, SiteCount), CodeGcEntry, CodeGcAgent, and
// CodeGcState (New, RegisterAgent, IsLiveAgent, AgentSafepoint, UnregisterAgent, RegisterCode,
// SyncOverlay, RetireCode, Agents, ReserveEntry, MaxFnEnd, Entries, CollectReclaimable).
//
// How: ClusterLedger ORs per-site CheckKind bits monotonically; CodeGcState tracks agent safepoint
// epochs and overlay addresses so retired code is freed only after all live agents pass an epoch
// and hold no table, overlay, or active frame references.

/// One site's monotonic 32-bit ledger word in cluster-shared memory.
struct LedgerSiteSlot {
    fn_index: u32
    offset: u32
    bits: u32
}

/// Cluster-wide site ledger table storing monotonic `CheckKind` failure bitmasks per `(fn_index, offset)`.
/// Bits are OR'd monotonically on guard failure (unless suppressed for polymorphic/megamorphic sites) and never cleared.
/// Caller serializes access under the cluster's code lock.
export linear view struct ClusterLedger {
    slots: HeapList[LedgerSiteSlot]
    alloc: &Alloc
}

/// Allocates an empty `ClusterLedger` backed by `alloc`.
export ClusterLedger.New(a: &Arena, alloc: &Alloc): ClusterLedger from alloc {
    _ = a
    return ClusterLedger(
        slots: HeapList[LedgerSiteSlot].New(alloc),
        alloc: alloc,
    )
}

/// Releases all ledger slot storage.
export ClusterLedger.Release(self) {
    ClusterLedger(slots, alloc) := self
    var s := slots
    s.Free(alloc)
}

/// Records `kind_tag` (0..31) at `(fn_index, offset)`; returns true if the bit was newly set.
/// Returns false on invalid kind tag (`>= 32`) or allocation limit without panicking (G1).
export ClusterLedger.Record(mut self, fn_index: u32, offset: u32, kind_tag: u8): bool {
    if kind_tag >= 32 {
        return false
    }
    bit := u32(1) << u32(kind_tag)
    for i in 0..self.slots.Len() {
        slot := &self.slots[i]
        if slot.fn_index == fn_index && slot.offset == offset {
            prev := slot.bits
            self.slots[i].bits = prev | bit
            return (prev & bit) == 0
        }
    }
    self.slots.Push(self.alloc, LedgerSiteSlot(
        fn_index: fn_index,
        offset: offset,
        bits: bit,
    )) else {
        return false
    }
    return true
}

/// Returns the current ledger word for `(fn_index, offset)` (0 if nothing recorded).
export ClusterLedger.ReadWord(&self, fn_index: u32, offset: u32): u32 {
    for i in 0..self.slots.Len() {
        slot := &self.slots[i]
        if slot.fn_index == fn_index && slot.offset == offset {
            return slot.bits
        }
    }
    return 0
}

/// Returns the number of distinct sites recorded in the ledger.
export ClusterLedger.SiteCount(&self): int {
    return self.slots.Len()
}

/// Metadata tracked for each installed code object under code GC.
export struct CodeGcEntry {
    export code_index: u32
    export fn_index: u32
    export entry_addr: u64
    /// Owning agent slot index for agent-owned code (`0` = cluster-shared, `> 0` = overlay-only).
    export owner_agent: u32
    export retired: bool
    export retire_gen: u64
    export freed: bool
}

/// Registered live agent entry tracked for overlay scanning and safepoint epochs.
export struct CodeGcAgent {
    export agent_id: u32
    export cx_addr: uint
    export seen_gen: u64
    export alive: bool
}

/// Cluster-wide epoch and root state for retiring and freeing cluster-shared and agent-owned code.
export view struct CodeGcState {
    epoch: u64
    agents: List[CodeGcAgent]
    entries: List[CodeGcEntry]
}

/// Constructs an empty `CodeGcState` with epoch starting at 1.
export CodeGcState.New(a: &Arena): CodeGcState from a {
    return CodeGcState(
        epoch: 1,
        agents: List[CodeGcAgent].New(a),
        entries: List[CodeGcEntry].New(a),
    )
}

/// Registers a live agent with `agent_id != 0` and `cx_addr`. Returns false on invalid args, conflicting live `cx_addr`, or OOM.
export CodeGcState.RegisterAgent(mut self, agent_id: u32, cx_addr: uint): bool {
    if agent_id == 0 || cx_addr == 0 {
        return false
    }
    for i in 0..self.agents.Len() {
        if self.agents[i].agent_id == agent_id && self.agents[i].alive {
            return self.agents[i].cx_addr == cx_addr
        }
    }
    self.agents.Push(CodeGcAgent(
        agent_id: agent_id,
        cx_addr: cx_addr,
        seen_gen: self.epoch - 1,
        alive: true,
    )) else { return false }
    return true
}

/// Returns true if `(agent_id, cx_addr)` matches a currently live registered agent.
export CodeGcState.IsLiveAgent(&self, agent_id: u32, cx_addr: uint): bool {
    if agent_id == 0 || cx_addr == 0 {
        return false
    }
    for ag in self.agents.Items() {
        if ag.alive && ag.agent_id == agent_id && ag.cx_addr == cx_addr {
            return true
        }
    }
    return false
}

/// Records that live agent `agent_id` has passed a safepoint at the current cluster epoch.
export CodeGcState.AgentSafepoint(mut self, agent_id: u32) {
    if agent_id == 0 {
        return
    }
    for i in 0..self.agents.Len() {
        if self.agents[i].alive && self.agents[i].agent_id == agent_id {
            self.agents[i].seen_gen = self.epoch
            return
        }
    }
}

/// Unregisters exiting agent `agent_id` and retires all live agent-owned code objects owned by it.
/// Returns the number of agent-owned code objects retired by teardown.
export CodeGcState.UnregisterAgent(mut self, agent_id: u32): int {
    if agent_id == 0 {
        return 0
    }
    for i in 0..self.agents.Len() {
        if self.agents[i].alive && self.agents[i].agent_id == agent_id {
            self.agents[i].alive = false
        }
    }
    var retired_count := 0
    for j in 0..self.entries.Len() {
        if !self.entries[j].freed && !self.entries[j].retired && self.entries[j].owner_agent == agent_id {
            self.RetireIndex(j)
            retired_count += 1
        }
    }
    return retired_count
}

CodeGcState.RetireIndex(mut self, idx: int) {
    if self.entries[idx].retired || self.entries[idx].freed {
        return
    }
    self.epoch += 1
    self.entries[idx].retired = true
    self.entries[idx].retire_gen = self.epoch
}

/// Registers an installed code object. If `owner_agent != 0`, retires any earlier live agent-owned object for the same
/// `(owner_agent, fn_index)` because the agent's overlay now names the new code instead.
export CodeGcState.RegisterCode(mut self, code_index: u32, fn_index: u32, entry_addr: u64, owner_agent: u32): bool {
    if entry_addr == 0 {
        return false
    }
    if owner_agent != 0 {
        for i in 0..self.entries.Len() {
            e := &self.entries[i]
            if !e.freed && !e.retired && e.owner_agent == owner_agent && e.fn_index == fn_index && e.code_index != code_index {
                self.RetireIndex(i)
            }
        }
    }
    self.entries.Push(CodeGcEntry(
        code_index: code_index,
        fn_index: fn_index,
        entry_addr: entry_addr,
        owner_agent: owner_agent,
        retired: false,
        retire_gen: 0,
        freed: false,
    )) else { return false }
    return true
}

/// Synchronizes agent-owned entries for `(owner_agent, fn_index)` against `current_overlay_addr`:
/// retires any live agent-owned entry whose `entry_addr != current_overlay_addr`.
export CodeGcState.SyncOverlay(mut self, owner_agent: u32, fn_index: u32, current_overlay_addr: u64): int {
    if owner_agent == 0 {
        return 0
    }
    var n := 0
    for i in 0..self.entries.Len() {
        e := &self.entries[i]
        if !e.freed && !e.retired && e.owner_agent == owner_agent && e.fn_index == fn_index && e.entry_addr != current_overlay_addr {
            self.RetireIndex(i)
            n += 1
        }
    }
    return n
}

/// Explicitly retires `code_index` if live; returns true if newly retired or already retired.
export CodeGcState.RetireCode(mut self, code_index: u32): bool {
    for i in 0..self.entries.Len() {
        if !self.entries[i].freed && self.entries[i].code_index == code_index {
            self.RetireIndex(i)
            return true
        }
    }
    return false
}

/// Returns live agent slots so `rt` can read their `cx.tier_budget` overlay words.
export CodeGcState.Agents(&self): []CodeGcAgent from self {
    return self.agents.Items()
}

/// Pre-reserves capacity for one `CodeGcEntry` so subsequent `RegisterCode` cannot fail OOM after publication.
export CodeGcState.ReserveEntry(mut self): bool {
    self.entries.Push(CodeGcEntry(
        code_index: 0,
        fn_index: 0,
        entry_addr: 0,
        owner_agent: 0,
        retired: true,
        retire_gen: 0,
        freed: true,
    )) else { return false }
    _ = self.entries.Pop()
    return true
}

/// Returns the exclusive upper bound on `fn_index` across registered code objects (overflow-safe).
export CodeGcState.MaxFnEnd(&self): u32 {
    var end: u32 = 0
    for e in self.entries.Items() {
        if !e.freed && e.owner_agent != 0 {
            next := if e.fn_index < 0xFFFF_FFFF { e.fn_index + 1 } else { 0xFFFF_FFFF }
            if next > end {
                end = next
            }
        }
    }
    return end
}

/// Returns tracked code entries for inspection and tests.
export CodeGcState.Entries(&self): []CodeGcEntry from self {
    return self.entries.Items()
}

/// Scans retired entries against:
/// - `live_table_codes`: code-object indices named by cluster `CodeTable` function entries;
/// - `live_overlay_addrs`: non-zero overlay addresses read from every live agent's `cx.tier_budget`;
/// - `active_frame_codes`: code-object indices referenced by active native/Lumen frames, IC chains, or code-to-code edges;
/// and marks every retired entry whose epoch has passed for all surviving live agents and which has zero references as `freed`,
/// returning their `code_index` list for `CodeTable.FreeEntry` and dependency-list removal.
export CodeGcState.CollectReclaimable(
    mut self,
    a: &Arena,
    live_table_codes: []u32,
    live_overlay_addrs: []u64,
    active_frame_codes: []u32,
): OutOfMemory![]u32 from a {
    // First, any agent-owned live entry whose owning agent exited or whose entry_addr is absent from live overlays is retired.
    for i in 0..self.entries.Len() {
        e := &self.entries[i]
        if e.freed || e.retired || e.owner_agent == 0 {
            continue
        }
        var owner_alive := false
        for ag in self.agents.Items() {
            if ag.alive && ag.agent_id == e.owner_agent {
                owner_alive = true
                break
            }
        }
        var overlay_live := false
        if owner_alive {
            for addr in live_overlay_addrs {
                if addr == e.entry_addr {
                    overlay_live = true
                    break
                }
            }
        }
        if !owner_alive || !overlay_live {
            self.RetireIndex(i)
        }
    }

    var out := List[u32].New(a)
    for i in 0..self.entries.Len() {
        e := self.entries[i]
        if e.freed || !e.retired {
            continue
        }
        var epoch_ok := true
        for ag in self.agents.Items() {
            if ag.alive && ag.seen_gen < e.retire_gen {
                epoch_ok = false
                break
            }
        }
        if !epoch_ok {
            continue
        }
        var referenced := false
        for ci in live_table_codes {
            if ci == e.code_index {
                referenced = true
                break
            }
        }
        if !referenced {
            for addr in live_overlay_addrs {
                if addr == e.entry_addr {
                    referenced = true
                    break
                }
            }
        }
        if !referenced {
            for ac in active_frame_codes {
                if ac == e.code_index {
                    referenced = true
                    break
                }
            }
        }
        if !referenced {
            self.entries[i].freed = true
            try out.Push(e.code_index)
        }
    }
    return out.Done()[..]
}
