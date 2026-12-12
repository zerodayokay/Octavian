// Why: dead non-shared backing stores must be reclaimed per agent on GC sweep, and GC pressure or host-reported external bytes must stay accounted cleanly.
// What: `Stores` methods `SetMarkEpoch`, `MarkEpoch`, `Sweep`, `SweepAllAgentNonShared`, `AccountOf`, `PressureDue`, `CycleStarted`, `ReportHostBytes`, `ReleaseHostBytes`, and `AdoptHostBytes`.
// How: assigns the agent current mark epoch on allocation, sweeps unmarked non-shared entries owned by that agent, and updates per-agent or cluster pressure counters.

import cage
import oct_platform.vm
import trusted

/// Sets agent `agent`'s mark epoch, which its new entries take and its sweep keeps: its cycle's start pause sets the
/// new cycle's (OS2 step 1, OS7).
export Stores.SetMarkEpoch(&self, agent: u32, epoch: u8): OutOfMemory!void {
    var g := self.state.Lock()
    g.Mut().accounts.SetEpoch(agent, epoch) else err {
        g.Unlock()
        fail err
    }
    g.Unlock()
}

/// Agent `agent`'s mark epoch.
export Stores.MarkEpoch(&self, agent: u32): u8 {
    var g := self.state.Lock()
    ep := g.Ref().accounts.Of(agent).epoch
    g.Unlock()
    return ep
}

/// Frees every live store agent `agent` owns that is not shared and whose entry the agent's current cycle did not
/// mark, its bytes with it (XM4, OS2 step 5). Returns how many entries it freed.
export Stores.Sweep(&self, c: &cage.Cage, rt: &vm.ReservationTable, agent: u32): u32 {
    var freed: u32
    {
        var g := self.state.Lock()
        defer g.Unlock()
        st := g.Mut()
        epoch := st.accounts.Of(agent).epoch
        freed = 0
        n := st.table.CommittedLen()
        var i: u32 = 1
        for i < n {
            idx := trusted.StoreIndex(raw: i)
            e := st.table.Get(idx)
            live := (e.flags & trusted.StoreFlagLive) != 0
            unmarked := live && e.owner == agent && (e.flags & trusted.StoreFlagShared) == 0 && e.mark != epoch
            if unmarked && FreeEntryLocked(st, c, rt, idx, e) {
                freed = freed +% 1
            }
            i = i +% 1
        }
    }
    return freed
}

/// Frees every non-shared live store owned by `agent` (detached or attached) as `agent` tears down.
/// Leaves shared stores untouched (their charges move to owner 0 via `AgentEnded`). Returns freed count.
export Stores.SweepAllAgentNonShared(&self, c: &cage.Cage, rt: &vm.ReservationTable, agent: u32): u32 {
    var freed: u32
    {
        var g := self.state.Lock()
        defer g.Unlock()
        st := g.Mut()
        freed = 0
        n := st.table.CommittedLen()
        var i: u32 = 1
        for i < n {
            idx := trusted.StoreIndex(raw: i)
            e := st.table.Get(idx)
            live := (e.flags & trusted.StoreFlagLive) != 0
            if live && e.owner == agent && (e.flags & trusted.StoreFlagShared) == 0 {
                if FreeEntryLocked(st, c, rt, idx, e) {
                    freed = freed +% 1
                }
            }
            i = i +% 1
        }
    }
    return freed
}

// ---- accounting and pressure (XM3, XM5) ----

/// Agent `agent`'s external-memory account (XM3).
export Stores.AccountOf(&self, agent: u32): Account {
    var g := self.state.Lock()
    acc := g.Ref().accounts.Of(agent)
    g.Unlock()
    return acc
}

/// True when agent `agent`'s external bytes since its last old-space cycle call for a cycle, given its old live bytes
/// after that cycle (XM5).
export Stores.PressureDue(&self, agent: u32, old_live_bytes: u64): bool {
    var g := self.state.Lock()
    due := g.Ref().accounts.PressureDue(agent, old_live_bytes)
    g.Unlock()
    return due
}

/// Resets agent `agent`'s XM5 counter as its old-space cycle starts (OS2 step 1).
export Stores.CycleStarted(&self, agent: u32) {
    var g := self.state.Lock()
    g.Mut().accounts.CycleStarted(agent)
    g.Unlock()
}

// ---- host memory (XM3, XM6) ----

/// Charges `bytes` of external memory the host reports for agent `agent` through 06's API (XM3).
export Stores.ReportHostBytes(&self, agent: u32, bytes: u64): OutOfMemory!void {
    var g := self.state.Lock()
    g.Mut().accounts.ChargeHost(agent, bytes) else err {
        g.Unlock()
        fail err
    }
    g.Unlock()
}

/// Takes `bytes` the host reports freed off agent `agent`'s account (XM3).
export Stores.ReleaseHostBytes(&self, agent: u32, bytes: u64) {
    var g := self.state.Lock()
    g.Mut().accounts.UnchargeHost(agent, bytes)
    g.Unlock()
}

/// Makes a host-owned fixed store holding a copy of `bytes` (XM6: a host buffer outside the data cage is copied in,
/// since JIT code and builtins reach stores only inside it, C9). The store is flagged Host and charged to `owner`.
export Stores.AdoptHostBytes(&self, c: &cage.Cage, rt: &vm.ReservationTable, owner: u32, bytes: []u8): vm.Error!trusted.StoreIndex {
    n := Cast[u64](bytes.Len())
    idx := try self.AllocateWith(c, rt, owner, n, n, trusted.StoreFlagHost)
    // INVARIANT C9: the new store's n bytes are committed inside the usable data cage, so the copy is in range.
    _ = c.DataCopyIn(self.Table().Offset(idx), bytes)
    return idx
}
