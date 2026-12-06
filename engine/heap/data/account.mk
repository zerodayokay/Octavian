// Why: external memory committed for backing stores or reported by an embedder must be tracked per agent to enforce caps and trigger old-space GC pressure.
// What: `PressureFloorBytes`, `Account`, `EmptyAccount`, and `Accounts` (`New`, `Of`, `Charge`, `Uncharge`, `Commit`, `ChargeHost`, `UnchargeHost`, `PressureDue`, `SetEpoch`, `CycleStarted`, `Move`).
// How: keys per-agent `Account` records by agent slot id (with agent 0 as the cluster account) inside the data cage rather than in `Cx`.

/// External bytes allocated since an agent's last old-space cycle that trigger a cycle (64 MiB target).
export const PressureFloorBytes: u64 = 67_108_864

/// One agent's external-memory account.
export struct Account {
    /// Bytes committed for the agent's stores and reported by its host (XM3).
    export committed: u64
    /// Of `committed`, the bytes the host reported (XM3, XM6).
    export host: u64
    /// Bytes reserved for the agent's growable stores and not committed (XM1's per-agent cap).
    export reserved_uncommitted: u64
    /// External bytes allocated since the agent's last old-space cycle started (XM5).
    export since_cycle: u64
    /// The mark epoch of the agent's current or last old-space cycle: its new entries take it (allocated black, OS7),
    /// and its sweep keeps the entries marked with it (XM4).
    export epoch: u8
}

/// The empty account.
export const EmptyAccount: Account = Account(committed: 0, host: 0, reserved_uncommitted: 0, since_cycle: 0, epoch: 0)

/// The accounts of a cluster's agents.
export view struct Accounts {
    by_agent: Map[u32, Account]
}

/// No accounts yet.
export Accounts.New(a: &Arena): Accounts from a {
    return Accounts(by_agent: Map[u32, Account].New(a))
}

/// `agent`'s account, empty for an agent with none.
export Accounts.Of(&self, agent: u32): Account {
    if acc := self.by_agent.Get(&agent) {
        return *acc
    }
    return EmptyAccount
}

// `agent`'s account for writing, made empty first if it has none.
Accounts.Ensure(mut self, agent: u32): OutOfMemory!mut Account from self {
    return try self.by_agent.Ensure(agent, EmptyAccount)
}

/// Charges `committed` newly allocated bytes and `uncommitted` newly reserved ones to `agent` (XM3, XM5).
export Accounts.Charge(mut self, agent: u32, committed: u64, uncommitted: u64): OutOfMemory!void {
    acc := try self.Ensure(agent)
    acc.committed = acc.committed +% committed
    acc.reserved_uncommitted = acc.reserved_uncommitted +% uncommitted
    acc.since_cycle = acc.since_cycle +% committed
}

/// Takes `committed` and `uncommitted` bytes off `agent`'s account, saturating at 0 (XM3).
export Accounts.Uncharge(mut self, agent: u32, committed: u64, uncommitted: u64) {
    if acc := self.by_agent.GetMut(&agent) {
        acc.committed = if acc.committed > committed { acc.committed -% committed } else { 0 }
        acc.reserved_uncommitted = if acc.reserved_uncommitted > uncommitted { acc.reserved_uncommitted -% uncommitted } else { 0 }
    }
}

/// Moves `uncommitted` reserved bytes of `agent`'s to committed, as a growable store commits pages (XM1, XM3, XM5).
export Accounts.Commit(mut self, agent: u32, bytes: u64): OutOfMemory!void {
    acc := try self.Ensure(agent)
    acc.reserved_uncommitted = if acc.reserved_uncommitted > bytes { acc.reserved_uncommitted -% bytes } else { 0 }
    acc.committed = acc.committed +% bytes
    acc.since_cycle = acc.since_cycle +% bytes
}

/// Charges `bytes` the host reports for `agent` (XM3, XM6); they count toward XM5's pressure too.
export Accounts.ChargeHost(mut self, agent: u32, bytes: u64): OutOfMemory!void {
    acc := try self.Ensure(agent)
    acc.committed = acc.committed +% bytes
    acc.host = acc.host +% bytes
    acc.since_cycle = acc.since_cycle +% bytes
}

/// Takes `bytes` the host freed off `agent`'s account, saturating at 0 (XM3).
export Accounts.UnchargeHost(mut self, agent: u32, bytes: u64) {
    if acc := self.by_agent.GetMut(&agent) {
        taken := if acc.host > bytes { bytes } else { acc.host }
        acc.host = acc.host -% taken
        acc.committed = if acc.committed > taken { acc.committed -% taken } else { 0 }
    }
}

/// True when `agent`'s external bytes allocated since its last old-space cycle exceed its old live bytes, or reach
/// 64 MiB: the next allocation slow path starts a cycle (XM5, OS1).
export Accounts.PressureDue(&self, agent: u32, old_live_bytes: u64): bool {
    since := self.Of(agent).since_cycle
    return since > old_live_bytes || since >= PressureFloorBytes
}

/// Sets `agent`'s mark epoch, as its old-space cycle's start pause sets the cycle's (OS2 step 1).
export Accounts.SetEpoch(mut self, agent: u32, epoch: u8): OutOfMemory!void {
    acc := try self.Ensure(agent)
    acc.epoch = epoch
}

/// Resets `agent`'s XM5 counter: its old-space cycle started (OS2 step 1).
export Accounts.CycleStarted(mut self, agent: u32) {
    if acc := self.by_agent.GetMut(&agent) {
        acc.since_cycle = 0
    }
}

/// Moves `committed` bytes of charge from agent `from` to agent `to` (a transfer, XM2; an ending agent's shared
/// stores, XM3); not counted as new allocation for XM5.
export Accounts.Move(mut self, from: u32, to: u32, committed: u64, uncommitted: u64): OutOfMemory!void {
    dst := try self.Ensure(to)
    dst.committed = dst.committed +% committed
    dst.reserved_uncommitted = dst.reserved_uncommitted +% uncommitted
    self.Uncharge(from, committed, uncommitted)
}
