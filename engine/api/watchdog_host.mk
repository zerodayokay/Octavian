// Why: an Engine needs pre-allocated per-cluster auxiliary tables, start gates, and a carrier watchdog loop to enforce agent deadlines.
// What: ClusterAuxHost, ClusterRegistryHost, Engine.{AllocStartGate, WaitStartGateEntered, ReleaseStartGate, FreeStartGate}, RunWatchdogReaper, and RunWatchdog.
// How: scans active cluster AgentRegistry slots for soft/hard deadlines and quantums, wakes expired gates, and reaps dead slots after two scan epochs.

import oct_base.sync
import oct_exec.agents
import oct_exec.agents.watchdog
import oct_jit.rt
import std.atomic

/// One 8-cluster slice of `ClusterAuxHost` (`8 * 8 = 64 = MaxEngineClusters`).
linear mut view struct ClusterAuxBank8 {
    cluster_ids: [8]atomic.Atomic[u32]
    exits: [8]AgentExitTable
    mailboxes: [8]SupervisorMailbox
    // lock ClusterAuxHost pending-start lock
    start_reqs: [8]atomic.Spin[PendingStartSlot]
}

ClusterAuxBank8.New(h_opt: ?&agents.ProcessHeap): ClusterAuxBank8 {
    return ClusterAuxBank8(
        cluster_ids: [
            atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0),
            atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0),
        ],
        exits: [
            AgentExitTable.New(), AgentExitTable.New(), AgentExitTable.New(), AgentExitTable.New(),
            AgentExitTable.New(), AgentExitTable.New(), AgentExitTable.New(), AgentExitTable.New(),
        ],
        mailboxes: [
            SupervisorMailbox.New(h_opt), SupervisorMailbox.New(h_opt), SupervisorMailbox.New(h_opt), SupervisorMailbox.New(h_opt),
            SupervisorMailbox.New(h_opt), SupervisorMailbox.New(h_opt), SupervisorMailbox.New(h_opt), SupervisorMailbox.New(h_opt),
        ],
        start_reqs: [
            NewEmptyPendingStartSpin(h_opt), NewEmptyPendingStartSpin(h_opt), NewEmptyPendingStartSpin(h_opt), NewEmptyPendingStartSpin(h_opt),
            NewEmptyPendingStartSpin(h_opt), NewEmptyPendingStartSpin(h_opt), NewEmptyPendingStartSpin(h_opt), NewEmptyPendingStartSpin(h_opt),
        ],
    )
}

ClusterAuxBank8.Close(self) {
    ClusterAuxBank8(cluster_ids: _, exits, mailboxes, start_reqs) := self
    [e0, e1, e2, e3, e4, e5, e6, e7] := exits
    e0.Close()
    e1.Close()
    e2.Close()
    e3.Close()
    e4.Close()
    e5.Close()
    e6.Close()
    e7.Close()
    [m0, m1, m2, m3, m4, m5, m6, m7] := mailboxes
    m0.Close()
    m1.Close()
    m2.Close()
    m3.Close()
    m4.Close()
    m5.Close()
    m6.Close()
    m7.Close()
    [s0, s1, s2, s3, s4, s5, s6, s7] := start_reqs
    FreePendingStartSpin(s0)
    FreePendingStartSpin(s1)
    FreePendingStartSpin(s2)
    FreePendingStartSpin(s3)
    FreePendingStartSpin(s4)
    FreePendingStartSpin(s5)
    FreePendingStartSpin(s6)
    FreePendingStartSpin(s7)
}

/// Auxiliary `Share` per-cluster tables living in `octavian.Run` (`exits`, `mailboxes`, `start_gates`, dispatcher handoffs).
/// Eight banks of 8 (`MaxEngineClusters = 64`) with heap-backed queues (`O08`).
linear mut view struct ClusterAuxHost {
    banks: [8]ClusterAuxBank8
    start_gates: [16]atomic.Atomic[u32]
    dispatch_seq: atomic.Atomic[u32]
    dispatch_stop: atomic.Atomic[u32]
    reap_seq: atomic.Atomic[u32]
    reap_stop: atomic.Atomic[u32]
    sup_live_reservations: atomic.Atomic[i64]
}

ClosePipes(pipes: HeapList[BridgePipe], alloc: &Alloc) {
    var pm := pipes
    for {
        p := pm.Pop() else { break }
        p.Close()
    }
    pm.FreeEmpty(alloc)
}

ClusterAuxHost.New(h_opt: ?&agents.ProcessHeap): ClusterAuxHost {
    return ClusterAuxHost(
        banks: [
            ClusterAuxBank8.New(h_opt), ClusterAuxBank8.New(h_opt), ClusterAuxBank8.New(h_opt), ClusterAuxBank8.New(h_opt),
            ClusterAuxBank8.New(h_opt), ClusterAuxBank8.New(h_opt), ClusterAuxBank8.New(h_opt), ClusterAuxBank8.New(h_opt),
        ],
        start_gates: [
            atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0),
            atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0),
            atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0),
            atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0), atomic.Atomic[u32].New(0),
        ],
        dispatch_seq: atomic.Atomic[u32].New(0),
        dispatch_stop: atomic.Atomic[u32].New(0),
        reap_seq: atomic.Atomic[u32].New(0),
        reap_stop: atomic.Atomic[u32].New(0),
        sup_live_reservations: atomic.Atomic[i64].New(0),
    )
}

ClusterAuxHost.Close(self) {
    ClusterAuxHost(
        banks,
        start_gates: _,
        dispatch_seq: _,
        dispatch_stop: _,
        reap_seq: _,
        reap_stop: _,
        sup_live_reservations: _,
    ) := self
    [b0, b1, b2, b3, b4, b5, b6, b7] := banks
    b0.Close()
    b1.Close()
    b2.Close()
    b3.Close()
    b4.Close()
    b5.Close()
    b6.Close()
    b7.Close()
}

ClusterAuxHost.InstallAt(&self, idx: int, cluster_id: u32) {
    bk := idx >> 3
    off := idx & 7
    self.banks[bk].exits[off].Reset()
    self.banks[bk].mailboxes[off].Reset()
    {
        var g := self.banks[bk].start_reqs[off].Lock()
        defer g.Unlock()
        if p := mut g.Mut().hs {
            p.cfg.Clear()
            p.host_fns.Clear()
        }
    }
    // release; pairs with Acquire load in SlotIndexOf
    self.banks[bk].cluster_ids[off].Store(cluster_id, atomic.Release)
}

ClusterAuxHost.RemoveAt(&self, idx: int) {
    bk := idx >> 3
    off := idx & 7
    {
        var g := self.banks[bk].start_reqs[off].Lock()
        defer g.Unlock()
        if p := mut g.Mut().hs {
            p.cfg.Clear()
            p.host_fns.Clear()
        }
    }
    // release; pairs with Acquire load in SlotIndexOf
    self.banks[bk].cluster_ids[off].Store(0, atomic.Release)
}

ClusterAuxHost.RequestSupervisorStart(&self, cluster_id: u32, cfg: ClusterInitCfg, host_fns: &HostFnTable): bool {
    idx := self.SlotIndexOf(cluster_id)
    if idx < 0 {
        return false
    }
    var sg := self.banks[idx >> 3].start_reqs[idx & 7].Lock()
    var ok := false
    if p := mut sg.Mut().hs {
        p.cfg.Clear()
        p.host_fns.Clear()
        ok = true
        alloc := p.heap.Alloc()
        n := host_fns.Len()
        var hi: u32 = 0
        for hi < n {
            if hb := host_fns.Get(hi) {
                p.host_fns.Push(alloc, hb) else {
                    ok = false
                    break
                }
            }
            hi = hi +% 1
        }
        if ok {
            p.cfg.Push(alloc, cfg) else {
                p.host_fns.Clear()
                ok = false
            }
        } else {
            p.host_fns.Clear()
        }
    }
    sg.Unlock()
    if !ok {
        return false
    }
    // acq_rel; pairs with Acquire in ClusterDispatcher
    _ = self.dispatch_seq.FetchAdd(1, atomic.AcqRel)
    self.dispatch_seq.Wake(true)
    return true
}

linear struct PendingStartReq {
    cfg: ClusterInitCfg
    host_fns: HostFnTable
}

ClusterAuxHost.PollPendingStart(&self, idx: int): ?PendingStartReq {
    var sg := self.banks[idx >> 3].start_reqs[idx & 7].Lock()
    if p := mut sg.Mut().hs {
        if cfg := p.cfg.Pop() {
            var tbl := HostFnTable.New()
            for hb in p.host_fns.Items() {
                if !tbl.Push(hb) {
                    p.host_fns.Clear()
                    sg.Unlock()
                    tbl.Close()
                    return none
                }
            }
            p.host_fns.Clear()
            sg.Unlock()
            return some(PendingStartReq(cfg: cfg, host_fns: tbl))
        }
    }
    sg.Unlock()
    return none
}

ClusterAuxHost.StopDispatcher(&self) {
    // release; pairs with Acquire load in ClusterDispatcher
    self.dispatch_stop.Store(1, atomic.Release)
    // acq_rel; pairs with Acquire in ClusterDispatcher
    _ = self.dispatch_seq.FetchAdd(1, atomic.AcqRel)
    self.dispatch_seq.Wake(true)
}

ClusterAuxHost.NotifyReaped(&self) {
    // acq_rel; pairs with Acquire load in RunWatchdogReaper
    _ = self.reap_seq.FetchAdd(1, atomic.AcqRel)
    self.reap_seq.Wake(true)
}

ClusterAuxHost.StopReaper(&self) {
    // release; pairs with Acquire load in RunWatchdogReaper
    self.reap_stop.Store(1, atomic.Release)
    // acq_rel; pairs with Acquire load in RunWatchdogReaper
    _ = self.reap_seq.FetchAdd(1, atomic.AcqRel)
    self.reap_seq.Wake(true)
}

ClusterAuxHost.AddSupReservations(&self, delta: i64) {
    // acq_rel; pairs with Acquire load in SupLiveReservations
    _ = self.sup_live_reservations.FetchAdd(delta, atomic.AcqRel)
}

ClusterAuxHost.SupLiveReservations(&self): int {
    // acquire; pairs with AcqRel FetchAdd in AddSupReservations
    v := self.sup_live_reservations.Load(atomic.Acquire)
    if v <= 0 {
        return 0
    }
    return Cast[int](v)
}

ClusterAuxHost.SlotIndexOf(&self, cluster_id: u32): int {
    for i in 0..MaxEngineClusters {
        // acquire; pairs with Release stores in InstallAt and RemoveAt
        if self.banks[i >> 3].cluster_ids[i & 7].Load(atomic.Acquire) == cluster_id {
            return i
        }
    }
    return -1
}

ClusterAuxHost.ExitsOf(&self, cluster_id: u32): ?&AgentExitTable from self {
    idx := self.SlotIndexOf(cluster_id)
    if idx < 0 {
        return none
    }
    return some(&self.banks[idx >> 3].exits[idx & 7])
}

ClusterAuxHost.MailboxOf(&self, cluster_id: u32): ?&SupervisorMailbox from self {
    idx := self.SlotIndexOf(cluster_id)
    if idx < 0 {
        return none
    }
    return some(&self.banks[idx >> 3].mailboxes[idx & 7])
}

ClusterAuxHost.AllocStartGate(&self): ?int {
    for i in 0..MaxStartGates {
        // acq_rel/acquire; pairs with Release store in FreeStartGate
        res := self.start_gates[i].CompareExchange(StartGateFree, StartGateArmed, atomic.AcqRel, atomic.Acquire)
        if res.ok {
            return some(i)
        }
    }
    return none
}

ClusterAuxHost.StartGateAt(&self, gate_id: int): ?&atomic.Atomic[u32] from self {
    if gate_id < 0 || gate_id >= MaxStartGates {
        return none
    }
    return some(&self.start_gates[gate_id])
}

ClusterAuxHost.FreeStartGate(&self, gate_id: int) {
    if gate_id >= 0 && gate_id < MaxStartGates {
        // release; pairs with AcqRel CAS in AllocStartGate
        self.start_gates[gate_id].Store(StartGateFree, atomic.Release)
    }
}

/// One 8-cluster slice of `ClusterRegistryHost` (`8 * 8 = 64 = MaxEngineClusters`).
linear mut view struct ClusterRegistryBank8 {
    slots: [8]ClusterRegistrySlot
}

ClusterRegistryBank8.New(h_opt: ?&agents.ProcessHeap, inbox_slots: int): OutOfMemory!ClusterRegistryBank8 {
    var s0 := try NewClusterSlot(h_opt, inbox_slots)
    var s1 := NewClusterSlot(h_opt, inbox_slots) else err {
        s0.Close()
        fail err
    }
    var s2 := NewClusterSlot(h_opt, inbox_slots) else err {
        s1.Close()
        s0.Close()
        fail err
    }
    var s3 := NewClusterSlot(h_opt, inbox_slots) else err {
        s2.Close()
        s1.Close()
        s0.Close()
        fail err
    }
    var s4 := NewClusterSlot(h_opt, inbox_slots) else err {
        s3.Close()
        s2.Close()
        s1.Close()
        s0.Close()
        fail err
    }
    var s5 := NewClusterSlot(h_opt, inbox_slots) else err {
        s4.Close()
        s3.Close()
        s2.Close()
        s1.Close()
        s0.Close()
        fail err
    }
    var s6 := NewClusterSlot(h_opt, inbox_slots) else err {
        s5.Close()
        s4.Close()
        s3.Close()
        s2.Close()
        s1.Close()
        s0.Close()
        fail err
    }
    var s7 := NewClusterSlot(h_opt, inbox_slots) else err {
        s6.Close()
        s5.Close()
        s4.Close()
        s3.Close()
        s2.Close()
        s1.Close()
        s0.Close()
        fail err
    }
    return ClusterRegistryBank8(slots: [s0, s1, s2, s3, s4, s5, s6, s7])
}

ClusterRegistryBank8.Close(self) {
    ClusterRegistryBank8(slots) := self
    [s0, s1, s2, s3, s4, s5, s6, s7] := slots
    s0.Close()
    s1.Close()
    s2.Close()
    s3.Close()
    s4.Close()
    s5.Close()
    s6.Close()
    s7.Close()
}

/// Process-wide (per-Engine) pre-allocated cluster registry table living in `octavian.Run` outside `wd_scope`.
/// Lets `AgentRef.Terminate`, `Agent.Wait`, and `RunWatchdog` reach cluster slots without locking or globals.
linear mut view struct ClusterRegistryHost {
    banks: [8]ClusterRegistryBank8
    aux: &ClusterAuxHost
    bank: ?BridgePipeBank
    // The process's one JIT code installer, shared by every agent's live tier runtime: the engine is a
    // process singleton (`vm.TryAcquireEngine`), and this host outlives every cluster and agent it registers.
    jit_code: rt.LiveSharedCode
}

NewClusterSlot(h_opt: ?&agents.ProcessHeap, inbox_slots: int): OutOfMemory!ClusterRegistrySlot {
    reg_val := try agents.AgentRegistry.NewLazy(0, DefaultClusterMaxAgentSlots)
    if h := h_opt {
        ib := agents.AgentInboxBank.New(h, inbox_slots) else err {
            reg_val.Close()
            fail err
        }
        return ClusterRegistrySlot(
            cluster_id: atomic.Atomic[u32].New(0),
            sweeping: atomic.Atomic[u32].New(0),
            reg: reg_val,
            inboxes: some(ib),
        )
    }
    return ClusterRegistrySlot(
        cluster_id: atomic.Atomic[u32].New(0),
        sweeping: atomic.Atomic[u32].New(0),
        reg: reg_val,
        inboxes: none,
    )
}

ClusterRegistryHost.New(h_opt: ?&agents.ProcessHeap, aux: &ClusterAuxHost, inbox_slots: int): OutOfMemory!ClusterRegistryHost {
    var b0 := try ClusterRegistryBank8.New(h_opt, inbox_slots)
    var b1 := ClusterRegistryBank8.New(h_opt, inbox_slots) else err {
        b0.Close()
        fail err
    }
    var b2 := ClusterRegistryBank8.New(h_opt, inbox_slots) else err {
        b1.Close()
        b0.Close()
        fail err
    }
    var b3 := ClusterRegistryBank8.New(h_opt, inbox_slots) else err {
        b2.Close()
        b1.Close()
        b0.Close()
        fail err
    }
    var b4 := ClusterRegistryBank8.New(h_opt, inbox_slots) else err {
        b3.Close()
        b2.Close()
        b1.Close()
        b0.Close()
        fail err
    }
    var b5 := ClusterRegistryBank8.New(h_opt, inbox_slots) else err {
        b4.Close()
        b3.Close()
        b2.Close()
        b1.Close()
        b0.Close()
        fail err
    }
    var b6 := ClusterRegistryBank8.New(h_opt, inbox_slots) else err {
        b5.Close()
        b4.Close()
        b3.Close()
        b2.Close()
        b1.Close()
        b0.Close()
        fail err
    }
    var b7 := ClusterRegistryBank8.New(h_opt, inbox_slots) else err {
        b6.Close()
        b5.Close()
        b4.Close()
        b3.Close()
        b2.Close()
        b1.Close()
        b0.Close()
        fail err
    }
    bank := if h := h_opt {
        b := BridgePipeBank.New(h) else err {
            b7.Close()
            b6.Close()
            b5.Close()
            b4.Close()
            b3.Close()
            b2.Close()
            b1.Close()
            b0.Close()
            fail err
        }
        some(b)
    } else {
        none
    }
    return ClusterRegistryHost(
        banks: [b0, b1, b2, b3, b4, b5, b6, b7],
        aux: aux,
        bank: bank,
        jit_code: rt.LiveSharedCode.New(),
    )
}

ClusterRegistryHost.Close(self) {
    ClusterRegistryHost(banks, aux: _, bank, jit_code) := self
    jit_code.Close()
    [b0, b1, b2, b3, b4, b5, b6, b7] := banks
    b0.Close()
    b1.Close()
    b2.Close()
    b3.Close()
    b4.Close()
    b5.Close()
    b6.Close()
    b7.Close()
    if b := bank {
        b.Close()
    }
}

ClusterRegistryHost.Install(&self, cluster_id: u32): bool {
    if cluster_id == 0 || cluster_id >= ClusterSlotPending {
        return false
    }
    for i in 0..MaxEngineClusters {
        sl := &self.banks[i >> 3].slots[i & 7]
        // acq_rel/acquire; pairs with the release store in ClusterRegistryHost.Remove
        res := sl.cluster_id.CompareExchange(0, ClusterSlotPending, atomic.AcqRel, atomic.Acquire)
        if res.ok {
            sl.reg.ResetForCluster(cluster_id)
            self.aux.InstallAt(i, cluster_id)
            // release; pairs with the acquire load in ClusterRegistryHost.RegistryOf and ClusterRegistryHost.SweepAllReaped
            sl.cluster_id.Store(cluster_id, atomic.Release)
            return true
        }
    }
    return false
}

ClusterRegistryHost.Remove(&self, cluster_id: u32) {
    if cluster_id == 0 || cluster_id >= ClusterSlotPending {
        return
    }
    for i in 0..MaxEngineClusters {
        sl := &self.banks[i >> 3].slots[i & 7]
        // acq_rel/acquire; pairs with the release store in ClusterRegistryHost.Install
        res := sl.cluster_id.CompareExchange(cluster_id, ClusterSlotPending, atomic.AcqRel, atomic.Acquire)
        if res.ok {
            self.aux.RemoveAt(i)
            for {
                // acquire; pairs with the acq_rel fetch-sub in ClusterRegistryHost.SweepAllReaped
                if sl.sweeping.Load(atomic.Acquire) == 0 {
                    break
                }
                atomic.Pause()
            }
            sl.reg.ResetForCluster(0)
            // release; pairs with the acq_rel CAS in ClusterRegistryHost.Install
            sl.cluster_id.Store(0, atomic.Release)
            return
        }
    }
}

ClusterRegistryHost.RegistryOf(&self, cluster_id: u32): ?&agents.AgentRegistry from self {
    if cluster_id == 0 || cluster_id >= ClusterSlotPending {
        return none
    }
    for i in 0..MaxEngineClusters {
        sl := &self.banks[i >> 3].slots[i & 7]
        // acquire; pairs with Release stores in Install and Remove
        if sl.cluster_id.Load(atomic.Acquire) == cluster_id {
            return some(&sl.reg)
        }
    }
    return none
}

ClusterRegistryHost.InboxesOf(&self, cluster_id: u32): ?&agents.AgentInboxBank from self {
    if cluster_id == 0 || cluster_id >= ClusterSlotPending {
        return none
    }
    for i in 0..MaxEngineClusters {
        sl := &self.banks[i >> 3].slots[i & 7]
        // acquire; pairs with Release stores in Install and Remove
        if sl.cluster_id.Load(atomic.Acquire) == cluster_id {
            if ib := &sl.inboxes {
                return some(&*ib)
            }
            return none
        }
    }
    return none
}

ClusterRegistryHost.SlotInboxesAt(&self, idx: int): ?&agents.AgentInboxBank from self {
    if ib := &self.banks[idx >> 3].slots[idx & 7].inboxes {
        return some(&*ib)
    }
    return none
}

ClusterRegistryHost.ExitsOf(&self, cluster_id: u32): ?&AgentExitTable from self {
    return self.aux.ExitsOf(cluster_id)
}

ClusterRegistryHost.RequestSupervisorStart(&self, cluster_id: u32, cfg: ClusterInitCfg, host_fns: &HostFnTable): bool {
    return self.aux.RequestSupervisorStart(cluster_id, cfg, host_fns)
}

ClusterRegistryHost.SlotRegistryAt(&self, idx: int): &agents.AgentRegistry from self {
    return &self.banks[idx >> 3].slots[idx & 7].reg
}

ClusterRegistryHost.ExitsAt(&self, idx: int): &AgentExitTable from self {
    return &self.aux.banks[idx >> 3].exits[idx & 7]
}

ClusterRegistryHost.MailboxAt(&self, idx: int): &SupervisorMailbox from self {
    return &self.aux.banks[idx >> 3].mailboxes[idx & 7]
}

ClusterRegistryHost.MailboxOf(&self, cluster_id: u32): ?&SupervisorMailbox from self {
    return self.aux.MailboxOf(cluster_id)
}

ClusterRegistryHost.BridgePipeAt(&self, cluster_id: u32, slot: int): ?&BridgePipe from self {
    idx := self.aux.SlotIndexOf(cluster_id)
    if idx < 0 || slot < 0 || slot >= MaxBridgeSlots {
        return none
    }
    pos := idx * MaxBridgeSlots + slot
    if b := &self.bank {
        items := b.pipes.Items()
        if pos < 0 || pos >= items.Len() {
            return none
        }
        return some(&items[pos])
    }
    return none
}

ClusterRegistryHost.AllocStartGate(&self): ?int {
    return self.aux.AllocStartGate()
}

ClusterRegistryHost.StartGateAt(&self, gate_id: int): ?&atomic.Atomic[u32] from self {
    return self.aux.StartGateAt(gate_id)
}

ClusterRegistryHost.FreeStartGate(&self, gate_id: int) {
    self.aux.FreeStartGate(gate_id)
}

/// Allocates a test synchronization start-gate holding an agent in `Starting` (Starting leg).
export Engine.AllocStartGate(&self): ?int {
    return self.reg_host.AllocStartGate()
}

/// Waits until the agent bound to `gate_id` has entered `Starting` and is waiting for release.
export Engine.WaitStartGateEntered(&self, gate_id: int): bool {
    g := self.reg_host.StartGateAt(gate_id) else { return false }
    for {
        // acquire; pairs with Release store of StartGateEntered in RunSpawnedAgent
        if g.Load(atomic.Acquire) >= StartGateEntered {
            return true
        }
        g.Wait(self.e_io, StartGateArmed) else {
            return false
        }
    }
}

/// Releases an agent waiting at `gate_id` to proceed from `Starting` to `Idle`/`Running`.
export Engine.ReleaseStartGate(&self, gate_id: int) {
    if g := self.reg_host.StartGateAt(gate_id) {
        // release; pairs with Acquire load of StartGateReleased in RunSpawnedAgent
        g.Store(StartGateReleased, atomic.Release)
        g.Wake(true)
    }
}

/// Releases `gate_id` back to the free pool.
export Engine.FreeStartGate(&self, gate_id: int) {
    self.reg_host.FreeStartGate(gate_id)
}

RegistryHasReaped(reg: &agents.AgentRegistry): bool {
    cap_n := reg.Capacity()
    var si: u32 = 0
    for si < cap_n {
        if sl := reg.Slot(si) {
            if sl.ReadState() == agents.AgentState.Reaped {
                return true
            }
        }
        si = si +% 1
    }
    return false
}

ClusterRegistryHost.NotifyReaped(&self) {
    self.aux.NotifyReaped()
}

ClusterRegistryHost.AddSupReservations(&self, delta: i64) {
    self.aux.AddSupReservations(delta)
}

ClusterRegistryHost.SupLiveReservations(&self): int {
    return self.aux.SupLiveReservations()
}

ClusterRegistryHost.HasReapedSlots(&self): bool {
    for i in 0..MaxEngineClusters {
        sl := &self.banks[i >> 3].slots[i & 7]
        // acquire; pairs with the release stores in ClusterRegistryHost.Install and ClusterRegistryHost.Remove
        cid := sl.cluster_id.Load(atomic.Acquire)
        if cid != 0 && cid < ClusterSlotPending {
            // acq_rel; pairs with the acquire load in ClusterRegistryHost.Remove
            _ = sl.sweeping.FetchAdd(1, atomic.AcqRel)
            var found := false
            // acquire; pairs with the acq_rel CAS in ClusterRegistryHost.Remove
            if sl.cluster_id.Load(atomic.Acquire) == cid {
                found = RegistryHasReaped(&sl.reg)
            }
            // acq_rel; pairs with the acquire load in ClusterRegistryHost.Remove
            _ = sl.sweeping.FetchSub(1, atomic.AcqRel)
            if found {
                return true
            }
        }
    }
    return false
}

ClusterRegistryHost.SweepAllReaped(&self, epoch: u64): u32 {
    var total: u32 = 0
    for i in 0..MaxEngineClusters {
        sl := &self.banks[i >> 3].slots[i & 7]
        // acquire; pairs with the release stores in ClusterRegistryHost.Install and ClusterRegistryHost.Remove
        cid := sl.cluster_id.Load(atomic.Acquire)
        if cid != 0 && cid < ClusterSlotPending {
            // acq_rel; pairs with the acquire load in ClusterRegistryHost.Remove
            _ = sl.sweeping.FetchAdd(1, atomic.AcqRel)
            // acquire; pairs with the acq_rel CAS in ClusterRegistryHost.Remove
            if sl.cluster_id.Load(atomic.Acquire) == cid {
                total = total +% sl.reg.SweepReaped(epoch)
            }
            // acq_rel; pairs with the acquire load in ClusterRegistryHost.Remove
            _ = sl.sweeping.FetchSub(1, atomic.AcqRel)
        }
    }
    return total
}

const WatchdogQuantumDefaultNs: u64 = 10_000_000
const WatchdogQuantumSpinningNs: u64 = 2_500_000

ScanRegistryWatchdog(reg: &agents.AgentRegistry, now_ns: u64): ?u64 {
    var next: ?u64 = none
    var sy := sync.EngineSync.New()
    cap_n := reg.Capacity()
    var si: u32 = 0
    for si < cap_n {
        if sl := reg.Slot(si) {
            st := sl.ReadState()
            if st == agents.AgentState.Starting || st == agents.AgentState.Idle || st == agents.AgentState.Running || st == agents.AgentState.Blocked {
                sig := sl.ReadSignifier()
                if sig != 0 {
                    if uc := sl.TryAcquireUser(sig) {
                        soft := sl.TakeSoftDeadlineDue(now_ns)
                        hard := sl.TakeHardDeadlineDue(now_ns)
                        var bits: u32 = 0
                        if soft.fired {
                            bits |= agents.InterruptSoftBit
                        }
                        if hard.fired {
                            sl.MarkHardDeadline()
                            bits |= agents.InterruptTermBit
                        }
                        if st == agents.AgentState.Running {
                            since := sl.ReadRunSince()
                            if since != 0 {
                                q_ns := if (sl.ReadFlags() & agents.SlotFlagSpinning) != 0 {
                                    WatchdogQuantumSpinningNs
                                } else {
                                    WatchdogQuantumDefaultNs
                                }
                                q_at := since +% q_ns
                                if now_ns >= q_at {
                                    bits |= agents.InterruptYieldBit
                                    next = agents.EarlierNs(next, some(now_ns +% q_ns))
                                } else {
                                    next = agents.EarlierNs(next, some(q_at))
                                }
                            }
                        }
                        if bits != 0 {
                            if sl.Gate().Poke(mut sy, sig, bits) {
                                sl.WakePark()
                            }
                        }
                        next = agents.EarlierNs(next, agents.EarlierNs(soft.left, hard.left))
                        uc.Release()
                    }
                }
            }
        }
        si = si +% 1
    }
    return next
}

/// Scans every active cluster's agent registry for expired soft/hard deadlines and running quantums.
ClusterRegistryHost.WatchdogScanTurn(&self, now_ns: u64): ?u64 {
    var next: ?u64 = none
    for i in 0..MaxEngineClusters {
        sl := &self.banks[i >> 3].slots[i & 7]
        // acquire; pairs with the release stores in ClusterRegistryHost.Install and ClusterRegistryHost.Remove
        cid := sl.cluster_id.Load(atomic.Acquire)
        if cid != 0 && cid < ClusterSlotPending {
            // acq_rel; pairs with the acquire load in ClusterRegistryHost.Remove
            _ = sl.sweeping.FetchAdd(1, atomic.AcqRel)
            // acquire; pairs with the acq_rel CAS in ClusterRegistryHost.Remove
            if sl.cluster_id.Load(atomic.Acquire) == cid {
                next = agents.EarlierNs(next, ScanRegistryWatchdog(&sl.reg, now_ns))
            }
            // acq_rel; pairs with the acquire load in ClusterRegistryHost.Remove
            _ = sl.sweeping.FetchSub(1, atomic.AcqRel)
        }
    }
    return next
}

// Companion reaper on the watchdog carrier: wakes when any agent enters `Reaped` and advances scan epochs until
// A24's two-scan rule drains `Reaped -> Free` across active clusters without spinning while idle.
RunWatchdogReaper(wd_io: Io, wd: &watchdog.WatchdogScope, reg_host: &ClusterRegistryHost) {
    for {
        // acquire; pairs with AcqRel FetchAdd in NotifyReaped and StopReaper
        seq := reg_host.aux.reap_seq.Load(atomic.Acquire)
        if reg_host.HasReapedSlots() {
            wd.Tick()
            _ = reg_host.SweepAllReaped(wd.Ticks())
            // acquire; pairs with Release store in StopReaper
            if reg_host.aux.reap_stop.Load(atomic.Acquire) != 0 {
                break
            }
            if reg_host.HasReapedSlots() {
                wd_io.Yield() else { break }
                continue
            }
        }
        // acquire; pairs with Release store in StopReaper
        if reg_host.aux.reap_stop.Load(atomic.Acquire) != 0 {
            break
        }
        reg_host.aux.reap_seq.Wait(wd_io, seq) else { break }
    }
    _ = reg_host.SweepAllReaped(wd.Ticks())
}

// The watchdog task on its carrier: scans active clusters' agent registries for
// expired soft/hard deadlines and running quantums, advances scan epochs, sweeps reaped slots, and parks with zero
// periodic wakes when no deadline or running quantum is active. RequestStop wakes the park.
RunWatchdog(wd_io: Io, wd: &watchdog.WatchdogScope, reg_host: &ClusterRegistryHost) {
    scope reaper_scope := wd_io.Scope() {
        reaper_scope.go RunWatchdogReaper(wd_io, wd, reg_host)
        hooks := agents.SchedulerHooks.Default()
        wd.Enter()
        for !wd.ShouldStop() {
            now := hooks.now_fn(hooks.ctx)
            next := reg_host.WatchdogScanTurn(now)
            wd.Tick()
            if reg_host.HasReapedSlots() {
                _ = reg_host.SweepAllReaped(wd.Ticks())
            }
            if hooks.park_fn(hooks.ctx, wd.Waker(), next) == agents.ParkResult.Cancelled {
                break
            }
        }
        wd.Leave()
        reg_host.aux.StopReaper()
    }
    _ = reg_host.SweepAllReaped(wd.Ticks())
}
