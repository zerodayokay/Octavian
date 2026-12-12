// Why: embedders need a top-level Engine and Cluster lifecycle API plus crash-record and monotonic-time utilities.
// What: Cluster, Engine, Run, RunWithHeap, RunOnNewThread, CrashKind, CrashRecordHeader, CrashRecordTotalBytes, InitCrashRecord, CloseCrashRecord, WriteCrashReport, WriteExit70Report, ReadCrashRecord, MonotonicNowNs, and RunForeignForTest.
// How: enforces one live Engine per process, acquires CPU features and shared marking/watchdog carriers on the root task, and tracks VM reservations per cluster.

import oct_base.hash
import oct_exec.agents
import oct_exec.agents.watchdog
import oct_exec.ray
import oct_heap.cage
import oct_heap.cx
import oct_heap.halo
import oct_heap.trace
import oct_heap.trusted
import oct_jit.rt
import oct_platform.cpu
import oct_platform.fault
import oct_platform.native
import oct_platform.vm
import std.atomic
import std.crypto
import std.runtime

/// Enters this cluster's agent with a watchdog-enforced hard timeout in milliseconds (`--timeout`).
/// Registers a live slot in the cluster's `AgentRegistry`, arms `slot.SetDeadlines(now + timeout_ms, 0)`, wakes the
/// watchdog carrier, and runs `body`; on expiration the watchdog pokes `InterruptTermBit` so Ray aborts with `Term`.
export Cluster.EnterWithTimeout[C](
    mut self,
    e: &Engine,
    a: &Arena,
    seed: ?u64,
    timeout_ms: u32,
    ctx: mut C,
    body: InsideBody[C],
): EnterError!trusted.LeakCensus {
    if timeout_ms == 0 {
        return try self.Enter(e, a, seed, ctx, body)
    }
    reg := e.RegistryOf(self.c_id) else {
        return try self.Enter(e, a, seed, ctx, body)
    }
    claim := reg.SpawnSlot(true, false) else {
        return try self.Enter(e, a, seed, ctx, body)
    }
    aid := reg.IdOf(&claim)
    slot := reg.Slot(aid.slot) else {
        _ = claim.Abandon()
        return try self.Enter(e, a, seed, ctx, body)
    }
    var blk := trusted.AgentBlock.New(claim)
    defer {
        _ = slot.TransitionToTerminating()
        slot.CloseUsers()
        _ = blk.Free()
        _ = slot.MarkDead()
        _ = slot.MarkReaped()
        e.reg_host.NotifyReaped()
    }
    _ = slot.SetStartingToIdle()
    now := native.MonotonicNowNs()
    _ = slot.SetRunning(now)
    slot.SetDeadlines(now +% (u64(timeout_ms) *% 1_000_000), 0)
    e.Watchdog().Signal()
    return try self.EnterWithBlock(e, a, SecretOf(seed), none, mut blk, ctx, body)
}

/// Optional local cage handle owned by a `Cluster` under `octavian.Run` (none under `RunWithHeap`, where the
/// cluster's single 129 GiB Cage is owned by `ClusterSupervisorMain` to prevent duplicate reservations).
linear struct ClusterCage {
    inner: ?cage.Cage
}

ClusterCage.ReadObjectByte(&self, offset: u64): u8 {
    if c := &self.inner {
        return c.ReadObjectByte(offset)
    }
    return 0
}

ClusterCage.Release(self, tbl: mut vm.ReservationTable) {
    ClusterCage(inner) := self
    if c := inner {
        c.Release(tbl)
    }
}

/// Linear cluster owning one Cage, one TrustedSpace, and its trusted-space HooksBlock.
export linear mut view struct Cluster {
    c_id: u32
    c_preset: ClusterPreset
    lockdown: bool
    cage_val: ClusterCage
    trusted_space: ?trusted.TrustedSpace
    hooks_run: ?trusted.PageRun
    sup_hooks_addr: u64
    sup_hooks_checks: uint
    sup_hooks_coverage: uint
    hooks_block: trusted.HooksBlock
    next_agent_slot: u32
    next_signifier: u64
    // The cluster's code table and its VerifyCap, which only this record holds.
    code_table: trusted.CodeTable
    verify_cap: trusted.VerifyCap
    // The frame loop of Ray's entry, the hooks block's Ray slot.
    frame_loop: ray.FrameLoop
    use_env_ray: bool
    // ClusterOptions.regex_step_limit, which the RegExp builtins pass to oct_exec.regex's caller loop.
    regex_limit: u64
    // The engine's feature set, which every compile for this cluster assumes.
    features: cpu.FeatureSet
    // External full-collection & memory-pressure request bits read by `Cluster.Enter`'s agent at safepoints.
    gc_requests: atomic.Atomic[u32]
    // Cluster shared_memory flag and default/wired Atomics hooks.
    shared_memory: bool
    atomics_hooks: cx.AtomicsHooks
    // Optional multi-agent cluster supervisor started via `ClusterDispatcher` on root scope.
    sup_started: bool
    // Freezes `RegisterHostFunction` once any snapshot has been installed via `InstallSnapshot` (`B-8`).
    snap_installed: bool
    // H9 / BR2 (d) visibility backstop (on if opts.backstop || lockdown || StressPrivateIntoPublic).
    backstop: bool
    // Synthetic `"octavian:agents"` module exposure (`04 6`).
    agents_module: bool
    // Experimental structs seam.
    experimental_structs: bool
    // Host proposal flags bitmask.
    proposals: u32
    // Spectre-v1 index masking flag.
    spectre_index_mask: bool
    // Atomics.Mutex scheduling policy.
    mutex_policy: MutexPolicy
    // Live JIT tiering policy.
    tier_mode: TierMode
    // Cluster-registered host functions (dynamic `HostFnTable`).
    host_fns: HostFnTable
    // Saved Cage preset sizes for spawning `ClusterSupervisor`.
    image_region_size: u64
    trusted_space_size: u64
    // Runtime JSX transform options.
    jsx: OwnedJsxOptions
    // Opt-in Phase-A Velox `schema<T>()` / `route.*<Req, Res>` lowering.
    velox_schema_lowering: bool
    // Optional per-cluster fixed nursery block capacity (0 = inherit Engine.Options / adaptive).
    nursery_blocks: u32
    // Freezes core primordial prototypes and constructors at realm startup.
    freeze_intrinsics: bool
    // Optional cluster-wide deterministic replay event-log & barrier hooks.
    replay_hooks: ?ClusterReplayHooks
}

/// Returns this cluster's identifier.
export Cluster.Id(&self): u32 {
    return self.c_id
}

/// Reports whether the H9 / BR2 (d) public-to-private visibility backstop is active on this cluster.
export Cluster.Backstop(&self): bool {
    return self.backstop
}

/// Reports whether the synthetic `"octavian:agents"` module is enabled on this cluster.
export Cluster.AgentsModule(&self): bool {
    return self.agents_module
}

/// Reports whether `experimental_structs` is enabled on this cluster.
export Cluster.ExperimentalStructs(&self): bool {
    return self.experimental_structs
}

/// Returns the proposal flags bitmask configured on this cluster.
export Cluster.Proposals(&self): u32 {
    return self.proposals
}

/// Returns whether Spectre-v1 JIT index masking is enabled on this cluster.
export Cluster.SpectreIndexMask(&self): bool {
    return self.spectre_index_mask
}

/// Reports this cluster's `Atomics.Mutex` scheduling policy.
export Cluster.GetMutexPolicy(&self): MutexPolicy {
    return self.mutex_policy
}

/// Registers a bound host function on this cluster before spawning, entering, or installing snapshots (`06` section 3, `B6`, `O13`, `B-8`).
export Cluster.RegisterHostFunction(mut self, binding: HostFnBinding): bool {
    if self.sup_started || self.snap_installed {
        return false
    }
    return self.host_fns.Push(binding)
}

/// Returns the number of host functions registered on this cluster.
export Cluster.HostFunctionCount(&self): u32 {
    return self.host_fns.Len()
}

/// Returns the CPU feature set this cluster's compiles assume: the engine's one read.
export Cluster.Features(&self): cpu.FeatureSet {
    return self.features
}

/// Returns the address-space preset used by this cluster.
export Cluster.Preset(&self): ClusterPreset {
    return self.c_preset
}

/// Reports the immutable Ray-only mode chosen at cluster creation.
export Cluster.Lockdown(&self): bool {
    return self.lockdown
}

/// Returns the trusted-space virtual address of this cluster's HooksBlock page.
export Cluster.HooksAddr(&self): u64 {
    if hr := self.hooks_run {
        return hr.Addr()
    }
    return self.sup_hooks_addr
}

/// Returns a shared borrow of this cluster's HooksBlock (HeapHooks, VerifyHooks, checks, coverage).
export Cluster.Hooks(&self): &trusted.HooksBlock from self {
    return &self.hooks_block
}

/// Reads the checks slot word stored in this cluster's trusted-space HooksBlock page.
export Cluster.HooksChecksSlot(&self): uint {
    if ts := &self.trusted_space {
        if hr := self.hooks_run {
            return Trunc[uint](ts.ReadU64(hr, 0))
        }
    }
    return self.sup_hooks_checks
}

/// Reads the coverage slot word stored in this cluster's trusted-space HooksBlock page.
export Cluster.HooksCoverageSlot(&self): uint {
    if ts := &self.trusted_space {
        if hr := self.hooks_run {
            return Trunc[uint](ts.ReadU64(hr, 8))
        }
    }
    return self.sup_hooks_coverage
}

/// Returns the host's `regex_step_limit` for this cluster's matches (0: no limit).
export Cluster.RegexStepLimit(&self): u64 {
    return self.regex_limit
}

/// Returns the cluster-configured fixed nursery block capacity (0 = inherit engine default / adaptive).
export Cluster.NurseryBlocks(&self): u32 {
    return self.nursery_blocks
}

/// Reports whether this cluster freezes core primordial intrinsics at realm startup.
export Cluster.FreezeIntrinsics(&self): bool {
    return self.freeze_intrinsics
}

/// Returns the optional cluster-wide deterministic replay hook bundle.
export Cluster.ReplayHooks(&self): ?ClusterReplayHooks {
    return self.replay_hooks
}

/// Requests a full old-space collection at the next safepoint of an entered attached agent.
/// Safe to call before `Cluster.Enter` or on an unattached run (ignored harmlessly when unattached or integrity-flagged).
export Cluster.RequestFullCollection(&self) {
    halo.OldCycle.RequestExternalFull(&self.gc_requests)
}

/// Notifies the cluster of external memory pressure, requesting a full collection at the next safepoint of an
/// entered attached agent. Safe before `Cluster.Enter` or on an unattached run.
export Cluster.NotifyMemoryPressure(&self) {
    halo.OldCycle.RequestMemoryPressure(&self.gc_requests)
}

/// Creates a new linear Agent handle belonging to this cluster.
export Cluster.NewAgent(mut self): Agent {
    slot := self.next_agent_slot
    self.next_agent_slot = self.next_agent_slot +% 1
    sig := self.next_signifier
    self.next_signifier = self.next_signifier +% 1
    return Agent(id: agents.NewAgentId(self.c_id, slot, sig), marker: Cell.New(0))
}

/// Releases this cluster's trusted space and Cage reservations through the engine's root-task table.
export Cluster.Close(self, e: mut Engine) {
    Cluster(
        c_id,
        c_preset,
        lockdown: _,
        cage_val,
        trusted_space,
        hooks_run,
        sup_hooks_addr: _,
        sup_hooks_checks: _,
        sup_hooks_coverage: _,
        hooks_block,
        next_agent_slot,
        next_signifier,
        code_table,
        verify_cap,
        frame_loop,
        use_env_ray: _,
        regex_limit,
        features,
        gc_requests,
        shared_memory,
        atomics_hooks,
        sup_started,
        snap_installed: _,
        backstop: _,
        agents_module: _,
        experimental_structs: _,
        proposals: _,
        spectre_index_mask: _,
        mutex_policy: _,
        tier_mode: _,
        host_fns,
        image_region_size: _,
        trusted_space_size: _,
        jsx: _,
        velox_schema_lowering: _,
        nursery_blocks: _,
        freeze_intrinsics: _,
        replay_hooks: _,
    ) := self
    host_fns.Close()
    _ = gc_requests
    _ = shared_memory
    _ = atomics_hooks
    _ = c_preset
    _ = hooks_run
    _ = hooks_block
    _ = next_agent_slot
    _ = next_signifier
    _ = frame_loop
    _ = regex_limit
    _ = features
    if sup_started {
        if mb := e.reg_host.MailboxOf(c_id) {
            mb.PostShutdown()
            mb.WaitDone(e.e_io)
        }
    }
    e.reg_host.Remove(c_id)
    code_table.ReleaseWithVerifyCap(verify_cap)
    if ts := trusted_space {
        _ = ts.Teardown(mut *e.reservations)
    }
    cage_val.Release(mut *e.reservations)
    _ = fault.CloseSink(c_id)
}

/// Linear process-wide engine owned by the root task (AS17).
export linear view struct Engine {
    e_io: Io
    e_heap: ?&agents.ProcessHeap
    e_options: Options
    reservations: mut vm.ReservationTable
    e_root_scope: &Scope
    reg_host: &ClusterRegistryHost
    next_cluster_id: u32
    watchdog_state: &watchdog.WatchdogScope
    capi_watch: &CapiWatchSlot
    code_regions: u32
    // The process's marking carrier, none under `Options.simulated`.
    marking: ?Io
    // The CPU feature set, read once by the root task, and how many reads made it (one).
    features: cpu.FeatureSet
    feature_reads: u32
}

/// Returns this cluster's registered `AgentRegistry` (`from e`'s root arena), if active.
export Engine.RegistryOf(&self, cluster_id: u32): ?&agents.AgentRegistry from self {
    return self.reg_host.RegistryOf(cluster_id)
}

/// Returns this cluster's registered `AgentInboxBank` (`from e`'s root scope), if active.
export Engine.InboxesOf(&self, cluster_id: u32): ?&agents.AgentInboxBank from self {
    return self.reg_host.InboxesOf(cluster_id)
}

/// Returns the static process `Heap` attached via `RunWithHeap`, or `none` under `octavian.Run`.
export Engine.ProcessHeap(&self): ?&agents.ProcessHeap from self {
    return self.e_heap
}

/// Returns this cluster's `AgentExitTable` (`from e`'s root arena), if active.
export Engine.ExitsOf(&self, cluster_id: u32): ?&AgentExitTable from self {
    return self.reg_host.ExitsOf(cluster_id)
}

Engine.MailboxOf(&self, cluster_id: u32): ?&SupervisorMailbox from self {
    return self.reg_host.MailboxOf(cluster_id)
}

Engine.BridgePipeAt(&self, cluster_id: u32, slot: int): ?&BridgePipe from self {
    return self.reg_host.BridgePipeAt(cluster_id, slot)
}

Engine.StartGateAt(&self, gate_id: int): ?&atomic.Atomic[u32] from self {
    return self.reg_host.StartGateAt(gate_id)
}

/// Advances the watchdog scan epoch by one scan and sweeps `Reaped -> Free` across active clusters.
/// Returns the number of slots reclaimed to `Free`.
export Engine.TickWatchdogReclaim(&self): u32 {
    self.watchdog_state.Tick()
    return self.reg_host.SweepAllReaped(self.watchdog_state.Ticks())
}

/// Returns the Options this engine was started with.
export Engine.Options(&self): Options {
    return self.e_options
}

/// Returns the engine root task's Io.
export Engine.Io(&self): Io {
    return self.e_io
}

/// Returns a shared borrow of the engine's root Scope (outlives every task spawned on it, AS17).
export Engine.RootScope(&self): &Scope from self {
    return self.e_root_scope
}

/// Returns the number of live VM reservations currently tracked by the engine (root table + active cluster supervisors).
export Engine.LiveReservations(&self): int {
    return self.reservations.LiveCount() + self.reg_host.SupLiveReservations()
}

// Engine.Features is the CPU feature set the root task read for this engine, which each new cluster records.
Engine.Features(&self): cpu.FeatureSet {
    return self.features
}

// Engine.ReadFeatures reads the CPU's feature set into the engine; the root task's start is its one caller.
Engine.ReadFeatures(mut self) {
    self.features = cpu.Read()
    self.feature_reads += 1
}

// Engine.FeatureReads is how many times this engine read the CPU's features: one, at its root task's start (;
// tests_features.mk). It counts calls of ReadFeatures, the one caller of cpu.Read here.
Engine.FeatureReads(&self): u32 {
    return self.feature_reads
}

/// Returns the number of code regions reserved by this engine (0 after octavian.Run).
export Engine.CodeRegionCount(&self): u32 {
    return self.code_regions
}

/// Returns a shared borrow of the engine's watchdog state.
export Engine.Watchdog(&self): &watchdog.WatchdogScope from self {
    return self.watchdog_state
}

/// Returns a shared borrow of the engine's C API watchdog slot.
export Engine.CapiWatch(&self): &CapiWatchSlot from self {
    return self.capi_watch
}

/// Returns the Io the marking helpers run on: the marking carrier, or under `Options.simulated` the engine's own.
export Engine.MarkingIo(&self): Io {
    if m := self.marking {
        return m
    }
    return self.e_io
}

/// Returns the number of marking carriers this engine holds: `MarkingCarriers`, or 0 under `Options.simulated`.
export Engine.MarkingCarrierCount(&self): int {
    return if self.marking.IsSome() { MarkingCarriers } else { 0 }
}

/// Creates a Cluster, reserving its Cage and TrustedSpace through the root task's ReservationTable
/// and allocating its HooksBlock in trusted space.
export Engine.NewCluster(mut self, a: &Arena, opts: ClusterOptions): EngineError!Cluster from a {
    return try self.NewClusterWithTable(a, opts, false)
}

// The dedicated native and staged JIT witnesses opt into the prepared selector table.
Engine.NewClusterWithTable(mut self, a: &Arena, opts: ClusterOptions, prepared: bool): EngineError!Cluster from a {
    policy_lockdown := native.JitLockdown()
    lockdown := opts.lockdown || policy_lockdown
    backstop := opts.backstop || lockdown || (self.e_options.checks.stress & halo.StressPrivateIntoPublic) != 0
    cid := self.next_cluster_id
    self.next_cluster_id = self.next_cluster_id +% 1
    if self.next_cluster_id == 0 || self.next_cluster_id >= ClusterSlotPending {
        self.next_cluster_id = 1
    }

    // The process first cluster adds the fault filter, and every cluster opens its fault sink.
    fault.InstallFilter()
    // Idempotently register the ETW provider at first cluster creation.
    _ = rt.RegisterEtwProvider()
    if !fault.OpenSink(cid, opts.diag_handle) {
        fail Unsupported
    }
    onerr {
        _ = fault.CloseSink(cid)
    }
    if (opts.image_region_size & (cage.ChunkSize -% 1)) != 0 {
        fail vm.Misaligned
    }
    if opts.image_region_size > (cage.ObjUsableSizeForPreset(opts.preset) -% cage.NullRegionSize -% cage.ChunkSize) {
        fail vm.RangeError
    }
    if opts.trusted_space_size == 0 || (opts.trusted_space_size & (vm.GranuleAlign -% 1)) != 0 || (opts.trusted_space_size >> 12) > 0xFFFF_FFFF {
        fail vm.Misaligned
    }

    hooks := BuildClusterHooks(cid, self.e_options.checks.slot, self.e_options.coverage)

    // Under `RunWithHeap`, `ClusterSupervisorMain` owns the cluster's single 129 GiB Cage + TrustedSpace so we
    // Never reserve a duplicate unused 129 GiB Cage here. Under `octavian.Run` (single-agent, no supervisor),
    // the cluster reserves its single Cage + TrustedSpace directly in `self.reservations`.
    if self.e_heap.IsSome() {
        (table, cap: verify_cap) := (if prepared {
            trusted.CodeTable.NewPreparedWithVerifyCap(CodeEntriesMax, CodeEntriesInit)
        } else {
            trusted.CodeTable.NewWithVerifyCap(CodeEntriesMax, CodeEntriesInit)
        }) else err {
            fail err
        }
        if !self.reg_host.Install(cid) {
            table.ReleaseWithVerifyCap(verify_cap)
            fail Unsupported
        }
        return Cluster(
            c_id: cid,
            c_preset: opts.preset,
            lockdown: lockdown,
            cage_val: ClusterCage(inner: none),
            trusted_space: none,
            hooks_run: none,
            sup_hooks_addr: 0,
            sup_hooks_checks: self.e_options.checks.slot,
            sup_hooks_coverage: self.e_options.coverage,
            hooks_block: hooks,
            next_agent_slot: 0,
            next_signifier: 1,
            code_table: table,
            verify_cap: verify_cap,
            frame_loop: opts.frame_loop,
            use_env_ray: opts.use_env_ray,
            regex_limit: opts.regex_step_limit,
            features: self.features,
            gc_requests: atomic.Atomic[u32].New(0),
            shared_memory: opts.shared_memory,
            atomics_hooks: DefaultAtomicsHooks(),
            sup_started: false,
            snap_installed: false,
            backstop: backstop,
            agents_module: opts.agents_module,
            experimental_structs: opts.experimental_structs,
            proposals: opts.proposals,
            spectre_index_mask: opts.spectre_index_mask,
            mutex_policy: opts.mutex_policy,
            tier_mode: opts.tier_mode,
            host_fns: HostFnTable.New(),
            image_region_size: opts.image_region_size,
            trusted_space_size: opts.trusted_space_size,
            jsx: OwnedJsxOptions.From(opts.jsx),
            velox_schema_lowering: opts.velox_schema_lowering,
            nursery_blocks: opts.nursery_blocks,
            freeze_intrinsics: opts.freeze_intrinsics,
            replay_hooks: opts.replay_hooks,
        )
    }

    var c := try cage.Cage.Reserve(mut *self.reservations, cid, opts.preset, opts.image_region_size)
    var ts := trusted.TrustedSpace.New(a, mut *self.reservations, cid, opts.trusted_space_size) else err {
        c.Release(mut *self.reservations)
        fail err
    }
    hooks_run := ts.AllocPages(&*self.reservations, 1) else err {
        _ = ts.Teardown(mut *self.reservations)
        c.Release(mut *self.reservations)
        fail err
    }

    (table, cap: verify_cap) := (if prepared {
        trusted.CodeTable.NewPreparedWithVerifyCap(CodeEntriesMax, CodeEntriesInit)
    } else {
        trusted.CodeTable.NewWithVerifyCap(CodeEntriesMax, CodeEntriesInit)
    }) else err {
        _ = ts.Teardown(mut *self.reservations)
        c.Release(mut *self.reservations)
        fail err
    }
    var code_table := table
    if prepared {
        entropy := if lockdown || self.e_options.simulated { none } else { DrawClusterJitSeed(self.e_io) }
        _ = code_table.BindClusterJitEntropy(&verify_cap, mut c, entropy)
    }
    _ = ts.WriteU64(hooks_run, 0, u64(hooks.checks))
    _ = ts.WriteU64(hooks_run, 8, u64(hooks.coverage))
    _ = ts.WriteU64(hooks_run, 16, u64(cid))

    if !self.reg_host.Install(cid) {
        code_table.ReleaseWithVerifyCap(verify_cap)
        _ = ts.Teardown(mut *self.reservations)
        c.Release(mut *self.reservations)
        fail Unsupported
    }

    return Cluster(
        c_id: cid,
        c_preset: opts.preset,
        lockdown: lockdown,
        cage_val: ClusterCage(inner: some(c)),
        trusted_space: some(ts),
        hooks_run: some(hooks_run),
        sup_hooks_addr: 0,
        sup_hooks_checks: 0,
        sup_hooks_coverage: 0,
        hooks_block: hooks,
        next_agent_slot: 0,
        next_signifier: 1,
        code_table: code_table,
        verify_cap: verify_cap,
        frame_loop: opts.frame_loop,
        use_env_ray: opts.use_env_ray,
        regex_limit: opts.regex_step_limit,
        features: self.features,
        gc_requests: atomic.Atomic[u32].New(0),
        shared_memory: opts.shared_memory,
        atomics_hooks: DefaultAtomicsHooks(),
        sup_started: false,
        snap_installed: false,
        backstop: backstop,
        agents_module: opts.agents_module,
        experimental_structs: opts.experimental_structs,
        proposals: opts.proposals,
        spectre_index_mask: opts.spectre_index_mask,
        mutex_policy: opts.mutex_policy,
        tier_mode: opts.tier_mode,
        host_fns: HostFnTable.New(),
        image_region_size: opts.image_region_size,
        trusted_space_size: opts.trusted_space_size,
        jsx: OwnedJsxOptions.From(opts.jsx),
        velox_schema_lowering: opts.velox_schema_lowering,
        nursery_blocks: opts.nursery_blocks,
        freeze_intrinsics: opts.freeze_intrinsics,
        replay_hooks: opts.replay_hooks,
    )
}

DrawClusterJitSeed(io: Io): ?hash.Secret {
    var bytes: [16]u8 = [0; 16]
    defer crypto.Wipe(mut bytes)
    crypto.RandomNative(io, mut bytes) else { return none }
    return hash.Secret.FromBytes(&bytes)
}

Engine.Close(self) {
    Engine(e_io, e_heap, e_options, reservations, e_root_scope, reg_host, next_cluster_id, watchdog_state, capi_watch, code_regions, marking, features, feature_reads) := self
    _ = e_heap
    _ = marking
    _ = features
    _ = feature_reads
    _ = e_io
    _ = e_options
    _ = reservations
    _ = e_root_scope
    _ = reg_host
    _ = next_cluster_id
    _ = watchdog_state
    _ = capi_watch
    _ = code_regions
}

/// Marking carriers per process: `clamp(Processors() / 8, 2, 4)` when multi-carrier marking is enabled.
const MarkingCarriers: int = 1

// The process marking carrier, allocated once through `oct_platform.vm` carrier table beside the watchdog
// and reused by every later engine; none under `Options.simulated`, whose engine runs marking helpers on
// its own Io.
AcquireMarking(io: Io, simulated: bool): EngineError!?Io {
    if simulated {
        return none
    }
    acq := try vm.CarrierTable.Acquire(io, vm.CarrierKind.GcHelper0)
    return some(acq.ded)
}

/// Opens the engine's root task inside the caller's task, enforces the one-engine guard,
/// holds per-cluster reservations in the root task's frame (AS17), runs the watchdog's loop on
/// its dedicated carrier (unless `options.simulated`), and runs `body` until
/// `body`, all tasks spawned on the root scope, and the watchdog scope complete.
export Run[S](
    a: &Arena,
    io: Io,
    options: Options,
    state: S,
    body: fn(e: mut Engine, sc: &Scope, s: S into sc),
): EngineError!void {
    try RunInternal[S](a, none, io, options, state, body)
}

/// Variant of `octavian.Run` supplying the process heap `h` to enable multi-agent cluster spawning
/// (`Cluster.SpawnAgent`, `Cluster.SpawnEval`) cleanly without storing `state` into `Engine`.
export RunWithHeap[S](
    a: &Arena,
    h: &agents.ProcessHeap,
    io: Io,
    options: Options,
    state: S,
    body: fn(e: mut Engine, sc: &Scope, s: S into sc),
): EngineError!void {
    try RunInternal[S](a, some(h), io, options, state, body)
}

RunInternal[S](
    a: &Arena,
    h_opt: ?&agents.ProcessHeap,
    io: Io,
    options: Options,
    state: S,
    body: fn(e: mut Engine, sc: &Scope, s: S into sc),
): EngineError!void {
    if !vm.TryAcquireEngine() {
        fail Unsupported
    }
    defer vm.ReleaseEngine()

    wd_io := if options.simulated {
        io
    } else {
        acq := try vm.CarrierTable.Acquire(io, vm.CarrierKind.Watchdog)
        acq.ded
    }
    marking := try AcquireMarking(io, options.simulated)

    wd_state := watchdog.WatchdogScope.New(options.simulated)
    capi_watch := CapiWatchSlot.New()
    var reservations := vm.ReservationTable.New(a)
    var aux_host := ClusterAuxHost.New(h_opt)
    inbox_slots := if options.cluster_inbox_slots == 0 {
        agents.DefaultClusterInboxSlots
    } else {
        Cast[int](options.cluster_inbox_slots)
    }
    var reg_host := ClusterRegistryHost.New(h_opt, &aux_host, inbox_slots) else {
        aux_host.Close()
        reservations.Close()
        fail Unsupported
    }

    scope wd_scope := wd_io.Scope() {
        wd_scope.go RunWatchdog(wd_io, &wd_state, &reg_host)
        wd_scope.go RunCapiWatchdog(wd_io, &capi_watch)

        scope dispatch_scope := io.Scope() {
            dispatch_scope.go ClusterDispatcher(io, h_opt, &reg_host, &wd_state)

            scope root_scope := io.Scope() {
                var eng := Engine(
                    e_io: io,
                    e_heap: h_opt,
                    e_options: options,
                    reservations: mut reservations,
                    e_root_scope: &root_scope,
                    reg_host: &reg_host,
                    next_cluster_id: 1,
                    watchdog_state: &wd_state,
                    capi_watch: &capi_watch,
                    code_regions: 0,
                    marking: marking,
                    features: cpu.FeatureSet.Baseline,
                    feature_reads: 0,
                )
                // The engine's one read of the CPU, before anything can compile.
                eng.ReadFeatures()
                body(mut eng, &root_scope, state)
                eng.Close()
            }

            aux_host.StopDispatcher()
        }

        wd_state.RequestStop()
        capi_watch.RequestStop()
    }

    reg_host.Close()
    aux_host.Close()
    reservations.Close()
}

JoinThread(j: runtime.Joined, io: Io) {
    var cur := j
    var cur_io := io
    for {
        cur.Join(cur_io) else {
            cur_io = io.NoCancel()
            continue
        }
        return
    }
}

/// Runs an engine root entry on a dedicated OS thread via `runtime.Thread`, joining it cleanly
/// and enforcing the process-wide one-engine guard (`Unsupported` if an engine is already alive).
export RunOnNewThread(io: Io, entry: fn(Io)): EngineError!void {
    if !vm.TryAcquireEngine() {
        fail Unsupported
    }
    defer vm.ReleaseEngine()

    j := runtime.Thread(io, entry)
    JoinThread(j, io)
}

/// Re-exported crash-record v1 termination kind.
export type CrashKind = trace.CrashKind

/// Re-exported decoded crash-record v1 header.
export type CrashRecordHeader = trace.CrashRecordHeader

/// Total byte size of a v1 crash-record mapping.
export const CrashRecordTotalBytes: u64 = trace.CrashRecordTotalBytes

/// Opens and maps the process-wide crash record at `path` for `--crash-record`.
export InitCrashRecord(path: str): bool {
    if !fault.OpenCrashRecord(path, trace.CrashRecordTotalBytes) {
        return false
    }
    trace.InitCrashRecordHeader()
    return true
}

/// Unmaps and closes the active process-wide crash record if open.
export CloseCrashRecord(): bool {
    return fault.CloseCrashRecord()
}

/// Writes the engine crash report from MkPanicHook.
/// Allocates nothing, takes no lock, and is a safe no-op if no crash record is mapped.
export WriteCrashReport(info: &runtime.PanicInfo) {
    trace.WritePanicHeader(info.code, info.file, info.line, info.column, info.message)
}

/// Writes a status-70 checking-failure header into the active crash record (no-op if unmapped).
export WriteExit70Report(msg: str) {
    trace.WriteExit70Header(msg)
}

/// Parses and validates a crash-record v1 header from raw file bytes read by a parent process.
export ReadCrashRecord(a: &Arena, bytes: []u8): OutOfMemory!CrashRecordHeader from a {
    return try trace.ReadCrashRecord(a, bytes)
}

/// Returns monotonic nanoseconds from `oct_platform.native`.
export MonotonicNowNs(): u64 {
    return native.MonotonicNowNs()
}

/// Spawns a foreign OS thread running `entry(arg)` and waits off carriers via `runtime.Blocking` (tests only).
/// Never called from shipping binaries so DCE omits CreateThread from `octavian.exe` and `octavianjs.dll`.
export RunForeignForTest(io: Io, entry: fn(u64), arg: u64): bool {
    ft := native.SpawnForeignThread(entry, arg)
    return JoinEngineThread(io, ft)
}
