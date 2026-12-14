// Why: multi-agent clusters need a supervisor API to spawn agents, manage public GC/shapes, and coordinate cross-agent state.
// What: AgentBoundaryRecord, AgentSpawnOptions, SpawnBodyFn, SpawnRecordFn, SpawnAgentSession, Cluster.{SpawnAgent, SpawnEval, AgentTraceCount, WaiterContainsAgent, AllHv1Ok, CollectPublic, Public*, ParkingTotalEntries, ShapeLiveSegments, ShapeStoreBlocks, ShapeFeedbackRuns}.
// How: lazily starts ClusterSupervisorMain under Engine.RootScope and exposes session inbox, symbol, waiter, and public-GC operations.

import oct_base.hash
import oct_base.sync
import oct_exec.agents
import oct_exec.agents.watchdog
import builtins_symbol = oct_exec.builtins.symbol
import oct_exec.ray
import oct_exec.runtime
import oct_heap.cage
import oct_heap.cx
import oct_heap.data
import oct_heap.halo
import oct_heap.image
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.shape
import oct_object.string
import oct_object.symbol
import oct_platform.cpu
import oct_platform.native
import oct_platform.vm
import std.atomic
import stdrt = std.runtime

const SpawnAgentTrustedBytes: u64 = 1 << 20
const SpawnShapesMax: u32 = 131_072
const SpawnShapesInit: u32 = 64
const SpawnDefaultNurseryBlocks: int = 0
const SpawnChunksPerAgent: u32 = 8
const SpawnDataPagesPerAgent: u32 = 2048

/// Job/yield boundary trace recorded by `SpawnAgentSession`.
export struct AgentBoundaryRecord {
    export slot: u32
    export job_seq: u32
    export stack_lo: uint
    export stack_hi: uint
    export carriers: int
    export yields: u64
    export mono_ns: u64
}

/// Spawn configuration for `Cluster.SpawnAgent` / `Cluster.SpawnEval` (`04 11`).
export struct AgentSpawnOptions {
    export can_block: bool
    export keep_alive: bool
    export is_pool: bool
    export seed: ?u64
    export nursery_blocks: int
    export soft_deadline_ns: u64
    export hard_deadline_ns: u64
    /// Forces `HV1` verification at teardown even when `Options.checks.stress` lacks `StressVerifyHeap`.
    export verify_hv1: bool
    /// Optional start-gate slot index (`Engine.AllocStartGate`) holding the agent in `Starting` (`Starting` leg).
    export start_gate_id: ?int
    /// Inbox queue byte cap for this agent (`queueLimit`).
    export queue_limit: u64
    /// Optional sender+receiver memory limit (`0` = unlimited; `04 12.2`, Halo private memory cap).
    export memory_limit: u64
    /// Optional per-agent RegExp step limit (`0` = inherit `ClusterOptions.regex_step_limit`).
    export regex_step_limit: u64
}

/// Default agent spawn options (`can_block = true`, `keep_alive = false`, `nursery_blocks = 0` inheriting cluster/engine).
export AgentSpawnOptions.Default(): AgentSpawnOptions {
    return AgentSpawnOptions(
        can_block: true,
        keep_alive: false,
        is_pool: false,
        seed: none,
        nursery_blocks: SpawnDefaultNurseryBlocks,
        soft_deadline_ns: 0,
        hard_deadline_ns: 0,
        verify_hv1: false,
        start_gate_id: none,
        queue_limit: agents.DefaultQueueLimit,
        memory_limit: 0,
        regex_step_limit: 0,
    )
}

/// Callback executed inside a spawned agent's task (`Inside` + `SpawnAgentSession`).
export type SpawnBodyFn = fn(mut Inside, mut SpawnAgentSession, u64): void

/// Callback invoked inside a spawned agent's event loop for each popped `InboxRecord`.
export type SpawnRecordFn = fn(mut SpawnAgentSession, mut Inside, &agents.InboxRecord, u64): void

// Public block descriptor + start-bit snapshot for cross-agent `BlockTable` synchronization (`HV4`).
struct PublicBlockSnap {
    blk: u32
    desc: trusted.BlockDesc
    start_words: [64]u64
}

const EmptyPublicBlockSnap: PublicBlockSnap = PublicBlockSnap(
    blk: 0,
    desc: trusted.FreeBlockDesc,
    start_words: [0; 64],
)

const MaxSyncedPublicBlocks: int = 64

struct PublicSyncBuf {
    items: [64]PublicBlockSnap
    len: int
}

mut view struct PublicSyncCatalog {
    // lock PublicSyncCatalog buffer lock
    buf: atomic.Spin[PublicSyncBuf]
}

PublicSyncCatalog.New(): PublicSyncCatalog {
    return PublicSyncCatalog(
        buf: atomic.Spin[PublicSyncBuf].New(PublicSyncBuf(items: [EmptyPublicBlockSnap; 64], len: 0)),
    )
}

PublicSyncCatalog.RecordFrom(&self, bt: &trusted.BlockTable, blk: u32) {
    _ = self
    _ = bt
    _ = blk
}

PublicSyncCatalog.SyncTo(&self, pool: &trusted.TrustedPool, bt: mut trusted.BlockTable): vm.Error!void {
    // ClusterBlockMeta already shares all Public, Mixed, and Image descriptors and chunk side metadata
    // lock-free via Acquire/Release, so no per-agent snapshot overwrite (`bt.SetDesc`) is needed.
    _ = self
    _ = pool
    _ = bt
}

// Disjoint non-overlapping 8 MiB (2-chunk) cage window allocator across active concurrent agents in a cluster.
linear struct ChunkAllocState {
    next_chunk: u32
    max_chunks: u32
    recycled: HeapList[u32]
}

linear mut view struct ChunkWindowAllocator {
    heap: &agents.ProcessHeap
    // lock ChunkWindowAllocator state lock
    state: atomic.Spin[ChunkAllocState]
}

ChunkWindowAllocator.New(h: &agents.ProcessHeap, first_chunk: u32, max_chunks: u32): ChunkWindowAllocator from h {
    return ChunkWindowAllocator(
        heap: h,
        state: atomic.Spin[ChunkAllocState].New(ChunkAllocState(
            next_chunk: first_chunk,
            max_chunks: max_chunks,
            recycled: HeapList[u32].New(h.Alloc()),
        )),
    )
}

ChunkWindowAllocator.Close(self) {
    ChunkWindowAllocator(heap, state) := self
    ChunkAllocState(next_chunk: _, max_chunks: _, recycled) := state.Into()
    recycled.Free(heap.Alloc())
}

ChunkWindowAllocator.Acquire(&self): ?u32 {
    var g := self.state.Lock()
    if ch := g.Mut().recycled.Pop() {
        g.Unlock()
        return some(ch)
    }
    ch := g.Ref().next_chunk
    lim := g.Ref().max_chunks
    if ch > lim || SpawnChunksPerAgent > (lim -% ch) {
        g.Unlock()
        return none
    }
    g.Mut().next_chunk = ch +% SpawnChunksPerAgent
    g.Unlock()
    return some(ch)
}

ChunkWindowAllocator.Release(&self, start_chunk: u32, cm: &trusted.ClusterBlockMeta, data_clean: bool) {
    if !data_clean {
        return
    }
    // Only recycle this chunk window if ZERO blocks in it remain Mixed, Public, or Image in ClusterBlockMeta.
    var c_off: u32 = 0
    for c_off < SpawnChunksPerAgent {
        base_blk := (start_chunk +% c_off) *% cage.BlocksPerChunk
        var bi: u32 = 0
        for bi < cage.BlocksPerChunk {
            if cm.LoadState(base_blk +% bi) != trusted.BlockStateFree {
                return
            }
            bi = bi +% 1
        }
        c_off = c_off +% 1
    }
    var g := self.state.Lock()
    _ = g.Mut().recycled.Push(self.heap.Alloc(), start_chunk) else {}
    g.Unlock()
}

// Shared cluster runtime owned by `ClusterSupervisorMain` inside `Engine.RootScope`.
mut view struct ClusterSupervisorShared {
    c_id: u32
    lockdown: bool
    tier_mode: TierMode
    spectre_index_mask: bool
    backstop: bool
    frame_loop: ray.FrameLoop
    use_env_ray: bool
    regex_limit: u64
    features: cpu.FeatureSet
    checks: ChecksRecord
    coverage: uint
    shared_memory: bool
    atomics_hooks: cx.AtomicsHooks
    publish_hooks: cx.PublishHooks
    interrupt_hooks: trusted.InterruptHooks
    agents_module: bool
    experimental_structs: bool
    proposals: u32
    host_fns: &HostFnTable
    tbl: &vm.ReservationTable
    cage_val: &cage.Cage
    stores: &data.Stores
    pool: &trusted.TrustedPool
    pub_meta: &trusted.ClusterBlockMeta
    pub_pool: &halo.PublicBlockPool
    pub_gc: &halo.PublicGC
    pub_wake: atomic.Atomic[u32]
    pub_done: atomic.Atomic[u32]
    pub_stop: atomic.Atomic[u32]
    pub_req_q: &halo.PublicRequestQueue
    atoms: &string.AtomTable
    ss: &shape.ShapeSpace
    types: &trusted.InstanceTypeTable
    sym_reg: &symbol.SymbolRegistry
    well_known: symbol.WellKnownSymbols
    names: runtime.Names
    waiters: &agents.WaiterTable
    parking: &agents.WaiterTable
    mutex_policy: agents.MutexPolicy
    trace_sink: &agents.AgentTraceSink
    pub_sync: PublicSyncCatalog
    chunks: &ChunkWindowAllocator
    reg: &agents.AgentRegistry
    inboxes: ?&agents.AgentInboxBank
    exits: &AgentExitTable
    reg_host: &ClusterRegistryHost
    wd: &watchdog.WatchdogScope
    mb: &SupervisorMailbox
    t262_agents: &Test262AgentBank
    heap: &agents.ProcessHeap
    boot_secret: hash.Secret
    jsx: OwnedJsxOptions
    velox_schema_lowering: bool
    nursery_blocks: u32
    freeze_intrinsics: bool
    replay_hooks: ?ClusterReplayHooks
    replay_seq: atomic.Atomic[u64]
    app_fp: u64
    boot_fp: u64
    boot_snap: ?&image.SnapshotData
    boot_snap_has_host_fns: bool
}

/// Per-spawned-agent session handle passed into `SpawnBodyFn`, wrapping scheduler controls & cluster services.
export view struct SpawnAgentSession {
    io: Io
    id: agents.AgentId
    slot: &agents.AgentSlot
    sup: &ClusterSupervisorShared
    bucket_list: mut agents.AgentBucketList
    hash_gen: &cell.AgentHashGen
    a: &Arena
    boundaries: List[AgentBoundaryRecord]
    job_seq: u32
    yields: u64
    keep_alive: bool
    terminated: bool
    result_word: u64
    on_record: ?SpawnRecordFn
    on_record_ctx: u64
    received_count: u64
    room_signals: u64
    replay_hooks: ?runtime.ReplayHooks
    deferred_inbox: &agents.DeferredInboxQueue
}

/// Returns this spawned agent's `AgentId` ({cluster, slot, signifier}).
export SpawnAgentSession.Id(&self): agents.AgentId {
    return self.id
}

/// Reports whether this spawned agent's `[[CanBlock]]` flag is true (`04 11`, `06 2`).
export SpawnAgentSession.CanBlock(&self): bool {
    return (self.slot.ReadFlags() & agents.SlotFlagCanBlock) != 0
}

/// Returns this agent's current registry slot state.
export SpawnAgentSession.SlotState(&self): agents.AgentState {
    return self.slot.ReadState()
}

/// Polls interrupts including `YIELD`, `TERM`, and `FlagIntegrity`. Returns `true` if `TERM` or integrity loss was observed.
export SpawnAgentSession.Poll(mut self, w: &Inside): bool {
    if self.terminated || runtime.TermPending(&w.env) || w.env.pk.TermTaken(&*w.env.s.agent_cx) || w.HeapLost() {
        self.terminated = true
        return true
    }
    if w.env.pk.Has(agents.InterruptYieldBit) {
        _ = self.io.Yield() else {}
        self.yields = self.yields +% 1
    }
    return false
}

/// The process heap this agent's cluster runs on: host-side state the agent's task keeps beyond any one job
/// (connection pools, I/O completion queues) allocates from it, with no ambient global.
export SpawnAgentSession.Heap(&self): &agents.ProcessHeap from self {
    return self.sup.heap
}

/// `Poll` through a shared borrow, for a host loop that keeps shared loans of the session (`Heap`) across its
/// polls: observes `TERM` and integrity loss and honours `YIELD` like `Poll`, but records neither
/// on the session, so the loop must stop at the first `true`.
export SpawnAgentSession.PollShared(&self, w: &Inside): bool {
    if self.terminated || runtime.TermPending(&w.env) || w.env.pk.TermTaken(&*w.env.s.agent_cx) || w.HeapLost() {
        return true
    }
    if w.env.pk.Has(agents.InterruptYieldBit) {
        _ = self.io.Yield() else {}
    }
    return false
}

/// Marks a custom persistent worker loop active (`Running` + `PublicGC` mutator activity) without appending a
/// boundary record, so quiescent cluster shape sweeps never race live JS execution.
export SpawnAgentSession.SetActive(&self): bool {
    var spins := 0
    for {
        if self.slot.SetRunning(native.MonotonicNowNs()) {
            var pub_m := sync.EngineSync.New()
            self.sup.pub_gc.proto.NoteMutatorActive(mut pub_m)
            return true
        }
        st := self.slot.ReadState()
        if st != agents.AgentState.Starting && st != agents.AgentState.Idle && st != agents.AgentState.Blocked && st != agents.AgentState.Running {
            return false
        }
        spins += 1
        if spins < 64 {
            atomic.Pause()
        } else {
            spins = 0
            _ = self.io.Yield() else { return false }
        }
    }
}

/// Marks a custom persistent worker loop parked (`Idle`) before waiting for new work.
export SpawnAgentSession.SetIdle(&self): bool {
    return self.slot.SetIdle()
}

/// Yields the carrier cooperatively (`Io.Yield`).
export SpawnAgentSession.Yield(mut self) {
    _ = self.io.Yield() else {}
    self.yields = self.yields +% 1
}

/// Transitions `Idle -> Running` (waiting for any collector claim) and records a boundary snapshot.
export SpawnAgentSession.BeginJob(mut self): bool {
    var spins := 0
    for {
        if self.slot.SetRunning(native.MonotonicNowNs()) {
            break
        }
        st := self.slot.ReadState()
        if st != agents.AgentState.Starting && st != agents.AgentState.Idle && st != agents.AgentState.Blocked && st != agents.AgentState.Running {
            return false
        }
        spins += 1
        if spins < 64 {
            atomic.Pause()
        } else {
            spins = 0
            self.Yield()
        }
    }
    self.job_seq = self.job_seq +% 1
    var pub_m := sync.EngineSync.New()
    self.sup.pub_gc.proto.NoteMutatorActive(mut pub_m)
    bounds := stdrt.StackBounds()
    _ = self.boundaries.Push(AgentBoundaryRecord(
        slot: self.id.slot,
        job_seq: self.job_seq,
        stack_lo: bounds.lo,
        stack_hi: bounds.hi,
        carriers: stdrt.Carriers(),
        yields: self.yields,
        mono_ns: native.MonotonicNowNs(),
    )) else {}
    return true
}

/// Records the end of a job boundary / forced yield and polls for `TERM`.
/// Returns `true` while the agent stays live, or `false` if `TERM` was observed.
export SpawnAgentSession.EndJob(mut self, w: &Inside): bool {
    bounds := stdrt.StackBounds()
    _ = self.boundaries.Push(AgentBoundaryRecord(
        slot: self.id.slot,
        job_seq: self.job_seq,
        stack_lo: bounds.lo,
        stack_hi: bounds.hi,
        carriers: stdrt.Carriers(),
        yields: self.yields,
        mono_ns: native.MonotonicNowNs(),
    )) else {}
    return !self.Poll(w)
}

/// Returns the recorded job boundary snapshots.
export SpawnAgentSession.Boundaries(&self): []AgentBoundaryRecord from self {
    return self.boundaries.Items()
}

/// Updates whether `keepAlive` keeps the event loop parked after this callback returns.
export SpawnAgentSession.SetKeepAlive(mut self, keep_alive: bool) {
    self.keep_alive = keep_alive
}

/// Records the result word returned in this agent's `AgentExitEntry` (`04 17`).
export SpawnAgentSession.SetResult(mut self, val: u64) {
    self.result_word = val
}

/// Returns the current result word recorded for this agent (`04 17`).
export SpawnAgentSession.Result(&self): u64 {
    return self.result_word
}

/// Installs an inbox record handler callback invoked by `DrainInbox` on every popped `InboxRecord`.
export SpawnAgentSession.SetRecordHandler(mut self, cb: ?SpawnRecordFn, ctx: u64) {
    self.on_record = cb
    self.on_record_ctx = ctx
}

/// Installs or clears per-agent deterministic replay hooks on this spawned agent session.
export SpawnAgentSession.SetReplayHooks(mut self, hooks: ?runtime.ReplayHooks into self) {
    self.replay_hooks = hooks
}

/// Returns the number of inbox messages currently deferred by a replay `before_deliver` barrier.
export SpawnAgentSession.DeferredInboxCount(&self): int {
    return self.deferred_inbox.Len()
}

/// Drains all currently queued `InboxRecord`s for this agent, invoking any host callback and/or
/// installed `SpawnRecordFn`, moving sender->receiver byte accounting, and triggering `RoomAvailable` notices.
export SpawnAgentSession.DrainInbox(mut self, w: mut Inside): int {
    ib := self.sup.inboxes else {
        return 0
    }
    if self.HasReplayHooks() || self.deferred_inbox.Len() > 0 {
        return self.DrainInboxWithReplay(mut *w, ib)
    }
    var drained := 0
    for {
        if AgentTermObserved(mut *w) || w.HeapLost() {
            self.terminated = true
            break
        }
        match ib.PopToReceiver(self.sup.reg, self.id) {
            .Item(env) {
                agents.InboxEnvelope(rec, loop_fn, loop_arg) := env
                _ = loop_fn
                _ = loop_arg
                b := rec.accounted_bytes
                if rec.kind == agents.InboxRecordKind.RoomAvailable {
                    self.room_signals = self.room_signals +% 1
                }
                self.received_count = self.received_count +% 1
                if hf := rec.host_fn {
                    hf(rec.host_ctx)
                }
                if oh := self.on_record {
                    oh(mut *self, mut *w, &rec, self.on_record_ctx)
                } else {
                    HandleOctAgentsSessionRecord(mut *self, mut *w, &rec)
                }
                ib.UnpinRecordPublicRefs(&rec)
                rec.Release(self.sup.heap)
                ib.CompleteConsumed(self.id.slot, b)
                drained += 1
            }
            .InProgress {
                atomic.Pause()
            }
            .Empty {
                break
            }
        }
    }
    return drained
}

/// Pushes an `InboxRecord` from this agent to `target`, using `self.id` as sender for byte accounting & `"room"` notices.
export SpawnAgentSession.PostRecordTo(&self, target: agents.AgentId, rec: agents.InboxRecord, notify_room: bool): agents.InboxPushStatus {
    ib := self.sup.inboxes else {
        rec.Release(self.sup.heap)
        return agents.InboxPushStatus.Closed
    }
    return ib.PushRecord(self.sup.reg, target, rec, notify_room)
}

/// Pushes raw payload bytes from this agent (`self.id` sender) to `target` with `accounted_bytes` & optional `"room"` wake.
export SpawnAgentSession.PostBytesTo(&self, target: agents.AgentId, payload: []u8, accounted_bytes: u64, notify_room: bool): agents.InboxPushStatus {
    return self.PostBytesWithIdTo(target, 0, payload, accounted_bytes, notify_room)
}

/// Pushes raw payload bytes tagged with deterministic replay `logical_id` to `target`.
export SpawnAgentSession.PostBytesWithIdTo(
    &self,
    target: agents.AgentId,
    logical_id: u64,
    payload: []u8,
    accounted_bytes: u64,
    notify_room: bool,
): agents.InboxPushStatus {
    ib := self.sup.inboxes else {
        return agents.InboxPushStatus.Closed
    }
    var rec := agents.InboxRecord.WithBytes(self.sup.heap, agents.InboxRecordKind.Data, self.id, payload, accounted_bytes) else {
        return agents.InboxPushStatus.OutOfMemory
    }
    rec.call_id = logical_id
    return ib.PushRecord(self.sup.reg, target, rec, notify_room)
}

/// Returns current queued bytes in this agent's inbox.
export SpawnAgentSession.InboxQueuedBytes(&self): u64 {
    ib := self.sup.inboxes else {
        return 0
    }
    inbox := ib.InboxAt(self.id.slot) else {
        return 0
    }
    return inbox.QueuedBytes()
}

/// Returns outbound bytes currently held in remote inboxes on behalf of this agent.
export SpawnAgentSession.AccountedOutboundBytes(&self): u64 {
    ib := self.sup.inboxes else {
        return 0
    }
    acct := ib.AccountAt(self.id.slot) else {
        return 0
    }
    return acct.OutboundBytes()
}

/// Returns inbound bytes currently in this agent's task queue.
export SpawnAgentSession.AccountedInboundBytes(&self): u64 {
    ib := self.sup.inboxes else {
        return 0
    }
    acct := ib.AccountAt(self.id.slot) else {
        return 0
    }
    return acct.InboundBytes()
}

/// Returns total unmoved inbox bytes across the cluster.
export SpawnAgentSession.ClusterInboxBytes(&self): u64 {
    ib := self.sup.inboxes else {
        return 0
    }
    return ib.Accounting().InInboxBytes()
}

/// Returns total inbox records delivered to this agent so far.
export SpawnAgentSession.ReceivedCount(&self): u64 {
    return self.received_count
}

/// Returns total `RoomAvailable` signals delivered to this agent so far.
export SpawnAgentSession.RoomSignals(&self): u64 {
    return self.room_signals
}

/// Reads a cluster-shared well-known symbol (`Symbol.iterator`, etc.).
export SpawnAgentSession.ClusterWellKnownSymbol(&self, id: symbol.WellKnownId): word.Value {
    return word.EncodeSymbolUnchecked(self.sup.well_known.Get(id))
}

/// Syncs cluster-published public blocks into this agent's `BlockTable`, then invokes `Symbol.for(key)`
/// against the cluster-wide `SymbolRegistry` and publishes newly allocated public cells to sibling agents.
export SpawnAgentSession.SymbolForCluster(mut self, w: mut Inside, key: str): word.Value {
    self.sup.pub_sync.SyncTo(self.sup.pool, mut *w.env.s.bt) else {
        return word.Exc
    }
    key_idx := w.env.s.InternBytes(w.env.atoms, key.AsBytes()) else {
        return word.Exc
    }
    res := builtins_symbol.SymbolFor(mut w.env, self.sup.sym_reg, self.hash_gen, word.EncodeStringUnchecked(key_idx))
    if !word.IsSentinel(res) && word.IsSymbol(res) {
        self.sup.pub_sync.RecordFrom(&*w.env.s.bt, word.RefIndex(res) >> 12)
        self.sup.pub_sync.RecordFrom(&*w.env.s.bt, key_idx >> 12)
    }
    return res
}

/// Syncs cluster-published public blocks, then invokes `Symbol.keyFor(sym)`.
export SpawnAgentSession.SymbolKeyForCluster(&self, w: mut Inside, sym: word.Value): word.Value {
    self.sup.pub_sync.SyncTo(self.sup.pool, mut *w.env.s.bt) else {
        return word.Exc
    }
    return builtins_symbol.KeyFor(mut w.env, sym)
}

/// Syncs all cluster-published public blocks & start bits into this agent's `BlockTable` (`HV4`).
export SpawnAgentSession.SyncClusterPublic(&self, w: mut Inside): bool {
    self.sup.pub_sync.SyncTo(self.sup.pool, mut *w.env.s.bt) else {
        return false
    }
    return true
}

/// Appends an entry into the cluster `WaiterTable` tracked on this agent's bucket list.
export SpawnAgentSession.AppendWaiter(
    mut self,
    key: u64,
    block: agents.BlockRef,
    kind: agents.WaiterKind,
    ticket: u32,
): OutOfMemory!agents.AgentWaiterRef {
    return try self.sup.waiters.Append(
        agents.WaiterEntry(
            key: key,
            block: block,
            agent: self.id.signifier,
            kind: kind,
            ticket: ticket,
            entry_id: 0,
            enqueued_at: 0,
        ),
        mut *self.bucket_list,
    )
}

struct ClusterInitCfg {
    c_id: u32
    preset: ClusterPreset
    lockdown: bool
    tier_mode: TierMode
    spectre_index_mask: bool
    backstop: bool
    frame_loop: ray.FrameLoop
    use_env_ray: bool
    regex_limit: u64
    features: cpu.FeatureSet
    checks: ChecksRecord
    coverage: uint
    shared_memory: bool
    atomics_hooks: cx.AtomicsHooks
    publish_hooks: cx.PublishHooks
    interrupt_hooks: trusted.InterruptHooks
    agents_module: bool
    experimental_structs: bool
    proposals: u32
    mutex_policy: MutexPolicy
    image_region_size: u64
    trusted_space_size: u64
    boot_secret: hash.Secret
    jsx: OwnedJsxOptions
    velox_schema_lowering: bool
    nursery_blocks: u32
    freeze_intrinsics: bool
    replay_hooks: ?ClusterReplayHooks
}

/// Ensures this cluster's `ClusterSupervisorMain` task is running on `Engine.RootScope`.
Cluster.EnsureSupervisor(mut self, e: &Engine): EngineError!void {
    if self.sup_started {
        return
    }
    mb := e.MailboxOf(self.c_id) else { fail Unsupported }

    cfg := ClusterInitCfg(
        c_id: self.c_id,
        preset: self.c_preset,
        lockdown: self.lockdown,
        tier_mode: self.tier_mode,
        spectre_index_mask: self.spectre_index_mask,
        backstop: self.backstop,
        frame_loop: self.frame_loop,
        use_env_ray: self.use_env_ray,
        regex_limit: self.regex_limit,
        features: self.features,
        checks: e.Options().checks,
        coverage: e.Options().coverage,
        shared_memory: self.shared_memory,
        atomics_hooks: self.atomics_hooks,
        publish_hooks: self.hooks_block.publish,
        interrupt_hooks: self.hooks_block.interrupt,
        agents_module: self.agents_module,
        experimental_structs: self.experimental_structs,
        proposals: self.proposals,
        mutex_policy: self.mutex_policy,
        image_region_size: self.image_region_size,
        trusted_space_size: self.trusted_space_size,
        boot_secret: hash.Secret(k0: 0x4C36_3036_5350_4157, k1: 0x4E43_4C55_5354_4552),
        jsx: self.jsx,
        velox_schema_lowering: self.velox_schema_lowering,
        nursery_blocks: if self.nursery_blocks > 0 { self.nursery_blocks } else { e.Options().nursery_blocks },
        freeze_intrinsics: self.freeze_intrinsics,
        replay_hooks: self.replay_hooks,
    )

    if !e.reg_host.RequestSupervisorStart(self.c_id, cfg, &self.host_fns) {
        fail Unsupported
    }
    if !mb.WaitReady(e.Io()) {
        mb.PostShutdown()
        mb.WaitDone(e.Io())
        fail Unsupported
    }
    hm := mb.HooksMeta()
    self.sup_hooks_addr = hm.addr
    self.sup_hooks_checks = hm.checks
    self.sup_hooks_coverage = hm.coverage
    self.sup_started = true
}

/// Spawns a new JavaScript agent running as a task under `e.RootScope` (`06 2`, `04 11`),
/// started cleanly like the cluster's first agent (`Enter`), returning its linear `Agent` handle.
export Cluster.SpawnAgent(
    mut self,
    e: &Engine,
    opts: AgentSpawnOptions,
    arg: u64,
    body: SpawnBodyFn,
): EngineError!Agent {
    try self.EnsureSupervisor(e)
    mb := e.MailboxOf(self.c_id) else { fail Unsupported }
    req := SupervisorSpawnReq(
        req_id: 0,
        opts: opts,
        arg: arg,
        body: some(body),
        eval_off: 0,
        eval_len: 0,
        use_eval: false,
        bridge_slot: -1,
        eval_mode: SpawnModeDefault,
        snap_id: 0,
    )
    id := mb.SendSpawnAndWait(e.Io(), req) else { fail Unsupported }
    return Agent(id: id, marker: Cell.New(0))
}

/// Spawns a new JavaScript agent evaluating arbitrary-length UTF-8 `source` under `e.RootScope` (`06 2`).
export Cluster.SpawnEval(
    mut self,
    e: &Engine,
    opts: AgentSpawnOptions,
    source: str,
): EngineError!Agent {
    sb := source.AsBytes()
    try self.EnsureSupervisor(e)
    mb := e.MailboxOf(self.c_id) else { fail Unsupported }
    req := SupervisorSpawnReq(
        req_id: 0,
        opts: opts,
        arg: 0,
        body: none,
        eval_off: 0,
        eval_len: sb.Len(),
        use_eval: true,
        bridge_slot: -1,
        eval_mode: SpawnModeDefault,
        snap_id: 0,
    )
    id := mb.SendSpawnWithEvalAndWait(e.Io(), req, sb) else { fail Unsupported }
    return Agent(id: id, marker: Cell.New(0))
}

/// Verifies and installs a binary `"OCTI"` snapshot into this cluster's supervisor mailbox.
/// Returns a 1-based `snap_id` handle reusable across `SpawnAgentFromSnapshotId` and `SpawnEvalFromSnapshotId`.
/// Deduplicates by BLAKE3 checksum. Installing a snapshot BEFORE the first spawn enables the zero-copy
/// supervisor-decoded fast path (`boot_snap`) shared across all concurrently spawned agents.
export Cluster.InstallSnapshot(mut self, e: &Engine, snap_bytes: []u8): SnapshotError!u32 {
    info := try self.VerifySnapshot(snap_bytes)
    has_host_fns := self.host_fns.Len() > 0 && info.abi_fingerprint == self.AppSnapshotFingerprint()
    mb := e.MailboxOf(self.c_id) else { fail Unsupported }
    id := mb.InstallSnapshotBytes(snap_bytes, info.checksum, has_host_fns) else { fail OutOfMemory }
    self.snap_installed = true
    return id
}

/// Spawns a new JavaScript agent restoring directly from a previously installed snapshot `snap_id`.
export Cluster.SpawnAgentFromSnapshotId(
    mut self,
    e: &Engine,
    opts: AgentSpawnOptions,
    snap_id: u32,
    arg: u64,
    body: SpawnBodyFn,
): EngineError!Agent {
    if snap_id == 0 {
        fail vm.RangeError
    }
    try self.EnsureSupervisor(e)
    mb := e.MailboxOf(self.c_id) else { fail Unsupported }
    req := SupervisorSpawnReq(
        req_id: 0,
        opts: opts,
        arg: arg,
        body: some(body),
        eval_off: 0,
        eval_len: 0,
        use_eval: false,
        bridge_slot: -1,
        eval_mode: SpawnModeDefault,
        snap_id: snap_id,
    )
    id := mb.SendSpawnAndWait(e.Io(), req) else { fail Unsupported }
    return Agent(id: id, marker: Cell.New(0))
}

/// Spawns a new JavaScript agent restoring directly from verified `"OCTI"` `snap_bytes`.
/// Verifies and installs `snap_bytes` before starting the supervisor so concurrent agents share the
/// decoded `PreparedSnapshot` without re-running `install.Install` from scratch.
export Cluster.SpawnAgentFromSnapshot(
    mut self,
    e: &Engine,
    opts: AgentSpawnOptions,
    snap_bytes: []u8,
    arg: u64,
    body: SpawnBodyFn,
): SnapshotError!Agent {
    snap_id := try self.InstallSnapshot(e, snap_bytes)
    return try self.SpawnAgentFromSnapshotId(e, opts, snap_id, arg, body)
}

/// Spawns a new JavaScript agent restoring directly from a previously installed snapshot `snap_id`
/// and evaluating `source`.
export Cluster.SpawnEvalFromSnapshotId(
    mut self,
    e: &Engine,
    opts: AgentSpawnOptions,
    snap_id: u32,
    source: str,
): EngineError!Agent {
    if snap_id == 0 {
        fail vm.RangeError
    }
    sb := source.AsBytes()
    try self.EnsureSupervisor(e)
    mb := e.MailboxOf(self.c_id) else { fail Unsupported }
    req := SupervisorSpawnReq(
        req_id: 0,
        opts: opts,
        arg: 0,
        body: none,
        eval_off: 0,
        eval_len: sb.Len(),
        use_eval: true,
        bridge_slot: -1,
        eval_mode: SpawnModeDefault,
        snap_id: snap_id,
    )
    id := mb.SendSpawnWithEvalAndWait(e.Io(), req, sb) else { fail Unsupported }
    return Agent(id: id, marker: Cell.New(0))
}

/// Spawns a new JavaScript agent restoring directly from verified `"OCTI"` `snap_bytes`
/// and evaluating `source`.
export Cluster.SpawnEvalFromSnapshot(
    mut self,
    e: &Engine,
    opts: AgentSpawnOptions,
    snap_bytes: []u8,
    source: str,
): SnapshotError!Agent {
    snap_id := try self.InstallSnapshot(e, snap_bytes)
    return try self.SpawnEvalFromSnapshotId(e, opts, snap_id, source)
}

/// Returns total number of `agent` trace events (`AgentTraceSpawn`, `AgentTraceEnd`) recorded in this cluster (`04`, `18`).
export Cluster.AgentTraceCount(&self, e: &Engine): ?int {
    if !self.sup_started {
        return none
    }
    mb := e.MailboxOf(self.c_id) else { return none }
    res := mb.QueryInt(e.Io(), SupCmdTraceCount, 0) else { return none }
    return some(res.i_val)
}

/// Returns `true` if any WaiterTable bucket still contains an entry naming `agent_sig` (verification).
export Cluster.WaiterContainsAgent(&self, e: &Engine, agent_sig: u64): ?bool {
    if !self.sup_started {
        return none
    }
    mb := e.MailboxOf(self.c_id) else { return none }
    res := mb.QueryInt(e.Io(), SupCmdWaiterHasAgent, agent_sig) else { return none }
    return some(res.b_val)
}

/// Returns `true` when every spawned agent's teardown HV1 check succeeded.
export Cluster.AllHv1Ok(&self, e: &Engine): bool {
    exits := e.ExitsOf(self.c_id) else { return true }
    return exits.AllHv1Ok()
}

/// Runs a complete cluster public garbage collection cycle (`PC7`) across all active
/// spawned agents and returns total public cycles completed, or `none` if the supervisor is not running.
export Cluster.CollectPublic(&self, e: &Engine): ?int {
    if !self.sup_started {
        return none
    }
    mb := e.MailboxOf(self.c_id) else { return none }
    res := mb.QueryInt(e.Io(), SupCmdCollectPublic, 0) else { return none }
    return some(res.i_val)
}

/// Returns cluster public GC stats query values (`cycles`, `freed_blocks`, `shapes_freed`, `wk7_cleared`, `wk7_woken`).
export Cluster.PublicCycles(&self, e: &Engine): ?int {
    if !self.sup_started { return none }
    mb := e.MailboxOf(self.c_id) else { return none }
    res := mb.QueryInt(e.Io(), SupCmdPublicCycles, 0) else { return none }
    return some(res.i_val)
}

/// Returns the total number of public blocks freed across cluster public GC cycles.
export Cluster.PublicFreedBlocks(&self, e: &Engine): ?int {
    if !self.sup_started { return none }
    mb := e.MailboxOf(self.c_id) else { return none }
    res := mb.QueryInt(e.Io(), SupCmdPublicFreedBlocks, 0) else { return none }
    return some(res.i_val)
}

/// Returns the total number of cluster shapes freed during shape sweeps.
export Cluster.PublicShapesFreed(&self, e: &Engine): ?int {
    if !self.sup_started { return none }
    mb := e.MailboxOf(self.c_id) else { return none }
    res := mb.QueryInt(e.Io(), SupCmdPublicShapesFreed, 0) else { return none }
    return some(res.i_val)
}

/// Returns the total number of weak entries cleared by cluster `WK7` cycles.
export Cluster.PublicWk7Cleared(&self, e: &Engine): ?int {
    if !self.sup_started { return none }
    mb := e.MailboxOf(self.c_id) else { return none }
    res := mb.QueryInt(e.Io(), SupCmdPublicWk7Cleared, 0) else { return none }
    return some(res.i_val)
}

/// Returns the total number of weak-value wakeups observed during cluster `WK7` cycles.
export Cluster.PublicWk7Woken(&self, e: &Engine): ?int {
    if !self.sup_started { return none }
    mb := e.MailboxOf(self.c_id) else { return none }
    res := mb.QueryInt(e.Io(), SupCmdPublicWk7Woken, 0) else { return none }
    return some(res.i_val)
}

/// Returns total active entries across all `Atomics.Mutex` / `Atomics.Condition` parking-table buckets.
export Cluster.ParkingTotalEntries(&self, e: &Engine): ?int {
    if !self.sup_started { return none }
    mb := e.MailboxOf(self.c_id) else { return none }
    res := mb.QueryInt(e.Io(), SupCmdParkingTotal, 0) else { return none }
    return some(res.i_val)
}

/// Returns the number of currently live (owned, non-recycled) 1,024-slot shape segments in this cluster.
export Cluster.ShapeLiveSegments(&self, e: &Engine): ?int {
    if !self.sup_started { return none }
    mb := e.MailboxOf(self.c_id) else { return none }
    res := mb.QueryInt(e.Io(), SupCmdShapeLiveSegments, 0) else { return none }
    return some(res.i_val)
}

/// Returns the number of currently retained blocks in this cluster's `ShapeStore`.
export Cluster.ShapeStoreBlocks(&self, e: &Engine): ?int {
    if !self.sup_started { return none }
    mb := e.MailboxOf(self.c_id) else { return none }
    res := mb.QueryInt(e.Io(), SupCmdShapeStoreBlocks, 0) else { return none }
    return some(res.i_val)
}

/// Returns the number of currently live field-feedback runs in this cluster's `ShapeSpace`.
export Cluster.ShapeFeedbackRuns(&self, e: &Engine): ?int {
    if !self.sup_started { return none }
    mb := e.MailboxOf(self.c_id) else { return none }
    res := mb.QueryInt(e.Io(), SupCmdShapeFeedbackRuns, 0) else { return none }
    return some(res.i_val)
}
