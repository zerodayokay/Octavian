import oct_base.hash
import oct_base.sync
import oct_exec.agents
import oct_exec.agents.watchdog
import oct_exec.builtins.install
import oct_exec.builtins.table
import oct_exec.runtime
import oct_heap.barrier
import oct_heap.cage
import oct_heap.cx
import oct_heap.data
import oct_heap.halo
import oct_heap.image
import oct_heap.trusted
import oct_object.cell
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_object.symbol
import oct_platform.vm
import std.atomic
import std.time

struct ClusterBootstrapResult {
    wk: symbol.WellKnownSymbols
    names: runtime.Names
    chunks_opened: u32
}

DecodeSnapshotOpt(a: &Arena, bytes: []u8, app_fp: u64, boot_fp: u64): ?image.SnapshotData from a, bytes {
    dec := image.DecodeSnapshot(a, bytes, none) else {
        return none
    }
    if dec.abi_fingerprint != app_fp && dec.abi_fingerprint != boot_fp {
        return none
    }
    return some(dec)
}

RunClusterBootstrap(
    a: &Arena,
    c: &cage.Cage,
    stores: &data.Stores,
    tbl: &vm.ReservationTable,
    ts_base: u64,
    pool: &trusted.TrustedPool,
    pub_meta: &trusted.ClusterBlockMeta,
    pub_pool: &halo.PublicBlockPool,
    atoms: &string.AtomTable,
    ss: &shape.ShapeSpace,
    types: &trusted.InstanceTypeTable,
    pub_sync: &PublicSyncCatalog,
    secret: hash.Secret,
    backstop: bool,
): ?ClusterBootstrapResult {
    var bt_b := trusted.BlockTable.NewDefaultWithCluster(pub_meta) else {
        return none
    }
    bt_b.SetObjUsableSize(c.ObjUsableSize())
    defer bt_b.Release(pool)
    var ch_b := halo.ChunkPool.New(a, c)
    defer ch_b.Close()
    var b_blk := trusted.AgentBlock.NewUnpublished() else {
        return none
    }
    defer {
        _ = b_blk.Free()
    }
    boot_owner: u32 = 1
    defer {
        _ = ss.FreeAgentShapes(boot_owner)
        _ = ss.ReleaseRetiredShapes()
    }
    var b_views := b_blk.Split()
    b_cx := b_views.CxMut()
    b_cx.cage_base = c.ObjBase()
    b_cx.agent_id = boot_owner
    var n_b := halo.Nursery.New(a, boot_owner)
    defer {
        _ = n_b.Release(c, tbl, mut bt_b, mut ch_b, mut *b_cx, none)
    }
    var o_b := halo.OldAllocator.New(a, boot_owner, 1)
    defer o_b.Close()
    var l_b := halo.LargeAllocator.New(a, boot_owner, 1)
    defer l_b.Close()
    l_b.SetBackstop(backstop)
    var p_b := halo.PublicBlockAllocator.NewWithPool(a, 1, pub_pool)
    defer p_b.Close()
    p_b.SetBackstop(backstop)
    var ta_b := trusted.AgentTrustedAlloc.New(pool, SpawnAgentTrustedBytes)
    defer {
        _ = ta_b.Release()
    }
    var st_b := halo.AgentObjectState.New(&ta_b, ts_base, secret.k0, u64(boot_owner), mut *b_cx) else {
        return none
    }
    defer st_b.Release(mut *b_cx)
    var bc_b := barrier.BarrierContext.New(a, pool, mut *b_cx) else {
        return none
    }
    defer bc_b.Release()
    bc_b.SetBackstop(backstop)
    // Pre-warm all intrinsic property atoms into cluster `atoms` + `pub_meta` before any spawned agent starts.
    r_b_raw := realm.Realm.New(a, ss, none, 1, 0, boot_owner, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), secret) else {
        return none
    }
    var r_b := r_b_raw.WithSharedStores(stores)
    defer {
        r_b.DetachSharedStores()
        _ = stores.SweepAllAgentNonShared(c, tbl, boot_owner)
        _ = stores.AgentEnded(boot_owner) else {}
        r_b.Release()
    }
    runtime.EnterRealm(mut *b_cx, &r_b)
    var s_b := string.StrHeap(
        c: c,
        tbl: tbl,
        pool: pool,
        bt: mut bt_b,
        chunks: mut ch_b,
        agent_cx: mut *b_cx,
        nursery: mut n_b,
        old: mut o_b,
        large: mut l_b,
        public: mut p_b,
        bctx: mut bc_b,
        state: &st_b,
        secret: secret,
    )
    var names := runtime.InternNames(mut s_b, atoms) else {
        return none
    }
    hash_gen_b := cell.AgentHashGen.New(&st_b, boot_owner, secret)
    wk := symbol.NewWellKnownSymbols(mut s_b, atoms, &hash_gen_b) else {
        return none
    }
    names.to_primitive = wk.Get(symbol.WellKnownId.ToPrimitive)
    names.has_instance = wk.Get(symbol.WellKnownId.HasInstance)
    names.iterator = wk.Get(symbol.WellKnownId.Iterator)
    names.async_iterator = wk.Get(symbol.WellKnownId.AsyncIterator)
    names.to_string_tag = wk.Get(symbol.WellKnownId.ToStringTag)
    names.species = wk.Get(symbol.WellKnownId.Species)
    names.dispose = wk.Get(symbol.WellKnownId.Dispose)
    names.async_dispose = wk.Get(symbol.WellKnownId.AsyncDispose)
    names.is_concat_spreadable = wk.Get(symbol.WellKnownId.IsConcatSpreadable)
    names.match_ = wk.Get(symbol.WellKnownId.Match)
    names.match_all = wk.Get(symbol.WellKnownId.MatchAll)
    names.replace = wk.Get(symbol.WellKnownId.Replace)
    names.search = wk.Get(symbol.WellKnownId.Search)
    names.split = wk.Get(symbol.WellKnownId.Split)
    names.unscopables = wk.Get(symbol.WellKnownId.Unscopables)

    var ct_b := trusted.CodeTable.New(CodeEntriesMax, CodeEntriesInit) else {
        return none
    }
    defer ct_b.Release()
    var fns_b := List[runtime.NativeFn].New(a)
    for f in install.Natives {
        _ = fns_b.Push(WrapNative(f)) else {}
    }
    for f in HostNatives {
        _ = fns_b.Push(f) else {}
    }
    natives_b := table.RegisterNatives(mut ct_b, fns_b.Items()) else {
        return none
    }
    var ih_b := InstallHeap(
        s: mut s_b,
        ss: ss,
        atoms: atoms,
        names: &names,
        well_known: &wk,
        natives: natives_b,
        types: types,
        subspace: r_b.Subspace(),
    )
    install.Install(mut ih_b, ss, types, mut r_b) else {
        return none
    }
    _ = s_b.InternBytes(atoms, "print".AsBytes()) else { return none }
    _ = s_b.InternBytes(atoms, "$262".AsBytes()) else { return none }
    _ = s_b.InternBytes(atoms, "evalScript".AsBytes()) else { return none }
    _ = s_b.InternBytes(atoms, "gc".AsBytes()) else { return none }
    _ = s_b.InternBytes(atoms, "global".AsBytes()) else { return none }

    pb_n := pub_pool.BlockCount()
    var pbi: u32 = 0
    for pbi < pb_n {
        pub_sync.RecordFrom(&*s_b.bt, pub_pool.BlockAt(pbi))
        pbi = pbi +% 1
    }
    return some(ClusterBootstrapResult(
        wk: wk,
        names: names,
        chunks_opened: s_b.chunks.ChunksOpened(),
    ))
}

// Per-engine supervisor dispatcher started on `Engine.RootScope()` BEFORE `Engine` construction,
// holding zero loan on `Engine` so `Cluster.Close(e: mut Engine)` never hits a borrow conflict.
ClusterDispatcher(io: Io, h_opt: ?&agents.ProcessHeap, reg_host: &ClusterRegistryHost, wd: &watchdog.WatchdogScope) {
    scope sup_scope := io.ScopeWith(Limits(tasks: MaxEngineClusters + 32, stack: StackSize.Large)) {
        for {
            // acquire; pairs with AcqRel FetchAdd in RequestSupervisorStart and StopDispatcher
            seq := reg_host.aux.dispatch_seq.Load(atomic.Acquire)
            for i in 0..MaxEngineClusters {
                if start_req := reg_host.aux.PollPendingStart(i) {
                    PendingStartReq(cfg, host_fns) := start_req
                    if h := h_opt {
                        sup_scope.go ClusterSupervisorMain(
                            io,
                            h,
                            cfg,
                            host_fns,
                            reg_host.SlotRegistryAt(i),
                            reg_host.SlotInboxesAt(i),
                            reg_host.ExitsAt(i),
                            reg_host,
                            wd,
                            reg_host.MailboxAt(i),
                        )
                    } else {
                        host_fns.Close()
                        reg_host.MailboxAt(i).SetReady(false)
                        reg_host.MailboxAt(i).SetDone()
                    }
                }
            }
            // acquire; pairs with Release store in StopDispatcher
            if reg_host.aux.dispatch_stop.Load(atomic.Acquire) != 0 {
                break
            }
            reg_host.aux.dispatch_seq.Wait(io, seq) else { break }
        }
    }
}

SpawnSlotWithGrowth(
    reg: &agents.AgentRegistry,
    wd: &watchdog.WatchdogScope,
    reg_host: &ClusterRegistryHost,
    can_block: bool,
    is_pool: bool,
): ?trusted.SpawnClaim from reg {
    if reg_host.HasReapedSlots() {
        wd.Tick()
        _ = reg_host.SweepAllReaped(wd.Ticks())
    }
    if c := reg.SpawnSlot(can_block, is_pool) {
        return some(c)
    }
    for _ in 0..3 {
        if !reg_host.HasReapedSlots() {
            break
        }
        wd.Tick()
        _ = reg_host.SweepAllReaped(wd.Ticks())
        if c := reg.SpawnSlot(can_block, is_pool) {
            return some(c)
        }
    }
    grew := reg.CommitNextBlock() else { false }
    if !grew {
        return none
    }
    return reg.SpawnSlot(can_block, is_pool)
}

// Cluster bootstrap & supervisor task running inside `Engine.RootScope()`.
ClusterSupervisorMain(
    io: Io,
    h: &agents.ProcessHeap,
    cfg: ClusterInitCfg,
    host_fns_owned: HostFnTable,
    reg: &agents.AgentRegistry,
    inboxes: ?&agents.AgentInboxBank,
    exits: &AgentExitTable,
    reg_host: &ClusterRegistryHost,
    wd: &watchdog.WatchdogScope,
    mb: &SupervisorMailbox,
) {
    defer mb.SetDone()
    defer host_fns_owned.Close()
    var a := Arena.New(h) else {
        mb.SetReady(false)
        return
    }
    defer a.Free()

    var tbl := vm.ReservationTable.New(&a)
    defer tbl.Close()

    var c := cage.Cage.Reserve(mut tbl, cfg.c_id, cfg.preset, cfg.image_region_size) else {
        mb.SetReady(false)
        return
    }
    reg_host.AddSupReservations(2)
    defer reg_host.AddSupReservations(-2)
    defer c.Release(mut tbl)

    var ts := trusted.TrustedSpace.New(&a, mut tbl, cfg.c_id, cfg.trusted_space_size) else {
        mb.SetReady(false)
        return
    }
    reg_host.AddSupReservations(1)
    defer reg_host.AddSupReservations(-1)
    ts_base := ts.Base()
    defer {
        _ = ts.Teardown(mut tbl)
    }

    hooks_run := ts.AllocPages(&tbl, 1) else {
        mb.SetReady(false)
        return
    }
    _ = ts.WriteU64(hooks_run, 0, u64(cfg.checks.slot))
    _ = ts.WriteU64(hooks_run, 8, u64(cfg.coverage))
    _ = ts.WriteU64(hooks_run, 16, u64(cfg.c_id))
    hooks_addr := hooks_run.Addr()
    hooks_checks := Trunc[uint](ts.ReadU64(hooks_run, 0))
    hooks_coverage := Trunc[uint](ts.ReadU64(hooks_run, 8))

    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()

    var pub_meta := trusted.ClusterBlockMeta.NewDefault(&pool) else {
        mb.SetReady(false)
        return
    }
    defer pub_meta.Release()

    var pub_pool := halo.PublicBlockPool.New() else {
        mb.SetReady(false)
        return
    }
    defer pub_pool.Release()

    var pub_gc := halo.PublicGC.New(&pub_pool, 65_536) else {
        mb.SetReady(false)
        return
    }
    defer pub_gc.Release()

    var atoms := string.AtomTable.New(&pool) else {
        mb.SetReady(false)
        return
    }
    defer atoms.Release(&pool)

    var cta := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = cta.Release()
    }

    var ss := shape.ShapeSpace.New(&pool, &cta, SpawnShapesMax, SpawnShapesInit, cx.NoChecksHooks) else {
        mb.SetReady(false)
        return
    }
    defer {
        _ = ss.Release()
    }

    var types := NewInstanceTypes() else {
        mb.SetReady(false)
        return
    }
    defer types.Release()

    var sym_reg := symbol.SymbolRegistry.New(&pool) else {
        mb.SetReady(false)
        return
    }
    defer sym_reg.Release(&pool)

    var stores := data.Stores.NewClusterFromUsable(c.DataUsableSize(), 65_536) else {
        mb.SetReady(false)
        return
    }
    defer {
        _ = stores.ReleaseAll(&c, &tbl)
        stores.Close()
    }

    var waiters := agents.WaiterTable.New(h, 4) else {
        mb.SetReady(false)
        return
    }
    defer waiters.Close()
    var parking := agents.WaiterTable.New(h, 4) else {
        mb.SetReady(false)
        return
    }
    defer parking.Close()
    var trace_sink := agents.AgentTraceSink.New(&a)
    defer trace_sink.Close()
    var pub_sync := PublicSyncCatalog.New()

    boot := RunClusterBootstrap(
        &a,
        &c,
        &stores,
        &tbl,
        ts_base,
        &pool,
        &pub_meta,
        &pub_pool,
        &atoms,
        &ss,
        &types,
        &pub_sync,
        cfg.boot_secret,
        cfg.backstop,
    ) else {
        mb.SetReady(false)
        return
    }
    first_agent_chunk := c.FirstHeapChunk() +% (if boot.chunks_opened == 0 { u32(1) } else { boot.chunks_opened })
    var chunk_alloc := ChunkWindowAllocator.New(h, first_agent_chunk, c.TotalChunks())
    defer chunk_alloc.Close()

    var pub_req_q := halo.PublicRequestQueue.New() else {
        mb.SetReady(false)
        return
    }
    defer pub_req_q.Release()

    var t262_agents := Test262AgentBank.New(h) else {
        mb.SetReady(false)
        return
    }
    defer t262_agents.Close()

    app_fp := AppSnapshotFingerprintFlags(cfg.shared_memory, cfg.experimental_structs, cfg.proposals, &host_fns_owned)
    boot_fp := BootSnapshotFingerprintFlags(cfg.shared_memory, cfg.experimental_structs, cfg.proposals)
    var boot_snap_buf := List[u8].New(&a)
    var boot_snap_val: ?image.SnapshotData = none
    var boot_snap_has_host_fns := false
    boot_snap_hf := mb.CopySnapshot(1, mut boot_snap_buf) else { none }
    if boot_snap_hf.IsSome() {
        if dec := DecodeSnapshotOpt(&a, boot_snap_buf.Items(), app_fp, boot_fp) {
            boot_snap_has_host_fns = host_fns_owned.Len() > 0 && dec.abi_fingerprint == app_fp
            boot_snap_val = some(dec)
        }
    }

    var shared := ClusterSupervisorShared(
        c_id: cfg.c_id,
        lockdown: cfg.lockdown,
        tier_mode: cfg.tier_mode,
        spectre_index_mask: cfg.spectre_index_mask,
        backstop: cfg.backstop,
        frame_loop: cfg.frame_loop,
        use_env_ray: cfg.use_env_ray,
        regex_limit: cfg.regex_limit,
        features: cfg.features,
        checks: cfg.checks,
        coverage: cfg.coverage,
        shared_memory: cfg.shared_memory,
        atomics_hooks: cfg.atomics_hooks,
        publish_hooks: cfg.publish_hooks,
        interrupt_hooks: cfg.interrupt_hooks,
        agents_module: cfg.agents_module,
        experimental_structs: cfg.experimental_structs,
        proposals: cfg.proposals,
        host_fns: &host_fns_owned,
        tbl: &tbl,
        cage_val: &c,
        stores: &stores,
        pool: &pool,
        pub_meta: &pub_meta,
        pub_pool: &pub_pool,
        pub_gc: &pub_gc,
        pub_wake: atomic.Atomic[u32].New(0),
        pub_done: atomic.Atomic[u32].New(0),
        pub_stop: atomic.Atomic[u32].New(0),
        pub_req_q: &pub_req_q,
        atoms: &atoms,
        ss: &ss,
        types: &types,
        sym_reg: &sym_reg,
        well_known: boot.wk,
        names: boot.names,
        waiters: &waiters,
        parking: &parking,
        mutex_policy: ToAgentsMutexPolicy(cfg.mutex_policy),
        trace_sink: &trace_sink,
        pub_sync: pub_sync,
        chunks: &chunk_alloc,
        reg: reg,
        inboxes: inboxes,
        exits: exits,
        reg_host: reg_host,
        wd: wd,
        mb: mb,
        t262_agents: &t262_agents,
        heap: h,
        boot_secret: cfg.boot_secret,
        jsx: cfg.jsx,
        velox_schema_lowering: cfg.velox_schema_lowering,
        nursery_blocks: cfg.nursery_blocks,
        freeze_intrinsics: cfg.freeze_intrinsics,
        replay_hooks: cfg.replay_hooks,
        replay_seq: atomic.Atomic[u64].New(0),
        app_fp: app_fp,
        boot_fp: boot_fp,
        boot_snap: if bs := &boot_snap_val { some(&*bs) } else { none },
        boot_snap_has_host_fns: boot_snap_has_host_fns,
    )

    if ib := inboxes {
        ib.SetA24Stress((cfg.checks.stress & agents.StressAgentsA24) != 0)
    }

    mb.SetReadyWithHooks(true, hooks_addr, hooks_checks, hooks_coverage)

    scope agents_scope := io.ScopeWith(Limits(tasks: 4096, stack: StackSize.Large)) {
        agents_scope.go RunPublicCollectorCoordinator(io, &shared, mb)
        for {
            cmd := mb.TryPopCmd(io) else { break }
            if cmd.kind == SupCmdSpawn {
                req := cmd.spawn
                claim := SpawnSlotWithGrowth(reg, wd, reg_host, req.opts.can_block, req.opts.is_pool) else {
                    mb.AckSpawn(req.req_id, false, agents.NewAgentId(0, 0, 0))
                    continue
                }
                aid := reg.IdOf(&claim)
                if ib := shared.inboxes {
                    ib.PrepareOccupant(aid.slot, aid.signifier, req.opts.queue_limit, req.opts.memory_limit)
                }
                mb.AckSpawn(req.req_id, true, aid)
                agents_scope.go RunSpawnedAgent(io, &shared, claim, req, ts_base)
            } else if cmd.kind == SupCmdTraceCount {
                mb.AckQuery(cmd.req_id, shared.trace_sink.Len(), false)
            } else if cmd.kind == SupCmdWaiterHasAgent {
                mb.AckQuery(cmd.req_id, 0, shared.waiters.ContainsAgent(cmd.waiter_sig))
            } else if cmd.kind == SupCmdCollectPublic {
                if !shared.pub_req_q.Enqueue(cmd.req_id) {
                    mb.AckQuery(cmd.req_id, Trunc[int](shared.pub_gc.Stats().cycles), false)
                    continue
                }
                // acq_rel; pairs with the acquire in RunPublicCollectorCoordinator
                _ = shared.pub_wake.FetchAdd(1, atomic.AcqRel)
                shared.pub_wake.Wake(true)
            } else if cmd.kind == SupCmdPublicCycles {
                mb.AckQuery(cmd.req_id, Trunc[int](shared.pub_gc.Stats().cycles), false)
            } else if cmd.kind == SupCmdPublicFreedBlocks {
                mb.AckQuery(cmd.req_id, Trunc[int](u64(shared.pub_gc.Stats().freed_blocks)), false)
            } else if cmd.kind == SupCmdPublicShapesFreed {
                mb.AckQuery(cmd.req_id, Trunc[int](u64(shared.pub_gc.Stats().shapes_freed)), false)
            } else if cmd.kind == SupCmdPublicWk7Cleared {
                mb.AckQuery(cmd.req_id, Trunc[int](shared.pub_gc.Stats().wk7_cleared), false)
            } else if cmd.kind == SupCmdPublicWk7Woken {
                mb.AckQuery(cmd.req_id, Trunc[int](shared.pub_gc.Stats().wk7_woken), false)
            } else if cmd.kind == SupCmdParkingTotal {
                mb.AckQuery(cmd.req_id, shared.parking.TotalEntries(), false)
            } else if cmd.kind == SupCmdShapeLiveSegments {
                mb.AckQuery(cmd.req_id, Trunc[int](u64(shared.ss.LiveSegmentCount())), false)
            } else if cmd.kind == SupCmdShapeStoreBlocks {
                mb.AckQuery(cmd.req_id, Trunc[int](shared.ss.StoreRetained().blocks), false)
            } else if cmd.kind == SupCmdShapeFeedbackRuns {
                mb.AckQuery(cmd.req_id, Trunc[int](u64(shared.ss.Feedback().LiveRuns())), false)
            } else if cmd.kind == SupCmdShutdown {
                // release; pairs with the acquire in RunPublicCollectorCoordinator
                shared.pub_stop.Store(1, atomic.Release)
                // acq_rel; pairs with the acquire in RunPublicCollectorCoordinator
                _ = shared.pub_wake.FetchAdd(1, atomic.AcqRel)
                shared.pub_wake.Wake(true)
                var sy_sd := sync.EngineSync.New()
                cap_n := reg.Capacity()
                var si: u32 = 0
                for si < cap_n {
                    if sl := reg.Slot(si) {
                        st := sl.ReadState()
                        if st == agents.AgentState.Starting || st == agents.AgentState.Idle || st == agents.AgentState.Running || st == agents.AgentState.Blocked {
                            sig := sl.ReadSignifier()
                            if sig != 0 {
                                if sl.Gate().Poke(mut sy_sd, sig, agents.InterruptTermBit) {
                                    sl.WakePark()
                                }
                            }
                        }
                    }
                    si = si +% 1
                }
                break
            }
        }
        // release; pairs with the acquire in RunPublicCollectorCoordinator
        shared.pub_stop.Store(1, atomic.Release)
        // acq_rel; pairs with the acquire in RunPublicCollectorCoordinator
        _ = shared.pub_wake.FetchAdd(1, atomic.AcqRel)
        shared.pub_wake.Wake(true)
    }
}

view struct ShapeReclaimerView {
    ss: &shape.ShapeSpace
}

impl halo.ClusterShapeReclaimer for ShapeReclaimerView {
    FreeClusterShape(mut self, id: u32): bool {
        return self.ss.FreeShape(id)
    }

    ReleaseRetiredClusterShapes(mut self): u32 {
        return self.ss.ReleaseRetiredShapes()
    }
}

PokeAgentsForPublic(reg: &agents.AgentRegistry, pub_gc: &halo.PublicGC, kind: u32, c: u32, round: u32) {
    var sy := sync.EngineSync.New()
    cap_n := reg.Capacity()
    var si: u32 = 0
    for si < cap_n {
        if sl := reg.Slot(si) {
            st := sl.ReadState()
            if st == agents.AgentState.Idle || st == agents.AgentState.Running || st == agents.AgentState.Blocked || st == agents.AgentState.Starting {
                var want := false
                if kind == 1 {
                    want = pub_gc.SlotNeedsReport(mut sy, si, c)
                } else if kind == 2 {
                    want = pub_gc.SlotNeedsAck(mut sy, si, c, round)
                } else if kind == 3 {
                    want = pub_gc.SlotNeedsWeakWakeAck(mut sy, si, c, round)
                } else if kind == 4 {
                    want = pub_gc.SlotNeedsWeakClear(mut sy, si, c)
                } else if kind == 5 {
                    want = pub_gc.SlotNeedsMixedSweep(mut sy, si, c)
                } else {
                    want = true
                }
                if want {
                    sig := sl.ReadSignifier()
                    if sig != 0 && sl.Gate().Poke(mut sy, sig, agents.InterruptGcBit) {
                        sl.WakePark()
                    }
                }
            }
        }
        si = si +% 1
    }
}

HasActiveLiveAgents(reg: &agents.AgentRegistry): bool {
    cap_n := reg.Capacity()
    var si: u32 = 0
    for si < cap_n {
        if sl := reg.Slot(si) {
            st := sl.ReadState()
            if st == agents.AgentState.Idle || st == agents.AgentState.Running || st == agents.AgentState.Blocked {
                return true
            }
        }
        si = si +% 1
    }
    return false
}

HasRunningOrStartingAgents(reg: &agents.AgentRegistry): bool {
    cap_n := reg.Capacity()
    var si: u32 = 0
    for si < cap_n {
        if sl := reg.Slot(si) {
            st := sl.ReadState()
            if st == agents.AgentState.Running || st == agents.AgentState.Starting {
                return true
            }
        }
        si = si +% 1
    }
    return false
}

RunPublicMarkHelper(
    io: Io,
    pub_gc: &halo.PublicGC,
    c: &cage.Cage,
    bt: &trusted.BlockTable,
    layouts: halo.Layouts,
    stop: &atomic.Atomic[u32],
) {
    var s := sync.EngineSync.New()
    // acquire; pairs with the release in RunOneClusterPublicCycle
    for stop.Load(atomic.Acquire) == 0 {
        ph := pub_gc.proto.Phase(mut s)
        if ph == halo.PubPhaseMarking && pub_gc.work.Len() > 0 {
            _ = pub_gc.DrainWorklistStep(c, bt, layouts, halo.AssistCells)
        } else if ph != halo.PubPhaseMarking && ph != halo.PubPhaseWeakWait {
            return
        } else {
            io.Yield() else { return }
        }
    }
}

RunOneClusterPublicCycle(
    io: Io,
    sup: &ClusterSupervisorShared,
    pub_bt: mut trusted.BlockTable,
    pub_chunks: mut halo.ChunkPool,
    layouts: halo.Layouts,
) {
    var s := sync.EngineSync.New()
    c_num := sup.pub_gc.BeginPublicCycle(sup.cage_val, &*pub_bt, layouts)
    if c_num == 0 {
        return
    }
    if HasRunningOrStartingAgents(sup.reg) {
        sup.pub_gc.proto.NoteMutatorActive(mut s)
    }
    // PC1: wake all active agents to copy flag, grey roots, and report via local mark.
    PokeAgentsForPublic(sup.reg, sup.pub_gc, 1, c_num, 0)

    // PC3: run helper tracing concurrently while waiting for every active agent to report.
    var helper_stop := atomic.Atomic[u32].New(0)
    scope h_scope := io.Scope() {
        h_scope.go RunPublicMarkHelper(io, sup.pub_gc, sup.cage_val, &*pub_bt, layouts, &helper_stop)
        // acquire; pairs with the release in RunSupervisor
        for sup.pub_stop.Load(atomic.Acquire) == 0 {
            _ = sup.pub_gc.DrainWorklistStep(sup.cage_val, &*pub_bt, layouts, halo.AssistCells)
            if sup.pub_gc.AllActiveReported(mut s, c_num) && sup.pub_gc.work.Len() == 0 && sup.pub_gc.proto.BusyHelpers(mut s) == 0 {
                break
            }
            PokeAgentsForPublic(sup.reg, sup.pub_gc, 1, c_num, 0)
            io.Yield() else { break }
        }
        // release; pairs with the acquire in RunPublicMarkHelper
        helper_stop.Store(1, atomic.Release)
    }

    // acquire; pairs with the release in RunSupervisor
    if sup.pub_stop.Load(atomic.Acquire) != 0 {
        sup.pub_gc.proto.FinishCycle(mut s)
        return
    }

    _ = sup.pub_gc.RescanPublicBlocks(sup.cage_val, &*pub_bt, layouts)
    if ib := sup.inboxes {
        ib.MarkInFlightPublic(sup.pub_gc, sup.cage_val, &*pub_bt, c_num)
    }

    // PC4: SATB flush handshake rounds via InterruptGcBit until empty round.
    // acquire; pairs with the release in RunSupervisor
    for sup.pub_stop.Load(atomic.Acquire) == 0 {
        seq_b := sup.pub_gc.proto.WorkSeq(mut s)
        rnd := sup.pub_gc.proto.StartDrainRound(mut s)
        // acquire; pairs with the release in RunSupervisor
        for sup.pub_stop.Load(atomic.Acquire) == 0 {
            if sup.pub_gc.AllActiveAcked(mut s, c_num, rnd) {
                break
            }
            PokeAgentsForPublic(sup.reg, sup.pub_gc, 2, c_num, rnd)
            io.Yield() else { break }
        }
        // acquire; pairs with the release in RunSupervisor
        if sup.pub_stop.Load(atomic.Acquire) != 0 {
            sup.pub_gc.proto.FinishCycle(mut s)
            return
        }
        if ib := sup.inboxes {
            ib.MarkInFlightPublic(sup.pub_gc, sup.cage_val, &*pub_bt, c_num)
        }
        if sup.pub_gc.proto.WorkSeq(mut s) == seq_b && sup.pub_gc.work.Len() == 0 && !sup.pub_gc.HasPublicRescan(&*pub_bt) {
            break
        }
        sup.pub_gc.proto.ResumeMarking(mut s)
        _ = sup.pub_gc.DrainWorklistStep(sup.cage_val, &*pub_bt, layouts, 0xFFFF_FFFF_FFFF_FFFF)
        _ = sup.pub_gc.RescanPublicBlocks(sup.cage_val, &*pub_bt, layouts)
    }

    // WK7: cross-collector WeakMap ephemeron wake fixed point.
    // acquire; pairs with the release in RunSupervisor
    for sup.pub_stop.Load(atomic.Acquire) == 0 {
        seq_b := sup.pub_gc.proto.WorkSeq(mut s)
        mseq_b := sup.pub_gc.proto.PubMarkSeq(mut s)
        wrnd := sup.pub_gc.proto.EnterWeakWait(mut s)
        // acquire; pairs with the release in RunSupervisor
        for sup.pub_stop.Load(atomic.Acquire) == 0 {
            if sup.pub_gc.AllActiveWeakWakeAcked(mut s, c_num, wrnd) {
                break
            }
            PokeAgentsForPublic(sup.reg, sup.pub_gc, 3, c_num, wrnd)
            io.Yield() else { break }
        }
        // acquire; pairs with the release in RunSupervisor
        if sup.pub_stop.Load(atomic.Acquire) != 0 {
            sup.pub_gc.proto.FinishCycle(mut s)
            return
        }
        if sup.pub_gc.proto.WorkSeq(mut s) == seq_b && sup.pub_gc.proto.PubMarkSeq(mut s) == mseq_b && sup.pub_gc.proto.BusyHelpers(mut s) == 0 && sup.pub_gc.work.Len() == 0 && !sup.pub_gc.HasPublicRescan(&*pub_bt) {
            break
        }
        sup.pub_gc.proto.ResumeMarking(mut s)
        _ = sup.pub_gc.DrainWorklistStep(sup.cage_val, &*pub_bt, layouts, 0xFFFF_FFFF_FFFF_FFFF)
        _ = sup.pub_gc.RescanPublicBlocks(sup.cage_val, &*pub_bt, layouts)
    }

    // WK7 final weak-clearing handshake across all active agents.
    sup.pub_gc.proto.EnterWeakClear(mut s)
    // acquire; pairs with the release in RunSupervisor
    for sup.pub_stop.Load(atomic.Acquire) == 0 {
        if sup.pub_gc.AllActiveWeakCleared(mut s, c_num) {
            break
        }
        PokeAgentsForPublic(sup.reg, sup.pub_gc, 4, c_num, 0)
        io.Yield() else { break }
    }
    // acquire; pairs with the release in RunSupervisor
    if sup.pub_stop.Load(atomic.Acquire) != 0 {
        sup.pub_gc.proto.FinishCycle(mut s)
        return
    }

    // PC6: sweep BlockStatePublic blocks, await every active agent's H8 mixed-block sweep,
    // and reclaim cluster shapes (S20 when agents are quiesced and none joined mid-cycle).
    sup.pub_gc.proto.EnterSweep(mut s)
    PokeAgentsForPublic(sup.reg, sup.pub_gc, 5, c_num, 0)
    _ = sup.pub_gc.SweepPublicSpace(sup.cage_val, sup.tbl, mut *pub_bt, mut *pub_chunks, layouts)
    // acquire; pairs with the release in RunSupervisor
    for sup.pub_stop.Load(atomic.Acquire) == 0 {
        if sup.pub_gc.AllActiveMixedSwept(mut s, c_num) {
            break
        }
        PokeAgentsForPublic(sup.reg, sup.pub_gc, 5, c_num, 0)
        io.Yield() else { break }
    }
    // acquire; pairs with the release in RunSupervisor
    if sup.pub_stop.Load(atomic.Acquire) != 0 {
        sup.pub_gc.proto.FinishCycle(mut s)
        return
    }
    if !HasRunningOrStartingAgents(sup.reg) && !sup.pub_gc.proto.HadMidCycleJoin(mut s, c_num) && !sup.pub_gc.proto.HadMutatorActivity(mut s, c_num) {
        var shape_rec := ShapeReclaimerView(ss: sup.ss)
        _ = sup.pub_gc.SweepClusterShapes(sup.ss.Table(), mut shape_rec)
    }
    sup.pub_gc.proto.FinishCycle(mut s)
    // acq_rel; pairs with the acquire in CollectPublic
    _ = sup.pub_done.FetchAdd(1, atomic.AcqRel)
    sup.pub_done.Wake(true)
}

RunPublicCollectorCoordinator(io: Io, sup: &ClusterSupervisorShared, mb: &SupervisorMailbox) {
    var pub_a := Arena.New(sup.heap) else { return }
    defer pub_a.Free()
    var pub_bt := trusted.BlockTable.NewDefaultWithCluster(sup.pub_meta) else { return }
    pub_bt.SetObjUsableSize(sup.cage_val.ObjUsableSize())
    defer pub_bt.Release(sup.pool)
    var pub_chunks := halo.ChunkPool.New(&pub_a, sup.cage_val)
    defer pub_chunks.Close()
    layouts := halo.Layouts(shapes: sup.ss.Table(), types: sup.types)

    publish_all := (sup.checks.stress & halo.StressPublishAll) != 0
    var req_batch := List[u64].New(&pub_a)
    defer { _ = req_batch.Done() }
    // acquire; pairs with the release in RunSupervisor
    for sup.pub_stop.Load(atomic.Acquire) == 0 {
        // acquire; pairs with the acq_rel in CollectPublic
        seq := sup.pub_wake.Load(atomic.Acquire)
        req_batch.Clear()
        _ = sup.pub_req_q.DrainInto(mut req_batch)
        need := req_batch.Len() > 0 || sup.pub_gc.Due(sup.checks.stress) && HasActiveLiveAgents(sup.reg) || (publish_all && HasActiveLiveAgents(sup.reg))
        if need {
            RunOneClusterPublicCycle(io, sup, mut pub_bt, mut pub_chunks, layouts)
            cyc := Trunc[int](sup.pub_gc.Stats().cycles)
            for rid in req_batch.Items() {
                mb.AckQuery(rid, cyc, true)
            }
            // acquire; pairs with the release in RunSupervisor
            if publish_all && req_batch.Len() == 0 && sup.pub_stop.Load(atomic.Acquire) == 0 {
                io.Sleep(time.Millis(1)) else { break }
            }
            continue
        }
        sup.pub_wake.Wait(io, seq) else { break }
    }
    req_batch.Clear()
    _ = sup.pub_req_q.DrainInto(mut req_batch)
    for rem_rid in req_batch.Items() {
        mb.AckQuery(rem_rid, Trunc[int](sup.pub_gc.Stats().cycles), false)
    }
}
