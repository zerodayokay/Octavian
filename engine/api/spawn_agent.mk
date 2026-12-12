import oct_base.hash
import oct_base.sync
import oct_exec.agents
import oct_exec.builtins.collections
import oct_exec.builtins.install
import oct_exec.builtins.json
import oct_exec.builtins.proxy
import oct_exec.ray
import oct_exec.runtime
import oct_heap.barrier
import oct_heap.halo
import oct_heap.stack
import oct_heap.trusted
import oct_heap.verify
import oct_heap.walk
import oct_heap.word
import oct_object.cell
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_jit.rt
import oct_platform.native
import std.atomic
import stdrt = std.runtime

// Runs `HV1` verification over `w.env` + `pub_pool` (`A46`).
VerifySpawnedAgentHv1(w: &Inside, a: &Arena, pub_pool: &halo.PublicBlockPool): bool {
    var pub_sums := verify.PublicChecksums.New(a)
    defer pub_sums.Done()
    _ = pub_pool
    n := &*w.env.s.nursery
    hv := walk.HeapView(
        c: w.hv.c,
        bt: &*w.env.s.bt,
        shapes: w.env.ss.Table(),
        types: w.hv.types,
        open_top: n.OpenTop(&*w.env.s.agent_cx),
        open_block: n.OpenBlock(),
    )
    var sums := verify.ShapeChecksums.New(SpawnShapesMax, SpawnShapesInit) else {
        return false
    }
    defer sums.Release()
    vctx := trusted.VerifyContext.New(hv.c, hv.bt, hv.shapes)
    hooks := ClusterVerifyHooks(vctx.Ctx())
    report := verify.VerifyHeapWithPublic(a, &hv, &hooks, &sums, some(&pub_sums), some(&w.env.cycle.pub_starts)) else {
        return false
    }
    return report.Ok()
}

struct AgentBodyOutcome {
    reason: agents.ExitReason
    hv1_ok: bool
    tasks_run: u64
    result_word: u64
    boundaries_len: int
    carriers_seen: int
    yields_done: u64
}

EmptyOutcome(reason: agents.ExitReason, hv1_ok: bool, tag: u64): AgentBodyOutcome {
    return AgentBodyOutcome(
        reason: reason,
        hv1_ok: hv1_ok,
        tasks_run: 0,
        result_word: tag,
        boundaries_len: 0,
        carriers_seen: 0,
        yields_done: 0,
    )
}

// Executes the JS agent's initialization, body/eval, idle keepAlive loop, mixed-block handoff, and step-9 HV1 check.
// When this returns, all private-heap structures (`Nursery`, `Old`, `Large`, `Realm`, `VmStack`, `Inside`) are released!
RunSpawnedAgentBody(
    io: Io,
    sup: &ClusterSupervisorShared,
    id: agents.AgentId,
    slot: &agents.AgentSlot,
    views: mut trusted.Agent,
    bucket_list: mut agents.AgentBucketList,
    ts_base: u64,
    agent_a: &Arena,
    opts: AgentSpawnOptions,
    arg: u64,
    body: ?SpawnBodyFn,
    eval_src: str,
    use_eval: bool,
    bridge_slot: int,
    eval_mode: u32,
    snap_id: u32,
    svc_pipe: &runtime.SvcPipe into agent_a,
    blk_pipe: &agents.BlockingPipe,
    out_incoming: mut List[runtime.IncomingCallMeta],
    out_held_mutexes: mut List[u32],
    out_park_list: mut agents.AgentBucketList,
): AgentBodyOutcome {
    start_chunk := sup.chunks.Acquire() else {
        return EmptyOutcome(agents.ExitReason.Memory, true, 1002)
    }
    defer sup.chunks.Release(start_chunk, sup.pub_meta, true)

    var bt := trusted.BlockTable.NewDefaultWithCluster(sup.pub_meta) else {
        return EmptyOutcome(agents.ExitReason.Memory, true, 1001)
    }
    bt.SetObjUsableSize(sup.cage_val.ObjUsableSize())
    defer bt.Release(sup.pool)

    var chunks := halo.ChunkPool.NewRange(agent_a, sup.cage_val, start_chunk, start_chunk +% SpawnChunksPerAgent)
    defer chunks.Close()

    owner_id := id.slot +% 1
    defer {
        _ = sup.ss.FreeAgentShapes(owner_id)
        _ = sup.ss.ReleaseRetiredShapes()
    }
    pk := views.AgentPoke()
    agent_cx := views.CxMut()
    agent_cx.cage_base = sup.cage_val.ObjBase()
    agent_cx.agent_id = owner_id
    agent_cx.stress = sup.checks.stress

    var large := halo.LargeAllocator.New(agent_a, owner_id, 3)
    large.SetBackstop(sup.backstop)
    var public := halo.PublicBlockAllocator.NewWithPool(agent_a, 3, sup.pub_pool)
    public.SetBackstop(sup.backstop)
    var nursery := halo.Nursery.New(agent_a, owner_id)
    var old := halo.OldAllocator.New(agent_a, owner_id, 1)
    defer {
        old.ReleasePrivate(sup.cage_val, sup.tbl, mut bt, mut chunks, none)
        old.Close()
        _ = nursery.Release(sup.cage_val, sup.tbl, mut bt, mut chunks, mut *agent_cx, none)
        public.FlushBuffer(sup.cage_val, mut bt)
        public.Close()
        large.ReleasePrivate(sup.cage_val, sup.tbl, mut bt, none)
        large.Close()
    }

    var talloc := trusted.AgentTrustedAlloc.New(sup.pool, SpawnAgentTrustedBytes)
    defer {
        _ = talloc.Release()
    }
    // `StrHeap`, cluster-shared `sup.atoms`, shapes, and `AgentObjectState` MUST use
    // cluster-shared `sup.boot_secret`; `opts.seed` seeds ONLY per-agent PRNG (`Math.random`).
    secret := sup.boot_secret
    rng_secret := SeedOrDefaultU64(opts.seed, sup.boot_secret)
    var state := halo.AgentObjectState.New(&talloc, ts_base, secret.k0, u64(owner_id), mut *agent_cx) else {
        return EmptyOutcome(agents.ExitReason.Memory, true, 1004)
    }
    defer state.Release(mut *agent_cx)

    var bctx := barrier.BarrierContext.New(agent_a, sup.pool, mut *agent_cx) else {
        return EmptyOutcome(agents.ExitReason.Memory, true, 1005)
    }
    defer bctx.Release()
    bctx.SetBackstop(sup.backstop)

    var sums := verify.ShapeChecksums.New(SpawnShapesMax, SpawnShapesInit) else {
        return EmptyOutcome(agents.ExitReason.Memory, true, 1006)
    }
    defer sums.Release()

    var vs := stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes) else {
        return EmptyOutcome(agents.ExitReason.Memory, true, 1007)
    }
    defer vs.Release()
    vs.Own(sup.c_id, owner_id)
    if !runtime.StartAgentLimits(mut *agent_cx, pk, &vs) {
        return EmptyOutcome(agents.ExitReason.Memory, true, 1008)
    }

    var cta := trusted.ClusterTrustedAlloc.New(sup.pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = cta.Release()
    }
    var agent_shapes := shape.AgentShapes.New(&talloc, &state, owner_id) else {
        return EmptyOutcome(agents.ExitReason.Memory, true, 1009)
    }
    defer agent_shapes.Release()

    var cycle := halo.OldCycle.New(agent_a, sup.pool, owner_id, old.SweepEpoch(), trusted.DefaultMarkWorklistEntries) else {
        return EmptyOutcome(agents.ExitReason.Memory, true, 1010)
    }
    defer cycle.Release()
    cycle.AttachPublicGC(sup.pub_gc, id.slot)

    var pinned_syms := halo.PinnedSymbolAllocator.New(agent_a, owner_id, old.SweepEpoch())
    defer {
        pinned_syms.ReleasePrivate(sup.cage_val, sup.tbl, mut bt, mut chunks, none)
        pinned_syms.Close()
    }
    var root_scope := stdrt.RootScope.New()
    defer root_scope.Free()
    host_clock := HostClock.New(agent_a, io)
    hash_gen := cell.AgentHashGen.New(&state, owner_id, secret)

    r1_raw := realm.Realm.New(agent_a, sup.ss, none, 1, 0, owner_id, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), secret) else {
        return EmptyOutcome(agents.ExitReason.Memory, true, 1011)
    }
    var r1 := r1_raw.WithSharedStores(sup.stores)
    defer {
        r1.DetachSharedStores()
        _ = sup.stores.SweepAllAgentNonShared(sup.cage_val, sup.tbl, owner_id)
        _ = sup.stores.AgentEnded(owner_id) else {}
        r1.Release()
    }
    r1.SetSharedMemory(sup.shared_memory)
    r1.SetExperimentalStructs(sup.experimental_structs)
    r1.SetProposalsMask(RealmProposalsMask(sup.proposals))
    var spawned_ah := sup.atomics_hooks
    spawned_ah.mutex_policy = match sup.mutex_policy {
        agents.MutexPolicy.Barging { 0 }
        agents.MutexPolicy.Fifo { 1 }
    }
    r1.SetAtomicsHooks(spawned_ah)
    r1.SetPublishHooks(sup.publish_hooks)
    runtime.EnterRealm(mut *agent_cx, &r1)

    ct_pair := trusted.CodeTable.NewWithVerifyCap(CodeEntriesMax, CodeEntriesInit) else {
        return EmptyOutcome(agents.ExitReason.Memory, true, 1012)
    }
    (table, cap: verify_cap) := ct_pair
    var code_table := table
    defer {
        _ = code_table.FreeImages(&cta)
        code_table.ReleaseWithVerifyCap(verify_cap)
    }

    var fns := List[runtime.NativeFn].New(agent_a)
    for f in install.Natives {
        _ = fns.Push(WrapNative(f)) else {}
    }
    for f in HostNatives {
        _ = fns.Push(f) else {}
    }
    hf_len := sup.host_fns.Len()
    var hbi: u32 = 0
    for hbi < hf_len {
        if hb := sup.host_fns.Get(hbi) {
            _ = fns.Push(hb.slow) else {}
        }
        hbi = hbi +% 1
    }
    natives := runtime.RegisterNatives(mut code_table, fns.Items()) else {
        return EmptyOutcome(agents.ExitReason.Memory, true, 1013)
    }

    var s := string.StrHeap(
        c: sup.cage_val,
        tbl: sup.tbl,
        pool: sup.pool,
        bt: mut bt,
        chunks: mut chunks,
        agent_cx: mut *agent_cx,
        nursery: mut nursery,
        old: mut old,
        large: mut large,
        public: mut public,
        bctx: mut bctx,
        state: &state,
        secret: secret,
    )
    var names := sup.names
    var restored_app_opt: ?RestoredAppState = none
    var snap_has_host_fns := false
    if snap_id != 0 {
        res := RestoreSpawnedAgentSnapshot(agent_a, sup, snap_id, mut s, &agent_shapes, owner_id, &hash_gen, mut pinned_syms, mut code_table, &verify_cap, &cta, natives.Index(0), mut r1) else err {
            reason := match err {
                OutOfMemory { agents.ExitReason.Memory }
                _ { agents.ExitReason.Host }
            }
            return EmptyOutcome(reason, true, 1014)
        }
        SpawnedSnapRestoreOut(ra, has_host_fns) := res
        restored_app_opt = some(ra)
        snap_has_host_fns = has_host_fns
    } else {
        var ih := InstallHeap(
            s: mut s,
            ss: sup.ss,
            atoms: sup.atoms,
            names: &names,
            well_known: &sup.well_known,
            natives: natives,
            types: sup.types,
            subspace: r1.Subspace(),
        )
        install.Install(mut ih, sup.ss, sup.types, mut r1) else {
            return EmptyOutcome(agents.ExitReason.Memory, true, 1014)
        }
    }

    var out := List[u8].New(agent_a)

    var child_name: str = ""
    var child_src: str = ""
    var has_child_script := false
    var child_spawn_id: u64 = 0
    var child_parent := agents.NewAgentId(0, 0, 0)
    var t262_is_worker := false
    var t262_group_slot := -1
    var t262_group_gen: u32 = 0
    var t262_worker_src: str = ""
    if eval_mode == SpawnModeChildScript && bridge_slot >= 0 {
        if bpipe := sup.reg_host.BridgePipeAt(sup.c_id, bridge_slot) {
            if bpkt := bpipe.RecvReq(io) {
                if parsed := UnpackChildScriptPacket(agent_a, bpkt.Items()) {
                    child_spawn_id = parsed.spawn_id
                    child_parent = parsed.parent
                    child_name = parsed.name
                    child_src = parsed.source
                    has_child_script = true
                }
                bpkt.Free(sup.heap.Alloc())
            }
            sup.mb.ReleaseBridgeSlot(bridge_slot)
        }
    } else if eval_mode == SpawnModeTest262Worker && bridge_slot >= 0 {
        if bpipe := sup.reg_host.BridgePipeAt(sup.c_id, bridge_slot) {
            if bpkt := bpipe.RecvReq(io) {
                if parsed := UnpackTest262WorkerPacket(agent_a, bpkt.Items()) {
                    t262_is_worker = true
                    t262_group_slot = parsed.group_slot
                    t262_group_gen = parsed.group_gen
                    t262_worker_src = parsed.source
                }
                bpkt.Free(sup.heap.Alloc())
            }
            sup.mb.ReleaseBridgeSlot(bridge_slot)
        }
    }

    var ext_alloc_backing := trusted.AgentTrustedAlloc.New(sup.pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ext_alloc_backing.Release()
    }
    ext_alloc := ext_alloc_backing.AsAlloc()
    var regex_cache := runtime.NewRegexProgramCache(agent_a, sup.heap.Alloc())
    defer regex_cache.Close()
    var jobs := runtime.JobQueue.NewWithRegexCache(agent_a, mut regex_cache)
    jobs.SetCanBlock(opts.can_block)
    jobs.SetAgentsModule(sup.agents_module)
    jobs.SetExperimentalStructs(sup.experimental_structs)
    jobs.SetProposals(sup.proposals)
    jobs.SetJsxOptions(sup.jsx.ToJsxOptions())
    jobs.SetVeloxSchemaLowering(sup.velox_schema_lowering)
    eff_regex_limit := if opts.regex_step_limit > 0 { opts.regex_step_limit } else { sup.regex_limit }
    jobs.SetRegexStepLimit(eff_regex_limit)
    jobs.SetNativeBase(HostNativeBase())
    RegisterHostJobMeta(mut jobs, natives, sup.host_fns)
    jobs.SetOctAgentsBuilder(some(agents.BuildOctAgentsNamespace))
    jobs.AttachServicePipe(svc_pipe, id.cluster, id.slot, id.signifier, child_name)
    var trem := halo.TrustedRemembered.New(agent_a)
    defer trem.Close()
    var fs_mod := FsModuleHost.New(sup.heap, "")
    defer fs_mod.Close()

    code := runtime.ScriptCode(cap: &verify_cap, store: &cta)
    var w := Inside(
        env: runtime.Env(
            s: mut s,
            pk: pk,
            cycle: mut cycle,
            ss: sup.ss,
            agent: some(&agent_shapes),
            atoms: sup.atoms,
            realm: mut r1,
            names: names,
            call: runtime.Call,
            vs: mut vs,
            code: mut code_table,
            ray: some(runtime.RayEntry(step: ray.Step, frame: sup.frame_loop, run_env: if sup.use_env_ray { some(ray.RunInEnv) } else { none })),
            tier: none,
            first_glint_budget: none,
            natives: natives,
            out: mut out,
            script: some(runtime.HostScript(code: code, a: agent_a)),
            scratch: agent_a,
            jobs: mut jobs,
            trusted_rem: mut trem,
            types: sup.types,
            after_collect: AfterCollectCheck(sup.checks.stress),
            proxy: some(proxy.BuildProxyHooks()),
            clock: some(BuildClockHooks(&host_clock)),
            symbol_reg: some(sup.sym_reg),
            hash_gen: some(&hash_gen),
            pinned_syms: some(mut pinned_syms),
            random_state: runtime.RandomState.Seed(rng_secret, if opts.seed.IsSome() { u32(1) } else { owner_id }, 1),
            global_object: word.Undefined,
            root_scope: some(&root_scope),
            interrupt_hooks: sup.interrupt_hooks,
            host_event_loop: none,
            module_hooks: if eval_mode == SpawnModeEvalFull { some(fs_mod.Hooks()) } else { none },
        ),
        code: code,
        a: agent_a,
        hv: VerifyView(c: sup.cage_val, types: sup.types, sums: &sums),
        classes: NativeClassRegistry.New(agent_a),
        ext_buffers: ExternalBufferTable.NewWithHostAndAlloc(agent_a, none, &ext_alloc, &ext_alloc_backing),
        replay_hooks: none,
        cluster_replay_hooks: sup.replay_hooks,
    )
    defer w.Close()
    if ra := &restored_app_opt {
        FinishAppSnapshotRestore(mut w, agent_a, &*ra) else {
            return EmptyOutcome(agents.ExitReason.Memory, true, 1015)
        }
        if !snap_has_host_fns && sup.host_fns.Len() > 0 {
            InstallClusterHostBindings(mut w.env, sup.host_fns) else {
                return EmptyOutcome(agents.ExitReason.Memory, true, 1015)
            }
        }
    } else {
        InstallHost(mut w.env) else {
            return EmptyOutcome(agents.ExitReason.Memory, true, 1015)
        }
        InstallClusterHostBindings(mut w.env, sup.host_fns) else {
            return EmptyOutcome(agents.ExitReason.Memory, true, 1015)
        }
    }
    w.env.jobs.cleanup_fr = some(collections.CleanupFinalizationRegistryJob)
    w.env.jobs.json_parse_utf8 = some(json.ParseJsonUtf8)
    eff_nursery := if opts.nursery_blocks > 0 { Trunc[u32](opts.nursery_blocks) } else { sup.nursery_blocks }
    AttachNursery(mut w.env, eff_nursery)
    if sup.freeze_intrinsics {
        _ = w.FreezeIntrinsics()
    }
    if opts.memory_limit > 0 {
        w.SetHaloMemoryLimit(opts.memory_limit)
    }

    // PC5: join cluster public collector, copy marking flag, and count as reported if joining mid-cycle.
    var pub_s := sync.EngineSync.New()
    join_bits := sup.pub_gc.SlotJoin(mut pub_s, id.slot)
    w.env.s.agent_cx.barrier_state = w.env.s.agent_cx.barrier_state | join_bits
    w.env.s.bctx.SetPublicCycle(join_bits != 0)
    if (sup.checks.stress & halo.StressPublishAll) != 0 {
        // acq_rel; pairs with the acquire in RunPublicCollectorCoordinator
        _ = sup.pub_wake.FetchAdd(1, atomic.AcqRel)
        sup.pub_wake.Wake(true)
    }

    deferred_inbox := agents.DeferredInboxQueue.New(sup.heap) else {
        var pub_l := sync.EngineSync.New()
        sup.pub_gc.SlotLeave(mut pub_l, id.slot)
        return EmptyOutcome(agents.ExitReason.Memory, true, 1015)
    }
    defer {
        for drec := deferred_inbox.Pop() {
            if ib := sup.inboxes {
                ib.UnpinRecordPublicRefs(&drec)
                b := drec.accounted_bytes
                drec.Release(sup.heap)
                ib.CompleteConsumed(id.slot, b)
            } else {
                drec.Release(sup.heap)
            }
        }
        deferred_inbox.CloseEmpty()
    }

    var sess := SpawnAgentSession(
        io: io,
        id: id,
        slot: slot,
        sup: sup,
        bucket_list: bucket_list,
        hash_gen: &hash_gen,
        a: agent_a,
        boundaries: List[AgentBoundaryRecord].New(agent_a),
        job_seq: 0,
        yields: 0,
        keep_alive: opts.keep_alive,
        terminated: false,
        result_word: 0,
        on_record: none,
        on_record_ctx: 0,
        received_count: 0,
        room_signals: 0,
        replay_hooks: none,
        deferred_inbox: &deferred_inbox,
    )

    if !slot.SetStartingToIdle() {
        var pub_l := sync.EngineSync.New()
        sup.pub_gc.SlotLeave(mut pub_l, id.slot)
        return EmptyOutcome(agents.ExitReason.Terminated, true, 1016)
    }

    // Wire live Tier 1 Glint + OSR + ICs + Regex JIT for spawned agents when not in lockdown (`O11`, `O16`).
    var opt_tier_rt: ?rt.LiveTierRuntime = if !sup.lockdown {
        some(NewLiveTierRuntime(agent_a, pk, sup.features, sup.c_id, secret.k0, sup.spectre_index_mask))
    } else {
        none
    }
    var agent_budget := if !sup.lockdown {
        rt.LiveAgentBudget.New(pk, &*w.env.code)
    } else {
        rt.LiveAgentBudget.Empty()
    }
    if tr := mut opt_tier_rt {
        tr.ShareCode(&sup.reg_host.jit_code)
        tr.SetTierMode(sup.tier_mode)
        _ = agent_budget.Attach(mut *w.env.s.agent_cx, mut *w.env.code)
        w.env.tier = some(tr.Hooks())
        w.env.SetWasmHooks(some(tr.WasmHooks()))
    }

    // Run body and idle keepAlive loop inside `svc_scope` so `RunAgentSvcLoop` stays alive for JS host requests
    // and exits cleanly when `svc_pipe.RequestClose()` runs before `w` & `svc_pipe` drop (`L6-08`).
    var pub_large_swept_cycle: u32 = 0
    scope svc_scope := io.ScopeWith(Limits(tasks: 16, stack: StackSize.Default)) {
        svc_scope.go RunAgentSvcLoop(io, sup, id, slot, svc_pipe, blk_pipe, t262_is_worker, t262_group_slot, t262_group_gen)

        if eval_mode == SpawnModeEvalFull {
            RunEvalFullWorker(mut w, mut sess, bridge_slot, &fs_mod)
        } else if eval_mode == SpawnModeBridge {
            RunBridgeWorker(mut w, mut sess, bridge_slot)
        } else if eval_mode == SpawnModeTest262Worker {
            if t262_is_worker {
                RunTest262WorkerAgent(mut w, mut sess, t262_group_slot, t262_group_gen, t262_worker_src)
            }
        } else if eval_mode == SpawnModeChildScript {
            var spawn_ok := true
            var spawn_err_type: str = ""
            var spawn_err: str = ""
            if sup.agents_module {
                _ = agents.ExposeSelfGlobal(mut w.env)
            }
            if has_child_script && child_src.Len() > 0 {
                if sess.BeginJob() {
                    ev := w.Eval(if child_name.Len() > 0 { child_name } else { "agent.js" }, child_src) else err {
                        spawn_ok = false
                        d := EvalErrorDetails(mut w, agent_a, err)
                        spawn_err_type = d.error_type
                        spawn_err = d.message
                        if spawn_err.Len() == 0 {
                            spawn_err = d.error_type
                        }
                        word.Undefined
                    }
                    sess.SetResult(ev)
                    if spawn_ok {
                        w.MicrotaskCheckpoint() else err {
                            spawn_ok = false
                            d := EvalErrorDetails(mut w, agent_a, err)
                            spawn_err_type = d.error_type
                            spawn_err = d.message
                            if spawn_err.Len() == 0 {
                                spawn_err = d.error_type
                            }
                        }
                    }
                    _ = sess.EndJob(&w)
                } else {
                    spawn_ok = false
                    spawn_err_type = "TypeError"
                    spawn_err = "Agent terminated"
                }
            }
            if has_child_script && child_parent.signifier != 0 {
                NotifyParentSpawnDone(sup, id, child_parent, child_spawn_id, spawn_ok, spawn_err_type, spawn_err)
            }
            if !spawn_ok {
                sess.terminated = true
            }
        } else if use_eval {
            if sess.BeginJob() {
                ev := w.Eval("spawn.js", eval_src) else { word.Undefined }
                sess.SetResult(ev)
                _ = w.MicrotaskCheckpoint() else {}
                _ = sess.EndJob(&w)
            }
        } else if cb := body {
            cb(mut w, mut sess, arg)
        }

        if AgentTermObserved(mut w) {
            sess.terminated = true
        }

        // Idle `keepAlive` loop until terminated (`04 12.3`, `12.4`, `A4` Idle leg).
        hooks := agents.SchedulerHooks.Default()
        for !sess.terminated && !AgentTermObserved(mut w) && !w.HeapLost() {
            if w.env.pk.Has(agents.InterruptTermBit) {
                sess.terminated = true
                break
            }
            if w.env.pk.Has(agents.InterruptGcBit) || w.env.cycle.Due(&*w.env.s.old, w.env.s.agent_cx.stress) {
                for !sess.terminated && !AgentTermObserved(mut w) && !w.HeapLost() {
                    if w.env.pk.Has(agents.InterruptTermBit) {
                        sess.terminated = true
                        break
                    }
                    if w.env.pk.Has(agents.InterruptGcBit) {
                        if ag := trusted.LendAgent(mut *w.env.s.agent_cx, w.env.pk) {
                            var ag_v := ag
                            var sy_gc := sync.EngineSync.New()
                            d := agents.Dispose(ag_v.Take(mut sy_gc), agents.PollSite.Idle, false)
                            if d.deferred != 0 {
                                _ = ag_v.Defer(mut sy_gc, d.deferred)
                            }
                            if d.term || ag_v.Tail().Terminated() {
                                ag_v.TailMut().MarkTerminated()
                                sess.terminated = true
                                break
                            }
                        }
                        w.env.s.agent_cx.collect_due = 1
                    }
                    var p_sw := sync.EngineSync.New()
                    if sup.pub_gc.proto.Phase(mut p_sw) == halo.PubPhaseSweeping {
                        sw_c := sup.pub_gc.proto.Cycle(mut p_sw)
                        if sw_c != 0 && pub_large_swept_cycle != sw_c {
                            _ = w.env.s.public.SweepUnmarkedPublic(sup.cage_val, sup.tbl, mut *w.env.s.bt)
                            pub_large_swept_cycle = sw_c
                        }
                    }
                    runtime.Safepoint(mut w.env)
                    var p_after := sync.EngineSync.New()
                    if sup.pub_gc.proto.Phase(mut p_after) == halo.PubPhaseSweeping {
                        sw_c2 := sup.pub_gc.proto.Cycle(mut p_after)
                        if sw_c2 != 0 && pub_large_swept_cycle != sw_c2 {
                            _ = w.env.s.public.SweepUnmarkedPublic(sup.cage_val, sup.tbl, mut *w.env.s.bt)
                            pub_large_swept_cycle = sw_c2
                        }
                    }
                    if w.env.pk.Has(agents.InterruptTermBit) || AgentTermObserved(mut w) {
                        sess.terminated = true
                        break
                    }
                    if !w.env.pk.Has(agents.InterruptGcBit) && !w.env.cycle.Due(&*w.env.s.old, w.env.s.agent_cx.stress) {
                        break
                    }
                    io.Yield() else { break }
                }
                if sess.terminated {
                    break
                }
            }
            _ = sess.DrainInbox(mut w)
            stay_alive := (sess.keep_alive && !w.env.jobs.SelfClosed()) || w.env.jobs.HasPendingAsyncWork() || w.env.jobs.HasActiveOnmessage()
            if sess.terminated || !stay_alive {
                break
            }
            if AgentTermObserved(mut w) || w.HeapLost() {
                if AgentTermObserved(mut w) {
                    sess.terminated = true
                }
                break
            }
            _ = slot.SetIdle()
            if AgentTermObserved(mut w) {
                sess.terminated = true
                break
            }
            if w.env.pk.Has(agents.InterruptGcBit) {
                continue
            }
            if ib := sup.inboxes {
                if inb := ib.InboxAt(id.slot) {
                    if inb.PendingCount() > 0 {
                        continue
                    }
                }
            }
            park_res := hooks.park_fn(hooks.ctx, slot.ParkWaker(), none)
            if park_res == agents.ParkResult.Cancelled || AgentTermObserved(mut w) {
                sess.terminated = true
                break
            }
        }
        DrainHeldMutexesForTeardown(mut w.env, out_held_mutexes, out_park_list)
        svc_pipe.RequestClose()
    }
    w.FinalizeExternalBuffers()
    w.env.SetWasmHooks(none)
    w.env.tier = none
    agent_budget.Close(mut *w.env.s.agent_cx, mut *w.env.code)
    if tier_rt := opt_tier_rt {
        tier_rt.Close(mut *w.env.code, mut *w.env.realm)
    }
    // Preserve unsettled incoming async call metadata for `04 17 step 6` rejection in `RunSpawnedAgentInner`,
    // and drop agent-local pending call/spawn maps (`04 17 step 7`).
    for ic in w.env.jobs.ActiveIncomingCalls() {
        if ic.active {
            _ = out_incoming.Push(ic) else {}
        }
    }
    w.env.jobs.ClearPendingCalls()
    w.env.jobs.ClearPendingSpawns()
    w.env.jobs.ClearAllIncomingCalls()
    if AgentTermObserved(mut w) {
        sess.terminated = true
    }

    // H9 / BR2 (d) `private-into-public` stress mode: inject a private reference write into a public cell with
    // backstop on so FlagIntegrity triggers cleanly on this agent without affecting the cluster.
    if (sup.checks.stress & halo.StressPrivateIntoPublic) != 0 && !w.HeapLost() {
        pub_c := w.env.s.public.AllocPublic(sup.cage_val, sup.tbl, sup.pool, mut *w.env.s.bt, mut *w.env.s.chunks, &*w.env.s.agent_cx, 32, trusted.InvalidShapeId, 0, true, none) else { u32(0) }
        if pub_c != 0 {
            priv_c := w.env.s.old.AllocOld(sup.cage_val, sup.tbl, sup.pool, mut *w.env.s.bt, mut *w.env.s.chunks, &*w.env.s.agent_cx, 32, trusted.InvalidShapeId, 0, none) else { u32(0) }
            if priv_c != 0 {
                _ = barrier.WriteBarrierValue(sup.cage_val, mut *w.env.s.bt, mut *w.env.s.bctx, mut *w.env.s.agent_cx, pub_c, 32, 16, word.EncodeObjectUnchecked(priv_c))
            }
        }
    }

    // 04 17 step 1b: flush PC2 buffer, sweep unmarked public large allocs if in PC6 sweep, hand off mixed blocks
    // and surviving public large allocs to cluster custody, then leave public collector membership (PC5).
    w.env.s.public.FlushBuffer(sup.cage_val, mut *w.env.s.bt)
    var pub_exit_s := sync.EngineSync.New()
    if sup.pub_gc.proto.Phase(mut pub_exit_s) == halo.PubPhaseSweeping {
        sw_exit := sup.pub_gc.proto.Cycle(mut pub_exit_s)
        if sw_exit != 0 && pub_large_swept_cycle != sw_exit {
            _ = w.env.s.public.SweepUnmarkedPublic(sup.cage_val, sup.tbl, mut *w.env.s.bt)
            pub_large_swept_cycle = sw_exit
        }
    }
    layouts_exit := halo.Layouts(shapes: sup.ss.Table(), types: w.env.types)
    _ = halo.HandOffMixedBlocksWithGC(sup.cage_val, mut *w.env.s.bt, &*w.env.s.old, mut w.env.cycle.pub_starts, some(sup.pub_pool), some(sup.pub_gc), layouts_exit, owner_id)
    sup.pub_gc.HandOffPublicLarge(mut *w.env.s.public)
    var pub_leave := sync.EngineSync.New()
    sup.pub_gc.SlotLeave(mut pub_leave, id.slot)
    _ = w.env.code.FreeImages(&cta)

    // 04 17 step 9 + A46: HV1 heap verification in checking mode (`StressVerifyHeap` or `verify_hv1`).
    var hv1_ok := true
    if w.HeapLost() && !w.env.s.chunks.OomTriggered() {
        hv1_ok = false
    } else if opts.verify_hv1 || (sup.checks.stress & halo.StressVerifyHeap) != 0 {
        hv1_ok = VerifySpawnedAgentHv1(&w, agent_a, sup.pub_pool)
    }

    reason := if w.HeapLost() {
        agents.ExitReason.Memory
    } else if sess.terminated {
        if slot.HardDeadlineFired() {
            agents.ExitReason.Deadline
        } else {
            agents.ExitReason.Terminated
        }
    } else {
        agents.ExitReason.Returned
    }
    return AgentBodyOutcome(
        reason: reason,
        hv1_ok: hv1_ok,
        tasks_run: u64(sess.job_seq),
        result_word: sess.result_word,
        boundaries_len: sess.boundaries.Items().Len(),
        carriers_seen: stdrt.Carriers(),
        yields_done: sess.yields,
    )
}

struct SpawnedAgentRunOut {
    emit_end: bool
    ex: agents.ExitRecord
    hv1_ok: bool
    result_word: u64
    boundaries_len: int
    carriers_seen: int
    yields_done: u64
}

AgentTermObserved(w: mut Inside): bool {
    if runtime.TermPending(&w.env) || w.env.pk.Has(agents.InterruptTermBit) {
        return true
    }
    if ag := trusted.LendAgent(mut *w.env.s.agent_cx, w.env.pk) {
        return ag.Tail().Terminated()
    }
    return false
}

// Runs the claimed block and agent session inside a dedicated scope so `blk.Free()` completes
// strictly BEFORE `slot.MarkReaped()` or `sup.exits.PublishFull(...)` executes (`A24`).
RunSpawnedAgentInner(
    io: Io,
    sup: &ClusterSupervisorShared,
    id: agents.AgentId,
    slot: &agents.AgentSlot,
    claim: trusted.SpawnClaim,
    req: SupervisorSpawnReq,
    ts_base: u64,
    svc_pipe: &runtime.SvcPipe,
    agent_scope: &Scope,
    blk_pipe: &agents.BlockingPipe,
): SpawnedAgentRunOut {
    SupervisorSpawnReq(req_id: _, opts, arg, body, eval_off, eval_len, use_eval, bridge_slot, eval_mode, snap_id) := req
    var blk := trusted.AgentBlock.New(claim)
    defer {
        _ = blk.Free()
    }

    var agent_a := Arena.New(sup.heap) else {
        _ = slot.TransitionToTerminating()
        agent_scope.Cancel()
        blk_pipe.RequestClose()
        slot.CloseUsers()
        if ib := sup.inboxes {
            ib.DrainOnTeardown(id.slot)
        }
        return SpawnedAgentRunOut(
            emit_end: false,
            ex: agents.ExitRecord(reason: agents.ExitReason.Memory, held_locks: false, tasks_run: 0, microtasks_run: 0, timers_fired: 0),
            hv1_ok: true,
            result_word: 0,
            boundaries_len: 0,
            carriers_seen: 0,
            yields_done: 0,
        )
    }
    defer agent_a.Free()

    // Emit `agent` spawn trace event (`04` / `18`).
    agents.EmitAgentTraceEvent(some(sup.trace_sink), id, agents.AgentTraceSpawn, sup.c_id)
    var views := blk.Split()

    // Arm optional per-agent soft/hard deadlines (`AgentSpawnOptions`, `04 16.3`, `O08`) and wake watchdog.
    if opts.hard_deadline_ns > 0 || opts.soft_deadline_ns > 0 {
        now := native.MonotonicNowNs()
        hard_at := if opts.hard_deadline_ns > 0 { now +% opts.hard_deadline_ns } else { u64(0) }
        soft_at := if opts.soft_deadline_ns > 0 { now +% opts.soft_deadline_ns } else { u64(0) }
        slot.SetDeadlines(hard_at, soft_at)
        sup.wd.Signal()
    }

    // Optional `Starting` gate (`A4`: terminate while `Starting`).
    if gid := opts.start_gate_id {
        if g := sup.reg_host.StartGateAt(gid) {
            // release; pairs with Acquire load in WaitStartGateEntered
            g.Store(StartGateEntered, atomic.Release)
            g.Wake(true)
            for {
                // acquire; pairs with Release store in ReleaseStartGate
                if g.Load(atomic.Acquire) >= StartGateReleased {
                    break
                }
                g.Wait(io, StartGateEntered) else {
                    break
                }
            }
        }
    }

    var sy := sync.EngineSync.New()
    if views.Pending() {
        taken := views.Take(mut sy)
        if (taken & agents.InterruptTermBit) != 0 {
            _ = slot.TransitionToTerminating()
            agent_scope.Cancel()
            blk_pipe.RequestClose()
            slot.CloseUsers()
            if ib := sup.inboxes {
                ib.DrainOnTeardown(id.slot)
            }
            return SpawnedAgentRunOut(
                emit_end: true,
                ex: agents.ExitRecord(reason: agents.ExitReason.Terminated, held_locks: false, tasks_run: 0, microtasks_run: 0, timers_fired: 0),
                hv1_ok: true,
                result_word: 0,
                boundaries_len: 0,
                carriers_seen: 0,
                yields_done: 0,
            )
        }
        _ = views.Defer(mut sy, taken)
    }

    var bucket_list := agents.AgentBucketList.New(&agent_a)
    var park_bucket_list := agents.AgentBucketList.New(&agent_a)
    var pending_in := List[runtime.IncomingCallMeta].New(&agent_a)
    var held_mutexes := List[u32].New(&agent_a)
    var eval_buf := List[u8].New(&agent_a)
    if eval_len > 0 {
        sup.mb.CopyEval(eval_off, eval_len, mut eval_buf) else {}
    }
    eval_str := if eval_buf.Len() > 0 { str.From(eval_buf.Items()) else { "" } } else { "" }
    outcome := RunSpawnedAgentBody(
        io,
        sup,
        id,
        slot,
        mut views,
        mut bucket_list,
        ts_base,
        &agent_a,
        opts,
        arg,
        body,
        eval_str,
        use_eval,
        bridge_slot,
        eval_mode,
        snap_id,
        svc_pipe,
        blk_pipe,
        mut pending_in,
        mut held_mutexes,
        mut park_bucket_list,
    )

    // 04 17 step 1: transition live state to Terminating.
    _ = slot.TransitionToTerminating()
    // 04 17 step 2: cancel the agent's Mk scope immediately; step 12 waits for cancelled children (e.g. runtime.Blocking).
    agent_scope.Cancel()
    blk_pipe.RequestClose()
    // 04 17 step 3: close users count before removing waiter-table entries (`A24`).
    slot.CloseUsers()
    // 04 17 steps 6 & 7: answer all queued and active pending incoming calls with `AgentTerminatedError`.
    if ib := sup.inboxes {
        ib.DrainOnTeardownWithCalls(some(sup.reg), id)
    }
    var term_pay: [1]u8 = [agents.CallReplyTerminated]
    for ic in pending_in.Items() {
        SendReplyToCaller(sup, id, agents.NewAgentId(ic.caller_cluster, ic.caller_slot, ic.caller_sig), ic.call_id, &term_pay)
    }
    // 04 17 step 4: remove every entry this agent has in `WaiterTable` and `ParkingTable` (`L3-46`, `A41`, `L6-12`).
    _ = sup.waiters.RemoveAgentEntries(id.signifier, mut bucket_list)
    _ = sup.parking.RemoveAgentEntries(id.signifier, mut park_bucket_list)
    // 04 17 step 5: release every held `Atomics.Mutex` to its next waiter.
    released_locks := agents.ReleaseHeldMutexesOnTeardown(
        sup.parking,
        sup.cage_val,
        sup.reg,
        id.slot,
        sup.mutex_policy,
        native.MonotonicNowNs(),
        held_mutexes.Items(),
    )
    ex := agents.ExitRecord(
        reason: outcome.reason,
        held_locks: released_locks,
        tasks_run: outcome.tasks_run,
        microtasks_run: 0,
        timers_fired: 0,
    )
    return SpawnedAgentRunOut(
        emit_end: true,
        ex: ex,
        hv1_ok: outcome.hv1_ok,
        result_word: outcome.result_word,
        boundaries_len: outcome.boundaries_len,
        carriers_seen: outcome.carriers_seen,
        yields_done: outcome.yields_done,
    )
}

HasClusterBlockingHostFn(sup: &ClusterSupervisorShared): bool {
    n := sup.host_fns.Len()
    var i: u32 = 0
    for i < n {
        if hb := sup.host_fns.Get(i) {
            if w := hb.blocking_work {
                _ = w
                return true
            }
        }
        i = i +% 1
    }
    return false
}

SignalBridgePipeClose(sup: &ClusterSupervisorShared, req: &SupervisorSpawnReq) {
    if req.eval_mode == SpawnModeEvalFull || req.eval_mode == SpawnModeBridge {
        if bp := sup.reg_host.BridgePipeAt(sup.c_id, req.bridge_slot) {
            bp.SignalClose()
        }
    }
}

// Runs one spawned agent inside `agents_scope` (child of `Engine.RootScope()`),
// matching `Cluster.Enter` initialization and running `04-agents.md 17` teardown (`A4`, `A41`, `A46`).
RunSpawnedAgent(io: Io, sup: &ClusterSupervisorShared, claim: trusted.SpawnClaim, req: SupervisorSpawnReq, ts_base: u64) {
    id := sup.reg.IdOf(&claim)
    slot := sup.reg.Slot(id.slot) else {
        _ = claim.Abandon()
        // Signal BridgePipe strictly BEFORE PublishFull so the caller waking from Agent.Wait never races on the slot.
        SignalBridgePipeClose(sup, &req)
        sup.exits.PublishFull(
            id.signifier,
            agents.ExitRecord(reason: agents.ExitReason.Memory, held_locks: false, tasks_run: 0, microtasks_run: 0, timers_fired: 0),
            true,
            0,
            0,
            0,
            0,
        )
        return
    }
    var svc_pipe := runtime.SvcPipe.NewWithWaker(sup.heap, slot.ParkWaker()) else {
        _ = claim.Abandon()
        _ = slot.TransitionToTerminating()
        slot.CloseUsers()
        if ib := sup.inboxes {
            ib.DrainOnTeardown(id.slot)
        }
        SignalBridgePipeClose(sup, &req)
        _ = slot.MarkDead()
        sup.exits.PublishFull(
            id.signifier,
            agents.ExitRecord(reason: agents.ExitReason.Memory, held_locks: false, tasks_run: 0, microtasks_run: 0, timers_fired: 0),
            true,
            0,
            0,
            0,
            0,
        )
        _ = slot.MarkReaped()
        sup.reg_host.NotifyReaped()
        return
    }
    defer svc_pipe.Close()
    var blk_pipe := agents.BlockingPipe.New(sup.heap) else {
        _ = claim.Abandon()
        _ = slot.TransitionToTerminating()
        slot.CloseUsers()
        if ib := sup.inboxes {
            ib.DrainOnTeardown(id.slot)
        }
        SignalBridgePipeClose(sup, &req)
        _ = slot.MarkDead()
        sup.exits.PublishFull(
            id.signifier,
            agents.ExitRecord(reason: agents.ExitReason.Memory, held_locks: false, tasks_run: 0, microtasks_run: 0, timers_fired: 0),
            true,
            0,
            0,
            0,
            0,
        )
        _ = slot.MarkReaped()
        sup.reg_host.NotifyReaped()
        return
    }
    defer blk_pipe.Close()
    scope agent_scope := io.ScopeWith(Limits(tasks: 64, stack: StackSize.Default)) {
        if HasClusterBlockingHostFn(sup) {
            agent_scope.go RunBlockingDispatcher(io, slot, &svc_pipe, &blk_pipe)
        }
        out := RunSpawnedAgentInner(io, sup, id, slot, claim, req, ts_base, &svc_pipe, &agent_scope, &blk_pipe)
        // Signal BridgePipe strictly BEFORE PublishFull so once Agent.Wait returns and caller releases/reuses the
        // bridge slot, this worker never touches the BridgePipe again.
        SignalBridgePipeClose(sup, &req)
        // 04 17 step 11: after `blk.Free()` finished draining users & clearing `gate.block`, emit trace end, mark Dead, publish exit.
        if out.emit_end {
            agents.EmitAgentTraceEvent(some(sup.trace_sink), id, agents.AgentTraceEnd, agents.ExitReasonCode(out.ex.reason))
        }
        _ = slot.MarkDead()
        sup.exits.PublishFull(
            id.signifier,
            out.ex,
            out.hv1_ok,
            out.result_word,
            out.boundaries_len,
            out.carriers_seen,
            out.yields_done,
        )
    }
    // 04 17 step 12: `agent_scope` exited after waiting cleanly for any active `runtime.Blocking` child; mark Reaped.
    blk_pipe.RequestClose()
    _ = slot.MarkReaped()
    sup.reg_host.NotifyReaped()
}

SeedOrDefaultU64(seed: ?u64, fallback: hash.Secret): hash.Secret {
    if s := seed {
        return hash.Secret(k0: s ^ 0x9E37_79B9_7F4A_7C15, k1: s ^ 0xBF58_476D_1CE4_E5B9)
    }
    return fallback
}
