import oct_base.hash
import oct_exec.agents
import oct_exec.builtins.collections
import oct_exec.builtins.install
import oct_exec.builtins.json
import oct_exec.builtins.proxy
import oct_exec.ray
import oct_exec.runtime
import oct_heap.barrier
import oct_heap.cage
import oct_heap.cx
import oct_heap.data
import oct_heap.halo
import oct_heap.stack
import oct_heap.trusted
import oct_heap.verify
import oct_heap.word
import oct_object.bigint
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.exotic
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_object.symbol
import oct_platform.cpu
import oct_platform.vm
import std.atomic
import stdrt = std.runtime

// Entering a cluster's one agent at L1 (06 section 2;): the agent's heap over the cluster's cage and
// trusted space, the cluster's shape space on its trusted allocator, the instance-type table with every L1 row, the
// verifier hooks composed over the object-side checks, and realm 1. Mirrors `string.RunOnHeap` and the runtime
// tests' environment, which are its test-only forms.

// Instance types (O9, O10): the cell rows, then each owning module's rows (L1-20, L1-22, L1-27; objects-closures Q1).
NewInstanceTypes(): vm.Error!trusted.InstanceTypeTable {
    var types := try trusted.InstanceTypeTable.NewDefault()
    onerr types.Release()
    try cell.PopulateInstanceTypeTable(mut types)
    try closure.RegisterClosureTypes(mut types)
    try exotic.RegisterExoticTypes(mut types)
    try string.RegisterTypes(mut types)
    try elements.RegisterStoreTypes(mut types)
    try bigint.RegisterTypes(mut types)
    return types
}

// VerifyHooks.check_object over a `trusted.VerifyContext` word: each object-side structure check in
// turn, the first failure's code winning. Each passes a cell that is not its structure.
// OCT: T9 to T14's string check needs the cluster secret in VerifyContext (heap-access ruling 3); it joins then.
CheckObject(ctx: uint, idx: u32): u32 {
    return CheckObjectMode(ctx, idx, true)
}

// After final marking, only the object's own storage remains meaningful for an unswept dead cell (HV1).
CheckDeadObject(ctx: uint, idx: u32): u32 {
    return CheckObjectMode(ctx, idx, false)
}

CheckObjectMode(ctx: uint, idx: u32, follow: bool): u32 {
    check_elements := if follow { elements.CheckElementsCell } else { elements.CheckDeadElementsCell }
    code := trusted.VerifyCheckCell(ctx, idx, check_elements)
    if code != cx.CheckPassed {
        return code
    }
    check_env := if follow { closure.CheckDynEnv } else { closure.CheckDeadDynEnv }
    code2 := trusted.VerifyCheckCell(ctx, idx, check_env)
    if code2 != cx.CheckPassed {
        return code2
    }
    // BG1 and BG2 (01 section 9): no leading zero limb, no negative zero, the limb count within the limit.
    return trusted.VerifyCheckCell(ctx, idx, bigint.CheckBigIntCell)
}

// VerifyHooks.shape_checksum over a `trusted.VerifyContext` word: S1's recomputation through its shape table.
ShapeChecksum(ctx: uint, shape_id: u32): u64 {
    return shape.ShapeChecksumHook(trusted.VerifyContextShapes(ctx), shape_id)
}

/// The verifier hooks a cluster's HV1-lite runs with: context `ctx` is a live `trusted.VerifyContext`'s word.
export ClusterVerifyHooks(ctx: uint): cx.VerifyHooks {
    return cx.VerifyHooks(ctx: ctx, shape_checksum: some(ShapeChecksum), check_object: some(CheckObject), check_shape: none)
}

/// Enters the cluster's agent (06 section 2's inside face): builds its heap, shape space, instance types, verifier
/// hooks and realm over the cluster's cage and trusted space, runs `body` with them and `ctx`, then frees every
/// image the agent's scripts made and releases the rest. `seed` fixes the cluster secret (`--seed`, 18 1.2). The
/// census of the cluster's trusted allocator, less what the shape space keeps on purpose (AL8), is returned: no
/// leak is 0 blocks.
export Cluster.Enter[C](mut self, e: &Engine, a: &Arena, seed: ?u64, ctx: mut C, body: InsideBody[C]): EnterError!trusted.LeakCensus {
    return try self.EnterWith(e, a, seed, none, ctx, body)
}

Cluster.EnterWith[C](mut self, e: &Engine, a: &Arena, seed: ?u64, ext_req: ?&atomic.Atomic[u32], ctx: mut C, body: InsideBody[C]): EnterError!trusted.LeakCensus {
    // The agent's block (CT1): its Cx after the poke record, reached through the block's views. Unpublished:
    // the cluster's one agent at L1 has no registry slot another task could poke it through (06 section 2).
    var blk := try trusted.AgentBlock.NewUnpublished()
    defer {
        _ = blk.Free()
    }
    return try self.EnterWithBlock(e, a, SecretOf(seed), ext_req, mut blk, ctx, body)
}

/// Enters an agent bound to `slot` at `slot_gen` so watchdog deadlines and interrupts can poke its gate (L3-51).
export Cluster.EnterWithSlot[C](
    mut self,
    e: &Engine,
    a: &Arena,
    seed: ?u64,
    slot: &agents.AgentSlot,
    slot_gen: u64,
    ext_req: ?&atomic.Atomic[u32],
    ctx: mut C,
    body: InsideBody[C],
): EnterError!trusted.LeakCensus {
    claim := slot.AcquireForSpawn(0, slot_gen, true, false) else {
        fail vm.Unsupported
    }
    var blk := trusted.AgentBlock.New(claim)
    defer {
        _ = blk.Free()
        _ = slot.TransitionToTerminating()
        _ = slot.MarkDead()
        _ = slot.MarkReaped()
        _ = slot.ReclaimFree()
    }
    return try self.EnterWithBlock(e, a, SecretOf(seed), ext_req, mut blk, ctx, body)
}

struct EnterClusterCfg {
    c_id: u32
    backstop: bool
    shared_memory: bool
    experimental_structs: bool
    proposals: u32
    mutex_policy: MutexPolicy
    atomics_hooks: cx.AtomicsHooks
    hooks_block: trusted.HooksBlock
    agents_module: bool
    frame_loop: ray.FrameLoop
    use_env_ray: bool
    lockdown: bool
    tier_mode: TierMode
    features: cpu.FeatureSet
    spectre_index_mask: bool
    jsx: OwnedJsxOptions
    velox_schema_lowering: bool
    nursery_blocks: u32
    regex_limit: u64
    freeze_intrinsics: bool
    replay_hooks: ?ClusterReplayHooks
}

Cluster.EnterWithBlock[C](
    mut self,
    e: &Engine,
    a: &Arena,
    secret: hash.Secret,
    ext_req: ?&atomic.Atomic[u32],
    blk: mut trusted.AgentBlock,
    ctx: mut C,
    body: InsideBody[C],
): EnterError!trusted.LeakCensus {
    return try self.EnterWithBlockAndHooks(e, a, secret, ext_req, NoEnterHooks, blk, ctx, body)
}

Cluster.EnterWithBlockAndHooks[C](
    mut self,
    e: &Engine,
    a: &Arena,
    secret: hash.Secret,
    ext_req: ?&atomic.Atomic[u32],
    hooks: EnterHooks,
    blk: mut trusted.AgentBlock,
    ctx: mut C,
    body: InsideBody[C],
): EnterError!trusted.LeakCensus {
    return try self.EnterWithBlockAndReplay(e, a, secret, ext_req, hooks, none, blk, ctx, body)
}

Cluster.EnterWithBlockAndReplay[C](
    mut self,
    e: &Engine,
    a: &Arena,
    secret: hash.Secret,
    ext_req: ?&atomic.Atomic[u32],
    hooks: EnterHooks,
    replay: ?runtime.ReplayHooks,
    blk: mut trusted.AgentBlock,
    ctx: mut C,
    body: InsideBody[C],
): EnterError!trusted.LeakCensus {
    cfg := EnterClusterCfg(
        c_id: self.c_id,
        backstop: self.backstop,
        shared_memory: self.shared_memory,
        experimental_structs: self.experimental_structs,
        proposals: self.proposals,
        mutex_policy: self.mutex_policy,
        atomics_hooks: self.atomics_hooks,
        hooks_block: self.hooks_block,
        agents_module: self.agents_module,
        frame_loop: self.frame_loop,
        use_env_ray: self.use_env_ray,
        lockdown: self.lockdown,
        tier_mode: self.tier_mode,
        features: self.features,
        spectre_index_mask: self.spectre_index_mask,
        jsx: self.jsx,
        velox_schema_lowering: self.velox_schema_lowering,
        nursery_blocks: self.nursery_blocks,
        regex_limit: self.regex_limit,
        freeze_intrinsics: self.freeze_intrinsics,
        replay_hooks: self.replay_hooks,
    )
    if c := &self.cage_val.inner {
        if ts := mut self.trusted_space {
            return try EnterWithSpace(c, ts, &*e.reservations, mut self.code_table, &self.verify_cap, &self.gc_requests, &self.host_fns, cfg, e, a, secret, ext_req, hooks, replay, blk, ctx, body)
        }
    }
    var local_tbl := vm.ReservationTable.New(a)
    defer local_tbl.Close()
    var local_c := try cage.Cage.Reserve(mut local_tbl, self.c_id, self.c_preset, self.image_region_size)
    defer local_c.Release(mut local_tbl)
    var local_ts := try trusted.TrustedSpace.New(a, mut local_tbl, self.c_id, self.trusted_space_size)
    defer {
        _ = local_ts.Teardown(mut local_tbl)
    }
    return try EnterWithSpace(&local_c, mut local_ts, &local_tbl, mut self.code_table, &self.verify_cap, &self.gc_requests, &self.host_fns, cfg, e, a, secret, ext_req, hooks, replay, blk, ctx, body)
}

EnterWithSpace[C](
    c: &cage.Cage,
    ts: mut trusted.TrustedSpace,
    tbl: &vm.ReservationTable,
    code_table: mut trusted.CodeTable,
    verify_cap: &trusted.VerifyCap,
    gc_requests: &atomic.Atomic[u32],
    host_fns: &HostFnTable,
    cfg: EnterClusterCfg,
    e: &Engine,
    a: &Arena,
    secret: hash.Secret,
    ext_req: ?&atomic.Atomic[u32],
    hooks: EnterHooks,
    replay: ?runtime.ReplayHooks,
    blk: mut trusted.AgentBlock,
    ctx: mut C,
    body: InsideBody[C],
): EnterError!trusted.LeakCensus {
    ts_base := ts.Base()
    var pool := trusted.TrustedPool.New(ts, tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.NewDefault()
    bt.SetObjUsableSize(c.ObjUsableSize())
    defer bt.Release(&pool)
    var chunks := halo.ChunkPool.New(a, c)
    defer chunks.Close()
    var large := halo.LargeAllocator.New(a, InsideAgent, 3)
    defer large.Close()
    large.SetBackstop(cfg.backstop)
    var public := halo.PublicBlockAllocator.New(a, 3)
    defer public.Close()
    public.SetBackstop(cfg.backstop)
    var views := blk.Split()
    pk := views.AgentPoke()
    agent_cx := views.CxMut()
    // No nursery block is open: the first allocation's slow path takes one through the agent's nursery.
    agent_cx.cage_base = c.ObjBase()
    agent_cx.agent_id = InsideAgent
    // (7): the run's stress word, from the checks slot's record that only the checking roots fill.
    agent_cx.stress = e.Options().checks.stress
    // The agent's one nursery (NU1), which both heap views hold (StrHeap, ObjectHeap); its blocks go back to the pool
    // at the agent's end.
    var nursery := halo.Nursery.New(a, InsideAgent)
    defer {
        _ = nursery.Release(c, tbl, mut bt, mut chunks, mut *agent_cx, none)
    }
    var talloc := trusted.AgentTrustedAlloc.New(&pool, AgentTrustedBytes)
    defer {
        _ = talloc.Release()
    }
    var state := try halo.AgentObjectState.New(&talloc, ts_base, secret.k0, 0, mut *agent_cx)
    defer state.Release(mut *agent_cx)
    var bctx := try barrier.BarrierContext.New(a, &pool, mut *agent_cx)
    defer bctx.Release()
    bctx.SetBackstop(cfg.backstop)
    var atoms := try string.AtomTable.New(&pool)
    defer atoms.Release(&pool)
    var types := try NewInstanceTypes()
    defer types.Release()
    var sums := try verify.ShapeChecksums.New(ShapesMax, ShapesInit)
    defer sums.Release()
    var vs := try stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes)
    defer vs.Release()
    vs.Own(cfg.c_id, InsideAgent)
    // The views pair the Cx and the token by construction, so the start is refused only for a forged pair.
    if !runtime.StartAgentLimits(mut *agent_cx, pk, &vs) {
        fail vm.Unsupported
    }
    var cta := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    onerr {
        _ = cta.Release()
    }
    var ss := try shape.ShapeSpace.New(&pool, &cta, ShapesMax, ShapesInit, cx.NoChecksHooks)
    onerr {
        _ = ss.Release()
    }
    var agent := try shape.AgentShapes.New(&talloc, &state, InsideAgent)
    defer agent.Release()
    // The agent's one old allocator and its one old-space cycle (OS2; H5's Q1): every old placement of the agent goes
    // through `old`, and its private large cells through `large`; released after the cycle, in reverse order.
    var old := halo.OldAllocator.New(a, InsideAgent, 1)
    defer old.Close()
    var pinned_syms := halo.PinnedSymbolAllocator.New(a, InsideAgent, old.SweepEpoch())
    defer {
        pinned_syms.ReleasePrivate(c, tbl, mut bt, mut chunks, none)
        pinned_syms.Close()
    }
    var sym_reg := try symbol.SymbolRegistry.New(&pool)
    defer sym_reg.Release(&pool)
    var root_scope := stdrt.RootScope.New()
    defer root_scope.Free()
    host_clock := HostClock.New(a, e.Io())
    var cycle := try halo.OldCycle.New(a, &pool, InsideAgent, old.SweepEpoch(), trusted.DefaultMarkWorklistEntries)
    defer cycle.Release()
    if req := ext_req {
        cycle.AttachExternalRequests(req)
    } else {
        cycle.AttachExternalRequests(gc_requests)
    }
    var cluster_stores := try data.Stores.NewClusterFromUsable(c.DataUsableSize(), 4096)
    defer {
        _ = cluster_stores.ReleaseAll(c, tbl)
        cluster_stores.Close()
    }
    var r1 := (try realm.Realm.New(a, &ss, none, FirstRealm, 0, InsideAgent, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), secret)).WithSharedStores(&cluster_stores)
    defer {
        r1.DetachSharedStores()
        _ = cluster_stores.SweepAllAgentNonShared(c, tbl, InsideAgent)
        _ = cluster_stores.AgentEnded(InsideAgent) else {}
        r1.Release()
    }
    r1.SetSharedMemory(cfg.shared_memory)
    r1.SetExperimentalStructs(cfg.experimental_structs)
    r1.SetProposalsMask(RealmProposalsMask(cfg.proposals))
    var entered_ah := cfg.atomics_hooks
    entered_ah.mutex_policy = MutexPolicyCode(cfg.mutex_policy)
    r1.SetAtomicsHooks(entered_ah)
    r1.SetPublishHooks(cfg.hooks_block.publish)
    if pr := hooks.promise_rejection {
        r1.SetPromiseRejectionHooks(pr)
    }
    runtime.EnterRealm(mut *agent_cx, &r1)
    var s := string.StrHeap(
        c: c,
        tbl: tbl,
        pool: &pool,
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
    var names := try runtime.InternNames(mut s, &atoms)
    var hash_gen := cell.AgentHashGen.New(&state, InsideAgent, secret)
    wk := try symbol.NewWellKnownSymbols(mut s, &atoms, &hash_gen)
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
    // The cluster's native functions, one consecutive table: the builtins' (install.Natives), then the
    // host's (host.mk), whose indexes HostNative offsets.
    // OCT: registered at the agent's entry, which is once per cluster at L1 (integrate-shell Q3).
    var fns := List[runtime.NativeFn].New(a)
    for f in install.Natives {
        try fns.Push(WrapNative(f))
    }
    for f in HostNatives {
        try fns.Push(f)
    }
    hfn_n := host_fns.Len()
    var hi: u32 = 0
    for hi < hfn_n {
        if hb := host_fns.Get(hi) {
            try fns.Push(hb.slow)
        }
        hi = hi +% 1
    }
    natives := try runtime.RegisterNatives(mut *code_table, fns.Items())
    // Realm 1's intrinsics and global properties from the builtin table (13 1.1, BI1; L1-111).
    var ih := InstallHeap(s: mut s, ss: &ss, atoms: &atoms, names: &names, well_known: &wk, natives: natives, types: &types, subspace: r1.Subspace())
    try install.Install(mut ih, &ss, &types, mut r1)
    var out := List[u8].New(a)
    var ext_alloc_backing := trusted.AgentTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ext_alloc_backing.Release()
    }
    ext_alloc := ext_alloc_backing.AsAlloc()
    var regex_cache := runtime.NewRegexProgramCache(a, &ext_alloc)
    defer regex_cache.Close()
    var jobs := runtime.JobQueue.NewWithRegexCache(a, mut regex_cache)
    jobs.SetDefaultBufferHost(hooks.buffer_host)
    jobs.SetCanBlock(true)
    jobs.SetAgentsModule(cfg.agents_module)
    jobs.SetExperimentalStructs(cfg.experimental_structs)
    jobs.SetProposals(cfg.proposals)
    jobs.SetJsxOptions(cfg.jsx.ToJsxOptions())
    jobs.SetVeloxSchemaLowering(cfg.velox_schema_lowering)
    jobs.SetRegexStepLimit(cfg.regex_limit)
    jobs.SetNativeBase(HostNativeBase())
    RegisterHostJobMeta(mut jobs, natives, host_fns)
    jobs.SetOctAgentsBuilder(some(agents.BuildOctAgentsNamespace))
    var trem := halo.TrustedRemembered.New(a)
    defer trem.Close()
    code := runtime.ScriptCode(cap: verify_cap, store: &cta)
    var w := Inside(
        env: runtime.Env(
            s: mut s,
            pk: pk,
            cycle: mut cycle,
            ss: &ss,
            agent: some(&agent),
            atoms: &atoms,
            realm: mut r1,
            names: names,
            call: runtime.Call,
            vs: mut vs,
            code: mut *code_table,
            ray: some(runtime.RayEntry(step: ray.Step, frame: cfg.frame_loop, run_env: if cfg.use_env_ray { some(ray.RunInEnv) } else { none })),
            tier: none,
            first_glint_budget: none,
            natives: natives,
            out: mut out,
            script: some(runtime.HostScript(code: code, a: a)),
            scratch: a,
            jobs: mut jobs,
            trusted_rem: mut trem,
            types: &types,
            after_collect: AfterCollectCheck(e.Options().checks.stress),
            proxy: some(proxy.BuildProxyHooks()),
            clock: some(BuildClockHooks(&host_clock)),
            symbol_reg: some(&sym_reg),
            hash_gen: some(&hash_gen),
            pinned_syms: some(mut pinned_syms),
            random_state: runtime.RandomState.Seed(secret, InsideAgent, u64(FirstRealm)),
            global_object: word.Undefined,
            root_scope: some(&root_scope),
            interrupt_hooks: cfg.hooks_block.interrupt,
            host_event_loop: hooks.event_loop,
            module_hooks: hooks.module_hooks,
        ),
        code: code,
        a: a,
        hv: VerifyView(c: c, types: &types, sums: &sums),
        classes: NativeClassRegistry.New(a),
        ext_buffers: ExternalBufferTable.NewWithHostAndAlloc(a, hooks.buffer_host, &ext_alloc, &ext_alloc_backing),
        replay_hooks: replay,
        cluster_replay_hooks: cfg.replay_hooks,
    )
    onerr w.Close()
    try InstallHost(mut w.env)
    try InstallClusterHostBindings(mut w.env, host_fns)
    w.env.jobs.cleanup_fr = some(collections.CleanupFinalizationRegistryJob)
    w.env.jobs.json_parse_utf8 = some(json.ParseJsonUtf8)
    eff_nursery := if cfg.nursery_blocks > 0 { cfg.nursery_blocks } else { e.Options().nursery_blocks }
    AttachNursery(mut w.env, eff_nursery)
    if cfg.freeze_intrinsics {
        _ = w.FreezeIntrinsics()
    }
    RunWithLiveTier(mut w, pk, cfg.lockdown, cfg.tier_mode, cfg.features, cfg.c_id, secret.k0, cfg.spectre_index_mask, some(&e.reg_host.jit_code), ctx, body)
    w.Close()
    _ = code_table.FreeImages(&cta)
    kept := ss.Release()
    return cta.Release().Excluding(kept)
}
