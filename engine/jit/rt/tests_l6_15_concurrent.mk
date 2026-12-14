// Why: Simultaneous agents allocate and publish code while sharing cluster metadata.
// What: Check eight Helios overlays, code reclamation and realm index growth.
// How: Drive dedicated workers through a barrier and verify every result after joining.

import glint
import helios
import oct_base.hash
import oct_exec.runtime
import oct_front.lumen
import oct_heap.barrier
import oct_heap.cage
import oct_heap.cx
import oct_heap.halo
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.protector
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_platform.cpu
import oct_platform.vm
import std.atomic
import std.raw
import std.sync
import stdrt = std.runtime

struct L615S12Shared {
    c: &cage.Cage
    tbl_addr: uint
    pool: &trusted.TrustedPool
    bt_addr: uint
    chunks_addr: uint
    pub_addr: uint
    ss: &shape.ShapeSpace
    atoms: &string.AtomTable
    types: &trusted.InstanceTypeTable
    code_addr: uint
    code_tbl: &vm.TrustedTable[trusted.CodeTableEntry]
    shape_tbl: &vm.TrustedTable[L615ShapeSlot]
    ts_base: u64
    hooks: runtime.TierHooks
    tramp_fn: u32
    fn_indices: [8]u32
    shape_ids: [8]u32
    barrier: &sync.Barrier
    ok_count: &atomic.Atomic[u32]
    secret: hash.Secret
}

L615S12Worker(io: Io, heap: &Heap, shared_cfg: &L615S12Shared, worker_idx: int) {
    var a := Arena.New(heap) else { return }
    defer a.Free()
    agent_id := Trunc[u32](worker_idx + 1)
    fn_idx := shared_cfg.fn_indices[worker_idx]
    own_shape := shared_cfg.shape_ids[worker_idx]

    var blk := trusted.AgentBlock.NewUnpublished() else { return }
    defer { _ = blk.Free() }
    var views := blk.Split()
    pk := views.AgentPoke()
    agent_cx := views.CxMut()
    agent_cx.cage_base = shared_cfg.c.ObjBase()
    agent_cx.agent_id = agent_id
    agent_cx.js_depth_limit = 64
    agent_cx.code_table = Trunc[uint](shared_cfg.code_tbl.EntryAddr(0))
    agent_cx.shape_table = if (worker_idx % 2) == 0 { uint(0) } else { Trunc[uint](shared_cfg.shape_tbl.EntryAddr(0)) }

    var budgets := trusted.TierBudgetTable.New(pk, 64, 16) else { return }
    defer budgets.Release()
    if !budgets.Install(mut *agent_cx) {
        return
    }
    defer { _ = budgets.Uninstall(mut *agent_cx) }

    var talloc := trusted.AgentTrustedAlloc.New(shared_cfg.pool, 262_144)
    defer { _ = talloc.Release() }
    var state := halo.AgentObjectState.New(&talloc, shared_cfg.ts_base, Trunc[u64](agent_id), 0, mut *agent_cx) else { return }
    defer state.Release(mut *agent_cx)
    var bctx := barrier.BarrierContext.New(&a, shared_cfg.pool, mut *agent_cx) else { return }
    defer bctx.Release()

    var old := halo.OldAllocator.New(&a, agent_id, 1)
    defer old.Close()
    var large := halo.LargeAllocator.New(&a, agent_id, 3)
    defer large.Close()

    var vs := stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes) else { return }
    defer vs.Release()
    if !runtime.StartAgentLimits(mut *agent_cx, pk, &vs) {
        return
    }

    var cycle := halo.OldCycle.New(&a, shared_cfg.pool, 1, old.SweepEpoch(), 1024) else { return }
    defer cycle.Release()
    var r := realm.Realm.New(&a, shared_cfg.ss, none, agent_id, 0, agent_id, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), shared_cfg.secret) else { return }
    defer r.Release()
    runtime.EnterRealm(mut *agent_cx, &r)
    defer { agent_cx.realm = 0 }

    unsafe "invariant: shared_cfg holds addresses of cluster reservation/block/chunk/public/code tables pinned for the entire Joined scope of S12 workers; established by: L6-15 S12 test fixture" {
        tbl := &*raw.FromAddr[vm.ReservationTable](shared_cfg.tbl_addr)
        bt := mut *raw.FromAddr[trusted.BlockTable](shared_cfg.bt_addr)
        pub := mut *raw.FromAddr[halo.PublicBlockAllocator](shared_cfg.pub_addr)
        code := mut *raw.FromAddr[trusted.CodeTable](shared_cfg.code_addr)

        var w_chunks := halo.ChunkPool.NewRange(&a, shared_cfg.c, shared_cfg.c.FirstHeapChunk() +% Trunc[u32]((worker_idx + 1) * 2), shared_cfg.c.FirstHeapChunk() +% Trunc[u32]((worker_idx + 2) * 2))
        defer w_chunks.Close()
        var env_scratch := a.Sub() else { return }
        defer env_scratch.Free()
        fns: [0]runtime.NativeFn = []
        natives := runtime.RegisterNatives(code, &fns) else { return }
        var nursery := halo.Nursery.New(&a, agent_id)
        var s := string.StrHeap(
            c: shared_cfg.c, tbl: tbl, pool: shared_cfg.pool, bt: mut *bt, chunks: mut w_chunks, agent_cx: mut *agent_cx,
            nursery: mut nursery, old: mut old, large: mut large, public: pub,
            bctx: mut bctx, state: &state, secret: shared_cfg.secret,
        )
        defer { _ = nursery.Release(shared_cfg.c, tbl, mut *raw.FromAddr[trusted.BlockTable](shared_cfg.bt_addr), mut w_chunks, mut *agent_cx, none) }
        names := runtime.InternNames(mut s, shared_cfg.atoms) else { return }
        var out := List[u8].New(&a)
        var embed_buf := List[u8].New(&a)
        var jobs := runtime.JobQueue.New(&a)
        var rem := halo.TrustedRemembered.New(&a)
        defer rem.Close()
        var env := runtime.Env(
            s: mut s, pk: pk, cycle: mut cycle, ss: shared_cfg.ss, agent: none, atoms: shared_cfg.atoms,
            realm: mut r, names: names, call: runtime.Call, vs: mut vs, code: code,
            ray: some(runtime.RayEntry(step: L615TestRayStep, frame: L615TestRayFrame, run_env: none)),
            tier: some(shared_cfg.hooks), first_glint_budget: none, natives: natives, out: mut out, embed_buf: mut embed_buf, script: none,
            scratch: &env_scratch, jobs: mut jobs, trusted_rem: mut rem, types: shared_cfg.types, after_collect: none, proxy: none,
            clock: none, symbol_reg: none, hash_gen: none, pinned_syms: none,
            random_state: runtime.RandomState.Default(), global_object: word.Undefined, root_scope: none,
            interrupt_hooks: trusted.NoInterruptHooks, host_event_loop: none, module_hooks: none,
        )

        _ = shared_cfg.barrier.Wait(io) else { return }
        if !LiveTierRegisterAgent(mut env) {
            return
        }
        tramp_cl := L615MakeClosure(&a, mut *env.s, shared_cfg.ss, &env.names, env.realm.Subspace(), shared_cfg.tramp_fn) else { return }
        target_cl := L615MakeClosure(&a, mut *env.s, shared_cfg.ss, &env.names, env.realm.Subspace(), fn_idx) else { return }
        obj := L615MakeOrdinary(mut *env.s, shared_cfg.ss, own_shape) else { return }

        // Tier up this agent's class-heavy function to Helios O1 purely via its own overlay.
        _ = LiveTierUpAgentHeliosGraph(mut env, fn_idx, helios.PipelineMode.O1, L615S12BuilderFor(worker_idx), 0) else { return }
        if AgentOverlayRead(&*env.s.agent_cx, env.pk, fn_idx) == 0 {
            return
        }
        expected_ret := word.BoxInt32(42 + Trunc[i32](fn_idx))
        var all_ok := true
        for _ in 0..8 {
            got := runtime.Call(mut env, tramp_cl, word.Undefined, &[target_cl, obj])
            if got != expected_ret {
                all_ok = false
                break
            }
        }
        // Cluster ledger for this function must remain empty; code entry stays Ray.
        fn_entry := env.code.GetFunction(fn_idx) else { return }
        if LiveTierLedgerWord(&env, fn_idx, 0) != 0 ||
            fn_entry.Kind() != trusted.CodeKindRay {
            all_ok = false
        }
        _ = LiveTierUnregisterAgent(mut env)
        if all_ok {
            // Relaxed: joined by scope before main thread checks ok_count.
            _ = shared_cfg.ok_count.FetchAdd(1, atomic.Relaxed)
        }
    }
}

test "L6-15 S12 8-agent: 8 concurrent agents reach Helios O1 via CallJs overlay with empty cluster ledger" (sys: &System) {
    if !IsJsJitSupported() || !vm.QuerySupported() {
        return
    }
    a := sys.arena
    secret := hash.Secret.New(13, 19)
    var tbl := vm.ReservationTable.New(a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(a, mut tbl, 1, 33_554_432)
    ts_base := ts.Base()
    defer { _ = ts.Teardown(mut tbl) }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(8192, 8192)
    defer bt.Release(&pool)
    host_first := c.FirstHeapChunk()
    var chunks := halo.ChunkPool.NewRange(a, &c, host_first, host_first +% 2)
    defer chunks.Close()
    var public := halo.PublicBlockAllocator.New(a, 3)
    defer public.Close()
    var atoms := try string.AtomTable.New(&pool)
    defer atoms.Release(&pool)
    var store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    var ss := shape.ShapeSpace.New(&pool, &store, 16_384, 64, cx.NoChecksHooks) else err {
        _ = store.Release()
        fail err
    }
    defer {
        kept := ss.Release()
        Assert(store.Release().Excluding(kept).leaked_blocks == 0)
    }

    // Claim cluster segment 0 first, then reserve 8 agent-local shapes deterministically in segments 1..8.
    _ = try ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, word.Null, 4, 0, 0, 0))
    var shape_tbl := try vm.TrustedTable[L615ShapeSlot].New(16_384, 16_384, L615FreeShapeSlot)
    defer shape_tbl.Release()
    var shape_ids: [8]u32 = [0; 8]
    for k in 0..8 {
        var blk_s := try trusted.AgentBlock.NewUnpublished()
        defer { _ = blk_s.Free() }
        var vs_s := blk_s.Split()
        cx_s := vs_s.CxMut()
        aid := Trunc[u32](k + 1)
        cx_s.agent_id = aid
        var ta_s := trusted.AgentTrustedAlloc.New(&pool, 65_536)
        defer { _ = ta_s.Release() }
        var st_s := try halo.AgentObjectState.New(&ta_s, ts_base, Trunc[u64](k + 1), 0, mut *cx_s)
        defer st_s.Release(mut *cx_s)
        var ag_s := try shape.AgentShapes.New(&ta_s, &st_s, aid)
        defer ag_s.Release()
        sid := try ss.GetOrCreateRootShape(some(&ag_s), shape.MakeRootShapeKey(cell.InstanceOrdinary, word.Null, 4, 0, 0, aid))
        Assert(sid == (aid *% trusted.ShapeSegmentSize))
        Assert(shape_tbl.Set(sid, L615ShapeSlot(rec: ss.GetShape(sid), pad0: 0, pad1: 0)))
        shape_ids[k] = sid
    }

    (table: created, cap) := try trusted.CodeTable.NewWithVerifyCap(128, 32)
    var table := created
    defer {
        _ = table.FreeImages(&store)
        table.ReleaseWithVerifyCap(cap)
    }
    tramp_img := glint.DrvVerifiedFunction(a, "'use strict'; function s12Tramp(f, x) { return f(x); }").Must()
    tramp_fn := lumen.MakeFunction(mut table, &store, a, &tramp_img).Must()
    Assert(tramp_fn == 0 && FirstGlintTestVerify(a, &table, &cap, tramp_fn))

    var fn_indices: [8]u32 = [0; 8]
    for k in 0..8 {
        img := glint.DrvVerifiedFunction(a, "'use strict'; function agentHot(x) { return 99; }").Must()
        idx := lumen.MakeFunction(mut table, &store, a, &img).Must()
        Assert(idx == Trunc[u32](k + 1) && FirstGlintTestVerify(a, &table, &cap, idx))
        fn_indices[k] = idx
    }

    // Host environment for installing the cluster trampoline & running final CodeGC sweep.
    var blk_h := try trusted.AgentBlock.NewUnpublished()
    defer { _ = blk_h.Free() }
    var vh := blk_h.Split()
    pkh := vh.AgentPoke()
    cxh := vh.CxMut()
    cxh.cage_base = c.ObjBase()
    cxh.agent_id = 0
    var nursery_h := halo.Nursery.New(a, 1)
    defer { _ = nursery_h.Release(&c, &tbl, mut bt, mut chunks, mut *cxh, none) }
    var talloc_h := trusted.AgentTrustedAlloc.New(&pool, 262_144)
    defer { _ = talloc_h.Release() }
    var state_h := try halo.AgentObjectState.New(&talloc_h, ts_base, 9, 0, mut *cxh)
    defer state_h.Release(mut *cxh)
    var bctx_h := try barrier.BarrierContext.New(a, &pool, mut *cxh)
    defer bctx_h.Release()
    var old_h := halo.OldAllocator.New(a, 1, 1)
    defer old_h.Close()
    var large_h := halo.LargeAllocator.New(a, 1, 3)
    defer large_h.Close()
    var s_h := string.StrHeap(
        c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, agent_cx: mut *cxh,
        nursery: mut nursery_h, old: mut old_h, large: mut large_h, public: mut public,
        bctx: mut bctx_h, state: &state_h, secret: secret,
    )
    var cycle_h := try halo.OldCycle.New(a, &pool, 1, s_h.old.SweepEpoch(), 1024)
    defer cycle_h.Release()
    var r_h := try realm.Realm.New(a, &ss, none, 9, 0, 0, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), secret)
    defer r_h.Release()
    runtime.EnterRealm(mut *s_h.agent_cx, &r_h)
    defer { s_h.agent_cx.realm = 0 }
    names_h := try runtime.InternNames(mut s_h, &atoms)
    var vs_h := try stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes)
    defer vs_h.Release()
    Assert(runtime.StartAgentLimits(mut *s_h.agent_cx, pkh, &vs_h))
    var env_sc_h := try a.Sub()
    defer env_sc_h.Free()
    fns: [0]runtime.NativeFn = []
    natives_h := try runtime.RegisterNatives(mut table, &fns)
    var out_h := List[u8].New(a)
    var embed_buf_h := List[u8].New(a)
    var jobs_h := runtime.JobQueue.New(a)
    var rem_h := halo.TrustedRemembered.New(a)
    defer rem_h.Close()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    // Production gives each runtime an agent arena. The tier lock does
    // not serialize unrelated cluster allocations in the workers.
    var tier_arena := try a.Sub()
    defer tier_arena.Free()
    var live_rt := LiveTierRuntime.New(&tier_arena, tier_arena.Alloc(), pkh, LiveTierConfig(
        features: cpu.Read(),
        cluster_id: c.ClusterId(),
        blinding_seed: L615BlindingSeed,
        step_budget: 0,
        spectre_index_mask: false,
    ))
    hooks := live_rt.Hooks()
    var host_env := runtime.Env(
        s: mut s_h, pk: pkh, cycle: mut cycle_h, ss: &ss, agent: none, atoms: &atoms,
        realm: mut r_h, names: names_h, call: runtime.Call, vs: mut vs_h, code: mut table,
        ray: some(runtime.RayEntry(step: L615TestRayStep, frame: L615TestRayFrame, run_env: none)),
        tier: some(hooks), first_glint_budget: none, natives: natives_h, out: mut out_h, embed_buf: mut embed_buf_h, script: none,
        scratch: &env_sc_h, jobs: mut jobs_h, trusted_rem: mut rem_h, types: &types, after_collect: none, proxy: none,
        clock: none, symbol_reg: none, hash_gen: none, pinned_syms: none,
        random_state: runtime.RandomState.Default(), global_object: word.Undefined, root_scope: none,
        interrupt_hooks: trusted.NoInterruptHooks, host_event_loop: none, module_hooks: none,
    )
    defer { live_rt.Close(mut *host_env.code, mut *host_env.realm) }

    _ = LiveTierUpHeliosGraph(mut host_env, tramp_fn, helios.PipelineMode.O1, L615BuildCallJsTrampoline, 0).Must()

    var code_mirror := try vm.TrustedTable[trusted.CodeTableEntry].New(64, 64, trusted.CodeTableEntry(kind_word: 0, addr: 0))
    defer code_mirror.Release()
    for ci in 0..u32(16) {
        Assert(code_mirror.Set(ci, host_env.code.GetRaw(ci)))
    }

    var barrier := sync.Barrier.New(8)
    ok_count := atomic.Atomic[u32].New(0)
    shared_cfg := L615S12Shared(
        c: &c,
        tbl_addr: raw.Addr(raw.Of(&tbl)),
        pool: &pool,
        bt_addr: raw.Addr(raw.OfMut(mut *host_env.s.bt)),
        chunks_addr: raw.Addr(raw.OfMut(mut *host_env.s.chunks)),
        pub_addr: raw.Addr(raw.OfMut(mut *host_env.s.public)),
        ss: &ss,
        atoms: &atoms,
        types: &types,
        code_addr: raw.Addr(raw.OfMut(mut *host_env.code)),
        code_tbl: &code_mirror,
        shape_tbl: &shape_tbl,
        ts_base: ts_base,
        hooks: hooks,
        tramp_fn: tramp_fn,
        fn_indices: fn_indices,
        shape_ids: shape_ids,
        barrier: &barrier,
        ok_count: &ok_count,
        secret: secret,
    )
    scope sc := sys.io.Scope() {
        for k in 0..8 {
            ded := stdrt.Dedicated(sys.io)
            sc.go L615S12Worker(ded, sys.heap, &shared_cfg, k)
        }
    }
    // Relaxed: scope join synchronizes worker writes before this load.
    Assert(ok_count.Load(atomic.Relaxed) == 8)
    empty_u32: [0]u32 = []
    Assert(LiveTierCollectCodeGc(mut host_env, &empty_u32) == 8)
    for k in 0..8 {
        Assert(host_env.code.GetFunction(fn_indices[k]).Must().Kind() == trusted.CodeKindRay)
        Assert(LiveTierLedgerWord(&host_env, fn_indices[k], 0) == 0)
    }
}

linear view struct L615J38Registry {
    mu: atomic.Spin[u32]
    realm_addrs: HeapList[uint]
    alloc: &Alloc
    max_block: u32
    hook_calls: u32
    failed: bool
}

L615J38Registry.Release(self) {
    L615J38Registry(mu: _, realm_addrs, alloc, max_block: _, hook_calls: _, failed: _) := self
    var lst := realm_addrs
    lst.Free(alloc)
}

L615J38OnBlock(ctx: uint, block: u32): bool {
    if ctx == 0 {
        return false
    }
    unsafe "invariant: ctx names the stack-pinned L615J38Registry live across the CodeTable test scope; established by: J38 test" {
        reg := mut *raw.FromAddr[L615J38Registry](ctx)
        var g := reg.mu.Lock()
        end_idx := (block +% 1) *% trusted.CodeIndexBlockSize -% 1
        for addr in reg.realm_addrs.Items() {
            rlm := mut *raw.FromAddr[realm.Realm](addr)
            rlm.EnsureCodeDepCommitted(end_idx) else {
                reg.failed = true
                g.Unlock()
                return false
            }
        }
        if block > reg.max_block {
            reg.max_block = block
        }
        reg.hook_calls +%= 1
        g.Unlock()
        return true
    }
}

L615J38CreatorWorker(
    io: Io,
    heap: &Heap,
    ss: &shape.ShapeSpace,
    reg_addr: uint,
    secret: hash.Secret,
    barrier: &sync.Barrier,
    done: &atomic.Atomic[u32],
    worker_id: u32,
) {
    var a := Arena.New(heap) else { return }
    defer a.Free()
    _ = barrier.Wait(io) else { return }
    var ok := true
    for iter in 0..6 {
        rid := worker_id *% 100 +% Trunc[u32](iter) +% 1
        var r := realm.Realm.New(&a, ss, none, rid, 0, worker_id, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), secret) else {
            ok = false
            break
        }
        r_addr := raw.Addr(raw.OfMut(mut r))
        var max_blk_seen: u32 = 0
        unsafe "invariant: reg_addr names the stack-pinned L615J38Registry; established by: J38 test" {
            reg := mut *raw.FromAddr[L615J38Registry](reg_addr)
            {
                var g := reg.mu.Lock()
                defer g.Unlock()
                end_init := (reg.max_block +% 1) *% trusted.CodeIndexBlockSize -% 1
                r.EnsureCodeDepCommitted(end_init) else { ok = false }
                reg.realm_addrs.Push(reg.alloc, r_addr) else { ok = false }
            }

            var g2 := reg.mu.Lock()
            max_blk_seen = reg.max_block
            total := (max_blk_seen +% 1) *% trusted.CodeIndexBlockSize
            for idx in 0..total {
                if dep := r.ReadCommittedCodeDep(idx) {
                    if dep != protector.DepUnvalidated {
                        ok = false
                        break
                    }
                } else {
                    ok = false
                    break
                }
            }
            for i in 0..reg.realm_addrs.Len() {
                if reg.realm_addrs[i] == r_addr {
                    _ = reg.realm_addrs.Remove(i)
                    break
                }
            }
            g2.Unlock()
        }
        r.Release()
        if !ok {
            break
        }
    }
    if ok {
        // Relaxed: scope join synchronizes this counter.
        _ = done.FetchAdd(1, atomic.Relaxed)
    }
}

test "L6-15 J38 multi-agent: concurrent realm creation across index block boundary reads UNVALIDATED for every byte" (sys: &System) {
    a := sys.arena
    secret := hash.Secret.New(13, 19)
    var tbl := vm.ReservationTable.New(a)
    defer tbl.Close()
    var ts := try trusted.TrustedSpace.New(a, mut tbl, 1, 8_388_608)
    defer { _ = ts.Teardown(mut tbl) }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    var ss := shape.ShapeSpace.New(&pool, &store, 4096, 64, cx.NoChecksHooks) else err {
        _ = store.Release()
        fail err
    }
    defer {
        kept := ss.Release()
        Assert(store.Release().Excluding(kept).leaked_blocks == 0)
    }

    var ct := try trusted.CodeTable.New(2048, trusted.CodeIndexBlockSize)
    defer ct.Release()
    var reg := L615J38Registry(
        mu: atomic.Spin[u32].New(0),
        realm_addrs: HeapList[uint].New(a.Alloc()),
        alloc: a.Alloc(),
        max_block: 0,
        hook_calls: 0,
        failed: false,
    )
    reg_addr := raw.Addr(raw.OfMut(mut reg))
    ct.SetBlockHook(some(L615J38OnBlock), reg_addr)

    // Long-lived baseline realm created before any block growth beyond block 0.
    var base_realm := realm.Realm.New(a, &ss, none, 999, 0, 99, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), secret) else err {
        ct.SetBlockHook(none, 0)
        reg.Release()
        fail err
    }
    defer base_realm.Release()
    base_realm.EnsureCodeDepCommitted(trusted.CodeIndexBlockSize - 1) else err {
        ct.SetBlockHook(none, 0)
        reg.Release()
        fail err
    }
    unsafe "invariant: reg_addr names stack-pinned L615J38Registry; established by: L6-15 J38 test fixture" {
        var g := reg.mu.Lock()
        reg.realm_addrs.Push(reg.alloc, raw.Addr(raw.OfMut(mut base_realm))).Must()
        g.Unlock()
    }

    var barrier := sync.Barrier.New(5)
    done := atomic.Atomic[u32].New(0)
    scope sc := sys.io.Scope() {
        for w in 0..4 {
            ded := stdrt.Dedicated(sys.io)
            sc.go L615J38CreatorWorker(ded, sys.heap, &ss, reg_addr, secret, &barrier, &done, Trunc[u32](w + 1))
        }
        _ = barrier.Wait(sys.io) else { Assert(false) }
        // Publisher reserves/allocates 4 full index blocks (1024 entries across boundaries 256, 512, 768, 1024).
        for _ in 0..1024 {
            _ = ct.AllocCodeObject(trusted.CodeKindHeliosFn, 0x1000) else err {
                ct.SetBlockHook(none, 0)
                reg.Release()
                fail err
            }
        }
    }
    ct.SetBlockHook(none, 0)
    // Relaxed: scope join synchronizes this load.
    Assert(done.Load(atomic.Relaxed) == 4 && !reg.failed && reg.hook_calls >= 3)
    reg.Release()
    total_committed := ct.CommittedBlocks() * trusted.CodeIndexBlockSize
    for idx in 0..total_committed {
        Assert(base_realm.ReadCommittedCodeDep(idx).Must() == protector.DepUnvalidated)
    }
}
