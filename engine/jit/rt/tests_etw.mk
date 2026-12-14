// Why: Windows ETW JIT method-load/unload integration needs tests for idempotency, zero overhead when disabled, lifecycle events, and concurrency.
// What: Tests covering ETW registration, disabled EventWrite suppression, LiveTierRuntime load/unload emission, callback toggling, and unregister draining.
// How: Attaches an in-memory EtwCaptureLog sink, simulates ETW enable callbacks, and stresses concurrent foreign-thread callbacks against active writer guards.

import glint
import helios
import oct_base.hash
import oct_exec.regex
import oct_exec.runtime
import oct_front.lumen
import oct_front.prism.regexp
import oct_heap.barrier
import oct_heap.cage
import oct_heap.cx
import oct_heap.halo
import oct_heap.roots
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_platform.cpu
import oct_platform.native
import oct_platform.vm
import masm_x64
import std.atomic
import std.raw

const EtwTestSecret: hash.Secret = hash.Secret(k0: 0x4C38_3138_4554_5731, k1: 0x4C55_584A_534A_4954)
const EtwTestBlinding: u64 = 0x517C_C1B7_2722_0A95

struct EtwCapturedEvent {
    kind: EtwMethodEventKind
    code_addr: u64
    code_size: u32
    code_index: u32
    fn_index: u32
    code_kind: u8
    name_buf: [64]u8
    name_len: int
}

EtwCapturedEvent.Name(&self): str from self {
    return str.From(self.name_buf[0..self.name_len]) else { "" }
}

view struct EtwCaptureLog {
    a: &Arena
    events: List[EtwCapturedEvent]
}

EtwCaptureSink(ctx: uint, ev: &EtwMethodEvent) {
    if ctx == 0 {
        return
    }
    unsafe "invariant: ctx points to a live EtwCaptureLog on the test frame across synchronous installs/retires; established by: EtwTestAttachSink" {
        log := raw.FromAddr[EtwCaptureLog](ctx)
        var rec := EtwCapturedEvent(
            kind: ev.kind,
            code_addr: ev.code_addr,
            code_size: ev.code_size,
            code_index: ev.code_index,
            fn_index: ev.fn_index,
            code_kind: ev.code_kind,
            name_buf: [0; 64],
            name_len: 0,
        )
        bs := ev.name.AsBytes()
        n := if bs.Len() < 64 { bs.Len() } else { 64 }
        for i in 0..n {
            rec.name_buf[i] = bs[i]
        }
        rec.name_len = n
        log.events.Push(rec) else {}
    }
}

EtwTestLogPtr(log: mut EtwCaptureLog): uint {
    unsafe "invariant: log lives in caller test frame across synchronous installs and clears sink before return; established by: test defer" {
        return raw.Addr(raw.OfMut(log))
    }
}

EtwTestRayFrame(
    h: mut roots.Heap,
    vs: mut stack.VmStack,
    fp: u64,
    code: []u8,
    cpool: []u8,
    pc: u32,
    out_pc: mut u32,
): word.Value {
    _ = h
    _ = vs
    _ = fp
    _ = code
    _ = cpool
    _ = pc
    *out_pc = 0
    return word.BoxInt32(0)
}

EtwTestRayStep(
    fl: runtime.FrameLoop,
    h: mut roots.Heap,
    vs: mut stack.VmStack,
    ct: &trusted.CodeTable,
    ih: &trusted.InterruptHooks,
    base: u64,
    fp: u64,
    pc: u32,
    exc: word.Value,
    ex: mut runtime.EnvExit,
): word.Value {
    _ = fl
    _ = h
    _ = vs
    _ = ct
    _ = ih
    _ = base
    _ = fp
    _ = pc
    _ = ex
    if word.IsSentinel(exc) {
        return exc
    }
    return word.BoxInt32(0)
}

EtwFindEvent(log: &EtwCaptureLog, kind: EtwMethodEventKind, code_index: u32): ?int {
    for i, ev in log.events.Items() {
        if ev.kind == kind && ev.code_index == code_index {
            return some(i)
        }
    }
    return none
}

test "L8-18 ETW provider registration and unregistration are idempotent" {
    _ = UnregisterEtwProvider()
    Assert(!EtwProviderRegistered())
    Assert(!EtwProviderEnabled())

    Assert(RegisterEtwProvider())
    Assert(EtwProviderRegistered())
    // Second registration is an idempotent no-op.
    Assert(RegisterEtwProvider())
    Assert(EtwProviderRegistered())

    Assert(UnregisterEtwProvider())
    Assert(!EtwProviderRegistered())
    Assert(!EtwProviderEnabled())
    // Second unregistration is an idempotent no-op.
    Assert(UnregisterEtwProvider())
    Assert(!EtwProviderRegistered())
}

test "L8-18 ETW disabled provider keeps EventWrite count 0 across Glint and Regex install" (sys: &System) {
    a := sys.arena
    _ = UnregisterEtwProvider()
    Assert(RegisterEtwProvider())
    defer { _ = UnregisterEtwProvider() }

    was_enabled := EtwProviderEnabled()
    before_writes := EtwEventWriteCount()

    var res_table := vm.ReservationTable.New(a)
    defer res_table.Close()
    var space := trusted.TrustedSpace.New(a, mut res_table, 88, 1024 * 1024).Must()
    defer { _ = space.Teardown(mut res_table) }
    var pool := trusted.TrustedPool.New(mut space, &res_table)
    defer pool.Close()
    var store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer { _ = store.Release() }

    (table: ct_init, cap) := trusted.CodeTable.NewPreparedWithVerifyCap(16, 16).Must()
    var ct := ct_init
    defer {
        _ = ct.FreeImages(&store)
        ct.ReleaseWithVerifyCap(cap)
    }

    var log := EtwCaptureLog(a: a, events: List[EtwCapturedEvent].New(a))
    log_ptr := EtwTestLogPtr(mut log)
    empty_t: [0]u64 = []

    // 1. Prepared Glint install emits a matching Load event before execution.
    fn_img := glint.DrvVerifiedFunction(a, "'use strict'; function etwGlint(x) { return x; }").Must()
    fn_idx := lumen.MakeFunction(mut ct, &store, a, &fn_img).Must()
    Assert(FirstGlintTestVerify(a, &ct, &cap, fn_idx))
    r := ct.ReservePreparedCodeObject(trusted.CodeKindGlintFn).Must()
    var enc_g := masm_x64.Enc.New(a)
    InstTestPreparedObject(mut enc_g, &r).Must()
    obj := InstTestReservedObject(&enc_g, r.Index(), &empty_t)
    {
        var inst := CodeInstaller.NewFresh(sys.heap.Alloc(), 1).Must()
        defer inst.Release()
        inst.SetEtwSink(some(EtwCaptureSink), log_ptr)
        var cc := ClusterCode.New(sys.heap.Alloc(), 88).Must()
        staged := cc.PlacePreparedGlint(&inst, &ct, &r, fn_idx, obj).Must()
        Assert(staged.Commit().IsNone())

        g_idx := EtwFindEvent(&log, EtwMethodEventKind.Load, r.Index()).Must()
        g_ev := &log.events[g_idx]
        g_co := ct.GetCodeObject(r.Index()).Must()
        g_rng := vm.CodeMapLookup(g_co.EntryAddr()).Must()
        Assert(g_ev.code_addr == g_co.EntryAddr() && g_ev.code_addr == g_rng.start)
        Assert(u64(g_ev.code_size) == g_rng.end -% g_rng.start)
        Assert(g_ev.fn_index == fn_idx && g_ev.code_kind == trusted.CodeKindGlintFn)
        Assert(g_ev.Name().Len() > 0)
        cc.Release()
        inst.SetEtwSink(none, 0)
    }

    // 2. Regex install via TierInstallRegex (standard CodeInstaller) emits a matching Load event.
    var log_rx := EtwCaptureLog(a: a, events: List[EtwCapturedEvent].New(a))
    log_rx_ptr := EtwTestLogPtr(mut log_rx)
    {
        var ct_rx := trusted.CodeTable.New(16, 16).Must()
        defer ct_rx.Release()
        _ = ct_rx.AllocRayFunction(1, 2).Must()
        parsed := regexp.Parse(a, "abc(\\d+)", "").Must()
        prog := regex.Compile(a, &parsed).Must()
        var rxcfg := TierRxConfig.ForHost(EtwTestBlinding)
        rx_bin := CompileRegexProgram(a, &prog, &rxcfg).Must()
        var inst_rx := CodeInstaller.New(sys.heap.Alloc(), 1).Must()
        inst_rx.SetEtwSink(some(EtwCaptureSink), log_rx_ptr)
        var cc_rx := ClusterCode.New(sys.heap.Alloc(), 88).Must()
        rx_placed := TierInstallRegex(mut cc_rx, &inst_rx, mut ct_rx, &rx_bin, &empty_t).Must()

        rx_idx := EtwFindEvent(&log_rx, EtwMethodEventKind.Load, rx_placed.code_index).Must()
        rx_ev := &log_rx.events[rx_idx]
        rx_co := ct_rx.GetCodeObject(rx_placed.code_index).Must()
        Assert(rx_ev.code_addr == rx_co.EntryAddr() && rx_ev.code_addr == rx_placed.start)
        Assert(rx_ev.code_size == rx_placed.length && rx_ev.code_kind == trusted.CodeKindRegex)
        cc_rx.Release()
        inst_rx.SetEtwSink(none, 0)
        inst_rx.Release()
    }

    // With no external ETW session enabling the provider, EventWrite is never called.
    if !was_enabled && !EtwProviderEnabled() {
        Assert(EtwEventWriteCount() == before_writes)
    }
}

test "L8-18 ETW LiveTierRuntime emits named Helios and Regex load before execution and unload on retirement" (sys: &System) {
    if Target.os != Os.Windows || Target.arch != Arch.X64 {
        return
    }
    a := sys.arena
    _ = UnregisterEtwProvider()
    Assert(RegisterEtwProvider())
    defer { _ = UnregisterEtwProvider() }

    was_enabled := EtwProviderEnabled()
    before_writes := EtwEventWriteCount()

    var tbl := vm.ReservationTable.New(a)
    defer tbl.Close()
    var c := cage.Cage.Reserve(mut tbl, 89, vm.ClusterPreset.Compact, 0).Must()
    defer c.Release(mut tbl)
    var space := trusted.TrustedSpace.New(a, mut tbl, 89, 4 * 1024 * 1024).Must()
    defer { _ = space.Teardown(mut tbl) }
    ts_base := space.Base()
    var pool := trusted.TrustedPool.New(mut space, &tbl)
    defer pool.Close()

    var blk := trusted.AgentBlock.NewUnpublished().Must()
    defer { _ = blk.Free() }
    var views := blk.Split()
    pk := views.AgentPoke()
    cx_m := views.CxMut()
    cx_m.cage_base = c.ObjBase()
    cx_m.agent_id = 1
    cx_m.js_depth_limit = 64

    var talloc := trusted.AgentTrustedAlloc.New(&pool, 262_144)
    defer { _ = talloc.Release() }
    var bt := trusted.BlockTable.New(8192, 8192).Must()
    defer bt.Release(&pool)
    host_first := c.FirstHeapChunk()
    var chunks := halo.ChunkPool.NewRange(a, &c, host_first, host_first +% 2)
    defer chunks.Close()
    var nursery := halo.Nursery.New(a, 1)
    defer { _ = nursery.Release(&c, &tbl, mut bt, mut chunks, mut *cx_m, none) }
    var old := halo.OldAllocator.New(a, 1, 1)
    defer old.Close()
    var large := halo.LargeAllocator.New(a, 1, 3)
    defer large.Close()
    var public := halo.PublicBlockAllocator.New(a, 3)
    defer public.Close()
    var bctx := barrier.BarrierContext.New(a, &pool, mut *cx_m).Must()
    defer bctx.Release()
    var state := halo.AgentObjectState.New(&talloc, ts_base, 1, 0, mut *cx_m).Must()
    defer state.Release(mut *cx_m)

    var atoms := string.AtomTable.New(&pool).Must()
    defer atoms.Release(&pool)
    var store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    var ss := shape.ShapeSpace.New(&pool, &store, 8192, 64, cx.NoChecksHooks).Must()
    defer {
        kept := ss.Release()
        Assert(store.Release().Excluding(kept).leaked_blocks == 0)
    }

    (table: created, cap) := trusted.CodeTable.NewWithVerifyCap(64, 16).Must()
    var table := created
    defer {
        _ = table.FreeImages(&store)
        table.ReleaseWithVerifyCap(cap)
    }
    var s := string.StrHeap(
        c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, agent_cx: mut *cx_m,
        nursery: mut nursery, old: mut old, large: mut large, public: mut public,
        bctx: mut bctx, state: &state, secret: EtwTestSecret,
    )
    var cycle := halo.OldCycle.New(a, &pool, 1, s.old.SweepEpoch(), 1024).Must()
    defer cycle.Release()
    var r := realm.Realm.New(a, &ss, none, 1, 0, 1, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), EtwTestSecret).Must()
    defer r.Release()
    runtime.EnterRealm(mut *s.agent_cx, &r)
    defer { s.agent_cx.realm = 0 }
    names := runtime.InternNames(mut s, &atoms).Must()
    var vs := stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes).Must()
    defer vs.Release()
    Assert(runtime.StartAgentLimits(mut *s.agent_cx, pk, &vs))
    var env_scratch := a.Sub().Must()
    defer env_scratch.Free()
    fns: [0]runtime.NativeFn = []
    natives := runtime.RegisterNatives(mut table, &fns).Must()
    var out := List[u8].New(a)
    var embed_buf := List[u8].New(a)
    var jobs := runtime.JobQueue.New(a)
    var rem := halo.TrustedRemembered.New(a)
    defer rem.Close()
    var types := trusted.InstanceTypeTable.NewDefault().Must()
    defer types.Release()

    // Parse and verify a named JS function (`fold36`), interning its name atom in StrHeap.
    fn_img := glint.DrvVerifiedFunction(a, "'use strict'; function fold36() { return 17 + 19; }").Must()
    fn_name_idx := s.InternBytes(&atoms, "fold36".AsBytes()).Must()
    var fn_rec := fn_img
    fn_rec.name_atom = fn_name_idx
    fn_idx := lumen.MakeFunction(mut table, &store, a, &fn_rec).Must()
    Assert(FirstGlintTestVerify(a, &table, &cap, fn_idx))
    fn_entry := table.GetFunction(fn_idx).Must()
    fn_closure := L615MakeClosure(a, mut s, &ss, &names, r.Subspace(), fn_idx).Must()

    var live_rt := LiveTierRuntime.New(a, a.Alloc(), pk, LiveTierConfig(
        features: cpu.Read(),
        cluster_id: c.ClusterId(),
        blinding_seed: EtwTestBlinding,
        step_budget: 0,
        spectre_index_mask: false,
    ))
    var log := EtwCaptureLog(a: a, events: List[EtwCapturedEvent].New(a))
    log_ptr := EtwTestLogPtr(mut log)
    live_rt.SetEtwSink(some(EtwCaptureSink), log_ptr)

    var env := runtime.Env(
        s: mut s, pk: pk, cycle: mut cycle, ss: &ss, agent: none, atoms: &atoms,
        realm: mut r, names: names, call: runtime.Call, vs: mut vs, code: mut table,
        ray: some(runtime.RayEntry(step: EtwTestRayStep, frame: EtwTestRayFrame, run_env: none)),
        tier: some(live_rt.Hooks()), first_glint_budget: none, natives: natives, out: mut out, embed_buf: mut embed_buf, script: none,
        scratch: &env_scratch, jobs: mut jobs, trusted_rem: mut rem, types: &types, after_collect: none, proxy: none,
        clock: none, symbol_reg: none, hash_gen: none, pinned_syms: none,
        random_state: runtime.RandomState.Default(), global_object: word.Undefined, root_scope: none,
        interrupt_hooks: trusted.NoInterruptHooks, host_event_loop: none, module_hooks: none,
    )

    var p_empty: [0]helios.SiteProfile = []
    code_idx := LiveTierUpHelios(mut env, fn_idx, helios.PipelineMode.O1, &p_empty, 0).Must()

    // Load event must already exist and match CodeTable BEFORE fold36's first instruction runs.
    h_load_i := EtwFindEvent(&log, EtwMethodEventKind.Load, code_idx).Must()
    h_ev := &log.events[h_load_i]
    h_co := env.code.GetCodeObject(code_idx).Must()
    h_rng := vm.CodeMapLookup(h_co.EntryAddr()).Must()
    Assert(h_ev.code_addr == h_co.EntryAddr() && h_ev.code_addr == h_rng.start)
    Assert(u64(h_ev.code_size) == h_rng.end -% h_rng.start)
    Assert(h_ev.fn_index == fn_idx && h_ev.Name() == "fold36")

    // Also install and run a compiled Regex pattern.
    parsed_rx := regexp.Parse(a, "hello(\\d+)", "").Must()
    prog_rx := regex.Compile(a, &parsed_rx).Must()
    LiveTierCompileAndInstallRegex(mut env, 7, &prog_rx, false, 0, 1000).Must()
    rx_tok := LiveTierStageRxInput(&env, "xxhello42yy".AsBytes())
    Assert(rx_tok != 0)
    rx_pos := (env.tier.Must().run_regex_fn)(env.tier.Must().ctx, 7, rx_tok, 0)
    Assert(rx_pos == 2)

    // Execute Helios function after load event was observed.
    empty_args: [0]word.Value = []
    got := L615EnterJitAddr(mut env, fn_idx, fn_entry.Arity(), fn_entry.Regs(), fn_closure, word.Undefined, &empty_args, h_co.EntryAddr())
    Assert(got == word.BoxInt32(36))

    // Retire Helios code object -> emits matching Unload event once.
    Assert(LiveTierRetireCode(mut env, code_idx))
    h_unload_i := EtwFindEvent(&log, EtwMethodEventKind.Unload, code_idx).Must()
    h_un := &log.events[h_unload_i]
    Assert(h_un.code_addr == h_ev.code_addr && h_un.code_size == h_ev.code_size && h_un.Name() == "fold36")

    // Close LiveTierRuntime -> emits Unload for remaining live code objects (Regex + adapters), never duplicate for retired fn.
    env.tier = none
    live_rt.Close(mut *env.code, mut *env.realm)
    var unloads_for_h := 0
    var regex_unloads := 0
    for ev in log.events.Items() {
        if ev.kind == EtwMethodEventKind.Unload && ev.code_index == code_idx {
            unloads_for_h += 1
        }
        if ev.kind == EtwMethodEventKind.Unload && ev.code_kind == trusted.CodeKindRegex && ev.Name() == "oct:regex#7" {
            regex_unloads += 1
        }
    }
    Assert(unloads_for_h == 1 && regex_unloads == 1)

    if !was_enabled && !EtwProviderEnabled() {
        Assert(EtwEventWriteCount() == before_writes)
    }
}

test "L8-18 ETW EtwEnableCallback toggles real OS EventWrite emission and disables cleanly" (sys: &System) {
    a := sys.arena
    _ = UnregisterEtwProvider()
    Assert(RegisterEtwProvider())
    defer { _ = UnregisterEtwProvider() }

    // Simulate OS ETW control callback enabling the provider.
    EtwEnableCallback(0, 1, 4, 1, 0, 0, 0)
    Assert(EtwProviderEnabled())

    writes0 := EtwEventWriteCount()
    loads0 := EtwMethodLoadCount()
    unloads0 := EtwMethodUnloadCount()

    var res_table := vm.ReservationTable.New(a)
    defer res_table.Close()
    var space := trusted.TrustedSpace.New(a, mut res_table, 90, 1024 * 1024).Must()
    defer { _ = space.Teardown(mut res_table) }
    var pool := trusted.TrustedPool.New(mut space, &res_table)
    defer pool.Close()
    var store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer { _ = store.Release() }

    (table: ct_init, cap) := trusted.CodeTable.NewPreparedWithVerifyCap(16, 16).Must()
    var ct := ct_init
    defer {
        _ = ct.FreeImages(&store)
        ct.ReleaseWithVerifyCap(cap)
    }
    var inst := CodeInstaller.NewFresh(sys.heap.Alloc(), 1).Must()
    defer inst.Release()
    var cc := ClusterCode.New(sys.heap.Alloc(), 90).Must()
    defer cc.Release()

    fn_img := glint.DrvVerifiedFunction(a, "'use strict'; function etwActive(x) { return x; }").Must()
    fn_idx := lumen.MakeFunction(mut ct, &store, a, &fn_img).Must()
    fn_idx2 := lumen.MakeFunction(mut ct, &store, a, &fn_img).Must()
    Assert(FirstGlintTestVerify(a, &ct, &cap, fn_idx))
    Assert(FirstGlintTestVerify(a, &ct, &cap, fn_idx2))
    r1 := ct.ReservePreparedCodeObject(trusted.CodeKindGlintFn).Must()
    var enc1 := masm_x64.Enc.New(a)
    InstTestPreparedObject(mut enc1, &r1).Must()
    empty_t: [0]u64 = []
    staged1 := cc.PlacePreparedGlint(&inst, &ct, &r1, fn_idx, InstTestReservedObject(&enc1, r1.Index(), &empty_t)).Must()
    Assert(staged1.Commit().IsNone())

    if Target.os == Os.Windows {
        Assert(EtwEventWriteCount() == writes0 + 1)
        Assert(EtwMethodLoadCount() == loads0 + 1)
    }
    // Emit unload as well to verify both Load and Unload descriptors succeed through advapi32!EventWrite.
    EtwEmitWithDefaultName(none, 0, EtwMethodEventKind.Unload, 0x1000_0000, 64, r1.Index(), fn_idx, trusted.CodeKindGlintFn, true)
    if Target.os == Os.Windows {
        Assert(EtwEventWriteCount() == writes0 + 2)
        Assert(EtwMethodUnloadCount() == unloads0 + 1)
    }

    // Disable provider via callback and verify subsequent installs never invoke EventWrite.
    EtwEnableCallback(0, 0, 4, 0, 0, 0, 0)
    Assert(!EtwProviderEnabled())
    writes1 := EtwEventWriteCount()

    r2 := ct.ReservePreparedCodeObject(trusted.CodeKindGlintFn).Must()
    var enc2 := masm_x64.Enc.New(a)
    InstTestPreparedObject(mut enc2, &r2).Must()
    staged2 := cc.PlacePreparedGlint(&inst, &ct, &r2, fn_idx2, InstTestReservedObject(&enc2, r2.Index(), &empty_t)).Must()
    Assert(staged2.Commit().IsNone())
    Assert(EtwEventWriteCount() == writes1)

    Assert(UnregisterEtwProvider())
    Assert(!EtwProviderRegistered())
    Assert(!EtwProviderEnabled())
}

struct EtwForeignStress {
    done: atomic.Atomic[u32]
    iters: atomic.Atomic[u64]
    ready: atomic.Atomic[u32]
    local_ok: atomic.Atomic[u32]
}

EtwForeignEnableWorker(st: &EtwForeignStress) {
    cb: EtwEnableFn = EtwEnableCallback
    // release; pairs with acquire wait in main stress test if needed
    st.ready.Store(1, atomic.Release)
    for {
        // acquire; pairs with release store at end of local stress loop
        if st.done.Load(atomic.Acquire) != 0 {
            break
        }
        cb(0, 1, 4, 1, 0, 0, 0)
        cb(0, 0, 4, 0, 0, 0, 0)
        // relaxed; monotonic iteration progress counter joined before assertion
        _ = st.iters.FetchAdd(1, atomic.Relaxed)
    }
}

EtwLocalStressBody(st: &EtwForeignStress, unused: u32) {
    _ = unused
    for {
        // acquire; pairs with release store in EtwForeignEnableWorker
        if st.ready.Load(atomic.Acquire) != 0 {
            break
        }
        atomic.Pause()
    }
    var ok_flag: u32 = 1
    var i: u32 = 0
    for i < 64 {
        if !RegisterEtwProvider() {
            ok_flag = 0
        }
        EtwEmitWithDefaultName(none, 0, EtwMethodEventKind.Load, 0x1000_0000, 64, i + 1, i + 10, trusted.CodeKindGlintFn, true)
        EtwEmitWithDefaultName(none, 0, EtwMethodEventKind.Unload, 0x1000_0000, 64, i + 1, i + 10, trusted.CodeKindGlintFn, true)
        if !UnregisterEtwProvider() {
            ok_flag = 0
        }
        i += 1
    }
    // release; pairs with acquire load after WithForeignThread returns
    st.local_ok.Store(ok_flag, atomic.Release)
    // release; pairs with acquire load in EtwForeignEnableWorker
    st.done.Store(1, atomic.Release)
}

test "L8-18 ETW foreign OS thread enable callback and concurrent lifecycle stress never race or panic" {
    _ = UnregisterEtwProvider()
    var st := EtwForeignStress(
        done: atomic.Atomic[u32].New(0),
        iters: atomic.Atomic[u64].New(0),
        ready: atomic.Atomic[u32].New(0),
        local_ok: atomic.Atomic[u32].New(0),
    )
    Assert(native.WithForeignThread(&st, u32(0), EtwForeignEnableWorker, EtwLocalStressBody))
    // acquire; pairs with release store in EtwLocalStressBody
    Assert(st.local_ok.Load(atomic.Acquire) == 1)
    // acquire; pairs with worker thread completion before join
    Assert(st.iters.Load(atomic.Acquire) > 0)
    Assert(UnregisterEtwProvider())
    Assert(!EtwProviderRegistered())
    Assert(!EtwProviderEnabled())
    Assert(vm.EtwHandle() == 0)
    Assert(vm.EtwActiveWriters() == 0)
}

struct EtwDrainGate {
    foreign_started: atomic.Atomic[u32]
    foreign_done: atomic.Atomic[u32]
    unreg_ok: atomic.Atomic[u32]
    handle_before_end: atomic.Atomic[u64]
    reentry_blocked: atomic.Atomic[u32]
    done_was_zero: atomic.Atomic[u32]
}

EtwForeignUnregisterWorker(g: &EtwDrainGate) {
    // release; pairs with acquire wait in EtwLocalDrainHolder
    g.foreign_started.Store(1, atomic.Release)
    ok_v: u32 = if UnregisterEtwProvider() { 1 } else { 0 }
    // release; pairs with acquire load after join
    g.unreg_ok.Store(ok_v, atomic.Release)
    // release; pairs with acquire load after join
    g.foreign_done.Store(1, atomic.Release)
}

EtwLocalDrainHolder(g: &EtwDrainGate, expected_handle: u64) {
    _ = expected_handle
    for {
        // acquire; pairs with release store at start of EtwForeignUnregisterWorker
        if g.foreign_started.Load(atomic.Acquire) != 0 {
            break
        }
        atomic.Pause()
    }
    // Wait until foreign thread claims EtwStatusUnregistering while blocked on our active writer guard.
    for vm.EtwProviderState() != vm.EtwStatusUnregistering {
        atomic.Pause()
    }
    // While EtwEndWrite has not been called, EtwHandle must stay valid and new EtwBeginWrite must fail.
    // release; pairs with acquire load after join
    g.handle_before_end.Store(vm.EtwHandle(), atomic.Release)
    blocked: u32 = if vm.EtwBeginWrite() == 0 { 1 } else { 0 }
    // release; pairs with acquire load after join
    g.reentry_blocked.Store(blocked, atomic.Release)
    // acquire; pairs with release store at end of EtwForeignUnregisterWorker
    still_blocked: u32 = if g.foreign_done.Load(atomic.Acquire) == 0 { 1 } else { 0 }
    // release; pairs with acquire load after join
    g.done_was_zero.Store(still_blocked, atomic.Release)
    vm.EtwEndWrite()
}

test "L8-18 ETW UnregisterEtwProvider drains in-flight EventWrite before closing REGHANDLE" {
    _ = UnregisterEtwProvider()
    Assert(RegisterEtwProvider())
    defer { _ = UnregisterEtwProvider() }

    EtwEnableCallback(0, 1, 4, 1, 0, 0, 0)
    Assert(EtwProviderEnabled())
    if Target.os != Os.Windows {
        Assert(vm.EtwBeginWrite() == 0)
        return
    }
    h := vm.EtwBeginWrite()
    Assert(h != 0)
    Assert(vm.EtwActiveWriters() == 1)

    var g := EtwDrainGate(
        foreign_started: atomic.Atomic[u32].New(0),
        foreign_done: atomic.Atomic[u32].New(0),
        unreg_ok: atomic.Atomic[u32].New(0),
        handle_before_end: atomic.Atomic[u64].New(0),
        reentry_blocked: atomic.Atomic[u32].New(0),
        done_was_zero: atomic.Atomic[u32].New(0),
    )
    Assert(native.WithForeignThread(&g, h, EtwForeignUnregisterWorker, EtwLocalDrainHolder))
    // acquire; pairs with release stores in EtwLocalDrainHolder and EtwForeignUnregisterWorker
    Assert(g.handle_before_end.Load(atomic.Acquire) == h)
    // acquire; pairs with release store in EtwLocalDrainHolder
    Assert(g.reentry_blocked.Load(atomic.Acquire) == 1)
    // acquire; pairs with release store in EtwLocalDrainHolder
    Assert(g.done_was_zero.Load(atomic.Acquire) == 1)
    // acquire; pairs with release store in EtwForeignUnregisterWorker
    Assert(g.unreg_ok.Load(atomic.Acquire) == 1)
    // acquire; pairs with release store in EtwForeignUnregisterWorker
    Assert(g.foreign_done.Load(atomic.Acquire) == 1)
    Assert(!EtwProviderRegistered())
    Assert(!EtwProviderEnabled())
    Assert(vm.EtwHandle() == 0)
    Assert(vm.EtwActiveWriters() == 0)
}
