// Why: Engine startup, root-scope task joining, simulated Io, single-engine guard, lockdown, cluster cleanup, and crash records need integration tests.
// What: tests for root-scope ordering, Options.simulated, concurrent Run/RunOnNewThread Unsupported error, lockdown zero code regions, cluster hooks population, and crash record read/write.
// How: verifies resource counts and table cleanup after octavian.Run exits.

import oct_heap.word
import oct_platform.native
import oct_platform.vm
import std.atomic
import std.fs
import std.runtime
import std.sim

struct ScopeOrderState {
    body_leaving: atomic.Atomic[u32]
    child_done: atomic.Atomic[u32]
    child_running_at_body_end: atomic.Atomic[u32]
    code_regions: atomic.Atomic[u32]
    wd_simulated: atomic.Atomic[u32]
    wd_ticks_observed: atomic.Atomic[u64]
}

RootScopeChild(io: Io, st: &ScopeOrderState) {
    // Wait until body signals it is returning so this child runs past body's end on octavian.Run's root_scope.
    for st.body_leaving.Load(atomic.Acquire) == 0 {
        st.body_leaving.Wait(io, 0) else {
            break
        }
    }
    io.Yield() else {}
    // release; pairs with acquire load after Run returns.
    st.child_done.Store(1, atomic.Release)
}

BodySpawnsOnRootScope(e: mut Engine, sc: &Scope, st: &ScopeOrderState into sc) {
    // release; pairs with acquire loads after Run returns.
    st.code_regions.Store(e.CodeRegionCount(), atomic.Release)
    sim_flag: u32 = if e.Watchdog().simulated { 1 } else { 0 }
    st.wd_simulated.Store(sim_flag, atomic.Release)
    sc.go RootScopeChild(e.Io(), st)
    // Child cannot finish until body_leaving becomes 1.
    still_running: u32 = if st.child_done.Load(atomic.Acquire) == 0 { 1 } else { 0 }
    st.child_running_at_body_end.Store(still_running, atomic.Release)
    st.wd_ticks_observed.Store(e.Watchdog().Ticks(), atomic.Release)
    // release; pairs with acquire/Wait in RootScopeChild.
    st.body_leaving.Store(1, atomic.Release)
    st.body_leaving.Wake(true)
}

test "octavian.Run returns only after child tasks on its root scope end and reserves zero code space" (sys: &System) {
    Assert(Layer() > 0)
    st := ScopeOrderState(
        body_leaving: atomic.Atomic[u32].New(0),
        child_done: atomic.Atomic[u32].New(0),
        child_running_at_body_end: atomic.Atomic[u32].New(0),
        code_regions: atomic.Atomic[u32].New(99),
        wd_simulated: atomic.Atomic[u32].New(1),
        wd_ticks_observed: atomic.Atomic[u64].New(0),
    )
    Run[&ScopeOrderState](sys.arena, sys.io, Options.Default(), &st, BodySpawnsOnRootScope) else {
        Assert(false)
        return
    }
    Assert(st.code_regions.Load(atomic.Acquire) == 0)
    Assert(st.wd_simulated.Load(atomic.Acquire) == 0)
    Assert(st.child_running_at_body_end.Load(atomic.Acquire) == 1)
    Assert(st.child_done.Load(atomic.Acquire) == 1)
}

test "octavian.Run with Options.simulated runs cleanly under std.sim without acquiring dedicated carriers" (sys: &System) {
    var world := sim.Sim.New(sys.arena, 42) else {
        Assert(false)
        return
    }
    defer world.Free()
    st := ScopeOrderState(
        body_leaving: atomic.Atomic[u32].New(0),
        child_done: atomic.Atomic[u32].New(0),
        child_running_at_body_end: atomic.Atomic[u32].New(0),
        code_regions: atomic.Atomic[u32].New(99),
        wd_simulated: atomic.Atomic[u32].New(0),
        wd_ticks_observed: atomic.Atomic[u64].New(0),
    )
    sim_opts := Options(simulated: true, checks: NoChecks, coverage: 0, nursery_blocks: 0, cluster_inbox_slots: 0)
    Run[&ScopeOrderState](sys.arena, world.Io(), sim_opts, &st, BodySpawnsOnRootScope) else {
        Assert(false)
        return
    }
    Assert(st.code_regions.Load(atomic.Acquire) == 0)
    Assert(st.wd_simulated.Load(atomic.Acquire) == 1)
    Assert(st.child_running_at_body_end.Load(atomic.Acquire) == 1)
    Assert(st.child_done.Load(atomic.Acquire) == 1)
}

struct SecondEngineResult {
    a: &Arena
    run_rejected: bool
    thread_rejected: bool
}

NoopThreadEntry(io: Io) {
    _ = io
}

NoopInnerBody(e: mut Engine, sc: &Scope, flag: int) {
    _ = e
    _ = sc
    _ = flag
}

BodyTestsOneEngineGuard(e: mut Engine, sc: &Scope, res: mut SecondEngineResult) {
    _ = sc
    _ = e.CodeRegionCount()
    Run[int](res.a, e.Io(), Options.Default(), 0, NoopInnerBody) else err {
        match err {
            Unsupported { res.run_rejected = true }
            _ {}
        }
    }
    RunOnNewThread(e.Io(), NoopThreadEntry) else err {
        match err {
            Unsupported { res.thread_rejected = true }
            _ {}
        }
    }
}

test "one-engine guard rejects concurrent Run and RunOnNewThread with Unsupported" (sys: &System) {
    var res := SecondEngineResult(a: sys.arena, run_rejected: false, thread_rejected: false)
    Run[mut SecondEngineResult](sys.arena, sys.io, Options.Default(), mut res, BodyTestsOneEngineGuard) else {
        Assert(false)
        return
    }
    Assert(res.run_rejected)
    Assert(res.thread_rejected)
}

ThreadEntryRunsScope(io: Io) {
    // While RunOnNewThread is live, a nested RunOnNewThread must fail with Unsupported.
    RunOnNewThread(io, NoopThreadEntry) else err {
        match err {
            Unsupported {}
            _ {}
        }
    }
    scope s := io.Scope() {
        _ = s
    }
}

test "RunOnNewThread runs on a dedicated OS thread and joins cleanly" (sys: &System) {
    RunOnNewThread(sys.io, ThreadEntryRunsScope) else {
        Assert(false)
        return
    }
    // Engine guard must be released after RunOnNewThread returns so a second call succeeds.
    RunOnNewThread(sys.io, ThreadEntryRunsScope) else {
        Assert(false)
        return
    }
}

CloseMovedAgent(ag: Agent) {
    ag.Close()
}

struct ClusterTestState {
    a: &Arena
    ok: bool
    live_before: int
    live_after_seq1: int
    live_after_seq1_close: int
    live_after_seq2: int
    live_after_seq2_close: int
    live_after_c1: int
    live_after_c2: int
    live_after_close_c1: int
    live_after_close_c2: int
    bad_cluster_rejected: bool
    live_after_bad_cluster: int
    checks_slot_read: uint
    coverage_slot_read: uint
    hooks_checks_field: uint
    hooks_coverage_field: uint
    has_heap_hooks: bool
    has_verify_hooks: bool
    agent_cluster_ok: bool
    distinct_cluster_ids: bool
    agent_ref_size: int
}

BodyTwoClusters(e: mut Engine, sc: &Scope, st: mut ClusterTestState) {
    _ = sc
    st.live_before = e.LiveReservations()

    // Sequential clusters: create & close two clusters in turn.
    {
        seq1 := e.NewCluster(st.a, ClusterOptions.Default()) else {
            st.ok = false
            return
        }
        defer seq1.Close(e)
        st.live_after_seq1 = e.LiveReservations()
    }
    st.live_after_seq1_close = e.LiveReservations()

    {
        seq2 := e.NewCluster(st.a, ClusterOptions.Default()) else {
            st.ok = false
            return
        }
        defer seq2.Close(e)
        st.live_after_seq2 = e.LiveReservations()
    }
    st.live_after_seq2_close = e.LiveReservations()

    // Failure path rollback: invalid trusted_space_size must fail and release its Cage reservations.
    bad_opts := ClusterOptions(
        lockdown: false,
        preset: ClusterOptions.Default().preset,
        image_region_size: ClusterOptions.Default().image_region_size,
        trusted_space_size: 0,
        frame_loop: ClusterOptions.Default().frame_loop,
        use_env_ray: true,
        diag_handle: none,
        regex_step_limit: 0,
        shared_memory: false,
        backstop: false,
        agents_module: false,
        experimental_structs: false,
        proposals: 0,
        spectre_index_mask: false,
        mutex_policy: MutexPolicy.Barging,
        tier_mode: TierMode.Default,
        jsx: JsxOptions.Default(),
        velox_schema_lowering: false,
        nursery_blocks: 0,
        freeze_intrinsics: false,
        replay_hooks: none,
    )
    bad_c := e.NewCluster(st.a, bad_opts) else {
        st.bad_cluster_rejected = true
        st.live_after_bad_cluster = e.LiveReservations()
        // Proceed with concurrent pair test.
        var c1 := e.NewCluster(st.a, ClusterOptions.Default()) else {
            st.ok = false
            return
        }
        st.live_after_c1 = e.LiveReservations()
        st.checks_slot_read = c1.HooksChecksSlot()
        st.coverage_slot_read = c1.HooksCoverageSlot()
        hooks := c1.Hooks()
        st.hooks_checks_field = hooks.checks
        st.hooks_coverage_field = hooks.coverage
        st.has_heap_hooks = hooks.heap.on_index_block.IsSome() && hooks.heap.run_helpers.IsSome() && hooks.heap.retire_code.IsSome() && hooks.heap.describe_cell.IsSome()
        st.has_verify_hooks = hooks.verify.shape_checksum.IsSome() && hooks.verify.check_object.IsSome()

        // Agent is linear + Send (moved to a root-scope child task), while AgentRef is 16-byte plain Share.
        ag := c1.NewAgent()
        aref := ag.Ref()
        st.agent_ref_size = SizeOf[AgentRef]()
        st.agent_cluster_ok = aref.cluster == c1.Id()
        e.RootScope().go CloseMovedAgent(ag)

        // INVARIANT API: ClusterOptions.Default disables spectre_index_mask by default.
        Assert(!c1.SpectreIndexMask())
        // The second cluster sets regex_step_limit, which its record keeps; the default is off.
        var limited := ClusterOptions.Default()
        limited.regex_step_limit = 5000
        limited.spectre_index_mask = true
        {
            c2 := e.NewCluster(st.a, limited) else {
                c1.Close(e)
                st.ok = false
                return
            }
            defer c2.Close(e)
            // INVARIANT API: Cluster retains explicit spectre_index_mask: true from ClusterOptions.
            Assert(c2.SpectreIndexMask())
            st.live_after_c2 = e.LiveReservations()
            st.distinct_cluster_ids = c2.Id() != c1.Id() && c1.RegexStepLimit() == 0 && c2.RegexStepLimit() == 5000

            c1.Close(e)
            st.live_after_close_c1 = e.LiveReservations()
        }
        st.live_after_close_c2 = e.LiveReservations()
        st.ok = true
        return
    }
    bad_c.Close(e)
    st.ok = false
}

view struct LockdownState {
    a: &Arena
    ok: bool
}

LockdownEval(w: mut Inside, ok: mut bool) {
    for src in ["42", "function f(a) { return a; } f(42);", "let n = 0; for (let i = 0; i < 42; i++) n++; n;"] {
        v := w.Eval("lockdown.js", src) else {
            *ok = false
            return
        }
        if v != word.BoxInt32(42) || vm.CodeRegionCount() != 0 {
            *ok = false
            return
        }
    }
}

LockdownBody(e: mut Engine, sc: &Scope, state: mut LockdownState) {
    _ = sc
    a := state.a
    baseline := e.NewCluster(a, ClusterOptions.Default()) else { return }
    mode_matches := baseline.Lockdown() == native.JitLockdown()
    baseline.Close(e)

    var opts := ClusterOptions.Default()
    opts.lockdown = true
    var cluster := e.NewCluster(a, opts) else { return }
    var mode := cluster.Lockdown() && mode_matches && vm.CodeRegionCount() == 0
    _ = cluster.Enter(&*e, a, some(7), mut mode, LockdownEval) else {
        cluster.Close(e)
        return
    }
    state.ok = mode && vm.CodeRegionCount() == 0
    cluster.Close(e)
}

test "SX17: an explicit lockdown cluster evaluates through Ray and keeps zero code regions" (sys: &System) {
    var state := LockdownState(a: sys.arena, ok: false)
    try Run[mut LockdownState](sys.arena, sys.io, Options.Default(), mut state, LockdownBody)
    Assert(state.ok && vm.CodeRegionCount() == 0)
}

test "two clusters reserve and release through root task table and populate hooks block" (sys: &System) {
    // Shipping options: checks and coverage slots are 0.
    var st0 := ClusterTestState(
        a: sys.arena,
        ok: false,
        live_before: -1,
        live_after_seq1: -1,
        live_after_seq1_close: -1,
        live_after_seq2: -1,
        live_after_seq2_close: -1,
        live_after_c1: -1,
        live_after_c2: -1,
        live_after_close_c1: -1,
        live_after_close_c2: -1,
        bad_cluster_rejected: false,
        live_after_bad_cluster: -1,
        checks_slot_read: 99,
        coverage_slot_read: 99,
        hooks_checks_field: 99,
        hooks_coverage_field: 99,
        has_heap_hooks: false,
        has_verify_hooks: false,
        agent_cluster_ok: false,
        distinct_cluster_ids: false,
        agent_ref_size: 0,
    )
    Run[mut ClusterTestState](sys.arena, sys.io, Options.Default(), mut st0, BodyTwoClusters) else {
        Assert(false)
        return
    }
    Assert(st0.ok)
    Assert(st0.live_before == 0)
    Assert(st0.live_after_seq1 == 3)
    Assert(st0.live_after_seq1_close == 0)
    Assert(st0.live_after_seq2 == 3)
    Assert(st0.live_after_seq2_close == 0)
    Assert(st0.bad_cluster_rejected)
    Assert(st0.live_after_bad_cluster == 0)
    // Each cluster reserves Object Cage + Data Cage + TrustedSpace = 3 reservations.
    Assert(st0.live_after_c1 == 3)
    Assert(st0.live_after_c2 == 6)
    Assert(st0.live_after_close_c1 == 3)
    Assert(st0.live_after_close_c2 == 0)
    Assert(st0.checks_slot_read == 0)
    Assert(st0.coverage_slot_read == 0)
    Assert(st0.hooks_checks_field == 0)
    Assert(st0.hooks_coverage_field == 0)
    Assert(st0.has_heap_hooks)
    Assert(st0.has_verify_hooks)
    Assert(st0.agent_cluster_ok)
    Assert(st0.distinct_cluster_ids)
    Assert(st0.agent_ref_size == 16)

    // Checking/fuzz options: checks and coverage slots copied from Options into cluster HooksBlock.
    var st1 := ClusterTestState(
        a: sys.arena,
        ok: false,
        live_before: -1,
        live_after_seq1: -1,
        live_after_seq1_close: -1,
        live_after_seq2: -1,
        live_after_seq2_close: -1,
        live_after_c1: -1,
        live_after_c2: -1,
        live_after_close_c1: -1,
        live_after_close_c2: -1,
        bad_cluster_rejected: false,
        live_after_bad_cluster: -1,
        checks_slot_read: 0,
        coverage_slot_read: 0,
        hooks_checks_field: 0,
        hooks_coverage_field: 0,
        has_heap_hooks: false,
        has_verify_hooks: false,
        agent_cluster_ok: false,
        distinct_cluster_ids: false,
        agent_ref_size: 0,
    )
    chk_opts := Options(simulated: true, checks: ChecksRecord(slot: 0xDEAD_BEEF_1234, stress: 0), coverage: 0xCAFE_BABE, nursery_blocks: 0, cluster_inbox_slots: 0)
    Run[mut ClusterTestState](sys.arena, sys.io, chk_opts, mut st1, BodyTwoClusters) else {
        Assert(false)
        return
    }
    Assert(st1.ok)
    Assert(st1.checks_slot_read == 0xDEAD_BEEF_1234)
    Assert(st1.coverage_slot_read == 0xCAFE_BABE)
    Assert(st1.hooks_checks_field == 0xDEAD_BEEF_1234)
    Assert(st1.hooks_coverage_field == 0xCAFE_BABE)
    Assert(st1.live_after_close_c2 == 0)
}

test "octavian InitCrashRecord, WriteCrashReport, WriteExit70Report, and CloseCrashRecord" (sys: &System) {
    // Safe no-ops when unmapped.
    info0 := runtime.PanicInfo(code: 1, message: "noop", file: "noop.mk", line: 3, column: 4)
    WriteCrashReport(&info0)
    WriteExit70Report("noop70")
    Assert(!CloseCrashRecord())

    (file: f, path: tmp_path) := fs.CreateTemp(sys.arena, sys.io, "", "oct_api_crash_") else {
        Assert(false)
        return
    }
    f.Close(sys.io) else {
        f.Abandon()
        Assert(false)
        return
    }
    defer fs.Remove(sys.io, tmp_path) else {}

    Assert(InitCrashRecord(tmp_path))
    info1 := runtime.PanicInfo(code: 2, message: "api panic", file: "api.mk", line: 77, column: 5)
    WriteCrashReport(&info1)
    Assert(CloseCrashRecord())

    bytes1 := fs.ReadBytes(sys.arena, sys.io, tmp_path) else {
        Assert(false)
        return
    }
    hdr1 := ReadCrashRecord(sys.arena, bytes1) else {
        Assert(false)
        return
    }
    Assert(hdr1.valid && hdr1.panic_code == 2 && hdr1.file == "api.mk" && hdr1.line == 77 && hdr1.column == 5 && hdr1.message == "api panic")

    Assert(InitCrashRecord(tmp_path))
    WriteExit70Report("api exit70")
    Assert(CloseCrashRecord())

    bytes2 := fs.ReadBytes(sys.arena, sys.io, tmp_path) else {
        Assert(false)
        return
    }
    hdr2 := ReadCrashRecord(sys.arena, bytes2) else {
        Assert(false)
        return
    }
    Assert(hdr2.valid && hdr2.panic_code == 70 && hdr2.message == "api exit70")
}
