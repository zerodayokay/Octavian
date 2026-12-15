// Octavian Wave 2A adversarial review regression tests (`B-1`..`B-6`).
// Red-then-green coverage for:
//   B-1: `ClusterPreset.Micro` 2 GiB object-cage bounds & live Helios `vm.MicroDataMask` (`0xFFFF_FFFF`).
//   B-2: Uncatchable hard Halo OOM (never enters `catch` or `finally { while(true){} }`, never hangs).
//   B-3: Heap-owned byte-bounded `regex.ProgramCache` evictions under `8 MiB` `memory_limit` (zero leak/OOM).
//   B-4: `FreezeIntrinsics()` covers all 9 lazy generator/async primordials, `Symbol.unscopables`, and full table.
//   B-5: Replay blocks delivery into OOM/terminated agents, unpins deferred roots on close/clear, enforces caps.
//   B-6: Unified Halo + `SharedArrayBuffer` + `WebAssembly.Memory` memory budget enforcement (anti-2x-budget).

import oct_exec.agents
import oct_exec.regex
import oct_exec.runtime
import oct_heap.cage
import oct_heap.word
import oct_jit.rt
import oct_platform.cpu
import oct_platform.native
import oct_platform.vm
import std.atomic
import std.dyn

const RevMemLimit8MiB: u64 = 8 * 1024 * 1024
const RevMemFiveMiB: u64 = 5 * 1024 * 1024
const RevCellWordBytes: u64 = 8
const RevCellTwoWordsBytes: u64 = 16
const RevMicroPastOff: u64 = 0x1000
const RevExpectedSabSum: i32 = 2080
const RevRegexMinEvictions: u64 = 1900
const RevRegexJitMinEvictions: u64 = 1600
const RevInboxDeferId: u64 = 20
const RevInboxAcctBytes: u64 = 64
const RevInboxWaitNs: u64 = 5_000_000_000
const RevPromiseCapExtra: int = 4
const RevOomMaxElapsedNs: u64 = 5_000_000_000

// ---------------------------------------------------------------------------
// B-1: ClusterPreset.Micro object-cage bounds (< 2 GiB) & live Helios MicroDataMask
// ---------------------------------------------------------------------------

struct RevB1MicroCtx {
    obj_usable_ok: bool
    data_mask_ok: bool
    bt_usable_ok: bool
    bt_reject_at_end: bool
    bt_reject_span: bool
    cage_reject_at_end: bool
    cage_reject_past: bool
    reader_reject_at_end: bool
    place_reject_at_end: bool
    helios_sum: i32
    helios_fns: int
    helios_data_mask: u64
    ok: bool
}

RevB1MicroBody(w: mut Inside, ctx: mut RevB1MicroCtx) {
    usable := w.env.s.c.ObjUsableSize()
    idx_end := Trunc[u32](usable >> 3)
    idx_near := Trunc[u32]((usable -% RevCellWordBytes) >> 3)
    idx_past := Trunc[u32]((usable +% RevMicroPastOff) >> 3)

    ctx.obj_usable_ok = usable == cage.MicroUsableCageSize
    ctx.data_mask_ok = w.env.s.c.DataMask() == vm.MicroDataMask
    ctx.bt_usable_ok = w.env.s.bt.ObjUsableSize() == cage.MicroUsableCageSize

    // Direct cage, BlockTable, PlaceCellWords, and cell_reader bounds enforcement at >= 2 GiB on ClusterPreset.Micro.
    ctx.bt_reject_at_end = w.env.s.bt.CheckCellAccess(idx_end, 0, RevCellWordBytes, RevCellWordBytes) != cage.Hv4Status.Ok
    ctx.bt_reject_span = w.env.s.bt.CheckCellAccess(idx_near, 0, RevCellTwoWordsBytes, RevCellTwoWordsBytes) != cage.Hv4Status.Ok
    ctx.cage_reject_at_end = !w.env.s.c.LoadAlignedWordRelaxed(idx_end, RevCellWordBytes, 0).ok
    ctx.cage_reject_past = !w.env.s.c.LoadAlignedWordRelaxed(idx_past, RevCellWordBytes, 0).ok
    ctx.reader_reject_at_end = w.env.s.bt.ReadCell(w.env.s.c, idx_end, cage.CellHeaderBytes).IsNone()
    ctx.place_reject_at_end = !w.env.s.bt.PlaceCellWords(w.env.s.c, idx_end, cage.CellHeaderBytes, 1, 0, 0, 0, false, 0, 0)

    // Live Helios O2 compilation on a ClusterPreset.Micro cluster over SharedArrayBuffer TypedArray access.
    var tier_rt := NewLiveTierRuntime(w.a, w.env.pk, cpu.Read(), 1, 0, false)
    tier_rt.SetTierMode(rt.TierMode.HeliosO2Forced)
    var budget := rt.LiveAgentBudget.New(w.env.pk, &*w.env.code)
    _ = budget.Attach(mut *w.env.s.agent_cx, mut *w.env.code)
    w.env.tier = some(tier_rt.Hooks())
    w.env.SetWasmHooks(some(tier_rt.WasmHooks()))

    v := w.Eval(
        "b1_micro_helios.js",
        "const sab = new SharedArrayBuffer(4096); const view = new Int32Array(sab); for (let i = 0; i < 64; i++) view[i] = i + 1; function sumSab(a) { let s = 0; for (let i = 0; i < 64; i++) s += a[i]; return s; } let out = 0; for (let k = 0; k < 2500; k++) out = sumSab(view); out;",
    ) else { word.Undefined }
    if word.IsInt32(v) {
        ctx.helios_sum = word.UnboxInt32(v)
    }
    stats := tier_rt.Stats()
    ctx.helios_fns = stats.helios_fns
    ctx.helios_data_mask = tier_rt.LastHeliosDataCageMask()

    w.env.SetWasmHooks(none)
    w.env.tier = none
    budget.Close(mut *w.env.s.agent_cx, mut *w.env.code)
    tier_rt.Close(mut *w.env.code, mut *w.env.realm)
    ctx.ok = true
}

struct RevB1RunState {
    a: &Arena
    ctx: RevB1MicroCtx
}

RunRevB1Body(e: mut Engine, sc: &Scope, st: mut RevB1RunState) {
    _ = sc
    var copts := ClusterOptions.Default()
    copts.preset = ClusterPreset.Micro
    copts.shared_memory = true
    copts.lockdown = false
    var cl := e.NewCluster(st.a, copts) else { return }
    _ = cl.EnterWith(&*e, st.a, none, none, mut st.ctx, RevB1MicroBody) else {
        cl.Close(e)
        return
    }
    cl.Close(e)
}

test "Micro cage rejects >= 2 GiB offsets and live Helios uses MicroDataMask" (sys: &System) {
    var st := RevB1RunState(
        a: sys.arena,
        ctx: RevB1MicroCtx(
            obj_usable_ok: false,
            data_mask_ok: false,
            bt_usable_ok: false,
            bt_reject_at_end: false,
            bt_reject_span: false,
            cage_reject_at_end: false,
            cage_reject_past: false,
            reader_reject_at_end: false,
            place_reject_at_end: false,
            helios_sum: 0,
            helios_fns: 0,
            helios_data_mask: 0,
            ok: false,
        ),
    )
    RunWithHeap[mut RevB1RunState](sys.arena, sys.heap, sys.io, Options.Default(), mut st, RunRevB1Body) else {
        Assert(false)
        return
    }
    Assert(st.ctx.ok)
    Assert(st.ctx.obj_usable_ok && st.ctx.data_mask_ok && st.ctx.bt_usable_ok)
    Assert(st.ctx.bt_reject_at_end && st.ctx.bt_reject_span)
    Assert(st.ctx.cage_reject_at_end && st.ctx.cage_reject_past)
    Assert(st.ctx.reader_reject_at_end && st.ctx.place_reject_at_end)
    Assert(st.ctx.helios_sum == RevExpectedSabSum)
    if rt.IsJsJitSupported() {
        Assert(st.ctx.helios_fns > 0)
        Assert(st.ctx.helios_data_mask == vm.MicroDataMask)
    }
}

// ---------------------------------------------------------------------------
// B-2: Hard Halo OOM is uncatchable & never enters catch/finally infinite loops
// ---------------------------------------------------------------------------

struct RevB2State {
    a: &Arena
    io: Io
    set_reason: agents.ExitReason
    large_reason: agents.ExitReason
    set_elapsed_ns: u64
    large_elapsed_ns: u64
    sibling_ok: bool
    live_res_after: int
    ok: bool
}

RunRevB2Body(e: mut Engine, sc: &Scope, st: mut RevB2State) {
    _ = sc
    var cl := e.NewCluster(st.a, ClusterOptions.Default()) else { return }

    var opts := AgentSpawnOptions.Default()
    opts.memory_limit = RevMemLimit8MiB
    opts.verify_hv1 = true

    // 1. Exact adversarial reproducer: Set growth inside try/catch/finally infinite loops.
    t0 := native.MonotonicNowNs()
    ag_set := cl.SpawnEval(
        &*e,
        opts,
        "try { const s = new Set(); for (let i = 0; ; i++) s.add(i); } catch (e) { while (true) {} } finally { while (true) {} }",
    ) else {
        cl.Close(e)
        return
    }
    var no_ex: ?AgentExitEntry = none
    ex_set := ag_set.Wait(&*e, st.io) else { no_ex }
    st.set_elapsed_ns = native.MonotonicNowNs() -% t0
    ag_set.Close()
    if ex := ex_set {
        st.set_reason = ex.exit.reason
    }

    // 2. Large-object OOM inside try/catch/finally infinite loops.
    t1 := native.MonotonicNowNs()
    ag_lg := cl.SpawnEval(
        &*e,
        opts,
        "try { const a = []; for (let i = 0; ; i++) a.push(new Uint8Array(262144)); } catch (e) { while (true) {} } finally { while (true) {} }",
    ) else {
        cl.Close(e)
        return
    }
    ex_lg := ag_lg.Wait(&*e, st.io) else { no_ex }
    st.large_elapsed_ns = native.MonotonicNowNs() -% t1
    ag_lg.Close()
    if ex := ex_lg {
        st.large_reason = ex.exit.reason
    }

    // 3. Sibling agent runs cleanly on the same cluster after both hard OOMs.
    ag_sib := cl.SpawnEval(&*e, AgentSpawnOptions.Default(), "21 + 21;") else {
        cl.Close(e)
        return
    }
    ex_sib := ag_sib.Wait(&*e, st.io) else { no_ex }
    ag_sib.Close()
    if ex := ex_sib {
        st.sibling_ok = ex.exit.reason == agents.ExitReason.Returned &&
            word.IsInt32(ex.result_word) &&
            word.UnboxInt32(ex.result_word) == 42
    }

    cl.Close(e)
    st.live_res_after = e.LiveReservations()
    st.ok = true
}

test "hard Halo OOM is uncatchable and never enters catch/finally infinite loops" (sys: &System) {
    var st := RevB2State(
        a: sys.arena,
        io: sys.io,
        set_reason: agents.ExitReason.Returned,
        large_reason: agents.ExitReason.Returned,
        set_elapsed_ns: 0,
        large_elapsed_ns: 0,
        sibling_ok: false,
        live_res_after: -1,
        ok: false,
    )
    RunWithHeap[mut RevB2State](sys.arena, sys.heap, sys.io, Options.Default(), mut st, RunRevB2Body) else {
        Assert(false)
        return
    }
    Assert(st.ok)
    Assert(st.set_reason == agents.ExitReason.Memory)
    Assert(st.large_reason == agents.ExitReason.Memory)
    Assert(st.set_elapsed_ns < RevOomMaxElapsedNs)
    Assert(st.large_elapsed_ns < RevOomMaxElapsedNs)
    Assert(st.sibling_ok)
    Assert(st.live_res_after == 0)
}

// ---------------------------------------------------------------------------
// B-3: Heap-owned byte-bounded regex.ProgramCache reclamation under 8 MiB limit
// ---------------------------------------------------------------------------

struct RevB3Ctx {
    lockdown: bool
    hits: i32
    evictions: u64
    resident_bytes: u64
    heap_lost: bool
    ok: bool
}

RevB3EnterBody(w: mut Inside, ctx: mut RevB3Ctx) {
    w.SetHaloMemoryLimit(RevMemLimit8MiB)
    v := w.Eval(
        "b3_regex_churn.js",
        "let hits = 0; const pad = 'a'.repeat(1000); const subj = 'a'.repeat(500) + '0123456789'; for (let i = 0; i < 2000; i++) { const re = new RegExp(pad + i); if (re.test('x')) hits++; if (re.test(subj)) hits++; } hits;",
    ) else { word.BoxInt32(-1) }
    ctx.hits = if word.IsInt32(v) { word.UnboxInt32(v) } else { -1 }
    ctx.evictions = w.RegexCacheEvictions()
    ctx.resident_bytes = w.RegexCacheResidentBytes()
    ctx.heap_lost = w.HeapLost()
    ctx.ok = true
}

struct RevB3State {
    a: &Arena
    lockdown_ctx: RevB3Ctx
    jit_ctx: RevB3Ctx
    live_res_after: int
}

RunRevB3Body(e: mut Engine, sc: &Scope, st: mut RevB3State) {
    _ = sc
    var c_lock := ClusterOptions.Default()
    c_lock.preset = ClusterPreset.Micro
    c_lock.lockdown = true
    var cl1 := e.NewCluster(st.a, c_lock) else { return }
    _ = cl1.EnterWith(&*e, st.a, none, none, mut st.lockdown_ctx, RevB3EnterBody) else {
        cl1.Close(e)
        return
    }
    cl1.Close(e)

    var c_jit := ClusterOptions.Default()
    c_jit.preset = ClusterPreset.Micro
    c_jit.lockdown = false
    var cl2 := e.NewCluster(st.a, c_jit) else { return }
    _ = cl2.EnterWith(&*e, st.a, none, none, mut st.jit_ctx, RevB3EnterBody) else {
        cl2.Close(e)
        return
    }
    cl2.Close(e)
    st.live_res_after = e.LiveReservations()
}

test "regex.ProgramCache reclaims evicted entries under 8 MiB memory_limit without leak or OOM" (sys: &System) {
    var st := RevB3State(
        a: sys.arena,
        lockdown_ctx: RevB3Ctx(lockdown: true, hits: -1, evictions: 0, resident_bytes: 0, heap_lost: true, ok: false),
        jit_ctx: RevB3Ctx(lockdown: false, hits: -1, evictions: 0, resident_bytes: 0, heap_lost: true, ok: false),
        live_res_after: -1,
    )
    RunWithHeap[mut RevB3State](sys.arena, sys.heap, sys.io, Options.Default(), mut st, RunRevB3Body) else {
        Assert(false)
        return
    }
    Assert(st.lockdown_ctx.ok && !st.lockdown_ctx.heap_lost && st.lockdown_ctx.hits == 0)
    Assert(st.lockdown_ctx.evictions >= RevRegexMinEvictions)
    Assert(st.lockdown_ctx.resident_bytes <= regex.DefaultCacheMaxBytes)
    Assert(st.jit_ctx.ok && !st.jit_ctx.heap_lost && st.jit_ctx.hits == 0)
    Assert(st.jit_ctx.evictions >= RevRegexJitMinEvictions)
    Assert(st.jit_ctx.resident_bytes <= regex.DefaultCacheMaxBytes)
    Assert(st.live_res_after == 0)
}

// ---------------------------------------------------------------------------
// B-4: FreezeIntrinsics covers all 9 lazy generator/async primordials, unscopables, & full table
// ---------------------------------------------------------------------------

const RevB4AuditJs: str = "function checkFrozen(name, obj) { if (!obj || (typeof obj !== 'object' && typeof obj !== 'function')) return 'missing:' + name; if (!Object.isFrozen(obj)) return 'not-frozen:' + name; obj.__pwn_sloppy = 1; if (Object.prototype.hasOwnProperty.call(obj, '__pwn_sloppy')) return 'sloppy-mut:' + name; let threw = false; try { (function() { 'use strict'; obj.__pwn_strict = 1; })(); } catch (e) { threw = (e instanceof TypeError); } if (!threw) return 'strict-no-throw:' + name; return 'ok'; } const afProto = Object.getPrototypeOf(async function(){}); const gfProto = Object.getPrototypeOf(function*(){}); const genProto = Object.getPrototypeOf(Object.getPrototypeOf((function*(){})())); const agfProto = Object.getPrototypeOf(async function*(){}); const agenProto = Object.getPrototypeOf(Object.getPrototypeOf((async function*(){})())); const aiterProto = Object.getPrototypeOf(agenProto); const iterProto = Object.getPrototypeOf(genProto); const targets = [['AsyncFunction.prototype', afProto], ['AsyncFunction', afProto.constructor], ['GeneratorFunction.prototype', gfProto], ['GeneratorFunction', gfProto.constructor], ['GeneratorPrototype', genProto], ['GeneratorPrototype==gfProto.prototype', gfProto.prototype], ['AsyncGeneratorFunction.prototype', agfProto], ['AsyncGeneratorFunction', agfProto.constructor], ['AsyncGeneratorPrototype', agenProto], ['AsyncGeneratorPrototype==agfProto.prototype', agfProto.prototype], ['AsyncIteratorPrototype', aiterProto], ['IteratorPrototype', iterProto], ['Array.prototype[Symbol.unscopables]', Array.prototype[Symbol.unscopables]], ['WebAssembly', WebAssembly], ['WebAssembly.CompileError.prototype', WebAssembly.CompileError.prototype], ['WebAssembly.LinkError.prototype', WebAssembly.LinkError.prototype], ['WebAssembly.RuntimeError.prototype', WebAssembly.RuntimeError.prototype], ['WebAssembly.Memory.prototype', WebAssembly.Memory.prototype], ['DisposableStack.prototype', DisposableStack.prototype], ['AsyncDisposableStack.prototype', AsyncDisposableStack.prototype]]; if (typeof Temporal !== 'undefined' && Temporal.Instant) targets.push(['Temporal.Instant.prototype', Temporal.Instant.prototype]); let failIdx = 0; for (let i = 0; i < targets.length; i++) { if (checkFrozen(targets[i][0], targets[i][1]) !== 'ok') { failIdx = i + 1; break; } } failIdx;"

struct RevB4Ctx {
    fail_idx: i32
    ok: bool
}

RevB4EnterBody(w: mut Inside, ctx: mut RevB4Ctx) {
    v := w.Eval("b4_freeze.js", RevB4AuditJs) else { word.BoxInt32(-1) }
    ctx.fail_idx = if word.IsInt32(v) { word.UnboxInt32(v) } else { -1 }
    ctx.ok = true
}

struct RevB4State {
    a: &Arena
    io: Io
    enter_ctx: RevB4Ctx
    spawn_fail_idx: i32
    spawn_ok: bool
}

RunRevB4Body(e: mut Engine, sc: &Scope, st: mut RevB4State) {
    _ = sc
    var copts := ClusterOptions.Default()
    copts.preset = ClusterPreset.Micro
    copts.freeze_intrinsics = true
    var cl := e.NewCluster(st.a, copts) else { return }

    _ = cl.EnterWith(&*e, st.a, none, none, mut st.enter_ctx, RevB4EnterBody) else {
        cl.Close(e)
        return
    }

    ag := cl.SpawnEval(&*e, AgentSpawnOptions.Default(), RevB4AuditJs) else {
        cl.Close(e)
        return
    }
    var no_ex: ?AgentExitEntry = none
    ex := ag.Wait(&*e, st.io) else { no_ex }
    ag.Close()
    if entry := ex {
        st.spawn_ok = entry.exit.reason == agents.ExitReason.Returned
        st.spawn_fail_idx = if word.IsInt32(entry.result_word) { word.UnboxInt32(entry.result_word) } else { -1 }
    }
    cl.Close(e)
}

test "FreezeIntrinsics freezes all 9 lazy generator/async primordials, unscopables, and full table" (sys: &System) {
    var st := RevB4State(
        a: sys.arena,
        io: sys.io,
        enter_ctx: RevB4Ctx(fail_idx: -1, ok: false),
        spawn_fail_idx: -1,
        spawn_ok: false,
    )
    RunWithHeap[mut RevB4State](sys.arena, sys.heap, sys.io, Options.Default(), mut st, RunRevB4Body) else {
        Assert(false)
        return
    }
    Assert(st.enter_ctx.ok && st.enter_ctx.fail_idx == 0)
    Assert(st.spawn_ok && st.spawn_fail_idx == 0)
}

// ---------------------------------------------------------------------------
// B-5: Replay guards against dead/OOM agents, unpins deferred roots, enforces queue caps
// ---------------------------------------------------------------------------

RevB5AlwaysDefer(host: ?dyn.SharedRef, ctx: u64, ev: ReplayEvent): ReplayDecision {
    _ = host
    _ = ctx
    _ = ev
    return ReplayDecision.Defer
}

RevB5AlwaysProceed(host: ?dyn.SharedRef, ctx: u64, ev: ReplayEvent): ReplayDecision {
    _ = host
    _ = ctx
    _ = ev
    return ReplayDecision.Proceed
}

mut view struct RevB5Observer {
    delivered: atomic.Atomic[u32]
}

RevB5RecordOnEvent(host: ?dyn.SharedRef, ctx: u64, ev: ReplayEvent) {
    _ = ctx
    _ = ev
    h := host else { return }
    if !h.Is[RevB5Observer]() {
        return
    }
    _ = h.Get[RevB5Observer]().delivered.FetchAdd(1, atomic.AcqRel)
}

RevB5RecordHandler(sess: mut SpawnAgentSession, w: mut Inside, rec: &agents.InboxRecord, ctx: u64) {
    _ = w
    _ = rec
    _ = ctx
    // Must NEVER execute after OOM; mark sentinel result if invoked.
    sess.SetResult(word.BoxInt32(-99))
}

RevB5OomReceiverWorker(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = arg
    if !sess.BeginJob() {
        return
    }
    var obs := RevB5Observer(delivered: atomic.Atomic[u32].New(0))
    sess.SetRecordHandler(some(RevB5RecordHandler), 0)
    defer_hooks := some(ReplayHooks(
        host: none,
        ctx: 0,
        on_event: none,
        before_deliver: some(RevB5AlwaysDefer),
    ))
    // Wait until sender's message arrives and is buffered into `deferred_inbox`.
    shooks := agents.SchedulerHooks.Default()
    deadline := native.MonotonicNowNs() +% RevInboxWaitNs
    for sess.DeferredInboxCount() == 0 && native.MonotonicNowNs() < deadline {
        _ = sess.DrainInboxWith(mut *w, defer_hooks)
        if sess.DeferredInboxCount() > 0 {
            break
        }
        _ = shooks.park_fn(shooks.ctx, sess.slot.ParkWaker(), some(deadline))
    }
    if sess.DeferredInboxCount() != 1 {
        sess.SetResult(word.BoxInt32(-101))
        _ = sess.EndJob(&*w)
        return
    }
    // Trigger hard Halo OOM so the agent heap is lost.
    _ = w.Eval("b5_oom.js", "const s = new Set(); for (let i = 0; ; i++) s.add(i);") else { word.Undefined }
    if !w.HeapLost() {
        sess.SetResult(word.BoxInt32(-102))
        _ = sess.EndJob(&*w)
        return
    }
    // Switch barrier to Proceed and attempt delivery: MUST deliver 0 records into the dead/OOM'd agent!
    allow_hooks := some(ReplayHooks(
        host: some(dyn.SharedRef.Of(&obs)),
        ctx: 0,
        on_event: some(RevB5RecordOnEvent),
        before_deliver: some(RevB5AlwaysProceed),
    ))
    d1 := sess.DrainInboxWith(mut *w, allow_hooks)
    d2 := sess.DrainInbox(mut *w)
    if d1 != 0 || d2 != 0 || sess.ReceivedCount() != 0 || obs.delivered.Load(atomic.Acquire) != 0 {
        sess.SetResult(word.BoxInt32(-103))
    } else {
        sess.SetResult(word.BoxInt32(1))
    }
    _ = sess.EndJob(&*w)
}

RevB5SenderWorker(w: mut Inside, sess: mut SpawnAgentSession, target_sig: u64) {
    if !sess.BeginJob() {
        return
    }
    target := agents.NewAgentId(sess.Id().cluster, agents.SignifierSlot(target_sig), target_sig)
    payload := "never-deliver".AsBytes()
    _ = sess.PostBytesWithIdTo(target, RevInboxDeferId, payload, RevInboxAcctBytes, false)
    sess.SetResult(word.BoxInt32(1))
    _ = sess.EndJob(&*w)
}

struct RevB5PinCtx {
    clear_ok: bool
    cap_count: int
    cap_overflow_failed: int
    abort_dropped: int
    pins_after_abort_ok: bool
    ok: bool
}

RevB5PinAndCapBody(w: mut Inside, ctx: mut RevB5PinCtx) {
    base_pins := w.ActivePinnedRootCount()
    p1 := w.NewPromiseWithId(1) else { return }
    defer w.ReleasePromise(p1)
    p2 := w.NewPromiseWithId(2) else { return }
    defer w.ReleasePromise(p2)
    after_handles_pins := w.ActivePinnedRootCount()

    // 1. Defer 2 promises, then clear replay hooks via SetReplayHooks(none): MUST unpin all deferred roots!
    w.ResolvePromise(&p1, word.BoxInt32(11)) else { return }
    w.ResolvePromise(&p2, word.BoxInt32(22)) else { return }
    pins_while_deferred := w.ActivePinnedRootCount()
    w.SetReplayHooks(none)
    ctx.clear_ok = pins_while_deferred > after_handles_pins &&
        w.DeferredPromiseCount() == 0 &&
        w.ActivePinnedRootCount() == after_handles_pins

    // 2. Re-install Defer hooks and push MaxDeferredReplayPromises + 4 entries: bounded at 4096, zero leak!
    w.SetReplayHooks(some(ReplayHooks(
        host: none,
        ctx: 0,
        on_event: none,
        before_deliver: some(RevB5AlwaysDefer),
    )))
    var overflow_failed := 0
    total_push := runtime.MaxDeferredReplayPromises + RevPromiseCapExtra
    for i in 0..total_push {
        w.ResolvePromise(&p1, word.BoxInt32(Trunc[i32](i))) else {
            overflow_failed += 1
        }
    }
    ctx.cap_count = w.DeferredPromiseCount()
    ctx.cap_overflow_failed = overflow_failed
    ctx.abort_dropped = w.AbortDeferredReplay()
    ctx.pins_after_abort_ok = w.DeferredPromiseCount() == 0 && w.ActivePinnedRootCount() == after_handles_pins

    // 3. Leave 2 deferred promises pending on exit so Inside.Close() drains and unpins them cleanly.
    w.ResolvePromise(&p1, word.BoxInt32(99)) else { return }
    w.ResolvePromise(&p2, word.BoxInt32(100)) else { return }
    ctx.ok = base_pins >= 0 && w.DeferredPromiseCount() == 2
}

struct RevB5State {
    a: &Arena
    io: Io
    oom_reason: agents.ExitReason
    dead_delivered: u32
    pin_ctx: RevB5PinCtx
    live_res_after: int
}

RunRevB5Body(e: mut Engine, sc: &Scope, st: mut RevB5State) {
    _ = sc
    var copts := ClusterOptions.Default()
    copts.preset = ClusterPreset.Micro
    var cl := e.NewCluster(st.a, copts) else { return }

    // Part A: Spawned receiver buffers deferred inbox record, OOMs, and MUST NOT deliver into dead heap.
    var ropts := AgentSpawnOptions.Default()
    ropts.memory_limit = RevMemLimit8MiB
    recv_ag := cl.SpawnAgent(&*e, ropts, 0, RevB5OomReceiverWorker) else {
        cl.Close(e)
        return
    }
    recv_sig := recv_ag.Ref().signifier
    send_ag := cl.SpawnAgent(&*e, AgentSpawnOptions.Default(), recv_sig, RevB5SenderWorker) else {
        _ = recv_ag.Terminate(&*e)
        recv_ag.Close()
        cl.Close(e)
        return
    }
    var no_ex: ?AgentExitEntry = none
    _ = send_ag.Wait(&*e, st.io) else { no_ex }
    send_ag.Close()
    if ex := (recv_ag.Wait(&*e, st.io) else { no_ex }) {
        st.oom_reason = ex.exit.reason
        if word.IsInt32(ex.result_word) && word.UnboxInt32(ex.result_word) == 1 {
            st.dead_delivered = 0
        }
    }
    recv_ag.Close()
    cl.Close(e)

    // Part B & C: Deferred promise unpinning on SetReplayHooks(none) / Inside.Close() and 4096 queue cap.
    var c2 := ClusterOptions.Default()
    c2.preset = ClusterPreset.Micro
    var cl2 := e.NewCluster(st.a, c2) else { return }
    defer_hooks := some(ReplayHooks(
        host: none,
        ctx: 0,
        on_event: none,
        before_deliver: some(RevB5AlwaysDefer),
    ))
    _ = cl2.EnterWithReplay(&*e, st.a, none, NoEnterHooks, defer_hooks, mut st.pin_ctx, RevB5PinAndCapBody) else {
        cl2.Close(e)
        return
    }
    cl2.Close(e)
    st.live_res_after = e.LiveReservations()
}

test "replay blocks delivery into OOM agents, unpins deferred roots, and enforces queue caps" (sys: &System) {
    var st := RevB5State(
        a: sys.arena,
        io: sys.io,
        oom_reason: agents.ExitReason.Returned,
        dead_delivered: 99,
        pin_ctx: RevB5PinCtx(clear_ok: false, cap_count: 0, cap_overflow_failed: 0, abort_dropped: 0, pins_after_abort_ok: false, ok: false),
        live_res_after: -1,
    )
    RunWithHeap[mut RevB5State](sys.arena, sys.heap, sys.io, Options.Default(), mut st, RunRevB5Body) else {
        Assert(false)
        return
    }
    Assert(st.oom_reason == agents.ExitReason.Memory)
    Assert(st.dead_delivered == 0)
    Assert(st.pin_ctx.ok)
    Assert(st.pin_ctx.clear_ok)
    Assert(st.pin_ctx.cap_count == runtime.MaxDeferredReplayPromises)
    Assert(st.pin_ctx.cap_overflow_failed == RevPromiseCapExtra)
    Assert(st.pin_ctx.abort_dropped == runtime.MaxDeferredReplayPromises)
    Assert(st.pin_ctx.pins_after_abort_ok)
    Assert(st.live_res_after == 0)
}

// ---------------------------------------------------------------------------
// B-6: Unified Halo + SharedArrayBuffer + WebAssembly.Memory budget enforcement
// ---------------------------------------------------------------------------

const RevB6AuditJs: str = "let ok = 0; try { new SharedArrayBuffer(16 * 1024 * 1024); } catch (e) { if (e instanceof RangeError) ok |= 1; } try { new WebAssembly.Memory({ initial: 256 }); } catch (e) { if (e instanceof RangeError) ok |= 2; } try { new WebAssembly.Memory({ initial: 256, maximum: 256, shared: true }); } catch (e) { if (e instanceof RangeError) ok |= 4; } const m = new WebAssembly.Memory({ initial: 32, maximum: 256 }); try { m.grow(200); } catch (e) { if (e instanceof RangeError && m.buffer.byteLength === 32 * 65536) ok |= 8; } const sab5 = new SharedArrayBuffer(5 * 1024 * 1024); if (sab5.byteLength === 5 * 1024 * 1024) { try { new WebAssembly.Memory({ initial: 80 }); } catch (e) { if (e instanceof RangeError) ok |= 16; } } ok;"

const RevB6ExpectedMask: i32 = 31

struct RevB6Ctx {
    lockdown: bool
    mask: i32
    total_budgeted: u64
    ok: bool
}

RevB6InnerBody(w: mut Inside, ctx: mut RevB6Ctx) {
    w.SetHaloMemoryLimit(RevMemLimit8MiB)
    v := w.Eval("b6_budget.js", RevB6AuditJs) else { word.BoxInt32(-1) }
    ctx.mask = if word.IsInt32(v) { word.UnboxInt32(v) } else { -1 }
    ctx.total_budgeted = w.TotalBudgetedBytes()
    ctx.ok = true
}

RevB6EnterBody(w: mut Inside, ctx: mut RevB6Ctx) {
    RunWithLiveTier[RevB6Ctx](w, w.env.pk, ctx.lockdown, rt.TierMode.Default, cpu.Read(), 1, 0, false, none, ctx, RevB6InnerBody)
}

struct RevB6State {
    a: &Arena
    io: Io
    jit_ctx: RevB6Ctx
    lockdown_ctx: RevB6Ctx
    coupled_halo_reason: agents.ExitReason
    live_res_after: int
}

RunRevB6Body(e: mut Engine, sc: &Scope, st: mut RevB6State) {
    _ = sc
    // 1. Non-lockdown (guarded WasmHooks.AllocMem / GrowMem + SAB).
    var c_jit := ClusterOptions.Default()
    c_jit.preset = ClusterPreset.Micro
    c_jit.shared_memory = true
    c_jit.lockdown = false
    var cl1 := e.NewCluster(st.a, c_jit) else { return }
    _ = cl1.EnterWith(&*e, st.a, none, none, mut st.jit_ctx, RevB6EnterBody) else {
        cl1.Close(e)
        return
    }

    // 2. Coupled anti-2x-budget on SpawnEval: 5 MiB SAB + 6 MiB Halo Uint8Arrays -> ExitReason.Memory!
    var sopts := AgentSpawnOptions.Default()
    sopts.memory_limit = RevMemLimit8MiB
    sopts.verify_hv1 = true
    ag := cl1.SpawnEval(
        &*e,
        sopts,
        "const sab = new SharedArrayBuffer(5 * 1024 * 1024); const a = []; for (let i = 0; i < 96; i++) a.push(new Uint8Array(65536)); sab.byteLength + a.length;",
    ) else {
        cl1.Close(e)
        return
    }
    var no_ex: ?AgentExitEntry = none
    if ex := (ag.Wait(&*e, st.io) else { no_ex }) {
        st.coupled_halo_reason = ex.exit.reason
    }
    ag.Close()
    cl1.Close(e)

    // 3. Lockdown (DataStore WebAssembly.Memory fallback + SAB).
    var c_lock := ClusterOptions.Default()
    c_lock.preset = ClusterPreset.Micro
    c_lock.shared_memory = true
    c_lock.lockdown = true
    var cl2 := e.NewCluster(st.a, c_lock) else { return }
    _ = cl2.EnterWith(&*e, st.a, none, none, mut st.lockdown_ctx, RevB6EnterBody) else {
        cl2.Close(e)
        return
    }
    cl2.Close(e)
    st.live_res_after = e.LiveReservations()
}

test "unified Halo + SharedArrayBuffer + WebAssembly.Memory budget enforces memory_limit" (sys: &System) {
    var st := RevB6State(
        a: sys.arena,
        io: sys.io,
        jit_ctx: RevB6Ctx(lockdown: false, mask: 0, total_budgeted: 0, ok: false),
        lockdown_ctx: RevB6Ctx(lockdown: true, mask: 0, total_budgeted: 0, ok: false),
        coupled_halo_reason: agents.ExitReason.Returned,
        live_res_after: -1,
    )
    RunWithHeap[mut RevB6State](sys.arena, sys.heap, sys.io, Options.Default(), mut st, RunRevB6Body) else {
        Assert(false)
        return
    }
    Assert(st.jit_ctx.ok && st.jit_ctx.mask == RevB6ExpectedMask)
    Assert(st.jit_ctx.total_budgeted >= RevMemFiveMiB)
    Assert(st.lockdown_ctx.ok && st.lockdown_ctx.mask == RevB6ExpectedMask)
    Assert(st.lockdown_ctx.total_budgeted >= RevMemFiveMiB)
    Assert(st.coupled_halo_reason == agents.ExitReason.Memory)
    Assert(st.live_res_after == 0)
}
