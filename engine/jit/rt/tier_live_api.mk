// Why: Embedders, runtime helpers, and debugger hooks need safe APIs to trigger tier-up, manage agent overlays, run code GC, and invalidate debugged functions.
// What: LiveTierUpHelios*, LiveTierRegisterAgent, LiveTierSafepoint, LiveTierClearAgentOverlay, LiveTierUnregisterAgent, LiveTierRetireCode, LiveTierCollectCodeGc, LiveTierInvalidateForDebug, and query helpers.
// How: Acquires LiveTierState through scoped Env/Cx validators, tracks per-agent overlay code ownership for safepoint epoch reclamation, and resets debugged entries back to Ray.

import helios
import layout
import oct_base.sync
import oct_exec.regex
import oct_exec.runtime
import oct_heap.cx
import oct_heap.trusted
import std.atomic
import std.raw

enum LiveHookOut {
    Ok(v: bool)
    Addr(v: uint)
    I32(v: i32)
    U32(v: u32)
    OptU32(v: ?u32)
    IntVal(v: int)
    StatsVal(v: LiveTierStats)
    Err(v: layout.CompileError)
    Resume(ok: bool, base: u64, fp: u64, pc: u32)
    ValidatePlan(ok: bool, code_index: u32, dep_cell: u32, on_validate: bool)
    ExitPlan(ok: bool, need_gc: bool, need_remat: bool, resume: LiveResumeEntry)
}

view struct LivePlainDispatch[A] {
    arg: &A
    body: fn(mut LiveTierState, &A): LiveHookOut
}

view struct LiveEnvDispatch[A] {
    arg: &A
    body: fn(mut runtime.Env, mut LiveTierState, &A): LiveHookOut
}

view struct LiveTierStateCall[D] {
    cx_check: ?&cx.Cx
    cluster_check: ?u32
    env_w: ?mut runtime.Env
    data: &D
    out: mut ?LiveHookOut
    dispatch: fn(?mut runtime.Env, mut LiveTierState, &D): LiveHookOut
}

WithLiveTierState[D](
    ctx: uint,
    cx_check: ?&cx.Cx,
    cluster_check: ?u32,
    env_w: ?mut runtime.Env,
    data: &D,
    dispatch: fn(?mut runtime.Env, mut LiveTierState, &D): LiveHookOut,
): ?LiveHookOut {
    if ctx == 0 || (ctx & 7) != 0 {
        return none
    }
    var ok := true
    if e := &env_w {
        if !e.pk.Pairs(&*e.s.agent_cx) {
            ok = false
        }
    }
    if !ok {
        return none
    }
    st_ro := RtRef[LiveTierState](ctx)
    if st_ro.magic != LiveTierMagic || st_ro.self_addr != ctx || st_ro.closed {
        return none
    }
    lock_ref := RtRef[atomic.Spin[u32]](raw.Addr(raw.Of(&st_ro.state_lock)))
    var g := lock_ref.Lock()
    defer g.Unlock()
    var out: ?LiveHookOut = none
    call := LiveTierStateCall[D](
        cx_check: cx_check,
        cluster_check: cluster_check,
        env_w: env_w,
        data: data,
        out: mut out,
        dispatch: dispatch,
    )
    RtWithMut[LiveTierState, LiveTierStateCall[D]](ctx, call, fn(st: mut LiveTierState, c: LiveTierStateCall[D]) {
        LiveTierStateCall(cx_check: cxc, cluster_check: clc, env_w: ew, data: d, out: o, dispatch: f) := c
        if st.closed {
            return
        }
        if cx_p := cxc {
            if !st.pk.Pairs(cx_p) && !st.code_gc.IsLiveAgent(cx_p.agent_id, raw.Addr(raw.Of(cx_p))) {
                return
            }
        }
        if cid := clc {
            if st.cfg.cluster_id != cid {
                return
            }
        }
        if e := &ew {
            if !e.pk.Pairs(&*e.s.agent_cx) || st.cfg.cluster_id != e.s.c.ClusterId() {
                return
            }
        }
        *o = some(f(ew, st, d))
    })
    return out
}

WithLiveTierRuntime[A](ctx: uint, arg: &A, body: fn(mut LiveTierState, &A): LiveHookOut): ?LiveHookOut {
    d := LivePlainDispatch[A](arg: arg, body: body)
    return WithLiveTierState[LivePlainDispatch[A]](ctx, none, none, none, &d,
        fn(unused: ?mut runtime.Env, st: mut LiveTierState, w: &LivePlainDispatch[A]): LiveHookOut {
            _ = unused
            return w.body(st, w.arg)
    })
}

WithLiveTierRuntimeCx[A](ctx: uint, c: &cx.Cx, arg: &A, body: fn(mut LiveTierState, &A): LiveHookOut): ?LiveHookOut {
    d := LivePlainDispatch[A](arg: arg, body: body)
    return WithLiveTierState[LivePlainDispatch[A]](ctx, some(c), none, none, &d,
        fn(unused: ?mut runtime.Env, st: mut LiveTierState, w: &LivePlainDispatch[A]): LiveHookOut {
            _ = unused
            return w.body(st, w.arg)
    })
}

WithLiveTierRuntimeEnvRead[A](env: &runtime.Env, arg: &A, body: fn(mut LiveTierState, &A): LiveHookOut): ?LiveHookOut {
    tier := env.tier else { return none }
    if !env.pk.Pairs(&*env.s.agent_cx) {
        return none
    }
    d := LivePlainDispatch[A](arg: arg, body: body)
    return WithLiveTierState[LivePlainDispatch[A]](tier.ctx, some(&*env.s.agent_cx), some(env.s.c.ClusterId()), none, &d,
        fn(unused: ?mut runtime.Env, st: mut LiveTierState, w: &LivePlainDispatch[A]): LiveHookOut {
            _ = unused
            return w.body(st, w.arg)
    })
}

WithLiveTierRuntimeEnv[A](ctx: uint, env: mut runtime.Env, arg: &A, body: fn(mut runtime.Env, mut LiveTierState, &A): LiveHookOut): ?LiveHookOut {
    tier := env.tier else { return none }
    if ctx == 0 || tier.ctx != ctx {
        return none
    }
    d := LiveEnvDispatch[A](arg: arg, body: body)
    return WithLiveTierState[LiveEnvDispatch[A]](ctx, none, none, some(env), &d,
        fn(env_opt: ?mut runtime.Env, st: mut LiveTierState, w: &LiveEnvDispatch[A]): LiveHookOut {
            e := env_opt else { return LiveHookOut.Ok(v: false) }
            return w.body(e, st, w.arg)
    })
}

struct LiveTierUpArgs {
    fn_index: u32
    mode: helios.PipelineMode
    profiles: []helios.SiteProfile
    dep_cell: u32
}

/// Compiles verified JS function `fn_index` (`O1` or `O2`) via `env.tier` and installs it live.
export LiveTierUpHelios(
    env: mut runtime.Env,
    fn_index: u32,
    mode: helios.PipelineMode,
    profiles: []helios.SiteProfile,
    dep_cell: u32,
): layout.CompileError!u32 {
    tier := env.tier else { fail layout.CompileError.Internal() }
    args := LiveTierUpArgs(fn_index: fn_index, mode: mode, profiles: profiles, dep_cell: dep_cell)
    out := WithLiveTierRuntimeEnv[LiveTierUpArgs](tier.ctx, env, &args,
        fn(e: mut runtime.Env, st: mut LiveTierState, a: &LiveTierUpArgs): LiveHookOut {
            idx := st.TierUpAndInstallHelios(e, a.fn_index, a.mode, a.profiles, a.dep_cell) else err {
                return LiveHookOut.Err(v: err)
            }
            return LiveHookOut.U32(v: idx)
    }) else { fail layout.CompileError.Internal() }
    return match out {
        .U32(v) { v }
        .Err(v: e) { fail e }
        _ { fail layout.CompileError.Internal() }
    }
}

struct LiveTierGraphArgs {
    fn_index: u32
    mode: helios.PipelineMode
    build: LiveGraphBuildFn
    dep_cell: u32
}

/// Compiles an explicit Helios graph (`O1` or `O2`) via `env.tier` and installs it for verified `fn_index`.
export LiveTierUpHeliosGraph(
    env: mut runtime.Env,
    fn_index: u32,
    mode: helios.PipelineMode,
    build: LiveGraphBuildFn,
    dep_cell: u32,
): layout.CompileError!u32 {
    tier := env.tier else { fail layout.CompileError.Internal() }
    args := LiveTierGraphArgs(fn_index: fn_index, mode: mode, build: build, dep_cell: dep_cell)
    out := WithLiveTierRuntimeEnv[LiveTierGraphArgs](tier.ctx, env, &args,
        fn(e: mut runtime.Env, st: mut LiveTierState, a: &LiveTierGraphArgs): LiveHookOut {
            idx := st.TierUpAndInstallHeliosGraph(e, a.fn_index, a.mode, a.build, a.dep_cell, false) else err {
                return LiveHookOut.Err(v: err)
            }
            return LiveHookOut.U32(v: idx)
    }) else { fail layout.CompileError.Internal() }
    return match out {
        .U32(v) { v }
        .Err(v: e) { fail e }
        _ { fail layout.CompileError.Internal() }
    }
}

/// Compiles an explicit Helios IR graph (`O1` or `O2`) for verified `fn_index` as agent-owned code,
/// installing it ONLY into the calling agent's `cx.tier_budget` overlay (never the cluster `CodeTable` function entry).
export LiveTierUpAgentHeliosGraph(
    env: mut runtime.Env,
    fn_index: u32,
    mode: helios.PipelineMode,
    build: LiveGraphBuildFn,
    dep_cell: u32,
): layout.CompileError!u32 {
    tier := env.tier else { fail layout.CompileError.Internal() }
    args := LiveTierGraphArgs(fn_index: fn_index, mode: mode, build: build, dep_cell: dep_cell)
    out := WithLiveTierRuntimeEnv[LiveTierGraphArgs](tier.ctx, env, &args,
        fn(e: mut runtime.Env, st: mut LiveTierState, a: &LiveTierGraphArgs): LiveHookOut {
            idx := st.TierUpAndInstallHeliosGraph(e, a.fn_index, a.mode, a.build, a.dep_cell, true) else err {
                return LiveHookOut.Err(v: err)
            }
            return LiveHookOut.U32(v: idx)
    }) else { fail layout.CompileError.Internal() }
    return match out {
        .U32(v) { v }
        .Err(v: e) { fail e }
        _ { fail layout.CompileError.Internal() }
    }
}

/// Registers the calling agent in `CodeGcState` so its `cx.tier_budget` overlay words count as live function
/// entries and participates in safepoint epochs across agents.
export LiveTierRegisterAgent(env: mut runtime.Env): bool {
    t := env.tier else { return false }
    if env.s.agent_cx.agent_id == 0 || !env.pk.Pairs(&*env.s.agent_cx) {
        return false
    }
    cx_addr := raw.Addr(raw.Of(&*env.s.agent_cx))
    out := WithLiveTierRuntimeEnv[uint](t.ctx, env, &cx_addr, fn(e: mut runtime.Env, st: mut LiveTierState, addr: &uint): LiveHookOut {
        return LiveHookOut.Ok(v: st.code_gc.RegisterAgent(e.s.agent_cx.agent_id, *addr))
    }) else { return false }
    return match out {
        .Ok(v) { v }
        _ { false }
    }
}

LiveTierState.MarkCodeRetired(&self, code_index: u32) {
    word_idx := Cast[int](code_index >> 6)
    if word_idx >= 0 && word_idx < self.retired_bits.Len() {
        bit := u64(1) << (code_index & 63)
        // release; pairs with the acquire in IsCodeRetiredLockFree
        _ = self.retired_bits[word_idx].FetchOr(bit, atomic.Release)
    }
}

LiveTierState.IsCodeRetiredLockFree(&self, code_index: u32): bool {
    word_idx := Cast[int](code_index >> 6)
    if word_idx < 0 || word_idx >= self.retired_bits.Len() {
        return false
    }
    bit := u64(1) << (code_index & 63)
    // acquire; pairs with the release in MarkCodeRetired
    return (self.retired_bits[word_idx].Load(atomic.Acquire) & bit) != 0
}

LiveTierState.RetireFnIndex(mut self, idx: int) {
    if idx < 0 || idx >= self.fns.Len() || self.fns[idx].retired {
        return
    }
    self.fns[idx].retired = true
    f := &self.fns[idx]
    self.MarkCodeRetired(f.code_index)
    fn_name := str.From(f.fn_name[0..Cast[int](f.fn_name_len)]) else { "oct:helios" }
    EtwEmitMethodEvent(
        self.etw_sink,
        self.etw_ctx,
        EtwMethodEventKind.Unload,
        f.range.start,
        Trunc[u32](f.range.end -% f.range.start),
        f.code_index,
        f.fn_index,
        f.fn_kind,
        fn_name,
    )
}

/// Marks a code-GC safepoint epoch pass for the calling agent.
export LiveTierSafepoint(env: mut runtime.Env): bool {
    t := env.tier else { return false }
    var unused: u32 = 0
    out := WithLiveTierRuntimeEnv[u32](t.ctx, env, &unused, fn(e: mut runtime.Env, st: mut LiveTierState, u: &u32): LiveHookOut {
        _ = u
        aid := e.s.agent_cx.agent_id
        st.code_gc.AgentSafepoint(aid)
        // Synchronize live overlay bindings with the calling agent's actual `cx.tier_budget` words.
        var bi := st.agent_overlays.Len()
        for bi > 0 {
            bi -= 1
            b := st.agent_overlays[bi]
            if b.agent_id == aid {
                cur_addr := AgentOverlayRead(&*e.s.agent_cx, e.pk, b.fn_index)
                if cur_addr != b.entry_addr {
                    _ = st.code_gc.SyncOverlay(aid, b.fn_index, cur_addr)
                    if idx := st.FindFnByCodeIndex(b.code_index) {
                        st.RetireFnIndex(idx)
                    }
                    if cur_addr == 0 {
                        _ = st.agent_overlays.Remove(bi)
                    } else {
                        st.agent_overlays[bi].entry_addr = cur_addr
                    }
                }
            }
        }
        return LiveHookOut.Ok(v: true)
    }) else { return false }
    return match out {
        .Ok(v) { v }
        _ { false }
    }
}

/// Clears the calling agent's overlay word for `fn_index` and retires its agent-owned code object.
export LiveTierClearAgentOverlay(env: mut runtime.Env, fn_index: u32): bool {
    t := env.tier else { return false }
    out := WithLiveTierRuntimeEnv[u32](t.ctx, env, &fn_index, fn(e: mut runtime.Env, st: mut LiveTierState, fi: &u32): LiveHookOut {
        aid := e.s.agent_cx.agent_id
        if !AgentOverlayWrite(&*e.s.agent_cx, e.pk, *fi, 0) {
            return LiveHookOut.Ok(v: false)
        }
        st.ClearFnOverlayBinding(aid, *fi)
        _ = st.code_gc.SyncOverlay(aid, *fi, 0)
        for i in 0..st.fns.Len() {
            if st.fns[i].owner_agent == aid && st.fns[i].fn_index == *fi {
                st.RetireFnIndex(i)
            }
        }
        return LiveHookOut.Ok(v: true)
    }) else { return false }
    return match out {
        .Ok(v) { v }
        _ { false }
    }
}

/// Unregisters the calling agent on exit, clearing its overlay words and retiring all code owned by it.
export LiveTierUnregisterAgent(env: mut runtime.Env): int {
    t := env.tier else { return 0 }
    var unused: u32 = 0
    out := WithLiveTierRuntimeEnv[u32](t.ctx, env, &unused, fn(e: mut runtime.Env, st: mut LiveTierState, u: &u32): LiveHookOut {
        _ = u
        aid := e.s.agent_cx.agent_id
        AgentOverlayClearAll(&*e.s.agent_cx, e.pk, e.code.AllocatedCount())
        st.ClearAgentOverlayBindings(aid)
        for i in 0..st.fns.Len() {
            if st.fns[i].owner_agent == aid {
                st.RetireFnIndex(i)
            }
        }
        retired := st.code_gc.UnregisterAgent(aid)
        return LiveHookOut.IntVal(v: retired)
    }) else { return 0 }
    return match out {
        .IntVal(v) { v }
        _ { 0 }
    }
}

/// Explicitly retires `code_index` under code GC.
export LiveTierRetireCode(env: mut runtime.Env, code_index: u32): bool {
    t := env.tier else { return false }
    out := WithLiveTierRuntimeEnv[u32](t.ctx, env, &code_index, fn(e: mut runtime.Env, st: mut LiveTierState, ci: &u32): LiveHookOut {
        _ = e
        if idx := st.FindFnByCodeIndex(*ci) {
            st.RetireFnIndex(idx)
        }
        return LiveHookOut.Ok(v: st.code_gc.RetireCode(*ci))
    }) else { return false }
    return match out {
        .Ok(v) { v }
        _ { false }
    }
}

/// Runs a code-GC scan across cluster `CodeTable` function entries, all live agents' `cx.tier_budget` overlay words,
/// and `active_code_indices`, freeing eligible retired `CodeTable` entries and returning how many were freed.
export LiveTierCollectCodeGc(env: mut runtime.Env, active_code_indices: []u32): int {
    t := env.tier else { return 0 }
    out := WithLiveTierRuntimeEnv[[]u32](t.ctx, env, &active_code_indices, fn(e: mut runtime.Env, st: mut LiveTierState, active: &[]u32): LiveHookOut {
        aid := e.s.agent_cx.agent_id
        st.code_gc.AgentSafepoint(aid)
        // Collect live cluster function-entry code indices (fail closed on OOM).
        var table_codes := List[u32].New(st.a)
        n_committed := e.code.CommittedLen()
        var fi: u32 = 0
        for fi < n_committed {
            if entry := e.code.GetFunction(fi) {
                if entry.Kind() != trusted.CodeKindRay && entry.Kind() != trusted.CodeKindNative {
                    table_codes.Push(entry.CodeIndex()) else {
                        return LiveHookOut.IntVal(v: 0)
                    }
                }
            }
            fi += 1
        }
        // Scan real `cx.tier_budget` overlay words across every live registered agent.
        alloc_cnt := e.code.AllocatedCount()
        gc_fn_end := st.code_gc.MaxFnEnd()
        scan_limit := if alloc_cnt > gc_fn_end { alloc_cnt } else { gc_fn_end }
        var overlay_addrs := List[u64].New(st.a)
        for ag in st.code_gc.Agents() {
            if ag.alive && ag.cx_addr != 0 {
                if !AgentOverlayCollectCx(ag.cx_addr, scan_limit, mut overlay_addrs) {
                    return LiveHookOut.IntVal(v: 0)
                }
            }
        }
        reclaimed := st.code_gc.CollectReclaimable(st.a, table_codes.Items(), overlay_addrs.Items(), *active) else {
            return LiveHookOut.IntVal(v: 0)
        }
        // Synchronize live runtime metadata and overlay cache with retired/freed entries.
        n_entries := st.code_gc.Entries().Len()
        for gi in 0..n_entries {
            ge := st.code_gc.Entries()[gi]
            if ge.retired {
                if idx := st.FindFnByCodeIndex(ge.code_index) {
                    st.RetireFnIndex(idx)
                }
                var bi := st.agent_overlays.Len()
                for bi > 0 {
                    bi -= 1
                    if st.agent_overlays[bi].code_index == ge.code_index {
                        _ = st.agent_overlays.Remove(bi)
                    }
                }
            }
        }
        var freed_n := 0
        for ci in reclaimed {
            if idx := st.FindFnByCodeIndex(ci) {
                if st.fns[idx].dep_cell != 0 {
                    _ = e.realm.InvalidateAssumption(st.fns[idx].dep_cell, 1)
                }
                st.RetireFnIndex(idx)
                st.fns[idx].freed = true
            }
            if e.code.FreeEntry(ci) {
                freed_n += 1
            }
        }
        return LiveHookOut.IntVal(v: freed_n)
    }) else { return 0 }
    return match out {
        .IntVal(v) { v }
        _ { 0 }
    }
}

struct LiveLedgerQuery {
    fn_index: u32
    offset: u32
}

/// Reads the current cluster ledger bitmask for `(fn_index, offset)` (0 if nothing recorded).
export LiveTierLedgerWord(env: &runtime.Env, fn_index: u32, offset: u32): u32 {
    q := LiveLedgerQuery(fn_index: fn_index, offset: offset)
    out := WithLiveTierRuntimeEnvRead[LiveLedgerQuery](env, &q, fn(st: mut LiveTierState, arg: &LiveLedgerQuery): LiveHookOut {
        return LiveHookOut.U32(v: st.ledger.ReadWord(arg.fn_index, arg.offset))
    }) else { return 0 }
    return match out {
        .U32(v) { v }
        _ { 0 }
    }
}

/// Configures optional moving nursery GC checks inside live `Validate` and `Exit` shims.
export LiveTierSetGcPolicy(env: &runtime.Env, policy: LiveTierGcPolicy): bool {
    out := WithLiveTierRuntimeEnvRead[LiveTierGcPolicy](env, &policy,
        fn(st: mut LiveTierState, p: &LiveTierGcPolicy): LiveHookOut {
            st.gc_policy = *p
            return LiveHookOut.Ok(v: true)
    }) else { return false }
    return match out {
        .Ok(v) { v }
        _ { false }
    }
}

/// Configures the live tiering policy mode on `env.tier` (`default`, `ray`, `glint-first`, `helios-o1-forced`, `helios-o2-forced`).
export LiveTierSetMode(env: &runtime.Env, mode: TierMode): bool {
    out := WithLiveTierRuntimeEnvRead[TierMode](env, &mode,
        fn(st: mut LiveTierState, m: &TierMode): LiveHookOut {
            st.tier_mode = *m
            // release; pairs with the acquire in LiveTierOnHot
            st.tier_mode_atomic.Store(u32(u8(*m)), atomic.Release)
            return LiveHookOut.Ok(v: true)
    }) else { return false }
    return match out {
        .Ok(v) { v }
        _ { false }
    }
}

struct LiveEtwSinkArg {
    sink: ?EtwMethodSink
    ctx: uint
}

/// Attaches or clears an optional ETW method-event capture sink via `env.tier`.
export LiveTierSetEtwSink(env: &runtime.Env, sink: ?EtwMethodSink, ctx: uint): bool {
    arg := LiveEtwSinkArg(sink: sink, ctx: ctx)
    out := WithLiveTierRuntimeEnvRead[LiveEtwSinkArg](env, &arg,
        fn(st: mut LiveTierState, a: &LiveEtwSinkArg): LiveHookOut {
            st.etw_sink = a.sink
            st.etw_ctx = a.ctx
            return LiveHookOut.Ok(v: true)
    }) else { return false }
    return match out {
        .Ok(v) { v }
        _ { false }
    }
}

/// Reads current `LiveTierStats` through `env.tier`, or `none` when no tier runtime is attached.
export LiveTierStatsOf(env: &runtime.Env): ?LiveTierStats {
    out := WithLiveTierRuntimeEnvRead[u32](env, &0,
        fn(st: mut LiveTierState, unused: &u32): LiveHookOut {
            _ = unused
            return LiveHookOut.StatsVal(v: st.Stats())
    }) else { return none }
    return match out {
        .StatsVal(v) { some(v) }
        _ { none }
    }
}

/// Returns the installed Helios code index for `fn_index`, or `none`.
export LiveTierCodeIndexOf(env: &runtime.Env, fn_index: u32): ?u32 {
    out := WithLiveTierRuntimeEnvRead[u32](env, &fn_index,
        fn(st: mut LiveTierState, idx: &u32): LiveHookOut {
            return LiveHookOut.OptU32(v: st.CodeIndexOf(*idx))
    }) else { return none }
    return match out {
        .OptU32(v) { v }
        _ { none }
    }
}

/// Returns the number of `fn_index` entries queued via `TierHooks.OnBudget`.
export LiveTierBudgetQueueLen(env: &runtime.Env): int {
    out := WithLiveTierRuntimeEnvRead[u32](env, &0,
        fn(st: mut LiveTierState, unused: &u32): LiveHookOut {
            _ = unused
            return LiveHookOut.IntVal(v: st.budget_queue.Len())
    }) else { return 0 }
    return match out {
        .IntVal(v) { v }
        _ { 0 }
    }
}

struct LiveTierJobArgs {
    fn_index: u32
    mode: helios.PipelineMode
    dep_cell: u32
}

/// Stages a `WorkerStep` job plan on the attached live `TierRuntime`.
export LiveTierStageWorkerJob(env: &runtime.Env, fn_index: u32, mode: helios.PipelineMode, dep_cell: u32): bool {
    args := LiveTierJobArgs(fn_index: fn_index, mode: mode, dep_cell: dep_cell)
    out := WithLiveTierRuntimeEnvRead[LiveTierJobArgs](env, &args,
        fn(st: mut LiveTierState, a: &LiveTierJobArgs): LiveHookOut {
            st.StageWorkerJob(a.fn_index, a.mode, a.dep_cell)
            return LiveHookOut.Ok(v: true)
    }) else { return false }
    return match out {
        .Ok(v) { v }
        _ { false }
    }
}

/// True once the staged worker job finished via `TierHooks.WorkerStep`.
export LiveTierWorkerJobDone(env: &runtime.Env): bool {
    out := WithLiveTierRuntimeEnvRead[u32](env, &0,
        fn(st: mut LiveTierState, unused: &u32): LiveHookOut {
            _ = unused
            return LiveHookOut.Ok(v: st.step_plan.done)
    }) else { return false }
    return match out {
        .Ok(v) { v }
        _ { false }
    }
}

struct LiveTierRxStageArgs {
    bytes: []u8
}

/// Copies and stages an input byte slice on the attached live `TierRuntime`, returning its token for `RunRegex`.
export LiveTierStageRxInput(env: &runtime.Env, bytes: []u8): uint {
    args := LiveTierRxStageArgs(bytes: bytes)
    out := WithLiveTierRuntimeEnvRead[LiveTierRxStageArgs](env, &args,
        fn(st: mut LiveTierState, a: &LiveTierRxStageArgs): LiveHookOut {
            return LiveHookOut.Addr(v: st.StageRxInput(a.bytes))
    }) else { return 0 }
    return match out {
        .Addr(v) { v }
        _ { uint(0) }
    }
}

struct LiveTierRxInstallArgs {
    pat_id: u32
    prog: &regex.Program
    sticky: bool
    step_limit: u64
    slice_budget: i64
}

/// Compiles `&prog` via `CompileRegexProgram` and installs it under `pat_id` on the attached live `TierRuntime`.
export LiveTierCompileAndInstallRegex(
    env: mut runtime.Env,
    pat_id: u32,
    prog: &regex.Program,
    sticky: bool,
    step_limit: u64,
    slice_budget: i64,
): layout.CompileError!void {
    tier := env.tier else { fail layout.CompileError.Internal() }
    args := LiveTierRxInstallArgs(
        pat_id: pat_id,
        prog: prog,
        sticky: sticky,
        step_limit: step_limit,
        slice_budget: slice_budget,
    )
    out := WithLiveTierRuntimeEnv[LiveTierRxInstallArgs](tier.ctx, env, &args,
        fn(e: mut runtime.Env, st: mut LiveTierState, a: &LiveTierRxInstallArgs): LiveHookOut {
            st.CompileAndInstallRegexWith(mut *e.code, a.pat_id, a.prog, a.sticky, a.step_limit, a.slice_budget) else err {
                return LiveHookOut.Err(v: err)
            }
            return LiveHookOut.Ok(v: true)
    }) else { fail layout.CompileError.Internal() }
    match out {
        .Ok(v: _) {}
        .Err(v: e) { fail e }
        _ { fail layout.CompileError.Internal() }
    }
}

// Exact per-`fn_index` debug-disabled set helpers.
LiveTierState.IsDebugDisabled(&self, fn_index: u32): bool {
    for fi in self.debug_disabled.Items() {
        if fi == fn_index {
            return true
        }
    }
    return false
}

LiveTierState.MarkDebugDisabled(mut self, fn_index: u32) {
    if !self.IsDebugDisabled(fn_index) {
        self.debug_disabled.Push(fn_index) else {}
    }
}

LiveTierState.UnmarkDebugDisabled(mut self, fn_index: u32) {
    var i := self.debug_disabled.Len()
    for i > 0 {
        i -= 1
        if self.debug_disabled[i] == fn_index {
            _ = self.debug_disabled.Remove(i)
        }
    }
}

LiveTierState.HasDebugDisabledAtHotSlot(&self, hslot: u32): bool {
    for fi in self.debug_disabled.Items() {
        if (fi & OsrDirectMask) == hslot {
            return true
        }
    }
    return false
}

LiveTierState.HasFailedHotAtSlot(&self, hslot: u32): bool {
    for hf in &self.hot_fns {
        if (hf.fn_index & OsrDirectMask) == hslot && hf.failures >= LiveMaxCompileFailures {
            return true
        }
    }
    return false
}

/// JIT debug-copy invalidation:
/// when a breakpoint or stepping flood activates on `fn_index`:
/// 1. Records `fn_index` in the exact per-function `debug_disabled` set (blocking `TierUpAndInstall*` and stale `bg_ring`),
/// 2. Retires all active Glint and Helios code objects for `fn_index` (marking lock-free `retired_bits` + `code_gc`),
/// 3. Clears any cached OSR loop entry via `ClearOsrEntry`,
/// 4. Disables automatic re-tiering (`LiveHotDisabledBit` in `hot_ticks`) while debugged,
/// 5. Resets `CodeTable` entry `fn_index` back to `CodeKindRay` (`enter_ray` or `0`),
/// 6. Clears the calling agent's overlay slot for `fn_index`, and
/// 7. Pokes `InterruptDebugBit` on the agent's poke record for in-place debug exit.
export LiveTierInvalidateForDebug(env: mut runtime.Env, fn_index: u32): bool {
    // Always reset CodeTable entry back to Ray even when no live tier runtime is attached (e.g. lockdown).
    t := env.tier else {
        _ = env.code.UpdateFunctionTier(fn_index, trusted.CodeKindRay, 0, 0)
        return true
    }
    out := WithLiveTierRuntimeEnv[u32](t.ctx, env, &fn_index, fn(e: mut runtime.Env, st: mut LiveTierState, fi: &u32): LiveHookOut {
        target := *fi
        // 1. Mark `target` in exact per-function debug-disabled set so neither direct tier-up nor stale `bg_ring` compiles it.
        st.MarkDebugDisabled(target)
        // An inline frame depends on its callee's debugger state just as a compiled root does.
        for i in 0..st.fns.Len() {
            if st.fns[i].retired { continue }
            var affected := false
            for dependency in st.fns[i].inline_functions {
                if dependency == target {
                    affected = true
                    break
                }
            }
            if !affected { continue }
            ci := st.fns[i].code_index
            root := st.fns[i].fn_index
            if root != target {
                if st.LookupOsrEntryLockFree(root).code_index == ci { st.ClearOsrEntry(root) }
                if entry := e.code.GetFunction(root) {
                    if entry.CodeIndex() == ci {
                        _ = e.code.UpdateFunctionTier(root, trusted.CodeKindRay, st.ray_range.start, 0)
                    }
                }
                if hi := st.FindOrAddHot(root) {
                    st.hot_fns[hi].compiled = false
                    st.hot_fns[hi].helios_tier = 0
                }
            }
            st.RetireFnIndex(i)
            _ = st.code_gc.RetireCode(ci)
        }
        // 3. Retire active Glint code objects for `target`.
        for gi in 0..st.glint_fns.Len() {
            if st.glint_fns[gi].fn_index == target && !st.glint_fns[gi].retired {
                ci := st.glint_fns[gi].code_index
                st.glint_fns[gi].retired = true
                st.MarkCodeRetired(ci)
                _ = st.code_gc.RetireCode(ci)
            }
        }
        // 4. Clear lock-free OSR slot so running loops never OSR-enter stale JIT code.
        st.ClearOsrEntry(target)
        // 5. Suppress re-tiering (`LiveHotDisabledBit`) while a debug copy is active (`TierStep.Debug`).
        if st.hot_ticks.Len() > 0 {
            hslot := Cast[int](target & OsrDirectMask)
            // release; pairs with relaxed/acquire loads in LiveTierOnHot
            _ = st.hot_ticks[hslot].FetchOr(LiveHotDisabledBit, atomic.Release)
        }
        for hi in 0..st.hot_fns.Len() {
            if st.hot_fns[hi].fn_index == target {
                st.hot_fns[hi].compiled = true
            }
        }
        // 6. Reset cluster CodeTable function entry back to Ray (`CodeKindRay`).
        ray_addr := if st.ray_range.start != 0 { st.ray_range.start } else { u64(0) }
        _ = e.code.UpdateFunctionTier(target, trusted.CodeKindRay, ray_addr, 0)
        // 7. Clear agent-local overlay binding so calls route cleanly through Ray.
        aid := e.s.agent_cx.agent_id
        _ = AgentOverlayWrite(&*e.s.agent_cx, e.pk, target, 0)
        st.ClearFnOverlayBinding(aid, target)
        _ = st.code_gc.SyncOverlay(aid, target, 0)
        // 8. Poke `InterruptDebugBit` for in-place debug exit on any active JIT activation.
        if ag := trusted.LendAgent(mut *e.s.agent_cx, e.pk) {
            var ag_v := ag
            var sy := sync.EngineSync.New()
            _ = ag_v.Defer(mut sy, runtime.InterruptDebugBit)
        }
        return LiveHookOut.Ok(v: true)
    }) else { return false }
    return match out {
        .Ok(v) { v }
        _ { false }
    }
}

/// Restores automatic tier-up eligibility for `fn_index` once its last breakpoint and `DebugCopy` retire.
/// Preserves `LiveHotDisabledBit` on `hslot` when another debug-disabled function hashes to the same modulo-2048 slot.
export LiveTierRestoreNoDebug(env: mut runtime.Env, fn_index: u32): bool {
    t := env.tier else { return true }
    out := WithLiveTierRuntimeEnv[u32](t.ctx, env, &fn_index, fn(e: mut runtime.Env, st: mut LiveTierState, fi: &u32): LiveHookOut {
        _ = e
        target := *fi
        st.UnmarkDebugDisabled(target)
        slot_u32 := target & OsrDirectMask
        if st.hot_ticks.Len() > 0 && !st.HasDebugDisabledAtHotSlot(slot_u32) && !st.HasFailedHotAtSlot(slot_u32) {
            hslot := Cast[int](slot_u32)
            // release; pairs with the relaxed/acquire loads in LiveTierOnHot
            _ = st.hot_ticks[hslot].FetchAnd(~LiveHotDisabledBit, atomic.Release)
        }
        for hi in 0..st.hot_fns.Len() {
            if st.hot_fns[hi].fn_index == target {
                st.hot_fns[hi].compiled = false
                st.hot_fns[hi].ticks = 0
            }
        }
        return LiveHookOut.Ok(v: true)
    }) else { return false }
    return match out {
        .Ok(v) { v }
        _ { false }
    }
}

/// Enqueues a background Glint compile request for `fn_index` (for stale-queue testing).
export LiveTierEnqueueBgForTest(env: mut runtime.Env, fn_index: u32): bool {
    t := env.tier else { return false }
    out := WithLiveTierRuntimeEnv[u32](t.ctx, env, &fn_index, fn(e: mut runtime.Env, st: mut LiveTierState, fi: &u32): LiveHookOut {
        _ = e
        st.EnqueueBgCompile(*fi, trusted.CodeKindFnGlint)
        return LiveHookOut.Ok(v: true)
    }) else { return false }
    return match out {
        .Ok(v) { v }
        _ { false }
    }
}

/// Returns whether `fn_index` is currently marked debug-disabled in the live tier runtime.
export LiveTierIsDebugDisabled(env: mut runtime.Env, fn_index: u32): bool {
    t := env.tier else { return false }
    out := WithLiveTierRuntimeEnv[u32](t.ctx, env, &fn_index, fn(e: mut runtime.Env, st: mut LiveTierState, fi: &u32): LiveHookOut {
        _ = e
        return LiveHookOut.Ok(v: st.IsDebugDisabled(*fi))
    }) else { return false }
    return match out {
        .Ok(v) { v }
        _ { false }
    }
}

/// Retires compiled Glint/Helios code entries and clears OSR/overlay bindings after quiescent cluster
/// shape reclamation frees shape IDs, so no compiled `CheckShape` guard can alias a recycled shape ID.
LiveTierOnShapeSweep(ctx: uint, env: mut runtime.Env) {
    var unused: u32 = 0
    _ = WithLiveTierRuntimeEnv[u32](ctx, env, &unused, fn(e: mut runtime.Env, st: mut LiveTierState, arg: &u32): LiveHookOut {
        _ = arg
        ray_addr := if st.ray_range.start != 0 { st.ray_range.start } else { u64(0) }
        for i in 0..st.fns.Len() {
            if st.fns[i].retired {
                continue
            }
            ci := st.fns[i].code_index
            root := st.fns[i].fn_index
            st.ClearOsrEntry(root)
            if entry := e.code.GetFunction(root) {
                if entry.CodeIndex() == ci {
                    _ = e.code.UpdateFunctionTier(root, trusted.CodeKindRay, ray_addr, 0)
                }
            }
            st.RetireFnIndex(i)
            _ = st.code_gc.RetireCode(ci)
        }
        for gi in 0..st.glint_fns.Len() {
            if st.glint_fns[gi].retired {
                continue
            }
            ci := st.glint_fns[gi].code_index
            root := st.glint_fns[gi].fn_index
            st.ClearOsrEntry(root)
            if entry := e.code.GetFunction(root) {
                if entry.CodeIndex() == ci {
                    _ = e.code.UpdateFunctionTier(root, trusted.CodeKindRay, ray_addr, 0)
                }
            }
            st.glint_fns[gi].retired = true
            st.MarkCodeRetired(ci)
            _ = st.code_gc.RetireCode(ci)
        }
        for hi in 0..st.hot_fns.Len() {
            st.hot_fns[hi].compiled = false
            st.hot_fns[hi].helios_tier = 0
            st.hot_fns[hi].ticks = 0
        }
        aid := e.s.agent_cx.agent_id
        AgentOverlayClearAll(&*e.s.agent_cx, e.pk, e.code.AllocatedCount())
        st.ClearAgentOverlayBindings(aid)
        return LiveHookOut.Ok(v: true)
    })
}
