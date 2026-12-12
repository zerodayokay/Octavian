// Why: Drives the dedicated engine OS thread, cluster/agent task loops, deadline/interrupt handling, and `WithInside` stack-bound entry verification.
// What: `AgentBodyArgs`, `AgentInsideBody`, `RunOneAgent`, `RunClusterLoop`, `RunOneCluster`, `EngineRootBody`, `EngineThreadEntry`, `BridgeEngineMain`, `WithInside`, `WithInsideArgs`, and `EvalErrToStatus`.
// How: Spawns `octavian.Engine` on its dedicated thread, enters each `Inside` agent task to process synchronous run tickets, posted tasks, inspector dispatches, and host-class traces, and validates active task stacks before entering `InsideCtx`.

import octavian
import std.runtime

mut view struct AgentBodyArgs {
    e_io: Io
    e_watch: &octavian.CapiWatchSlot
    a: &Arena
    alloc: &Alloc
    checks_enabled: bool
    agent_idx: int
    agent_gen: u64
    slot_gen: u64
    hard_rel_ns: u64
    soft_rel_ns: u64
}

AgentInsideBody(w: mut octavian.Inside, ag: mut AgentBodyArgs) {
    ab := runtime.StackBounds()
    RelU64(&GAgentThreadLo, u64(ab.lo))
    RelU64(&GAgentThreadHi, u64(ab.hi))
    defer {
        ClearInterruptForAgent(ag.agent_idx, ag.agent_gen)
        RelU64(&GAgentThreadLo, 0)
        RelU64(&GAgentThreadHi, 0)
    }

    slot_gen := ag.slot_gen
    ag.e_watch.Activate(slot_gen, ComputeAbsDeadline(ag.hard_rel_ns), ComputeAbsDeadline(ag.soft_rel_ns))
    RelU64(&GActiveWatchSlotGen, slot_gen)
    RelU64(&GActiveWatchPtr, AddrOf(ag.e_watch))
    defer {
        RelU64(&GActiveWatchPtr, 0)
        RelU64(&GActiveWatchSlotGen, 0)
        ag.e_watch.Deactivate()
    }

    var area := HandleArea.New(mut *w, ag.a, ag.alloc, ag.checks_enabled, ag.agent_gen) else {
        CompleteEngineCmd(ag.e_io, StOutOfMemory)
        return
    }
    defer area.Close(mut *w)

    var tables := AgentTables.New(ag.a)
    defer tables.Cleanup(mut *w)

    AcquireTicketLock()
    RelU32(&GTicketState, TicketFree)
    RelU64(&GTicketCurGen, 0)
    RelU32(&GTicketPendingRun, 0)
    RelU64(&GTicketDetachAddr, 0)
    RelI32(&GTicketResult, StOk)
    RelU32(&GTicketAgentExited, 0)
    RelU32(&GActiveAgentRunBusy, 0)
    ReleaseTicketLock()

    RelU32(&GActiveAgentTerminated, 0)
    RelI32(&GActiveEnteredAgentIdx, Trunc[i32](ag.agent_idx))
    RelU64(&GActiveEnteredAgentGen, ag.agent_gen)
    defer {
        RelU32(&GActiveAgentTerminated, 1)
        RelI32(&GActiveEnteredAgentIdx, -1)
        RelU64(&GActiveEnteredAgentGen, 0)
    }

    var ctx := InsideCtx(
        w: mut *w,
        area: mut area,
        tables: mut tables,
        agent_idx: ag.agent_idx,
        agent_gen: ag.agent_gen,
        terminated: false,
    )
    ReplayClusterClassesOnAgent(mut ctx)

    RelU32(&GLastAgentCollections, ctx.w.CollectionCount())
    RelU32(&GLastAgentHeapLost, if ctx.w.HeapLost() { 1 } else { 0 })
    CompleteEngineCmd(ag.e_io, StOk)

    var exit_loop := false
    for !exit_loop {
        DrainPostedTasks(mut ctx, ag.agent_idx, ag.agent_gen)

        AcquireTicketLock()
        has_pending := SwapU32(&GTicketPendingRun, 0) != 0
        fn_addr := AcqU64(&GTicketFnAddr)
        ctx_addr := AcqU64(&GTicketCtxAddr)
        ReleaseTicketLock()

        if has_pending {
            ctx_ptr := VoidFromAddr(ctx_addr)
            st := RunWithCallbackBounds(mut ctx, ag.agent_idx, ag.agent_gen, fn_addr, ctx_ptr, false)
            if ctx.terminated || ag.e_watch.HardFired() {
                RelU32(&GActiveAgentTerminated, 1)
                exit_loop = true
            }
            var done_fn_addr: u64 = 0
            AcquireTicketLock()
            RelI32(&GTicketResult, st)
            if AcqU32(&GTicketState) == TicketRunning {
                RelU32(&GTicketState, TicketDone)
                RelU32(&GActiveAgentRunBusy, 0)
                GTicketWake.Wake()
            } else {
                done_fn_addr = AcqU64(&GTicketDetachAddr)
                RelU32(&GTicketState, TicketFree)
                RelU64(&GTicketCurGen, 0)
                RelU32(&GActiveAgentRunBusy, 0)
            }
            ReleaseTicketLock()
            if done_fn_addr != 0 {
                _ = CallDoneFn(done_fn_addr, ctx_ptr, st)
            }
            continue
        }

        var pend_done_addr: u64 = 0
        var pend_ctx_addr: u64 = 0
        var pend_st: i32 = StOk
        AcquireTicketLock()
        if AcqU32(&GTicketState) == TicketDetachPending {
            pend_done_addr = AcqU64(&GTicketDetachAddr)
            pend_ctx_addr = AcqU64(&GTicketCtxAddr)
            pend_st = AcqI32(&GTicketResult)
            RelU32(&GTicketState, TicketFree)
            RelU64(&GTicketCurGen, 0)
        }
        ReleaseTicketLock()
        if pend_done_addr != 0 {
            _ = CallDoneFn(pend_done_addr, VoidFromAddr(pend_ctx_addr), pend_st)
        }

        cmd_kind := AcqI32(&GCmdKind)
        cmd_arg := AcqU64(&GCmdArgU64)
        cmd_aidx := Cast[int](AcqI32(&GCmdAgentIdx))
        cmd_agen := AcqU64(&GCmdAgentGen)
        cmd_pending := AcqU32(&GCmdDoneFlag) == 0

        if cmd_kind == CmdFreeGlobal && cmd_pending {
            if cmd_aidx == ag.agent_idx && cmd_agen == ag.agent_gen {
                CompleteEngineCmd(ag.e_io, ctx.area.FreeGlobal(mut *ctx.w, cmd_arg))
            } else {
                CompleteEngineCmd(ag.e_io, StClosed)
            }
            continue
        }
        if cmd_kind == CmdInspectorDispatch && cmd_pending {
            st := RunForeignInspectorWithBounds(mut ctx, ag.agent_idx, ag.agent_gen, cmd_arg)
            CompleteEngineCmd(ag.e_io, st)
            continue
        }
        if cmd_kind == CmdRegisterClass && cmd_pending {
            cidx := Cast[int](cmd_arg)
            var st := StInvalidArgument
            if item := GetClusterClassItem(cidx) {
                nlen := Cast[int](item.name_len)
                cname := str.From(item.name[0..nlen]) else { "NativeClass" }
                reg := RegisterOneCClassInCtx(
                    mut ctx,
                    cname,
                    item.parent_id,
                    item.slots,
                    item.ext_bytes,
                    (item.flags & 1) != 0,
                    item.trace_fn,
                    item.fin_fn,
                    item.fin_ctx,
                )
                st = reg.st
                if st == StOk {
                    RelU32(&GCmdOutClassId, reg.class_id)
                }
            }
            CompleteEngineCmd(ag.e_io, st)
            continue
        }
        if cmd_kind == CmdModuleLoadFinish && cmd_pending {
            st := HandleModuleLoadFinishInCtx(mut ctx, cmd_arg, Trunc[i32](AcqU64(&GCmdArg2U64)))
            CompleteEngineCmd(ag.e_io, st)
            continue
        }
        if cmd_kind == CmdExitAgent && cmd_pending {
            if cmd_aidx == ag.agent_idx && cmd_agen == ag.agent_gen {
                exit_loop = true
            } else {
                CompleteEngineCmd(ag.e_io, StOk)
            }
            continue
        }
        if (cmd_kind == CmdFreeCluster || cmd_kind == CmdShutdownEngine) && cmd_pending {
            exit_loop = true
            continue
        }
        if cmd_kind == CmdNewAgent && cmd_pending {
            CompleteEngineCmd(ag.e_io, StBusy)
            continue
        }
        if cmd_kind == CmdNewCluster && cmd_pending {
            CompleteEngineCmd(ag.e_io, StUnsupported)
            continue
        }
        if AcqU32(&GActiveAgentTerminated) != 0 {
            exit_loop = true
            continue
        }

        GAgentWake.Wait(ag.e_io) else { exit_loop = true }
    }

    exit_reason: u32 = if ctx.terminated || ag.e_watch.HardFired() { 2 } else { 1 }
    RelU32(&GAgentExitReason[ag.agent_idx], exit_reason)
    RelU64(&GAgentExitCollections[ag.agent_idx], u64(ctx.w.CollectionCount()))
    RelU32(&GLastAgentCollections, ctx.w.CollectionCount())
    RelU32(&GLastAgentHeapLost, if ctx.w.HeapLost() { 1 } else { 0 })

    var cleanup_done: u64 = 0
    var cleanup_ctx: u64 = 0
    var cleanup_st: i32 = StOk
    AcquireTicketLock()
    RelU32(&GActiveAgentTerminated, 1)
    RelU32(&GTicketAgentExited, 1)
    if SwapU32(&GTicketPendingRun, 0) != 0 {
        late_st := if ctx.terminated || ag.e_watch.HardFired() { StTerminated } else { StClosed }
        RelI32(&GTicketResult, late_st)
        if AcqU32(&GTicketState) == TicketDetached {
            cleanup_done = AcqU64(&GTicketDetachAddr)
            cleanup_ctx = AcqU64(&GTicketCtxAddr)
            cleanup_st = late_st
            RelU32(&GTicketState, TicketFree)
            RelU64(&GTicketCurGen, 0)
            RelU32(&GActiveAgentRunBusy, 0)
        } else {
            RelU32(&GTicketState, TicketDone)
            RelU32(&GActiveAgentRunBusy, 0)
            GTicketWake.Wake()
        }
    } else {
        tst := AcqU32(&GTicketState)
        if tst == TicketDetached || tst == TicketDetachPending {
            cleanup_done = AcqU64(&GTicketDetachAddr)
            cleanup_ctx = AcqU64(&GTicketCtxAddr)
            cleanup_st = AcqI32(&GTicketResult)
            RelU32(&GTicketState, TicketFree)
            RelU64(&GTicketCurGen, 0)
            RelU32(&GActiveAgentRunBusy, 0)
        }
    }
    ReleaseTicketLock()
    if cleanup_done != 0 {
        _ = CallDoneFn(cleanup_done, VoidFromAddr(cleanup_ctx), cleanup_st)
    }
}

struct EngineThreadArgs {
    a: &Arena
    alloc: &Alloc
    checks_enabled: bool
}

ReadEngineCmd(io: Io): (kind: i32, cl_cfg: ClusterConfig, ag_cfg: AgentConfig, aidx: int, agen: u64) {
    _ = io
    return (
        kind: AcqI32(&GCmdKind),
        cl_cfg: ClusterConfig(
            preset: AcqU32(&GCmdClusterPreset),
            lockdown: AcqU32(&GCmdClusterLockdown) != 0,
            shared_memory: AcqU32(&GCmdClusterSharedMem) != 0,
            image_region_size: AcqU64(&GCmdClusterImageSz),
            trusted_space_size: AcqU64(&GCmdClusterTrustedSz),
        ),
        ag_cfg: AgentConfig(
            hard_rel_ns: AcqU64(&GCmdAgentHardNs),
            soft_rel_ns: AcqU64(&GCmdAgentSoftNs),
            has_seed: AcqU32(&GCmdAgentHasSeed) != 0,
            seed: AcqU64(&GCmdAgentSeed),
            snapshot_addr: AcqU64(&GCmdAgentSnapshot),
            snapshot_len: AcqU64(&GCmdAgentSnapshotLen),
        ),
        aidx: Cast[int](AcqI32(&GCmdAgentIdx)),
        agen: AcqU64(&GCmdAgentGen),
    )
}

CmdIsPending(): bool {
    return AcqU32(&GCmdDoneFlag) == 0
}

RunOneAgent(e: mut octavian.Engine, cl: mut octavian.Cluster, parent_a: &Arena, alloc: &Alloc, checks_enabled: bool, ag_cfg: AgentConfig, aidx: int, agen: u64): bool {
    var ag_arena := parent_a.Sub() else {
        CompleteEngineCmd(e.Io(), StOutOfMemory)
        return false
    }
    defer ag_arena.Free()
    slot_gen := AddU64(&GActiveAgentSlotGen, 1)
    seed: ?u64 = if ag_cfg.has_seed { some(ag_cfg.seed) } else { none }
    var bargs := AgentBodyArgs(
        e_io: e.Io(), e_watch: e.CapiWatch(), a: &ag_arena, alloc: alloc,
        checks_enabled: checks_enabled, agent_idx: aidx, agent_gen: agen,
        slot_gen: slot_gen, hard_rel_ns: ag_cfg.hard_rel_ns, soft_rel_ns: ag_cfg.soft_rel_ns,
    )
    // Snapshot data may be consulted after AgentInsideBody signals that oct_agent_new can return.
    // Keep a stable agent-owned copy through verification, relocation and teardown.
    bytes := ConstSlice[u8](VoidFromAddr(ag_cfg.snapshot_addr), Trunc[uint](ag_cfg.snapshot_len))
    image := ag_arena.Slice[u8](bytes.Len()) else {
        CompleteEngineCmd(e.Io(), StOutOfMemory)
        return false
    }
    if bytes.Len() != 0 { (mut image[..]).CopyFrom(bytes) }
    match cl.EnterWithSlot(&*e, &ag_arena, seed, e.CapiWatch().AgentSlot(), slot_gen, image[..], mut bargs, AgentInsideBody) {
        ok(_) {}
        err(reason) {
            st := match reason {
                OutOfMemory { StOutOfMemory }
                _ { if ag_cfg.snapshot_len != 0 { StVersion } else { StOutOfMemory } }
            }
            if CmdIsPending() { CompleteEngineCmd(e.Io(), st) }
            return false
        }
    }
    return true
}

RunClusterLoop(e: mut octavian.Engine, parent_a: &Arena, alloc: &Alloc, checks_enabled: bool, cl_in: octavian.Cluster): bool {
    var cl := cl_in
    var shutting_down := false
    for {
        cmd := ReadEngineCmd(e.Io())
        if cmd.kind != CmdNone && CmdIsPending() {
            if cmd.kind == CmdNewCluster {
                CompleteEngineCmd(e.Io(), StUnsupported)
                continue
            }
            if cmd.kind == CmdNewAgent {
                if !RunOneAgent(mut *e, mut cl, parent_a, alloc, checks_enabled, cmd.ag_cfg, cmd.aidx, cmd.agen) { continue }
                post := ReadEngineCmd(e.Io())
                if post.kind == CmdExitAgent && CmdIsPending() {
                    CompleteEngineCmd(e.Io(), StOk)
                    continue
                }
                if post.kind == CmdFreeCluster && CmdIsPending() { break }
                if post.kind == CmdShutdownEngine && CmdIsPending() {
                    shutting_down = true
                    break
                }
                continue
            }
            if cmd.kind == CmdFreeCluster { break }
            if cmd.kind == CmdExitAgent || cmd.kind == CmdRegisterClass {
                CompleteEngineCmd(e.Io(), StOk)
                continue
            }
            if cmd.kind == CmdFreeGlobal || cmd.kind == CmdInspectorDispatch || cmd.kind == CmdModuleLoadFinish {
                CompleteEngineCmd(e.Io(), StClosed)
                continue
            }
            if cmd.kind == CmdShutdownEngine {
                shutting_down = true
                break
            }
        }
        GEngineWake.Wait(e.Io()) else {
            shutting_down = true
            break
        }
    }
    cl.Close(mut *e)
    ResetClusterClasses()
    RelU64(&GActiveClusterTokenAddr, 0)
    if !shutting_down && CmdIsPending() { CompleteEngineCmd(e.Io(), StOk) }
    return shutting_down
}

RunOneCluster(e: mut octavian.Engine, parent_a: &Arena, alloc: &Alloc, checks_enabled: bool, cl_cfg: ClusterConfig): bool {
    var cl_arena := parent_a.Sub() else {
        CompleteEngineCmd(e.Io(), StOutOfMemory)
        return false
    }
    defer cl_arena.Free()
    var co := octavian.ClusterOptions.Default()
    co.preset = if cl_cfg.preset == 1 { octavian.ClusterPreset.BrowserSite } else { octavian.ClusterPreset.Compact }
    co.lockdown = cl_cfg.lockdown
    co.shared_memory = cl_cfg.shared_memory
    if cl_cfg.image_region_size != 0 { co.image_region_size = cl_cfg.image_region_size }
    if cl_cfg.trusted_space_size != 0 { co.trusted_space_size = cl_cfg.trusted_space_size }
    match e.NewCluster(&cl_arena, co) {
        ok(cl) {
            ResetClusterClasses()
            CompleteEngineCmd(e.Io(), StOk)
            return RunClusterLoop(mut *e, &cl_arena, alloc, checks_enabled, cl)
        }
        err(ce) {
            CompleteEngineCmd(e.Io(), if octavian.IsClusterInvalidSizeError(ce) { StInvalidArgument } else { StOutOfMemory })
            return false
        }
    }
}

EngineRootBody(e: mut octavian.Engine, sc: &Scope, args: &EngineThreadArgs) {
    _ = sc
    defer DrainActiveWatchOnShutdown(e.Io())
    RelI32(&GStartStatus, StOk)
    RelU32(&GStartDone, 1)
    GStartWake.Wake()
    var shutting_down := false
    for !shutting_down {
        cmd := ReadEngineCmd(e.Io())
        if cmd.kind != CmdNone && CmdIsPending() {
            if cmd.kind == CmdNewCluster {
                shutting_down = RunOneCluster(mut *e, args.a, args.alloc, args.checks_enabled, cmd.cl_cfg)
                continue
            }
            if cmd.kind == CmdExitAgent {
                CompleteEngineCmd(e.Io(), StOk)
                continue
            }
            if cmd.kind == CmdShutdownEngine {
                shutting_down = true
                continue
            }
            CompleteEngineCmd(e.Io(), StClosed)
            continue
        }
        GEngineWake.Wait(e.Io()) else { break }
    }
}

SignalStartResult(st: i32) {
    RelI32(&GStartStatus, st)
    RelU32(&GStartDone, 1)
    GStartWake.Wake()
}

EngineThreadEntry(io: Io) {
    cfg := EngineConfig(
        valid: true,
        opts: octavian.Options(
            simulated: AcqU32(&GStartSimulated) != 0,
            checks: octavian.ChecksRecord(slot: Trunc[uint](AcqU64(&GStartChecksSlot)), stress: AcqU32(&GStartStress)),
            coverage: 0,
            nursery_blocks: AcqU32(&GStartNurseryBlocks),
            cluster_inbox_slots: 0,
        ),
        checks_enabled: AcqU32(&GStartChecksEnabled) != 0,
    )
    var pool := VmPool.Init() else {
        SignalStartResult(StOutOfMemory)
        return
    }
    alloc := pool.MakeAlloc()
    {
        var a := Arena.NewIn(alloc) else {
            pool.Close()
            SignalStartResult(StOutOfMemory)
            return
        }
        defer a.Free()
        var targs := EngineThreadArgs(a: &a, alloc: alloc, checks_enabled: cfg.checks_enabled)
        match octavian.Run(&a, io, cfg.opts, &targs, EngineRootBody) {
            ok(_) {}
            err(e) {
                st := match e {
                    octavian.Unsupported { StUnsupported }
                    _ { StOutOfMemory }
                }
                if AcqU32(&GStartDone) == 0 { SignalStartResult(st) }
            }
        }
    }
    pool.Close()
}

EngineForeignTrampolineDirect(arg: u64) {
    if arg != 0 { _ = CallEngineMainAddr(arg) }
}

// Body of `oct_engine_main` entered via FromCNeeded -> RunFromC on the dedicated engine thread.
BridgeEngineMain(): i32 {
    io := runtime.TaskIo() else {
        SignalStartResult(StUnsupported)
        return StUnsupported
    }
    octavian.RunEngineThread(io, EngineThreadEntry)
    RelU32(&GEngineAlive, 0)
    RelU64(&GActiveEngineTokenAddr, 0)
    if CmdIsPending() {
        CompleteEngineCmd(io, if AcqI32(&GCmdKind) == CmdShutdownEngine { StOk } else { StClosed })
    }
    RelU32(&GEngineStopped, 1)
    GEngineExitWake.Wake()
    return StOk
}

// Runs `body` if called synchronously on the active entered agent's own task stack.
WithInside(agent_ptr: *u8, arg: u64, out_ptr: *u8, body: fn(mut InsideCtx, InsideCallArg): i32): i32 {
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: arg, u64_arg2: 0, u64_arg3: 0, ptr_arg: out_ptr, len_arg: 0, ptr2: NullPtr(), len2: 0, ptr3: NullPtr(),
    ), body)
}

WithInsideArgs(agent_ptr: *u8, carg: InsideCallArg, body: fn(mut InsideCtx, InsideCallArg): i32): i32 {
    // Inside `oct_*` functions are strictly forbidden while GC tracing (`oct_visit` only).
    if AcqU32(&GInGcTrace) != 0 {
        return StNotInside
    }
    if !OnActiveCallbackStack() {
        return StNotInside
    }
    idx := FindAgentIdx(agent_ptr)
    if idx < 0 { return StInvalidArgument }
    if AcqU32(&GAgentUsed[idx]) == 0 || AcqU32(&GAgentReleased[idx]) != 0 { return StClosed }
    if idx != Cast[int](AcqI32(&GCallbackAgentIdx)) { return StWrongAgent }
    if AcqU64(&GCallbackAgentGen) == 0 { return StWrongAgent }
    ctx_addr := AcqU64(&GCallbackInsideAddr)
    if ctx_addr == 0 { return StNotInside }
    return CallMutFromAddr[InsideCtx, InsideCallArg](Trunc[uint](ctx_addr), carg, body)
}

EvalErrToStatus(ctx: mut InsideCtx, e: octavian.EvalError): i32 {
    st := octavian.EvalErrorToCapiStatus(e)
    if st == StTerminated {
        ctx.terminated = true
        RelU32(&GActiveAgentTerminated, 1)
        if ctx.agent_idx >= 0 && ctx.agent_idx < MaxAgentTokens {
            RelU32(&GAgentExitReason[ctx.agent_idx], Cast[u32](StTerminated))
        }
    }
    return st
}
