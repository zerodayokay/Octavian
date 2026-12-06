// Why: Implements the host-side C ABI bridge for engine/cluster/agent lifecycle, foreign control, run tickets, snapshot images, and trace events.
// What: `BridgeEngineNew`, `BridgeEngineFree`, `BridgeClusterNew`, `BridgeClusterFree`, `BridgeClusterRegisterClass`, `BridgeAgentNew`, `BridgeAgentRelease`, `BridgeAgentSetDeadline`, `BridgeAgentTerminate`, `BridgeAgentRequestInterrupt`, `BridgeAgentPost`, `BridgeAgentClosed`, `BridgeAgentGc`, `BridgeAgentStats`, `BridgeRunBegin`, `BridgeRunNext`, `BridgeRunReply`, `BridgeRunDetach`, `BridgeImageLoad`, `BridgeImageMap`, `BridgeImageFree`, and `BridgeTraceEvents`.
// How: Validates ABI option struct sizes and pointers, serializes engine/cluster/agent control commands over the gate in `bridge_state.mk`, and handles lock-free deadlines, termination, and caller-thread forwarding.

import octavian
import std.build
import std.runtime
import std.time

BridgeEngineNew(opts_ptr: *u8, out_ptr: *u8, main_fn: fn(*u8): i32): i32 {
    if !ValidAlignedPtr(out_ptr, 8) || !ValidAlignedPtr(opts_ptr, 4) { return StInvalidArgument }
    sz := ReadAt[u32](opts_ptr, 0)
    if sz < 4 { return StInvalidArgument }
    if sz > 32 { return StVersion }
    var nursery_blocks: u32 = 0
    var simulated := false
    var checks_slot: uint = 0
    var stress: u32 = 0
    if sz >= 8 && !CheckAbiVersion(ReadAt[u32](opts_ptr, 4)) { return StVersion }
    if sz >= 12 { nursery_blocks = ReadAt[u32](opts_ptr, 8) }
    if sz >= 16 { simulated = ReadAt[u32](opts_ptr, 12) != 0 }
    if sz >= 24 && !ValidAlignedPtr(opts_ptr, 8) { return StInvalidArgument }
    if sz >= 24 { checks_slot = Trunc[uint](ReadAt[u64](opts_ptr, 16)) }
    if sz >= 32 { stress = Trunc[u32](ReadAt[u64](opts_ptr, 24)) }

    if OnActiveCallbackStack() || OnActiveAgentThread() { return StBusy }
    io := runtime.TaskIo() else { return StBusy }
    if !AcquireApiGate(io) { return StTerminated }
    if AcqU32(&GEngineAlive) != 0 {
        ReleaseApiGate()
        return StUnsupported
    }
    for AcqU32(&GEngineStopped) == 0 {
        GEngineExitWake.Wait(io) else {
            ReleaseApiGate()
            return StTerminated
        }
    }
    if th := TakeThreadHandle() { _ = octavian.JoinEngineThread(io, th) }

    RelU64(&GActiveWatchPtr, 0)
    RelU64(&GActiveWatchSlotGen, 0)
    RelU64(&GWatchUsers, 0)
    RelU64(&GActiveClusterTokenAddr, 0)
    RelI32(&GActiveEnteredAgentIdx, -1)
    RelU64(&GActiveEnteredAgentGen, 0)
    RelU32(&GActiveAgentTerminated, 0)
    RelU32(&GActiveAgentRunBusy, 0)
    RelU32(&GTicketLock, 0)
    RelU32(&GTicketAgentExited, 1)
    RelU64(&GTicketCurGen, 0)
    RelU32(&GTicketPendingRun, 0)
    RelU32(&GTicketState, TicketFree)
    RelU32(&GCmdDoneFlag, 0)
    RelU32(&GLastAgentCollections, 0)
    RelU32(&GLastAgentHeapLost, 0)
    RelU32(&GInGcTrace, 0)
    RelU32(&GIntPending, 0)
    ResetPostQueue()

    checks_enabled := checks_slot != 0 || build.Profile != build.ProfileKind.Release
    RelI32(&GCmdKind, CmdNone)
    RelU32(&GStartSimulated, if simulated { 1 } else { 0 })
    RelU64(&GStartChecksSlot, u64(checks_slot))
    RelU32(&GStartStress, stress)
    RelU32(&GStartNurseryBlocks, nursery_blocks)
    RelU32(&GStartChecksEnabled, if checks_enabled { 1 } else { 0 })
    for k in 0..MaxAgentTokens {
        RelU32(&GAgentUsed[k], 0)
        RelU32(&GAgentReleased[k], 0)
        RelU64(&GAgentGen[k], 0)
        RelU32(&GAgentExitReason[k], 0)
        RelU64(&GAgentExitCollections[k], 0)
    }

    RelU32(&GStartDone, 0)
    RelI32(&GStartStatus, StOk)
    RelU32(&GEngineStopped, 0)
    RelU32(&GEngineAlive, 1)

    th := octavian.SpawnEngineThread(EngineForeignTrampolineDirect, FnCodeAddr(main_fn))
    if !th.ok {
        RelU32(&GEngineAlive, 0)
        RelU32(&GEngineStopped, 1)
        ReleaseApiGate()
        return StOutOfMemory
    }
    SaveThreadHandle(th)

    var start_cancelled := false
    for AcqU32(&GStartDone) == 0 {
        GStartWake.Wait(io) else {
            start_cancelled = true
            break
        }
    }
    st := if start_cancelled { StTerminated } else { AcqI32(&GStartStatus) }
    if st != StOk {
        for AcqU32(&GEngineStopped) == 0 {
            GEngineExitWake.Wait(io.NoCancel()) else {}
        }
        if jh := TakeThreadHandle() { _ = octavian.JoinEngineThread(io.NoCancel(), jh) }
        ReleaseApiGate()
        return st
    }

    cur := AcqI32(&GEngineCursor)
    eidx := Cast[int](cur % Trunc[i32](TokenPoolCount))
    RelI32(&GEngineCursor, (cur +% 1) % Trunc[i32](TokenPoolCount))
    e_ptr := RefToOpaquePtr(&GEngineTokenWords[eidx])
    RelU64(&GActiveEngineTokenAddr, PtrAddr(e_ptr))
    WriteAt[*u8](out_ptr, 0, e_ptr)
    ReleaseApiGate()
    return StOk
}

BridgeEngineFree(engine_ptr: *u8): i32 {
    if FindEngineIdx(engine_ptr) < 0 { return StInvalidArgument }
    if OnActiveCallbackStack() || OnActiveAgentThread() { return StBusy }
    io := runtime.TaskIo() else { return StBusy }
    if !AcquireApiGate(io) { return StTerminated }
    defer ReleaseApiGate()
    active := AcqU64(&GActiveEngineTokenAddr)
    if active == 0 || active != PtrAddr(engine_ptr) { return StClosed }

    PokeActiveAgentTerm(-1, 0)
    GAgentWake.Wake()
    _ = SendEngineCmdUnderGate(io, CmdShutdownEngine, 0, -1, 0, DefaultClusterCfg(), DefaultAgentCfg(), true)
    for AcqU32(&GEngineStopped) == 0 {
        GEngineExitWake.Wait(io.NoCancel()) else {}
    }
    if th := TakeThreadHandle() { _ = octavian.JoinEngineThread(io.NoCancel(), th) }
    RelU64(&GActiveEngineTokenAddr, 0)
    RelU64(&GActiveClusterTokenAddr, 0)
    RelU32(&GEngineAlive, 0)
    return StOk
}

BridgeClusterNew(engine_ptr: *u8, opts_ptr: *u8, out_ptr: *u8): i32 {
    if !ValidAlignedPtr(out_ptr, 8) || FindEngineIdx(engine_ptr) < 0 { return StInvalidArgument }
    if OnActiveCallbackStack() || OnActiveAgentThread() { return StBusy }
    var cl_cfg := DefaultClusterCfg()
    if PtrAddr(opts_ptr) != 0 {
        if !ValidAlignedPtr(opts_ptr, 4) { return StInvalidArgument }
        sz := ReadAt[u32](opts_ptr, 0)
        if sz < 4 { return StInvalidArgument }
        if sz > 32 { return StVersion }
        if sz >= 8 {
            p := ReadAt[u32](opts_ptr, 4)
            if p > 1 { return StInvalidArgument }
            cl_cfg.preset = p
        }
        if sz >= 12 { cl_cfg.lockdown = ReadAt[u32](opts_ptr, 8) != 0 }
        if sz >= 16 { cl_cfg.shared_memory = ReadAt[u32](opts_ptr, 12) != 0 }
        if sz >= 24 && !ValidAlignedPtr(opts_ptr, 8) { return StInvalidArgument }
        if sz >= 24 { cl_cfg.image_region_size = ReadAt[u64](opts_ptr, 16) }
        if sz >= 32 { cl_cfg.trusted_space_size = ReadAt[u64](opts_ptr, 24) }
    }
    io := runtime.TaskIo() else { return StBusy }
    if !AcquireApiGate(io) { return StTerminated }
    defer ReleaseApiGate()
    active_e := AcqU64(&GActiveEngineTokenAddr)
    if active_e == 0 || active_e != PtrAddr(engine_ptr) { return StClosed }
    if AcqU64(&GActiveClusterTokenAddr) != 0 { return StUnsupported }

    st := SendEngineCmdUnderGate(io, CmdNewCluster, 0, -1, 0, cl_cfg, DefaultAgentCfg(), false)
    if st != StOk { return st }
    cur := AcqI32(&GClusterCursor)
    cidx := Cast[int](cur % Trunc[i32](TokenPoolCount))
    RelI32(&GClusterCursor, (cur +% 1) % Trunc[i32](TokenPoolCount))
    c_ptr := RefToOpaquePtr(&GClusterTokenWords[cidx])
    RelU64(&GActiveClusterTokenAddr, PtrAddr(c_ptr))
    WriteAt[*u8](out_ptr, 0, c_ptr)
    return StOk
}

BridgeClusterFree(cluster_ptr: *u8): i32 {
    if FindClusterIdx(cluster_ptr) < 0 { return StInvalidArgument }
    if OnActiveCallbackStack() || OnActiveAgentThread() { return StBusy }
    io := runtime.TaskIo() else { return StBusy }
    if !AcquireApiGate(io) { return StTerminated }
    defer ReleaseApiGate()
    active_c := AcqU64(&GActiveClusterTokenAddr)
    if active_c == 0 || active_c != PtrAddr(cluster_ptr) { return StClosed }

    PokeActiveAgentTerm(-1, 0)
    GAgentWake.Wake()
    st := SendEngineCmdUnderGate(io, CmdFreeCluster, 0, -1, 0, DefaultClusterCfg(), DefaultAgentCfg(), true)
    RelU64(&GActiveClusterTokenAddr, 0)
    return st
}

BridgeClusterRegisterClass(cluster_ptr: *u8, desc_ptr: *u8, out_id_ptr: *u8): i32 {
    if FindClusterIdx(cluster_ptr) < 0 || !ValidAlignedPtr(desc_ptr, 8) || !ValidAlignedPtr(out_id_ptr, 4) {
        return StInvalidArgument
    }
    sz := ReadAt[u32](desc_ptr, 0)
    if sz < 56 { return StInvalidArgument }
    if sz > 64 { return StVersion }
    name_ptr := ReadAt[*u8](desc_ptr, 8)
    name_len := ReadAt[uint](desc_ptr, 16)
    parent_id := ReadAt[u32](desc_ptr, 24)
    slot_count := ReadAt[u32](desc_ptr, 28)
    ext_bytes := ReadAt[u32](desc_ptr, 32)
    flags := ReadAt[u32](desc_ptr, 36)
    trace_fn := PtrAddr(ReadAt[*u8](desc_ptr, 40))
    fin_fn := PtrAddr(ReadAt[*u8](desc_ptr, 48))
    fin_ctx := if sz >= 64 { PtrAddr(ReadAt[*u8](desc_ptr, 56)) } else { u64(0) }
    if name_len == 0 || PtrAddr(name_ptr) == 0 || name_len > 64 { return StInvalidArgument }
    if OnActiveCallbackStack() || OnActiveAgentThread() { return StBusy }

    io := runtime.TaskIo() else { return StBusy }
    if !AcquireApiGate(io) { return StTerminated }
    defer ReleaseApiGate()
    active_c := AcqU64(&GActiveClusterTokenAddr)
    if active_c == 0 || active_c != PtrAddr(cluster_ptr) { return StClosed }

    nb := ConstSlice[u8](name_ptr, name_len)
    cidx := AddClusterClassSlot(nb, parent_id, slot_count, ext_bytes, flags, trace_fn, fin_fn, fin_ctx)
    if cidx < 0 { return StOutOfMemory }

    var out_cid: u32 = Trunc[u32](cidx + 1)
    if AcqI32(&GActiveEnteredAgentIdx) >= 0 {
        RelU32(&GCmdOutClassId, 0)
        st := SendEngineCmdUnderGate(io, CmdRegisterClass, Cast[u64](cidx), -1, 0, DefaultClusterCfg(), DefaultAgentCfg(), true)
        if st != StOk {
            PopLastClusterClassSlot()
            return st
        }
        assigned := AcqU32(&GCmdOutClassId)
        if assigned != 0 {
            out_cid = assigned
        }
    }
    WriteAt[u32](out_id_ptr, 0, out_cid)
    return StOk
}

BridgeAgentNew(cluster_ptr: *u8, opts_ptr: *u8, out_ptr: *u8): i32 {
    if !ValidAlignedPtr(out_ptr, 8) || FindClusterIdx(cluster_ptr) < 0 { return StInvalidArgument }
    if OnActiveCallbackStack() || OnActiveAgentThread() { return StBusy }
    var ag_cfg := DefaultAgentCfg()
    if PtrAddr(opts_ptr) != 0 {
        if !ValidAlignedPtr(opts_ptr, 4) { return StInvalidArgument }
        sz := ReadAt[u32](opts_ptr, 0)
        if sz < 4 { return StInvalidArgument }
        if sz > 40 { return StVersion }
        if sz >= 8 && ReadAt[u32](opts_ptr, 4) != 0 { return StInvalidArgument }
        if sz >= 16 && !ValidAlignedPtr(opts_ptr, 8) { return StInvalidArgument }
        if sz >= 16 { ag_cfg.hard_rel_ns = ReadAt[u64](opts_ptr, 8) }
        if sz >= 24 { ag_cfg.soft_rel_ns = ReadAt[u64](opts_ptr, 16) }
        if sz >= 32 { ag_cfg.seed = ReadAt[u64](opts_ptr, 24) }
        if sz >= 36 { ag_cfg.has_seed = ReadAt[u32](opts_ptr, 32) != 0 }
    }
    io := runtime.TaskIo() else { return StBusy }
    if !AcquireApiGate(io) { return StTerminated }
    defer ReleaseApiGate()
    active_c := AcqU64(&GActiveClusterTokenAddr)
    if active_c == 0 || active_c != PtrAddr(cluster_ptr) { return StClosed }

    cur := AcqI32(&GAgentCursor)
    if cur >= Trunc[i32](MaxAgentTokens) { return StOutOfMemory }
    aidx := Cast[int](cur)
    RelI32(&GAgentCursor, cur +% 1)
    agen := AddU64(&GNextAgentGen, 1)
    RelU32(&GAgentUsed[aidx], 1)
    RelU32(&GAgentReleased[aidx], 0)
    RelU64(&GAgentGen[aidx], agen)

    st := SendEngineCmdUnderGate(io, CmdNewAgent, 0, aidx, agen, DefaultClusterCfg(), ag_cfg, true)
    if st != StOk {
        RelU32(&GAgentReleased[aidx], 1)
        return st
    }
    WriteAt[*u8](out_ptr, 0, RefToOpaquePtr(&GAgentTokenWords[aidx]))
    return StOk
}

BridgeAgentRelease(agent_ptr: *u8): i32 {
    aidx := FindAgentIdx(agent_ptr)
    if aidx < 0 { return StInvalidArgument }
    if OnActiveCallbackStack() || OnActiveAgentThread() { return StBusy }
    if AcqU32(&GAgentUsed[aidx]) == 0 { return StInvalidArgument }
    if !CasU32(&GAgentReleased[aidx], 0, 1) { return StClosed }
    agen := AcqU64(&GAgentGen[aidx])
    if AcqI32(&GActiveEnteredAgentIdx) == Trunc[i32](aidx) && AcqU64(&GActiveEnteredAgentGen) == agen {
        PokeActiveAgentTerm(aidx, agen)
        io := runtime.TaskIo() else {
            GAgentWake.Wake()
            return StOk
        }
        _ = SendEngineCmdAndWait(io, CmdExitAgent, 0, aidx, agen, DefaultClusterCfg(), DefaultAgentCfg(), true)
    }
    return StOk
}

IsAgentLiveLockFree(agent_ptr: *u8): (st: i32, idx: int, agen: u64) {
    aidx := FindAgentIdx(agent_ptr)
    if aidx < 0 { return (st: StInvalidArgument, idx: -1, agen: 0) }
    if AcqU32(&GAgentUsed[aidx]) == 0 { return (st: StInvalidArgument, idx: -1, agen: 0) }
    if AcqU32(&GAgentReleased[aidx]) != 0 { return (st: StClosed, idx: -1, agen: 0) }
    agen := AcqU64(&GAgentGen[aidx])
    if AcqI32(&GActiveEnteredAgentIdx) != Trunc[i32](aidx) || AcqU64(&GActiveEnteredAgentGen) != agen {
        return (st: StClosed, idx: -1, agen: 0)
    }
    if AcqU32(&GActiveAgentTerminated) != 0 {
        return (st: StTerminated, idx: -1, agen: 0)
    }
    return (st: StOk, idx: aidx, agen: agen)
}

BridgeAgentSetDeadline(agent_ptr: *u8, hard_ns: u64, soft_ns: u64): i32 {
    chk := IsAgentLiveLockFree(agent_ptr)
    if chk.st != StOk { return if chk.st == StTerminated { StClosed } else { chk.st } }
    return if SetActiveWatchDeadlines(chk.idx, chk.agen, hard_ns, soft_ns) { StOk } else { StClosed }
}

BridgeAgentTerminate(agent_ptr: *u8): i32 {
    chk := IsAgentLiveLockFree(agent_ptr)
    if chk.st != StOk { return if chk.st == StTerminated { StOk } else { chk.st } }
    RelU32(&GActiveAgentTerminated, 1)
    PokeActiveAgentTerm(chk.idx, chk.agen)
    GAgentWake.Wake()
    GTicketFwdReplyWake.Wake()
    return StOk
}

BridgeAgentRequestInterrupt(agent_ptr: *u8, fn_ptr: *u8, ctx_ptr: *u8): i32 {
    if PtrAddr(fn_ptr) == 0 { return StInvalidArgument }
    chk := IsAgentLiveLockFree(agent_ptr)
    if chk.st != StOk { return if chk.st == StTerminated { StClosed } else { chk.st } }
    AcquirePostLock()
    RelU64(&GIntFn, PtrAddr(fn_ptr))
    RelU64(&GIntCtx, PtrAddr(ctx_ptr))
    RelI32(&GIntAgentIdx, Trunc[i32](chk.idx))
    RelU64(&GIntAgentGen, chk.agen)
    RelU32(&GIntPending, 1)
    ReleasePostLock()
    _ = PokeActiveAgentHost(chk.idx, chk.agen)
    GAgentWake.Wake()
    return StOk
}

BridgeAgentPost(agent_ptr: *u8, fn_ptr: *u8, ctx_ptr: *u8): i32 {
    if PtrAddr(fn_ptr) == 0 { return StInvalidArgument }
    chk := IsAgentLiveLockFree(agent_ptr)
    if chk.st != StOk { return if chk.st == StTerminated { StClosed } else { chk.st } }
    if !PushPostedTask(PtrAddr(fn_ptr), PtrAddr(ctx_ptr), Trunc[i32](chk.idx), chk.agen) { return StWouldBlock }
    GAgentWake.Wake()
    return StOk
}

BridgeAgentClosed(agent_ptr: *u8, out_info: *u8): i32 {
    aidx := FindAgentIdx(agent_ptr)
    if aidx < 0 || !ValidAlignedPtr(out_info, 4) { return StInvalidArgument }
    if AcqU32(&GAgentUsed[aidx]) == 0 { return StInvalidArgument }
    sz := ReadAt[u32](out_info, 0)
    if sz < 8 { return StInvalidArgument }
    if sz > 16 { return StVersion }
    agen := AcqU64(&GAgentGen[aidx])
    still_live := AcqU32(&GAgentReleased[aidx]) == 0 &&
        AcqI32(&GActiveEnteredAgentIdx) == Trunc[i32](aidx) &&
        AcqU64(&GActiveEnteredAgentGen) == agen &&
        AcqU32(&GActiveAgentTerminated) == 0
    if still_live { return StBusy }
    WriteAt[u32](out_info, 4, AcqU32(&GAgentExitReason[aidx]))
    if sz >= 16 && ValidAlignedPtr(out_info, 8) {
        WriteAt[u64](out_info, 8, AcqU64(&GAgentExitCollections[aidx]))
    }
    return StOk
}

BridgeAgentGcBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    kind := Trunc[u32](arg.u64_arg)
    if kind > 2 { return StInvalidArgument }
    prev_addr := PushCallbackInsideAddr(ctx)
    defer RelU64(&GCallbackInsideAddr, prev_addr)
    RunNativeTracePass(ctx)
    _ = ctx.w.TriggerGcKind(kind)
    ctx.area.PollWeakGlobals(mut *ctx.w)
    _ = ctx.w.PollBufferFinalizers()
    return StOk
}

BridgeAgentGc(agent_ptr: *u8, kind: u32): i32 {
    return WithInside(agent_ptr, u64(kind), NullPtr(), BridgeAgentGcBody)
}

BridgeAgentStatsBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 8) { return StInvalidArgument }
    sz := ReadAt[u32](arg.ptr_arg, 0)
    if sz < 32 { return StInvalidArgument }
    if sz > 40 { return StVersion }
    snap := ctx.w.AgentStatsSnapshot()
    WriteAt[u32](arg.ptr_arg, 4, snap.collections)
    WriteAt[u32](arg.ptr_arg, 8, snap.live_ext_buffers)
    WriteAt[u32](arg.ptr_arg, 12, snap.native_classes)
    WriteAt[u64](arg.ptr_arg, 16, snap.pending_microtasks)
    WriteAt[u32](arg.ptr_arg, 24, if snap.heap_lost { 1 } else { 0 })
    WriteAt[u32](arg.ptr_arg, 28, ctx.tables.c_frame_depth)
    if sz >= 40 { WriteAt[u64](arg.ptr_arg, 32, ctx.tables.trace_visited_count) }
    return StOk
}

BridgeAgentStats(agent_ptr: *u8, out_stats: *u8): i32 {
    return WithInside(agent_ptr, 0, out_stats, BridgeAgentStatsBody)
}

BridgeRunBegin(agent_ptr: *u8, fn_ptr: *u8, ctx_ptr: *u8, out_run: *u8): i32 {
    if !ValidAlignedPtr(out_run, 8) || PtrAddr(fn_ptr) == 0 { return StInvalidArgument }
    if OnActiveCallbackStack() || OnActiveAgentThread() { return StBusy }
    chk := IsAgentLiveLockFree(agent_ptr)
    if chk.st != StOk { return if chk.st == StTerminated { StClosed } else { chk.st } }
    if !CasU32(&GActiveAgentRunBusy, 0, 1) { return StBusy }

    AcquireTicketLock()
    if AcqU32(&GTicketAgentExited) != 0 {
        RelU32(&GActiveAgentRunBusy, 0)
        ReleaseTicketLock()
        return StClosed
    }
    if AcqU32(&GTicketState) != TicketFree {
        RelU32(&GActiveAgentRunBusy, 0)
        ReleaseTicketLock()
        return StBusy
    }
    gen_v := AddU64(&GTicketNextGen, 1)
    RelU64(&GTicketCurGen, gen_v)
    RelU64(&GTicketFnAddr, PtrAddr(fn_ptr))
    RelU64(&GTicketCtxAddr, PtrAddr(ctx_ptr))
    RelU64(&GTicketDetachAddr, 0)
    RelI32(&GTicketResult, StOk)
    RelU32(&GTicketState, TicketRunning)
    RelU32(&GTicketPendingRun, 1)
    ReleaseTicketLock()

    WriteAt[u64](out_run, 0, gen_v)
    GAgentWake.Wake()
    return StOk
}

BridgeRunNext(run_ticket: u64, timeout_ns: u64, req_ptr: *u8): i32 {
    if run_ticket == 0 || !ValidAlignedPtr(req_ptr, 8) { return StInvalidArgument }
    sz := ReadAt[u32](req_ptr, 0)
    if sz < 32 { return StInvalidArgument }
    if sz > 32 { return StVersion }
    if OnActiveCallbackStack() || OnActiveAgentThread() { return StBusy }
    io := runtime.TaskIo() else { return StBusy }

    deadline_ns: u64 = if timeout_ns == NoTimeoutNs { 0 } else if timeout_ns == 0 { 1 } else { ComputeAbsDeadline(timeout_ns) }
    for {
        AcquireTicketLock()
        if AcqU64(&GTicketCurGen) != run_ticket {
            ReleaseTicketLock()
            return StClosed
        }
        tst := AcqU32(&GTicketState)
        if tst == TicketDone {
            res := AcqI32(&GTicketResult)
            RelU32(&GTicketState, TicketFree)
            RelU64(&GTicketCurGen, 0)
            ReleaseTicketLock()
            WriteAt[u32](req_ptr, 4, ReqKindDone)
            WriteAt[*u8](req_ptr, 8, NullPtr())
            WriteAt[*u8](req_ptr, 16, NullPtr())
            WriteAt[u32](req_ptr, 24, 0)
            WriteAt[u32](req_ptr, 28, 0)
            return res
        }
        if tst == TicketForwarding {
            fk := AcqU32(&GTicketFwdKind)
            ff := AcqU64(&GTicketFwdFn)
            fa := AcqU64(&GTicketFwdArgs)
            fd := AcqU32(&GTicketFwdDepth)
            RelU32(&GTicketState, TicketForwardInFlight)
            ReleaseTicketLock()
            WriteAt[u32](req_ptr, 4, fk)
            WriteAt[*u8](req_ptr, 8, VoidFromAddr(ff))
            WriteAt[*u8](req_ptr, 16, VoidFromAddr(fa))
            WriteAt[u32](req_ptr, 24, fd)
            WriteAt[u32](req_ptr, 28, 0)
            return StOk
        }
        if tst == TicketForwardInFlight {
            ReleaseTicketLock()
            return StBusy
        }
        if tst != TicketRunning {
            ReleaseTicketLock()
            return StClosed
        }
        ReleaseTicketLock()

        if timeout_ns == 0 { return StTimeout }
        if timeout_ns != NoTimeoutNs {
            now := octavian.MonotonicNowNs()
            if now >= deadline_ns { return StTimeout }
            rem := deadline_ns -% now
            var expired := false
            var cancelled := false
            scope s := io.Scope() {
                s.CancelAfter(time.Nanos(Trunc[i64](if rem > 0x7FFF_FFFF_FFFF_FFFF { 0x7FFF_FFFF_FFFF_FFFF } else { rem })))
                GTicketWake.Wait(io) else {
                    if s.Expired() { expired = true } else { cancelled = true }
                }
            }
            if expired { return StTimeout }
            if cancelled { return StTerminated }
        } else {
            GTicketWake.Wait(io) else { return StTerminated }
        }
    }
}

BridgeRunReply(run_ticket: u64, status: i32): i32 {
    if run_ticket == 0 { return StInvalidArgument }
    AcquireTicketLock()
    if AcqU64(&GTicketCurGen) != run_ticket || AcqU32(&GTicketState) != TicketForwardInFlight {
        ReleaseTicketLock()
        return StInvalidArgument
    }
    RelI32(&GTicketFwdReplyStatus, status)
    RelU32(&GTicketFwdReplyReady, 1)
    RelU32(&GTicketState, TicketRunning)
    GTicketFwdReplyWake.Wake()
    ReleaseTicketLock()
    return StOk
}

BridgeRunDetach(run_ticket: u64, on_done: *u8): i32 {
    if run_ticket == 0 || PtrAddr(on_done) == 0 { return StInvalidArgument }
    var wake_agent := false
    var st := StOk
    AcquireTicketLock()
    if AcqU64(&GTicketCurGen) != run_ticket {
        st = StClosed
    } else {
        tst := AcqU32(&GTicketState)
        if tst == TicketRunning {
            RelU64(&GTicketDetachAddr, PtrAddr(on_done))
            RelU32(&GTicketState, TicketDetached)
            wake_agent = true
        } else if tst == TicketDone {
            RelU64(&GTicketDetachAddr, PtrAddr(on_done))
            if AcqU32(&GTicketAgentExited) != 0 {
                RelU32(&GTicketState, TicketFree)
                RelU64(&GTicketCurGen, 0)
                st = StClosed
            } else {
                RelU32(&GTicketState, TicketDetachPending)
                wake_agent = true
            }
        } else if tst == TicketForwarding || tst == TicketForwardInFlight {
            st = StBusy
        } else {
            st = StClosed
        }
    }
    ReleaseTicketLock()
    if wake_agent { GAgentWake.Wake() }
    return st
}

// =========================================================================
// Images (`oct_image_load/map/free`) and Trace Events (`oct_trace_events`)
// =========================================================================

BridgeImageLoad(engine_ptr: *u8, bytes_ptr: *u8, len: uint, out_img: *u8): i32 {
    if FindEngineIdx(engine_ptr) < 0 || !ValidAlignedPtr(out_img, 8) { return StInvalidArgument }
    active_e := AcqU64(&GActiveEngineTokenAddr)
    if active_e == 0 || active_e != PtrAddr(engine_ptr) { return StClosed }
    if len < 16 || PtrAddr(bytes_ptr) == 0 || len > MaxCapiBytes { return StInvalidArgument }
    if !ValidAlignedPtr(bytes_ptr, 4) { return StInvalidArgument }
    magic := ReadAt[u32](bytes_ptr, 0)
    ver := ReadAt[u32](bytes_ptr, 4)
    if magic != OctImageMagic || ver != OctImageVersion { return StVersion }
    for i in 0..TokenPoolCount {
        if CasU32(&GImageActive[i], 0, 1) {
            RelU64(&GImageByteLen[i], u64(len))
            WriteAt[*u8](out_img, 0, RefToOpaquePtr(&GImageTokenWords[i]))
            return StOk
        }
    }
    return StOutOfMemory
}

BridgeImageMap(engine_ptr: *u8, path_ptr: *u8, out_img: *u8): i32 {
    if FindEngineIdx(engine_ptr) < 0 || !ValidAlignedPtr(out_img, 8) || PtrAddr(path_ptr) == 0 { return StInvalidArgument }
    active_e := AcqU64(&GActiveEngineTokenAddr)
    if active_e == 0 || active_e != PtrAddr(engine_ptr) { return StClosed }
    // Verify non-empty C path; image file mapping returns OCT_VERSION unless backed by a validated OCTI file.
    if ReadAt[u8](path_ptr, 0) == 0 { return StInvalidArgument }
    return StVersion
}

BridgeImageFree(img_ptr: *u8): i32 {
    idx := FindImageIdx(img_ptr)
    if idx < 0 { return StInvalidArgument }
    if !CasU32(&GImageActive[idx], 1, 0) { return StClosed }
    RelU64(&GImageByteLen[idx], 0)
    return StOk
}

BridgeTraceEvents(engine_ptr: *u8, categories: *u8, writer_ptr: *u8, ctx_ptr: *u8): i32 {
    if FindEngineIdx(engine_ptr) < 0 || PtrAddr(writer_ptr) == 0 { return StInvalidArgument }
    active_e := AcqU64(&GActiveEngineTokenAddr)
    if active_e == 0 || active_e != PtrAddr(engine_ptr) { return StClosed }
    _ = categories
    payload := b"{\"traceEvents\":[{\"name\":\"octavian.engine\",\"cat\":\"octavian\",\"ph\":\"i\",\"ts\":0,\"pid\":1,\"tid\":1}]}"
    return CallWriterFn(PtrAddr(writer_ptr), ctx_ptr, SliceDataPtr(payload), Cast[uint](payload.Len()))
}
