// Why: each spawned agent needs an off-thread host service task handling inbox posts, calls, scope pools, WaiterTable, and Test262 groups.
// What: RunAgentSvcLoop and WaiterTable/ParkingTable/pool-worker service handlers.
// How: drains SvcPipe requests inside RunSpawnedAgentBody Io scope against ClusterSupervisorShared, AgentRegistry, and AgentInboxBank.

import oct_base.sync
import oct_exec.agents
import oct_exec.runtime
import oct_heap.cx
import oct_heap.trusted
import oct_platform.native
import std.atomic
import stdrt = std.runtime

/// Per-agent host service task running inside `RunSpawnedAgentBody`'s Io scope.
/// Bridges Io-free JS native invocations over `SvcPipe` to `ClusterSupervisorShared`, `AgentRegistry`,
/// `AgentInboxBank`, `AgentExitTable`, and `SupervisorMailbox`.
RunAgentSvcLoop(
    io: Io,
    sup: &ClusterSupervisorShared,
    self_id: agents.AgentId,
    slot: &agents.AgentSlot,
    pipe: &runtime.SvcPipe,
    blk_pipe: &agents.BlockingPipe,
    t262_is_worker: bool,
    t262_group_slot: int,
    t262_group_gen: u32,
) {
    alloc := sup.heap.Alloc()
    var wait_a := Arena.New(sup.heap) else { return }
    defer wait_a.Free()

    var slab := SvcPayloadSlab.New(&wait_a)
    var rslab := SvcU64Slab.New(&wait_a)
    var bslab := SvcU64Slab.New(&wait_a)
    var waiting_calls := List[SvcWaitingCall].New(&wait_a)
    var pool_workers := List[SvcPoolWorker].New(&wait_a)
    var queued_scope := List[SvcQueuedScopeTask].New(&wait_a)
    var park_list := agents.AgentBucketList.New(&wait_a)
    var wait_list := agents.AgentBucketList.New(&wait_a)
    var wait_async_stores := List[u32].New(&wait_a)
    var woken_buf := List[agents.WaiterEntry].New(&wait_a)
    var wait_cancel_flag := atomic.Atomic[u32].New(0)
    var held_overflow := agents.HeldMutexList.New(&wait_a)
    var next_wait_ticket: u32 = 1
    var drained_park_list := false
    var t262_state := Test262SvcState(
        is_worker: t262_is_worker,
        group_slot: t262_group_slot,
        group_gen: t262_group_gen,
        worker_left: false,
        last_bcast_seq: 0,
    )
    var t262_stores := List[u32].New(&wait_a)

    defer {
        CleanupTest262SvcGroup(io, sup, mut t262_state, &t262_stores)
        if !drained_park_list {
            _ = sup.parking.RemoveAgentEntries(self_id.signifier, mut park_list)
        }
        removed_waits := sup.waiters.RemoveAgentEntries(self_id.signifier, mut wait_list)
        if removed_waits > 0 {
            var rem_idx := 0
            for rem_idx < wait_async_stores.Len() && Cast[u32](rem_idx) < removed_waits {
                st_raw := wait_async_stores.Items()[rem_idx]
                if st_raw != 0 {
                    _ = sup.stores.ReleaseShared(sup.cage_val, sup.tbl, trusted.StoreIndex(raw: st_raw))
                }
                rem_idx += 1
            }
        }
        held_overflow.Clear()
        for wc in waiting_calls.Items() {
            UnpinWordsInBank(sup, rslab.Get(wc.refs_slot))
            slab.FreeSlot(wc.payload_slot)
            rslab.FreeSlot(wc.refs_slot)
            bslab.FreeSlot(wc.blocks_slot)
        }
        for qs in queued_scope.Items() {
            UnpinWordsInBank(sup, rslab.Get(qs.refs_slot))
            slab.FreeSlot(qs.payload_slot)
            rslab.FreeSlot(qs.refs_slot)
            bslab.FreeSlot(qs.blocks_slot)
        }
        for pw in pool_workers.Items() {
            TerminateSlotImmediate(sup.reg, pw.id)
        }
    }

    scope svc_sub := io.ScopeWith(Limits(tasks: 4096, stack: StackSize.Default)) {
        for {
            // acquire; pairs with AcqRel FetchAdd in SvcPipe.PushReq and RequestClose
            seq := pipe.req_seq.Load(atomic.Acquire)
            var popped := false
            match pipe.req_q.Pop() {
                .Item(val: req) {
                    popped = true
                    if req.op == runtime.SvcOpTerminate || req.op == runtime.SvcOpAwaitExit {
                        target := agents.NewAgentId(req.target_cluster, req.target_slot, req.target_sig)
                        if req.op == runtime.SvcOpTerminate {
                            TerminateSlotImmediate(sup.reg, target)
                        }
                        call_id := req.u0
                        with_rec := req.op == runtime.SvcOpAwaitExit
                        rep_op := req.op
                        req.Free()
                        svc_sub.go WaitExitAndNotify(io, sup, self_id, target, call_id, with_rec)
                        var rep := runtime.SvcPacket.Empty(sup.heap, rep_op)
                        rep.status = runtime.SvcStatusOk
                        _ = pipe.PushRep(rep)
                    } else if req.op == runtime.SvcOpScopeAbort {
                        abort_scope := req.u0
                        req.Free()
                        var qi := 0
                        for qi < queued_scope.Len() {
                            if queued_scope.Items()[qi].scope_id == abort_scope {
                                rem := queued_scope.Items()[qi]
                                var term_rep: [1]u8 = [agents.CallReplyTerminated]
                                SendReplyToCaller(sup, self_id, self_id, rem.call_id, &term_rep)
                                UnpinWordsInBank(sup, rslab.Get(rem.refs_slot))
                                slab.FreeSlot(rem.payload_slot)
                                rslab.FreeSlot(rem.refs_slot)
                                bslab.FreeSlot(rem.blocks_slot)
                                last := queued_scope.Len() - 1
                                if qi != last {
                                    queued_scope.ItemsMut()[qi] = queued_scope.Items()[last]
                                }
                                _ = queued_scope.Pop()
                                continue
                            }
                            qi += 1
                        }
                        var any_busy := false
                        for pw in pool_workers.Items() {
                            if pw.busy && pw.scope_id == abort_scope {
                                any_busy = true
                                break
                            }
                        }
                        if any_busy {
                            svc_sub.go ScopeGraceTimer(io, pipe, abort_scope)
                        }
                    } else if req.op == agents.SvcOpRunBlocking {
                        if breq := PrepareSvcRunBlocking(sup, pipe, blk_pipe, req) {
                            ticket := breq.ticket
                            slot.OpenWait(ticket)
                            _ = slot.SetBlocked()
                            if !blk_pipe.PushReq(breq) {
                                _ = slot.CompleteWait(ticket, agents.WaitStatus.None)
                                RestoreAgentRunningAfterBlocking(slot)
                                PushBlockingErrorReply(sup.heap, pipe, agents.BlockingStatusCanceled)
                                slot.WakePark()
                            }
                        }
                    } else if req.op == agents.SvcOpRunBlockingEnd {
                        req.Free()
                    } else if req.op == agents.SvcOpAtomicsWaitPrepare {
                        store_raw := req.target_cluster
                        store_gen := req.target_slot
                        abs_off := req.target_sig
                        byte_idx := req.u0
                        expected := Trunc[i64](req.u1)
                        packed_to := req.u2
                        is_i64 := req.flag
                        req.Free()
                        has_to := (packed_to & AwTimeoutPresentBit) != 0
                        to_ns := packed_to & AwTimeoutMask
                        ticket := next_wait_ticket
                        next_wait_ticket = if ticket +% 1 == 0 { 1 } else { ticket +% 1 }
                        var eng := sync.EngineSync.New()
                        var eng_mem := sync.EngineSync.New()
                        var mem := agents.CageAtomicsAccess.New(sup.cage_val)
                        blk := agents.BlockRef(index: store_raw, generation: store_gen)
                        prep := agents.AtomicsWaitPrepareWith(
                            mut eng,
                            mut eng_mem,
                            sup.waiters,
                            mut mem,
                            byte_idx,
                            blk,
                            abs_off,
                            is_i64,
                            expected,
                            self_id.signifier,
                            slot,
                            ticket,
                            native.MonotonicNowNs(),
                            mut wait_list,
                        )
                        if prep.kind == agents.AtomicsWaitPrepKind.Parked {
                            _ = slot.SetBlocked()
                            // release; pairs with acquire load in RunAtomicsWaitWatcher
                            wait_cancel_flag.Store(0, atomic.Release)
                            svc_sub.go RunAtomicsWaitWatcher(io, sup, self_id, slot, pipe, prep.ticket, prep.wref, has_to, to_ns, &wait_cancel_flag)
                        } else {
                            var rep := runtime.SvcPacket.Empty(sup.heap, agents.SvcOpAtomicsWaitPrepare)
                            rep.status = if prep.kind == agents.AtomicsWaitPrepKind.NotEqual { AwStatusNotEqual } else { AwStatusFull }
                            _ = pipe.PushRep(rep)
                        }
                    } else if req.op == agents.SvcOpAtomicsWaitCancel {
                        req.Free()
                        // release; pairs with acquire load in RunAtomicsWaitWatcher
                        wait_cancel_flag.Store(1, atomic.Release)
                        slot.WakePark()
                    } else if req.op == agents.SvcOpAtomicsNotify {
                        store_raw := req.target_cluster
                        store_gen := req.target_slot
                        byte_idx := req.u0
                        cnt := Trunc[u32](if req.u1 > 0xFFFF_FFFF { 0xFFFF_FFFF } else { req.u1 })
                        req.Free()
                        var eng := sync.EngineSync.New()
                        var eng_tgt := sync.EngineSync.New()
                        var tgt := ClusterAtomicsNotifyTarget(sup: sup, sender_id: self_id)
                        blk := agents.BlockRef(index: store_raw, generation: store_gen)
                        woken := agents.AtomicsNotifyWith(
                            mut eng,
                            mut eng_tgt,
                            sup.waiters,
                            mut tgt,
                            self_id.signifier,
                            byte_idx,
                            blk,
                            cnt,
                            mut woken_buf,
                        ) else { u32(0) }
                        var rep := runtime.SvcPacket.Empty(sup.heap, agents.SvcOpAtomicsNotify)
                        rep.status = runtime.SvcStatusOk
                        rep.u0 = u64(woken)
                        _ = pipe.PushRep(rep)
                    } else if req.op == agents.SvcOpAtomicsWaitAsyncPrepare {
                        store_raw := req.target_cluster
                        store_gen := req.target_slot
                        abs_off := req.target_sig
                        byte_idx := req.u0
                        expected := Trunc[i64](req.u1)
                        packed_to := req.u2
                        is_i64 := req.flag
                        promise_ticket := req.status
                        req.Free()
                        has_to := (packed_to & AwTimeoutPresentBit) != 0
                        to_ns := packed_to & AwTimeoutMask
                        var eng := sync.EngineSync.New()
                        var eng_mem := sync.EngineSync.New()
                        var mem := agents.CageAtomicsAccess.New(sup.cage_val)
                        blk := agents.BlockRef(index: store_raw, generation: store_gen)
                        prep := agents.AtomicsWaitAsyncPrepareWith(
                            mut eng,
                            mut eng_mem,
                            sup.waiters,
                            mut mem,
                            byte_idx,
                            blk,
                            abs_off,
                            is_i64,
                            expected,
                            self_id.signifier,
                            promise_ticket,
                            native.MonotonicNowNs(),
                            mut wait_list,
                        )
                        var rep := runtime.SvcPacket.Empty(sup.heap, agents.SvcOpAtomicsWaitAsyncPrepare)
                        if prep.kind == agents.AtomicsWaitPrepKind.Parked {
                            RecordWaitAsyncStore(mut wait_async_stores, store_raw)
                            if has_to && to_ns > 0 {
                                svc_sub.go RunWaitAsyncTimerTask(io, sup, self_id, prep.wref, promise_ticket, blk, to_ns)
                            }
                            rep.status = AwStatusOk
                        } else if prep.kind == agents.AtomicsWaitPrepKind.NotEqual {
                            rep.status = AwStatusNotEqual
                        } else {
                            rep.status = AwStatusFull
                        }
                        _ = pipe.PushRep(rep)
                    } else if req.op >= runtime.SvcOpTest262Start && req.op <= runtime.SvcOpTest262Sleep {
                        HandleTest262SvcRequest(io, sup, pipe, mut t262_state, mut t262_stores, req)
                    } else if req.op >= cx.AtomicsSvcOpMutexParkPrepare && req.op <= cx.AtomicsSvcOpMutexHasHeldSeq {
                        HandleMutexCondSvcRequest(
                            io,
                            sup,
                            self_id,
                            slot,
                            pipe,
                            mut park_list,
                            mut held_overflow,
                            mut next_wait_ticket,
                            mut drained_park_list,
                            req,
                        )
                    } else {
                        HandleSvcRequest(
                            io,
                            sup,
                            self_id,
                            pipe,
                            alloc,
                            mut slab,
                            mut rslab,
                            mut bslab,
                            mut waiting_calls,
                            mut pool_workers,
                            mut queued_scope,
                            req,
                        )
                    }
                }
                .InProgress {
                    atomic.Pause()
                    continue
                }
                .Empty {}
            }
            if popped {
                continue
            }
            // acquire; pairs with Release store in SvcPipe.RequestClose
            if pipe.closed.Load(atomic.Acquire) != 0 {
                break
            }
            pipe.req_seq.Wait(io, seq) else { break }
        }
        svc_sub.Cancel()
    }
}

RecordWaitAsyncStore(stores: mut List[u32], store_raw: u32) {
    _ = stores.Push(store_raw) else {}
}

QueueWaitingCall(
    sup: &ClusterSupervisorShared,
    slab: mut SvcPayloadSlab,
    rslab: mut SvcU64Slab,
    bslab: mut SvcU64Slab,
    waiting_calls: mut List[SvcWaitingCall],
    target: agents.AgentId,
    sender: agents.AgentId,
    call_id: u64,
    payload: []u8,
    ref_words: []u64,
    block_words: []u64,
    acct: u64,
): bool {
    ps := slab.AllocCopy(payload) else { return false }
    rs := rslab.AllocCopy(ref_words) else {
        slab.FreeSlot(ps)
        return false
    }
    bs := bslab.AllocCopy(block_words) else {
        slab.FreeSlot(ps)
        rslab.FreeSlot(rs)
        return false
    }
    if !PinWordsInBank(sup, ref_words) {
        slab.FreeSlot(ps)
        rslab.FreeSlot(rs)
        bslab.FreeSlot(bs)
        return false
    }
    waiting_calls.Push(SvcWaitingCall(
        target: target,
        sender: sender,
        call_id: call_id,
        payload_slot: ps,
        refs_slot: rs,
        blocks_slot: bs,
        accounted_bytes: acct,
    )) else {
        UnpinWordsInBank(sup, ref_words)
        slab.FreeSlot(ps)
        rslab.FreeSlot(rs)
        bslab.FreeSlot(bs)
        return false
    }
    return true
}

QueueScopeTask(
    sup: &ClusterSupervisorShared,
    slab: mut SvcPayloadSlab,
    rslab: mut SvcU64Slab,
    bslab: mut SvcU64Slab,
    queued_scope: mut List[SvcQueuedScopeTask],
    scope_id: u64,
    call_id: u64,
    concurrency: u32,
    payload: []u8,
    ref_words: []u64,
    block_words: []u64,
): bool {
    ps := slab.AllocCopy(payload) else { return false }
    rs := rslab.AllocCopy(ref_words) else {
        slab.FreeSlot(ps)
        return false
    }
    bs := bslab.AllocCopy(block_words) else {
        slab.FreeSlot(ps)
        rslab.FreeSlot(rs)
        return false
    }
    if !PinWordsInBank(sup, ref_words) {
        slab.FreeSlot(ps)
        rslab.FreeSlot(rs)
        bslab.FreeSlot(bs)
        return false
    }
    queued_scope.Push(SvcQueuedScopeTask(
        scope_id: scope_id,
        call_id: call_id,
        concurrency: concurrency,
        payload_slot: ps,
        refs_slot: rs,
        blocks_slot: bs,
    )) else {
        UnpinWordsInBank(sup, ref_words)
        slab.FreeSlot(ps)
        rslab.FreeSlot(rs)
        bslab.FreeSlot(bs)
        return false
    }
    return true
}

DispatchScopeTaskToWorker(
    io: Io,
    sup: &ClusterSupervisorShared,
    self_id: agents.AgentId,
    slab: mut SvcPayloadSlab,
    rslab: mut SvcU64Slab,
    bslab: mut SvcU64Slab,
    waiting_calls: mut List[SvcWaitingCall],
    pool_workers: mut List[SvcPoolWorker],
    scope_id: u64,
    call_id: u64,
    concurrency: u32,
    payload: []u8,
    ref_words: []u64,
    block_words: []u64,
): bool {
    // 1. Reuse an idle live pool worker if one exists.
    workers := pool_workers.ItemsMut()
    for i in 0..workers.Len() {
        if !workers[i].busy && sup.reg.LookupLive(workers[i].id).IsSome() {
            workers[i].busy = true
            workers[i].scope_id = scope_id
            workers[i].call_id = call_id
            acct := if payload.Len() > 0 { Cast[u64](payload.Len()) } else { u64(1) }
            st := PushCallToTarget(sup, self_id, workers[i].id, call_id, payload, ref_words, block_words, acct, true)
            if st == agents.InboxPushStatus.Ok {
                return true
            }
            if st == agents.InboxPushStatus.WouldBlock {
                if QueueWaitingCall(sup, slab, rslab, bslab, waiting_calls, workers[i].id, self_id, call_id, payload, ref_words, block_words, acct) {
                    return true
                }
                workers[i].busy = false
                workers[i].scope_id = 0
                workers[i].call_id = 0
                var err_rep: [1]u8 = [agents.CallReplyErr]
                SendReplyToCaller(sup, workers[i].id, self_id, call_id, &err_rep)
                return true
            }
            // Worker closed/OOM: clear slot and fall through to try spawning replacement.
            workers[i].busy = false
            workers[i].scope_id = 0
            workers[i].call_id = 0
        }
    }

    // 2. Spawn a new pool worker up to `concurrency` (default `std.runtime.Carriers`).
    var alive_cnt := 0
    for w in pool_workers.Items() {
        if sup.reg.LookupLive(w.id).IsSome() {
            alive_cnt += 1
        }
    }
    raw_lim := if concurrency > 0 { Cast[int](concurrency) } else { stdrt.Carriers() }
    eff_lim := if raw_lim < 1 { 1 } else { raw_lim }
    if alive_cnt < eff_lim {
        var opts := AgentSpawnOptions.Default()
        opts.keep_alive = true
        opts.is_pool = true
        opts.can_block = true
        opts.queue_limit = agents.DefaultQueueLimit
        sreq := SupervisorSpawnReq(
            req_id: 0,
            opts: opts,
            arg: 0,
            body: none,
            eval_off: 0,
            eval_len: 0,
            use_eval: false,
            bridge_slot: -1,
            eval_mode: SpawnModeDefault,
            snap_id: 0,
        )
        if wid := sup.mb.SendSpawnAndWait(io, sreq) {
            _ = pool_workers.Push(SvcPoolWorker(
                id: wid,
                busy: true,
                scope_id: scope_id,
                call_id: call_id,
            )) else {}
            acct := if payload.Len() > 0 { Cast[u64](payload.Len()) } else { u64(1) }
            st := PushCallToTarget(sup, self_id, wid, call_id, payload, ref_words, block_words, acct, true)
            if st == agents.InboxPushStatus.Ok {
                return true
            }
            if st == agents.InboxPushStatus.WouldBlock {
                if QueueWaitingCall(sup, slab, rslab, bslab, waiting_calls, wid, self_id, call_id, payload, ref_words, block_words, acct) {
                    return true
                }
                var err_rep: [1]u8 = [agents.CallReplyErr]
                SendReplyToCaller(sup, wid, self_id, call_id, &err_rep)
                return true
            }
            var term_rep: [1]u8 = [agents.CallReplyTerminated]
            SendReplyToCaller(sup, wid, self_id, call_id, &term_rep)
            return true
        }
    }
    return false
}

HandleSvcRequest(
    io: Io,
    sup: &ClusterSupervisorShared,
    self_id: agents.AgentId,
    pipe: &runtime.SvcPipe,
    alloc: &Alloc,
    slab: mut SvcPayloadSlab,
    rslab: mut SvcU64Slab,
    bslab: mut SvcU64Slab,
    waiting_calls: mut List[SvcWaitingCall],
    pool_workers: mut List[SvcPoolWorker],
    queued_scope: mut List[SvcQueuedScopeTask],
    req: runtime.SvcPacket,
) {
    defer req.Free()
    if req.op == runtime.SvcOpSpawn {
        var rep := runtime.SvcPacket.Empty(sup.heap, req.op)
        bslot := sup.mb.AcquireBridgeSlot(io)
        if bslot < 0 {
            rep.status = runtime.SvcStatusRangeError
            _ = pipe.PushRep(rep)
            return
        }
        bpipe := sup.reg_host.BridgePipeAt(sup.c_id, bslot) else {
            sup.mb.ReleaseBridgeSlot(bslot)
            rep.status = runtime.SvcStatusRangeError
            _ = pipe.PushRep(rep)
            return
        }
        bpipe.Reset(alloc)
        var pay := HeapList[u8].New(alloc)
        _ = SvcWriteU64(alloc, mut pay, req.u0) // spawn_id
        _ = SvcWriteU32(alloc, mut pay, self_id.cluster)
        _ = SvcWriteU32(alloc, mut pay, self_id.slot)
        _ = SvcWriteU64(alloc, mut pay, self_id.signifier)
        _ = SvcWriteU32(alloc, mut pay, Trunc[u32](req.extra.Len()))
        pay.Extend(alloc, req.extra.Items()) else {}
        _ = SvcWriteU32(alloc, mut pay, Trunc[u32](req.bytes.Len()))
        pay.Extend(alloc, req.bytes.Items()) else {}
        if !bpipe.SendReq(pay) {
            sup.mb.ReleaseBridgeSlot(bslot)
            rep.status = runtime.SvcStatusOutOfMemory
            _ = pipe.PushRep(rep)
            return
        }

        var opts := AgentSpawnOptions.Default()
        opts.can_block = req.flag
        opts.memory_limit = req.u1
        opts.queue_limit = if req.u2 > 0 { req.u2 } else { agents.DefaultQueueLimit }
        opts.keep_alive = req.target_cluster != 0
        opts.is_pool = req.target_slot != 0
        sreq := SupervisorSpawnReq(
            req_id: 0,
            opts: opts,
            arg: 0,
            body: none,
            eval_off: 0,
            eval_len: 0,
            use_eval: false,
            bridge_slot: bslot,
            eval_mode: SpawnModeChildScript,
            snap_id: 0,
        )
        child_id := sup.mb.SendSpawnAndWait(io, sreq) else {
            sup.mb.ReleaseBridgeSlot(bslot)
            rep.status = runtime.SvcStatusRangeError
            _ = pipe.PushRep(rep)
            return
        }
        rep.status = runtime.SvcStatusOk
        rep.target_cluster = child_id.cluster
        rep.target_slot = child_id.slot
        rep.target_sig = child_id.signifier
        _ = pipe.PushRep(rep)
        return
    }

    if req.op == runtime.SvcOpPostPreflight {
        var rep := runtime.SvcPacket.Empty(sup.heap, req.op)
        target := agents.NewAgentId(req.target_cluster, req.target_slot, req.target_sig)
        ib := sup.inboxes else {
            rep.status = runtime.SvcStatusClosed
            _ = pipe.PushRep(rep)
            return
        }
        pf := ib.PreflightPost(sup.reg, target)
        rep.status = match pf.status {
            .Ok { runtime.SvcStatusOk }
            .WouldBlock { runtime.SvcStatusWouldBlock }
            .Closed { runtime.SvcStatusClosed }
            .OutOfMemory { runtime.SvcStatusOutOfMemory }
        }
        rep.u0 = pf.remaining
        _ = pipe.PushRep(rep)
        return
    }

    if req.op == runtime.SvcOpPost {
        var rep := runtime.SvcPacket.Empty(sup.heap, req.op)
        target := agents.NewAgentId(req.target_cluster, req.target_slot, req.target_sig)
        ib := sup.inboxes else {
            rep.status = runtime.SvcStatusClosed
            _ = pipe.PushRep(rep)
            return
        }
        acct := if req.bytes.Len() > 0 { Cast[u64](req.bytes.Len()) } else { u64(1) }
        rec := BuildInboxRecordFromParts(
            sup,
            agents.InboxRecordKind.Data,
            self_id,
            0,
            req.bytes.Items(),
            req.refs.Items(),
            req.blocks.Items(),
            acct,
        ) else {
            rep.status = runtime.SvcStatusOutOfMemory
            _ = pipe.PushRep(rep)
            return
        }
        st := ib.PushRecord(sup.reg, target, rec, false)
        rep.status = match st {
            .Ok { runtime.SvcStatusOk }
            .WouldBlock { runtime.SvcStatusWouldBlock }
            .Closed { runtime.SvcStatusClosed }
            .OutOfMemory { runtime.SvcStatusOutOfMemory }
        }
        _ = pipe.PushRep(rep)
        return
    }

    if req.op == runtime.SvcOpCall {
        var rep := runtime.SvcPacket.Empty(sup.heap, req.op)
        target := agents.NewAgentId(req.target_cluster, req.target_slot, req.target_sig)
        acct := CallAccountedBytes(req.bytes.Items())
        st := PushCallToTarget(sup, self_id, target, req.u0, req.bytes.Items(), req.refs.Items(), req.blocks.Items(), acct, true)
        if st == agents.InboxPushStatus.WouldBlock {
            if QueueWaitingCall(sup, slab, rslab, bslab, waiting_calls, target, self_id, req.u0, req.bytes.Items(), req.refs.Items(), req.blocks.Items(), acct) {
                rep.status = runtime.SvcStatusOk
            } else {
                rep.status = runtime.SvcStatusOutOfMemory
            }
        } else {
            rep.status = match st {
                .Ok { runtime.SvcStatusOk }
                .WouldBlock { runtime.SvcStatusWouldBlock }
                .Closed { runtime.SvcStatusClosed }
                .OutOfMemory { runtime.SvcStatusOutOfMemory }
            }
        }
        _ = pipe.PushRep(rep)
        return
    }

    if req.op == runtime.SvcOpRoomAvailable {
        from_t := agents.NewAgentId(req.target_cluster, req.target_slot, req.target_sig)
        var i := 0
        for i < waiting_calls.Len() {
            cur := waiting_calls.Items()[i]
            if cur.target.slot == from_t.slot && cur.target.signifier == from_t.signifier {
                rw := rslab.Get(cur.refs_slot)
                bw := bslab.Get(cur.blocks_slot)
                st := PushCallToTarget(sup, cur.sender, cur.target, cur.call_id, slab.Get(cur.payload_slot), rw, bw, cur.accounted_bytes, true)
                if st == agents.InboxPushStatus.WouldBlock {
                    i += 1
                    continue
                }
                if st == agents.InboxPushStatus.Closed || st == agents.InboxPushStatus.OutOfMemory {
                    var term_rep: [1]u8 = [agents.CallReplyTerminated]
                    SendReplyToCaller(sup, cur.target, self_id, cur.call_id, &term_rep)
                }
                UnpinWordsInBank(sup, rw)
                slab.FreeSlot(cur.payload_slot)
                rslab.FreeSlot(cur.refs_slot)
                bslab.FreeSlot(cur.blocks_slot)
                last := waiting_calls.Len() - 1
                if i != last {
                    waiting_calls.ItemsMut()[i] = waiting_calls.Items()[last]
                }
                _ = waiting_calls.Pop()
                continue
            }
            i += 1
        }
        return
    }

    if req.op == runtime.SvcOpCallReply {
        caller := agents.NewAgentId(req.target_cluster, req.target_slot, req.target_sig)
        _ = SendReplyToCallerWithParts(sup, self_id, caller, req.u0, req.bytes.Items(), req.refs.Items(), req.blocks.Items())
        return
    }

    if req.op == runtime.SvcOpScopeRun {
        call_id := req.u0
        scope_id := req.u1
        concurrency := Trunc[u32](req.u2)
        if !DispatchScopeTaskToWorker(
            io,
            sup,
            self_id,
            slab,
            rslab,
            bslab,
            waiting_calls,
            pool_workers,
            scope_id,
            call_id,
            concurrency,
            req.bytes.Items(),
            req.refs.Items(),
            req.blocks.Items(),
        ) {
            if !QueueScopeTask(sup, slab, rslab, bslab, queued_scope, scope_id, call_id, concurrency, req.bytes.Items(), req.refs.Items(), req.blocks.Items()) {
                var err_rep: [1]u8 = [agents.CallReplyErr]
                SendReplyToCaller(sup, self_id, self_id, call_id, &err_rep)
            }
        }
        var rep := runtime.SvcPacket.Empty(sup.heap, req.op)
        rep.status = runtime.SvcStatusOk
        _ = pipe.PushRep(rep)
        return
    }

    if req.op == runtime.SvcOpScopeWorkerDone {
        done_call := req.u0
        workers := pool_workers.ItemsMut()
        for i in 0..workers.Len() {
            if workers[i].busy && workers[i].call_id == done_call {
                workers[i].busy = false
                workers[i].scope_id = 0
                workers[i].call_id = 0
            }
        }
        if queued_scope.Len() > 0 {
            next := queued_scope.Items()[0]
            for j in 0..(queued_scope.Len() - 1) {
                queued_scope.ItemsMut()[j] = queued_scope.Items()[j + 1]
            }
            _ = queued_scope.Pop()
            var tmp_p := HeapList[u8].New(alloc)
            defer tmp_p.Free(alloc)
            var tmp_r := HeapList[u64].New(alloc)
            defer tmp_r.Free(alloc)
            var tmp_b := HeapList[u64].New(alloc)
            defer tmp_b.Free(alloc)
            tmp_p.Extend(alloc, slab.Get(next.payload_slot)) else {}
            tmp_r.Extend(alloc, rslab.Get(next.refs_slot)) else {}
            tmp_b.Extend(alloc, bslab.Get(next.blocks_slot)) else {}
            dispatched := DispatchScopeTaskToWorker(
                io,
                sup,
                self_id,
                slab,
                rslab,
                bslab,
                waiting_calls,
                pool_workers,
                next.scope_id,
                next.call_id,
                next.concurrency,
                tmp_p.Items(),
                tmp_r.Items(),
                tmp_b.Items(),
            )
            if dispatched {
                UnpinWordsInBank(sup, tmp_r.Items())
                slab.FreeSlot(next.payload_slot)
                rslab.FreeSlot(next.refs_slot)
                bslab.FreeSlot(next.blocks_slot)
            } else {
                queued_scope.Push(next) else {
                    UnpinWordsInBank(sup, tmp_r.Items())
                    slab.FreeSlot(next.payload_slot)
                    rslab.FreeSlot(next.refs_slot)
                    bslab.FreeSlot(next.blocks_slot)
                    var err_rep: [1]u8 = [agents.CallReplyErr]
                    SendReplyToCaller(sup, self_id, self_id, next.call_id, &err_rep)
                }
            }
        }
        return
    }

    if req.op == runtime.SvcOpScopeAbortForce {
        abort_scope := req.u0
        var wi := 0
        for wi < pool_workers.Len() {
            pw := pool_workers.Items()[wi]
            if pw.busy && pw.scope_id == abort_scope {
                // Cancel any waiting call targeting this worker for pw.call_id before terminating it.
                var ci := 0
                for ci < waiting_calls.Len() {
                    wc := waiting_calls.Items()[ci]
                    if wc.call_id == pw.call_id && wc.target.slot == pw.id.slot && wc.target.signifier == pw.id.signifier {
                        var term_rep: [1]u8 = [agents.CallReplyTerminated]
                        SendReplyToCaller(sup, pw.id, self_id, wc.call_id, &term_rep)
                        UnpinWordsInBank(sup, rslab.Get(wc.refs_slot))
                        slab.FreeSlot(wc.payload_slot)
                        rslab.FreeSlot(wc.refs_slot)
                        bslab.FreeSlot(wc.blocks_slot)
                        wlast := waiting_calls.Len() - 1
                        if ci != wlast {
                            waiting_calls.ItemsMut()[ci] = waiting_calls.Items()[wlast]
                        }
                        _ = waiting_calls.Pop()
                        continue
                    }
                    ci += 1
                }
                if sup.reg.LookupLive(pw.id).IsSome() {
                    TerminateSlotImmediate(sup.reg, pw.id)
                } else {
                    var term_rep: [1]u8 = [agents.CallReplyTerminated]
                    SendReplyToCaller(sup, pw.id, self_id, pw.call_id, &term_rep)
                }
                last := pool_workers.Len() - 1
                if wi != last {
                    pool_workers.ItemsMut()[wi] = pool_workers.Items()[last]
                }
                _ = pool_workers.Pop()
                continue
            }
            wi += 1
        }
        return
    }
}
