// Why: octavian:agents needs host-side payload slabs, blocking dispatchers, and Io-coupled helpers kept out of engine/exec.
// What: SvcPayloadSlab, SvcU64Slab, SvcWaitingCall, SvcPoolWorker, SvcQueuedScopeTask, RunBlockingDispatcher, FindClusterBlockingWork, and RPC serialization helpers.
// How: isolates Io and cluster supervisor interactions in engine/api so engine/exec stays Io-free.

import oct_base.sync
import oct_exec.agents
import oct_exec.runtime
import oct_heap.cx
import oct_heap.trusted
import oct_object.exotic
import oct_platform.native
import std.atomic
import std.simd
import stdrt = std.runtime
import std.time

/// Reusable payload slot inside `SvcPayloadSlab` (non-linear, zero leak across arbitrary retries, tasks).
struct SvcByteSlot {
    off: int
    len: int
    cap: int
    in_use: bool
}

/// Reusable arena-backed byte slab for queued service payloads in `RunAgentSvcLoop`.
view struct SvcPayloadSlab {
    slots: List[SvcByteSlot]
    buf: List[u8]
}

SvcPayloadSlab.New(a: &Arena): SvcPayloadSlab from a {
    return SvcPayloadSlab(
        slots: List[SvcByteSlot].New(a),
        buf: List[u8].New(a),
    )
}

SvcPayloadSlab.AllocCopy(mut self, src: []u8): ?int {
    need := src.Len()
    items := self.slots.ItemsMut()
    for i in 0..items.Len() {
        if !items[i].in_use && items[i].cap >= need {
            items[i].in_use = true
            items[i].len = need
            base := items[i].off
            for j in 0..need {
                self.buf.ItemsMut()[base + j] = src[j]
            }
            return some(i)
        }
    }
    base := self.buf.Len()
    for b in src {
        self.buf.Push(b) else { return none }
    }
    idx := self.slots.Len()
    self.slots.Push(SvcByteSlot(off: base, len: need, cap: need, in_use: true)) else { return none }
    return some(idx)
}

SvcPayloadSlab.Get(&self, idx: int): []u8 from self {
    if idx < 0 || idx >= self.slots.Len() {
        return self.buf.Items()[0..0]
    }
    sl := self.slots.Items()[idx]
    return self.buf.Items()[sl.off..(sl.off + sl.len)]
}

SvcPayloadSlab.FreeSlot(mut self, idx: int) {
    if idx >= 0 && idx < self.slots.Len() {
        self.slots.ItemsMut()[idx].in_use = false
    }
}

/// Reusable arena-backed `u64` slab for `PublicRef` words and `TransferredBlock` words in `RunAgentSvcLoop`.
view struct SvcU64Slab {
    slots: List[SvcByteSlot]
    buf: List[u64]
}

SvcU64Slab.New(a: &Arena): SvcU64Slab from a {
    return SvcU64Slab(
        slots: List[SvcByteSlot].New(a),
        buf: List[u64].New(a),
    )
}

SvcU64Slab.AllocCopy(mut self, src: []u64): ?int {
    need := src.Len()
    items := self.slots.ItemsMut()
    for i in 0..items.Len() {
        if !items[i].in_use && items[i].cap >= need {
            items[i].in_use = true
            items[i].len = need
            base := items[i].off
            for j in 0..need {
                self.buf.ItemsMut()[base + j] = src[j]
            }
            return some(i)
        }
    }
    base := self.buf.Len()
    for v in src {
        self.buf.Push(v) else { return none }
    }
    idx := self.slots.Len()
    self.slots.Push(SvcByteSlot(off: base, len: need, cap: need, in_use: true)) else { return none }
    return some(idx)
}

SvcU64Slab.Get(&self, idx: int): []u64 from self {
    if idx < 0 || idx >= self.slots.Len() {
        return self.buf.Items()[0..0]
    }
    sl := self.slots.Items()[idx]
    return self.buf.Items()[sl.off..(sl.off + sl.len)]
}

SvcU64Slab.FreeSlot(mut self, idx: int) {
    if idx >= 0 && idx < self.slots.Len() {
        self.slots.ItemsMut()[idx].in_use = false
    }
}

/// Sub-task entry tracking a pending `agent.call` held in `SvcLoop` due to `queueLimit`.
struct SvcWaitingCall {
    target: agents.AgentId
    sender: agents.AgentId
    call_id: u64
    payload_slot: int
    refs_slot: int
    blocks_slot: int
    accounted_bytes: u64
}

/// Pool worker entry owned by an agent's `scope` service state (`04 6`).
struct SvcPoolWorker {
    id: agents.AgentId
    busy: bool
    scope_id: u64
    call_id: u64
}

/// Queued `s.run(...)` call waiting for a busy `scope` pool worker to become idle.
struct SvcQueuedScopeTask {
    scope_id: u64
    call_id: u64
    concurrency: u32
    payload_slot: int
    refs_slot: int
    blocks_slot: int
}

SvcWriteU8(alloc: &Alloc, b: mut HeapList[u8], v: u8): bool {
    b.Push(alloc, v) else { return false }
    return true
}

SvcWriteU32(alloc: &Alloc, b: mut HeapList[u8], v: u32): bool {
    if !SvcWriteU8(alloc, b, Trunc[u8](v & 0xFF)) { return false }
    if !SvcWriteU8(alloc, b, Trunc[u8]((v >> 8) & 0xFF)) { return false }
    if !SvcWriteU8(alloc, b, Trunc[u8]((v >> 16) & 0xFF)) { return false }
    return SvcWriteU8(alloc, b, Trunc[u8]((v >> 24) & 0xFF))
}

SvcWriteU64(alloc: &Alloc, b: mut HeapList[u8], v: u64): bool {
    if !SvcWriteU32(alloc, b, Trunc[u32](v & 0xFFFF_FFFF)) { return false }
    return SvcWriteU32(alloc, b, Trunc[u32](v >> 32))
}

SvcReadU8(bytes: []u8, off: mut int): ?u8 {
    cur := *off
    if cur >= bytes.Len() {
        return none
    }
    v := bytes[cur]
    *off = cur + 1
    return some(v)
}

SvcReadU32(bytes: []u8, off: mut int): ?u32 {
    cur := *off
    if cur + 4 > bytes.Len() {
        return none
    }
    b0 := u32(bytes[cur])
    b1 := u32(bytes[cur + 1]) << 8
    b2 := u32(bytes[cur + 2]) << 16
    b3 := u32(bytes[cur + 3]) << 24
    *off = cur + 4
    return some(b0 | b1 | b2 | b3)
}

SvcReadU64(bytes: []u8, off: mut int): ?u64 {
    lo := SvcReadU32(bytes, off) else { return none }
    hi := SvcReadU32(bytes, off) else { return none }
    return some(u64(lo) | (u64(hi) << 32))
}

/// Unpacks `[spawn_id: u64, parent_cluster: u32, parent_slot: u32, parent_sig: u64, name_len: u32, name..., src_len: u32, src...]`
/// passed via `BridgePipe` for `SpawnModeChildScript`.
UnpackChildScriptPacket(
    a: &Arena,
    bytes: []u8,
): ?(spawn_id: u64, parent: agents.AgentId, name: str, source: str) from a {
    var off := 0
    spawn_id := SvcReadU64(bytes, mut off) else { return none }
    pc := SvcReadU32(bytes, mut off) else { return none }
    ps := SvcReadU32(bytes, mut off) else { return none }
    psig := SvcReadU64(bytes, mut off) else { return none }
    nlen := Cast[int](SvcReadU32(bytes, mut off) else { return none })
    if nlen < 0 || off + nlen > bytes.Len() {
        return none
    }
    var nbuf := a.Slice[u8](nlen) else { return none }
    for i in 0..nlen {
        nbuf[i] = bytes[off + i]
    }
    off += nlen
    name := str.From(nbuf[..]) else { "" }

    slen := Cast[int](SvcReadU32(bytes, mut off) else { return none })
    if slen < 0 || off + slen > bytes.Len() {
        return none
    }
    var sbuf := a.Slice[u8](slen) else { return none }
    for i in 0..slen {
        sbuf[i] = bytes[off + i]
    }
    off += slen
    source := str.From(sbuf[..]) else { "" }
    return some((spawn_id: spawn_id, parent: agents.NewAgentId(pc, ps, psig), name: name, source: source))
}

/// Sends `[ReplySpawnDoneByte, ok_u8, type_len: u32, type..., err_len: u32, err...]` back to parent's inbox when child script eval finishes.
NotifyParentSpawnDone(
    sup: &ClusterSupervisorShared,
    child_id: agents.AgentId,
    parent: agents.AgentId,
    spawn_id: u64,
    ok: bool,
    err_type: str,
    err_text: str,
) {
    ib := sup.inboxes else { return }
    alloc := sup.heap.Alloc()
    var pay := HeapList[u8].New(alloc)
    _ = SvcWriteU8(alloc, mut pay, agents.ReplySpawnDoneByte)
    _ = SvcWriteU8(alloc, mut pay, if ok { 1 } else { 0 })
    tb := err_type.AsBytes()
    _ = SvcWriteU32(alloc, mut pay, Trunc[u32](tb.Len()))
    pay.Extend(alloc, tb) else {}
    eb := err_text.AsBytes()
    _ = SvcWriteU32(alloc, mut pay, Trunc[u32](eb.Len()))
    pay.Extend(alloc, eb) else {}
    rec := agents.InboxRecord.WithKindAndCallId(sup.heap, agents.InboxRecordKind.Reply, child_id, spawn_id, pay.Items(), 0) else {
        pay.Free(alloc)
        return
    }
    pay.Free(alloc)
    _ = ib.PushRecord(sup.reg, parent, rec, false)
}

// Pins every cluster-public ref among `ref_words` as an in-flight `PublicGC` root, all or none:
// returns false, with exactly this call's pins rolled back, when no bank or no pin-table slot can root one, so a
// queued call or scope task never holds an unrooted `PublicRef`.
PinWordsInBank(sup: &ClusterSupervisorShared, ref_words: []u64): bool {
    for i in 0..ref_words.Len() {
        if pr := agents.VerifyClusterPublicFromSvc(sup.pub_meta, ref_words[i]) {
            ib := sup.inboxes else { return false }
            if !ib.PinPublicCell(pr.Index()) {
                UnpinWordsInBank(sup, ref_words[..i])
                return false
            }
        }
    }
    return true
}

UnpinWordsInBank(sup: &ClusterSupervisorShared, ref_words: []u64) {
    if ref_words.Len() == 0 {
        return
    }
    ib := sup.inboxes else { return }
    for rw in ref_words {
        if pr := agents.VerifyClusterPublicFromSvc(sup.pub_meta, rw) {
            ib.UnpinPublicCell(pr.Index())
        }
    }
}

BuildInboxRecordFromParts(
    sup: &ClusterSupervisorShared,
    kind: agents.InboxRecordKind,
    sender: agents.AgentId,
    call_id: u64,
    payload: []u8,
    ref_words: []u64,
    block_words: []u64,
    accounted_bytes: u64,
): OutOfMemory!agents.InboxRecord from sup, payload, ref_words, block_words {
    alloc := sup.heap.Alloc()
    var pr_list := HeapList[agents.PublicRef].New(alloc)
    for rw in ref_words {
        if pr := agents.VerifyClusterPublicFromSvc(sup.pub_meta, rw) {
            pr_list.Push(alloc, pr) else err {
                pr_list.Free(alloc)
                fail err
            }
        }
    }
    var blk_list := HeapList[agents.TransferredBlock].New(alloc)
    var bi := 0
    for bi + 4 < block_words.Len() {
        w0 := block_words[bi]
        w1 := block_words[bi + 1]
        w2 := block_words[bi + 2]
        w3 := block_words[bi + 3]
        w4 := block_words[bi + 4]
        tb := agents.TransferredBlock(
            store: trusted.StoreIndex(raw: Trunc[u32](w0)),
            generation: Trunc[u32](w1),
            offset: 0,
            byte_len: w2,
            max_byte_len: w3,
            is_shared: (w4 & 1) != 0,
            resizable: (w4 & 2) != 0,
        )
        blk_list.Push(alloc, tb) else err {
            blk_list.Free(alloc)
            pr_list.Free(alloc)
            fail err
        }
        bi += 5
    }
    rec := agents.InboxRecord.WithKindCallIdAndParts(
        sup.heap,
        kind,
        sender,
        call_id,
        payload,
        pr_list.Items(),
        blk_list.Items(),
        accounted_bytes,
    ) else err {
        blk_list.Free(alloc)
        pr_list.Free(alloc)
        fail err
    }
    blk_list.Free(alloc)
    pr_list.Free(alloc)
    return rec
}

SendReplyToCallerWithParts(
    sup: &ClusterSupervisorShared,
    sender: agents.AgentId,
    caller: agents.AgentId,
    call_id: u64,
    payload: []u8,
    ref_words: []u64,
    block_words: []u64,
): bool {
    ib := sup.inboxes else { return false }
    rec := BuildInboxRecordFromParts(
        sup,
        agents.InboxRecordKind.Reply,
        sender,
        call_id,
        payload,
        ref_words,
        block_words,
        0,
    ) else { return false }
    return ib.PushRecord(sup.reg, caller, rec, false) == agents.InboxPushStatus.Ok
}

SendReplyToCaller(
    sup: &ClusterSupervisorShared,
    sender: agents.AgentId,
    caller: agents.AgentId,
    call_id: u64,
    payload: []u8,
) {
    var empty_r: [0]u64 = []
    var empty_b: [0]u64 = []
    _ = SendReplyToCallerWithParts(sup, sender, caller, call_id, payload, &empty_r, &empty_b)
}

TerminateSlotImmediate(reg: &agents.AgentRegistry, target: agents.AgentId) {
    slot := reg.LookupLive(target) else { return }
    var sy := sync.EngineSync.New()
    if slot.Gate().Poke(mut sy, target.signifier, agents.InterruptTermBit) {
        slot.WakePark()
    }
}

WaitExitAndNotify(
    io: Io,
    sup: &ClusterSupervisorShared,
    self_id: agents.AgentId,
    target: agents.AgentId,
    call_id: u64,
    with_record: bool,
) {
    var rcode := agents.ExitReasonCode(agents.ExitReason.Terminated)
    var held_locks := false
    for {
        // acquire; pairs with AcqRel NotifyWaiters / Store in AgentExitLog
        seq := sup.exits.changed_seq.Load(atomic.Acquire)
        if found := sup.exits.Find(target.signifier) {
            rcode = agents.ExitReasonCode(found.exit.reason)
            held_locks = found.exit.held_locks
            break
        }
        if sup.reg.LookupLive(target).IsNone() {
            // Check once more after observing !LookupLive in case exit published concurrently.
            if found2 := sup.exits.Find(target.signifier) {
                rcode = agents.ExitReasonCode(found2.exit.reason)
                held_locks = found2.exit.held_locks
            }
            break
        }
        sup.exits.changed_seq.Wait(io, seq) else { break }
    }
    var pay: [4]u8 = [
        agents.ReplyAgentExitByte,
        if with_record { u8(1) } else { u8(0) },
        Trunc[u8](rcode),
        if held_locks { u8(1) } else { u8(0) },
    ]
    SendReplyToCaller(sup, target, self_id, call_id, &pay)
}

/// Computes `queueLimit`-accounted payload size for a `Call` record, excluding enclosed caller script text.
CallAccountedBytes(bytes: []u8): u64 {
    if bytes.Len() == 0 {
        return 1
    }
    if bytes[0] == 1 && bytes.Len() >= 10 {
        var off := 9
        has_src := SvcReadU8(bytes, mut off) else { 0 }
        if has_src != 0 && off + 8 <= bytes.Len() {
            off += 4
            slen := Cast[int](SvcReadU32(bytes, mut off) else { 0 })
            if slen >= 0 && off + slen <= bytes.Len() {
                off += slen
                rem := bytes.Len() - off
                return 16 +% if rem > 0 { Cast[u64](rem) } else { u64(1) }
            }
        }
    }
    return Cast[u64](bytes.Len())
}

PushCallToTarget(
    sup: &ClusterSupervisorShared,
    sender: agents.AgentId,
    target: agents.AgentId,
    call_id: u64,
    bytes: []u8,
    ref_words: []u64,
    block_words: []u64,
    accounted_bytes: u64,
    notify_room: bool,
): agents.InboxPushStatus {
    ib := sup.inboxes else { return agents.InboxPushStatus.Closed }
    rec := BuildInboxRecordFromParts(
        sup,
        agents.InboxRecordKind.Call,
        sender,
        call_id,
        bytes,
        ref_words,
        block_words,
        accounted_bytes,
    ) else {
        return agents.InboxPushStatus.OutOfMemory
    }
    return ib.PushRecord(sup.reg, target, rec, notify_room)
}

/// Grace timer task for `scope` rejection (`04 6`): sleeps 100 ms then emits `SvcOpScopeAbortForce`.
ScopeGraceTimer(io: Io, pipe: &runtime.SvcPipe, abort_scope: u64) {
    io.Sleep(time.Millis(100)) else { return }
    // acquire; pairs with Release store in SvcPipe.RequestClose
    if pipe.closed.Load(atomic.Acquire) != 0 {
        return
    }
    var fpkt := runtime.SvcPacket.Empty(pipe.HeapPtr(), runtime.SvcOpScopeAbortForce)
    fpkt.u0 = abort_scope
    _ = pipe.PushReq(fpkt)
}

RestoreAgentRunningAfterBlocking(slot: &agents.AgentSlot) {
    // Wait for any temporary A25 helper claim (`SlotClaimedBit`) before restoring Running.
    for {
        if slot.SetRunning(native.MonotonicNowNs()) {
            return
        }
        st := slot.ReadState()
        if st != agents.AgentState.Blocked && st != agents.AgentState.Running {
            return
        }
        atomic.Pause()
    }
}

PushBlockingErrorReply(heap: agents.BlockingHeapPtr, pipe: &runtime.SvcPipe, status: u32) {
    var err_rep := runtime.SvcPacket.Empty(heap, agents.SvcOpRunBlocking)
    err_rep.flag = false
    err_rep.status = status
    _ = pipe.PushRep(err_rep)
}

FinishBlockingDispatchOutcome(slot: &agents.AgentSlot, svc_pipe: &runtime.SvcPipe, item: agents.BlockingWorkItem) {
    agents.BlockingWorkItem(req: leftover_req, out: maybe_out) := item
    var ticket: u32 = 0
    if lr := leftover_req {
        ticket = lr.ticket
        lr.Free()
    }
    if res := maybe_out {
        agents.BlockingOutcome(heap: rh, ticket: out_ticket, res: bres) := res
        agents.BlockingCallResult(heap: _, ok: b_ok, status: b_status, payload: b_payload) := bres
        _ = slot.CompleteWait(out_ticket, agents.WaitStatus.Ok)
        RestoreAgentRunningAfterBlocking(slot)
        slot.WakePark()
        ra := rh.Alloc()
        rep := runtime.SvcPacket(
            heap: rh,
            op: agents.SvcOpRunBlocking,
            target_cluster: 0,
            target_slot: 0,
            target_sig: 0,
            u0: u64(out_ticket),
            u1: 0,
            u2: 0,
            flag: b_ok,
            status: b_status,
            bytes: b_payload,
            extra: HeapList[u8].New(ra),
            refs: HeapList[u64].New(ra),
            blocks: HeapList[u64].New(ra),
        )
        _ = svc_pipe.PushRep(rep)
    } else {
        if ticket != 0 {
            _ = slot.CompleteWait(ticket, agents.WaitStatus.None)
        }
        RestoreAgentRunningAfterBlocking(slot)
        PushBlockingErrorReply(svc_pipe.HeapPtr(), svc_pipe, agents.BlockingStatusRangeError)
        slot.WakePark()
    }
}

/// Child task inside `agent_scope` running `blocking` host requests via `std.runtime.Blocking` (`17 step 12`).
RunBlockingDispatcher(io: Io, slot: &agents.AgentSlot, svc_pipe: &runtime.SvcPipe, blk_pipe: &agents.BlockingPipe) {
    for {
        // acquire; pairs with AcqRel FetchAdd in BlockingPipe.PushReq and RequestClose
        seq := blk_pipe.req_seq.Load(atomic.Acquire)
        match blk_pipe.req_q.Pop() {
            .Item(val: req) {
                ticket := req.ticket
                // acq_rel; pairs with Acquire test reads on started_count
                _ = blk_pipe.started_count.FetchAdd(1, atomic.AcqRel)
                work := agents.BlockingWorkItem.FromRequest(req)
                item := stdrt.Blocking(io, work, agents.RunBlockingWorkItem) else {
                    work.Free()
                    _ = slot.CompleteWait(ticket, agents.WaitStatus.None)
                    RestoreAgentRunningAfterBlocking(slot)
                    PushBlockingErrorReply(svc_pipe.HeapPtr(), svc_pipe, agents.BlockingStatusCanceled)
                    slot.WakePark()
                    break
                }
                // acq_rel; pairs with Acquire test reads on completed_count
                _ = blk_pipe.completed_count.FetchAdd(1, atomic.AcqRel)
                FinishBlockingDispatchOutcome(slot, svc_pipe, item)
                continue
            }
            .InProgress {
                atomic.Pause()
                continue
            }
            .Empty {}
        }
        // acquire; pairs with Release store in BlockingPipe.RequestClose
        if blk_pipe.closed.Load(atomic.Acquire) != 0 {
            break
        }
        blk_pipe.req_seq.Wait(io, seq) else {
            break
        }
    }
}

FindClusterBlockingWork(sup: &ClusterSupervisorShared, name_bytes: []u8): ?agents.BlockingWorkFn {
    n := sup.host_fns.Len()
    var i: u32 = 0
    for i < n {
        if hb := sup.host_fns.Get(i) {
            var len := Cast[int](hb.name_len)
            if len > 64 {
                len = 64
            }
            if simd.Equal(hb.name_bytes[0..len], name_bytes) {
                return hb.blocking_work
            }
        }
        i = i +% 1
    }
    return none
}

PrepareSvcRunBlocking(
    sup: &ClusterSupervisorShared,
    pipe: &runtime.SvcPipe,
    blk_pipe: &agents.BlockingPipe,
    req: runtime.SvcPacket,
): ?agents.BlockingRequest from sup, req {
    runtime.SvcPacket(heap: rh, op: _, target_cluster: _, target_slot: _, target_sig: _, u0: _, u1: _, u2: _, flag: _, status: _, bytes: arg_bytes, extra: fn_name_bytes, refs: r_refs, blocks: r_blocks) := req
    ra := rh.Alloc()
    r_refs.Free(ra)
    r_blocks.Free(ra)
    if work := FindClusterBlockingWork(sup, fn_name_bytes.Items()) {
        fn_name_bytes.Free(ra)
        ticket := blk_pipe.AllocTicket()
        breq := agents.BlockingRequest(
            heap: sup.heap,
            ticket: ticket,
            work: work,
            args: agents.BlockingCallArgs.FromList(sup.heap, arg_bytes),
        )
        return some(breq)
    } else {
        arg_bytes.Free(ra)
        fn_name_bytes.Free(ra)
        var err_rep := runtime.SvcPacket.Empty(sup.heap, agents.SvcOpRunBlocking)
        err_rep.flag = false
        err_rep.status = agents.BlockingStatusUnsupported
        _ = pipe.PushRep(err_rep)
        return none
    }
}

WaitStatusCode(st: agents.WaitStatus): u64 {
    return match st {
        agents.WaitStatus.None { 0 }
        agents.WaitStatus.Waiting { 1 }
        agents.WaitStatus.Ok { 2 }
        agents.WaitStatus.Retry { 3 }
    }
}

HandleMutexCondSvcRequest(
    io: Io,
    sup: &ClusterSupervisorShared,
    self_id: agents.AgentId,
    slot: &agents.AgentSlot,
    pipe: &runtime.SvcPipe,
    park_list: mut agents.AgentBucketList,
    held_overflow: mut agents.HeldMutexList,
    next_wait_ticket: mut u32,
    drained_park_list: mut bool,
    req: runtime.SvcPacket,
) {
    _ = io
    op := req.op
    u0 := req.u0
    u1 := req.u1
    u2 := req.u2
    req.Free()

    var eng := sync.EngineSync.New()
    var cell := agents.CageMutexAccess.New(sup.cage_val)
    var target := agents.RegistryWaiterTarget.New(sup.reg)

    if op == cx.AtomicsSvcOpMutexParkCheck {
        ack_idx := Trunc[u32](u0)
        ticket := Trunc[u32](u1)
        w := slot.ReadWait()
        if w.seq == ticket && w.status != agents.WaitStatus.Waiting {
            park_list.Clear()
            RestoreAgentRunningAfterBlocking(slot)
        }
        packed := (u64(1) << 63) | (WaitStatusCode(w.status) << 32) | u64(w.seq)
        _ = sup.cage_val.StoreAlignedWordSeqCst(ack_idx, exotic.ConditionCellSize, exotic.OffConditionSeq, packed)
        return
    }

    var rep := runtime.SvcPacket.Empty(sup.heap, op)
    rep.status = runtime.SvcStatusOk

    if op == cx.AtomicsSvcOpMutexParkPrepare {
        ticket := *next_wait_ticket
        *next_wait_ticket = if ticket +% 1 == 0 { 1 } else { ticket +% 1 }
        var eng_cell := sync.EngineSync.New()
        prep := agents.MutexParkPrepareWith(mut eng, mut eng_cell, sup.parking, mut cell, Trunc[u32](u0), self_id.signifier, slot, ticket, u1, park_list)
        if prep.kind == agents.MutexParkPrepKind.Parked {
            _ = slot.SetBlocked()
        }
        rep.status = prep.ticket
        rep.u0 = match prep.kind {
            agents.MutexParkPrepKind.Parked { 0 }
            agents.MutexParkPrepKind.RetryFast { 1 }
            agents.MutexParkPrepKind.Full { 2 }
        }
        rep.u1 = u64(prep.wref.bucket)
        rep.u2 = prep.wref.entry_id
        _ = pipe.PushRep(rep)
        return
    }

    if op == cx.AtomicsSvcOpMutexParkTimeout || op == cx.AtomicsSvcOpMutexParkCancel {
        mutex_idx := Trunc[u32](u0)
        wref := agents.AgentWaiterRef(bucket: Trunc[u32](u1), entry_id: u2)
        var eng_cell := sync.EngineSync.New()
        res := agents.MutexParkRemoveOrCheckWith(mut eng, mut eng_cell, sup.parking, mut cell, mutex_idx, wref, self_id.signifier)
        park_list.RemoveEntry(wref.bucket, wref.entry_id)
        RestoreAgentRunningAfterBlocking(slot)
        if res == agents.MutexTimeoutKind.TimedOut {
            rep.flag = false
            _ = pipe.PushRep(rep)
            return
        }
        // CompleteWaiter now executes inside the bucket lock; keep a brief pause fallback if any external waiter target lags.
        var cur := slot.ReadWait()
        var wait_spins := 0
        for cur.status == agents.WaitStatus.Waiting && wait_spins < 64 {
            atomic.Pause()
            cur = slot.ReadWait()
            wait_spins += 1
        }
        if op == cx.AtomicsSvcOpMutexParkCancel && cur.status == agents.WaitStatus.Ok {
            agents.MutexClearHandoff(mut eng_cell, mut cell, mutex_idx)
            _ = agents.MutexUnlockWith(mut eng, mut eng_cell, sup.parking, mut cell, mut target, mutex_idx, self_id.slot, sup.mutex_policy, native.MonotonicNowNs())
            rep.flag = false
        } else {
            rep.flag = true
            rep.u0 = WaitStatusCode(cur.status)
        }
        _ = pipe.PushRep(rep)
        return
    }

    if op == cx.AtomicsSvcOpMutexUnlock {
        var eng_cell := sync.EngineSync.New()
        rep.flag = agents.MutexUnlockWith(mut eng, mut eng_cell, sup.parking, mut cell, mut target, Trunc[u32](u0), self_id.slot, sup.mutex_policy, native.MonotonicNowNs())
        _ = pipe.PushRep(rep)
        return
    }

    if op == cx.AtomicsSvcOpMutexRecordHeld {
        held_overflow.AddWithSeq(Trunc[u32](u0), Trunc[u32](u1)) else {
            rep.status = runtime.SvcStatusOutOfMemory
        }
        _ = pipe.PushRep(rep)
        return
    }

    if op == cx.AtomicsSvcOpMutexUnrecordHeld {
        rep.flag = held_overflow.RemoveWithSeq(Trunc[u32](u0), Trunc[u32](u1))
        _ = pipe.PushRep(rep)
        return
    }

    if op == cx.AtomicsSvcOpMutexHasHeldSeq {
        rep.flag = held_overflow.HasSeq(Trunc[u32](u0), Trunc[u32](u1))
        _ = pipe.PushRep(rep)
        return
    }

    if op == cx.AtomicsSvcOpMutexDrainHeld {
        alloc := sup.heap.Alloc()
        for midx in held_overflow.Items() {
            rep.bytes.Push(alloc, Trunc[u8](midx & 0xFF)) else { break }
            rep.bytes.Push(alloc, Trunc[u8]((midx >> 8) & 0xFF)) else { break }
            rep.bytes.Push(alloc, Trunc[u8]((midx >> 16) & 0xFF)) else { break }
            rep.bytes.Push(alloc, Trunc[u8]((midx >> 24) & 0xFF)) else { break }
        }
        held_overflow.Clear()
        for wref in park_list.Items() {
            rep.refs.Push(alloc, u64(wref.bucket)) else { break }
            rep.blocks.Push(alloc, wref.entry_id) else { break }
        }
        park_list.Clear()
        *drained_park_list = true
        _ = pipe.PushRep(rep)
        return
    }

    if op == cx.AtomicsSvcOpCondPrepare {
        ticket := *next_wait_ticket
        *next_wait_ticket = if ticket +% 1 == 0 { 1 } else { ticket +% 1 }
        var eng_cell := sync.EngineSync.New()
        prep := agents.CondWaitPrepareWith(mut eng, mut eng_cell, sup.parking, mut cell, Trunc[u32](u0), self_id.signifier, slot, ticket, u1, park_list)
        if prep.ok {
            _ = slot.SetBlocked()
        }
        rep.status = prep.ticket
        rep.flag = prep.ok
        rep.u1 = u64(prep.wref.bucket)
        rep.u2 = prep.wref.entry_id
        _ = pipe.PushRep(rep)
        return
    }

    if op == cx.AtomicsSvcOpCondTimeout || op == cx.AtomicsSvcOpCondCancel {
        wref := agents.AgentWaiterRef(bucket: Trunc[u32](u1), entry_id: u2)
        removed := agents.CondWaitRemoveWith(mut eng, sup.parking, wref, self_id.signifier)
        park_list.RemoveEntry(wref.bucket, wref.entry_id)
        RestoreAgentRunningAfterBlocking(slot)
        if !removed && op == cx.AtomicsSvcOpCondTimeout {
            var cur := slot.ReadWait()
            var wait_spins := 0
            for cur.status == agents.WaitStatus.Waiting && wait_spins < 64 {
                atomic.Pause()
                cur = slot.ReadWait()
                wait_spins += 1
            }
        }
        rep.flag = removed
        _ = pipe.PushRep(rep)
        return
    }

    if op == cx.AtomicsSvcOpCondNotify {
        var eng_cell := sync.EngineSync.New()
        rep.u0 = agents.CondNotifyWith(mut eng, mut eng_cell, sup.parking, mut cell, mut target, Trunc[u32](u0), u1)
        _ = pipe.PushRep(rep)
        return
    }

    _ = pipe.PushRep(rep)
}
