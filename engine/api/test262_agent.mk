// Why: Test262 concurrency suites need a zero-unsafe $262.agent multi-agent coordinator backed by real spawned agents.
// What: host service handlers and worker runners for $262.agent.{start, broadcast, receiveBroadcast, report, getReport, leaving, sleep, monotonicNow}.
// How: tracks worker groups inside RunAgentSvcLoop and synchronizes shared-buffer broadcasts and reports using WaiterTable and atomic ack counts.

import oct_exec.agents
import oct_exec.builtins.bigint
import oct_exec.builtins.buffer
import oct_exec.runtime
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.realm
import oct_platform.native
import std.atomic
import stdrt = std.runtime
import std.time

const MaxTest262AgentGroups: int = 8

const T262ValUndef: u8 = 0
const T262ValInt32: u8 = 1
const T262ValDouble: u8 = 2
const T262ValBigInt: u8 = 3

linear struct Test262AgentGroupState {
    epoch: u32
    active_workers: u32
    started_workers: u32
    bcast_seq: u32
    bcast_target: u32
    bcast_acks: u32
    children: HeapList[agents.AgentId]
    report_bytes: HeapList[u8]
    report_offs: HeapList[u32]
    report_lens: HeapList[u32]
    report_head: int
    bcast_store_raw: u32
    bcast_store_gen: u32
    bcast_val_kind: u8
    bcast_val_bits: u64
}

linear mut view struct Test262AgentGroup {
    in_use: atomic.Atomic[u32]
    wake_seq: atomic.Atomic[u32]
    state: atomic.Spin[Test262AgentGroupState] // lock Test262AgentGroup state lock
}

Test262AgentGroup.New(alloc: &Alloc): Test262AgentGroup {
    return Test262AgentGroup(
        in_use: atomic.Atomic[u32].New(0),
        wake_seq: atomic.Atomic[u32].New(0),
        // lock Test262AgentGroup state lock
        state: atomic.Spin[Test262AgentGroupState].New(Test262AgentGroupState(
            epoch: 1,
            active_workers: 0,
            started_workers: 0,
            bcast_seq: 0,
            bcast_target: 0,
            bcast_acks: 0,
            children: HeapList[agents.AgentId].New(alloc),
            report_bytes: HeapList[u8].New(alloc),
            report_offs: HeapList[u32].New(alloc),
            report_lens: HeapList[u32].New(alloc),
            report_head: 0,
            bcast_store_raw: 0,
            bcast_store_gen: 0,
            bcast_val_kind: T262ValUndef,
            bcast_val_bits: 0,
        )),
    )
}

Test262AgentGroup.Close(self, alloc: &Alloc) {
    Test262AgentGroup(in_use: _, wake_seq: _, state) := self
    Test262AgentGroupState(epoch: _, active_workers: _, started_workers: _, bcast_seq: _, bcast_target: _, bcast_acks: _, children, report_bytes, report_offs, report_lens, report_head: _, bcast_store_raw: _, bcast_store_gen: _, bcast_val_kind: _, bcast_val_bits: _) := state.Into()
    children.Free(alloc)
    report_bytes.Free(alloc)
    report_offs.Free(alloc)
    report_lens.Free(alloc)
}

linear mut view struct Test262AgentBank {
    heap: &agents.ProcessHeap
    groups: HeapList[Test262AgentGroup]
}

Test262AgentBank.New(h: &agents.ProcessHeap): OutOfMemory!Test262AgentBank from h {
    alloc := h.Alloc()
    var list := HeapList[Test262AgentGroup].New(alloc)
    for _ in 0..MaxTest262AgentGroups {
        var grp := Test262AgentGroup.New(alloc)
        list.Push(alloc, grp) else err {
            grp.Close(alloc)
            CloseTest262Groups(list, alloc)
            fail err
        }
    }
    return Test262AgentBank(heap: h, groups: list)
}

CloseTest262Groups(groups: HeapList[Test262AgentGroup], alloc: &Alloc) {
    var gs := groups
    for {
        grp := gs.Pop() else { break }
        grp.Close(alloc)
    }
    gs.FreeEmpty(alloc)
}

Test262AgentBank.Close(self) {
    Test262AgentBank(heap, groups) := self
    CloseTest262Groups(groups, heap.Alloc())
}

ReadAtomicU32Acquire(a: &atomic.Atomic[u32]): u32 {
    // acquire; pairs with Release/AcqRel stores on the same Test262AgentGroup counter
    return a.Load(atomic.Acquire)
}

Test262AgentBank.SlotAt(&self, idx: int): ?&Test262AgentGroup from self {
    items := self.groups.Items()
    if idx < 0 || idx >= items.Len() {
        return none
    }
    return some(&items[idx])
}

Test262AgentBank.Acquire(&self): ?(slot: int, epoch: u32) {
    items := self.groups.Items()
    for i in 0..items.Len() {
        grp := &items[i]
        // acq_rel; pairs with Release store in CleanupTest262SvcGroup
        cas := grp.in_use.CompareExchange(0, 1, atomic.AcqRel, atomic.Acquire)
        if cas.ok {
            var g := grp.state.Lock()
            st := g.Mut()
            st.epoch = st.epoch +% 1
            new_gen := st.epoch
            st.active_workers = 0
            st.started_workers = 0
            st.bcast_seq = 0
            st.bcast_target = 0
            st.bcast_acks = 0
            st.children.Clear()
            st.report_bytes.Clear()
            st.report_offs.Clear()
            st.report_lens.Clear()
            st.report_head = 0
            st.bcast_store_raw = 0
            st.bcast_store_gen = 0
            st.bcast_val_kind = T262ValUndef
            st.bcast_val_bits = 0
            // acq_rel; pairs with Acquire loads of wake_seq before grp.state.Lock in waiters
            _ = grp.wake_seq.FetchAdd(1, atomic.AcqRel)
            g.Unlock()
            return some((slot: i, epoch: new_gen))
        }
    }
    return none
}

/// Per-`RunAgentSvcLoop` `$262.agent` session state (tracks either a parent group or a worker's attached group).
struct Test262SvcState {
    is_worker: bool
    group_slot: int
    group_gen: u32
    worker_left: bool
    last_bcast_seq: u32
}

NoTest262SvcState(): Test262SvcState {
    return Test262SvcState(
        is_worker: false,
        group_slot: -1,
        group_gen: 0,
        worker_left: false,
        last_bcast_seq: 0,
    )
}

MarkTest262WorkerLeft(sup: &ClusterSupervisorShared, t262: mut Test262SvcState) {
    if !t262.is_worker || t262.worker_left || t262.group_slot < 0 {
        return
    }
    t262.worker_left = true
    if grp := sup.t262_agents.SlotAt(t262.group_slot) {
        var wake := false
        {
            var g := grp.state.Lock()
            defer g.Unlock()
            st := g.Mut()
            if st.epoch == t262.group_gen {
                if st.active_workers > 0 {
                    st.active_workers -= 1
                }
                // Only drop bcast_target when this worker had NOT yet acked the in-flight broadcast.
                if t262.last_bcast_seq < st.bcast_seq && st.bcast_target > 0 {
                    st.bcast_target -= 1
                }
                // acq_rel; pairs with Acquire loads of wake_seq in Broadcast waiters
                _ = grp.wake_seq.FetchAdd(1, atomic.AcqRel)
                wake = true
            }
        }
        if wake {
            grp.wake_seq.Wake(true)
        }
    }
}

/// Cleans up any `$262.agent` workers or parent group owned by `RunAgentSvcLoop` before teardown.
CleanupTest262SvcGroup(io: Io, sup: &ClusterSupervisorShared, t262: mut Test262SvcState, retained_stores: &List[u32]) {
    for raw_st in retained_stores.Items() {
        if raw_st != 0 {
            _ = sup.stores.ReleaseShared(sup.cage_val, sup.tbl, trusted.StoreIndex(raw: raw_st))
        }
    }
    if t262.is_worker {
        MarkTest262WorkerLeft(sup, t262)
        return
    }
    if t262.group_slot < 0 {
        return
    }
    grp := sup.t262_agents.SlotAt(t262.group_slot) else { return }

    alloc := sup.heap.Alloc()
    var kids := HeapList[agents.AgentId].New(alloc)
    defer kids.Free(alloc)
    // Bump generation under grp.state lock and wake every waiter so none stay parked in receiveBroadcast.
    {
        var g := grp.state.Lock()
        defer g.Unlock()
        st := g.Mut()
        st.epoch = st.epoch +% 1
        st.active_workers = 0
        st.bcast_target = 0
        st.bcast_acks = 0
        for cid in st.children.Items() {
            _ = kids.Push(alloc, cid) else {}
        }
        st.children.Clear()
        st.report_bytes.Clear()
        st.report_offs.Clear()
        st.report_lens.Clear()
        st.report_head = 0
        // acq_rel; pairs with Acquire loads of wake_seq in Start/Broadcast/RecvBroadcast waiters
        _ = grp.wake_seq.FetchAdd(1, atomic.AcqRel)
    }
    grp.wake_seq.Wake(true)

    for cid in kids.Items() {
        TerminateSlotImmediate(sup.reg, cid)
    }
    // Wait bounded grace for spawned workers to finish teardown cleanly before releasing the group slot.
    q := io.NoCancel()
    for cid in kids.Items() {
        scope ws := q.Scope() {
            ws.CancelAfter(time.Millis(2000))
            for {
                // acquire; pairs with AcqRel FetchAdd in AgentExitTable.Publish
                seq := sup.exits.changed_seq.Load(atomic.Acquire)
                if sup.exits.Find(cid.signifier).IsSome() || sup.reg.LookupLive(cid).IsNone() {
                    break
                }
                sup.exits.changed_seq.Wait(q, seq) else { break }
            }
        }
    }
    // release; pairs with AcqRel CompareExchange in Acquire
    grp.in_use.Store(0, atomic.Release)
    t262.group_slot = -1
}

/// Handles `SvcOpTest262Start`..`SvcOpTest262Sleep` inside `RunAgentSvcLoop`.
HandleTest262SvcRequest(
    io: Io,
    sup: &ClusterSupervisorShared,
    pipe: &runtime.SvcPipe,
    t262: mut Test262SvcState,
    retained_stores: mut List[u32],
    req: runtime.SvcPacket,
) {
    alloc := sup.heap.Alloc()
    defer req.Free()

    if req.op == runtime.SvcOpTest262Sleep {
        ms := Cast[i64](req.u0)
        if ms > 0 {
            scope ss := io.Scope() {
                ss.CancelAfter(time.Millis(ms))
                // Park cancellably until timer fires or pipe closes.
                for {
                    // acquire; pairs with Release store in SvcPipe.RequestClose
                    if pipe.closed.Load(atomic.Acquire) != 0 {
                        break
                    }
                    pipe.closed.Wait(io, 0) else { break }
                }
            }
        }
        var rep := runtime.SvcPacket.Empty(sup.heap, req.op)
        rep.status = runtime.SvcStatusOk
        _ = pipe.PushRep(rep)
        return
    }

    if req.op == runtime.SvcOpTest262Start {
        var rep := runtime.SvcPacket.Empty(sup.heap, req.op)
        if t262.is_worker {
            rep.status = runtime.SvcStatusUnsupported
            _ = pipe.PushRep(rep)
            return
        }
        if t262.group_slot < 0 {
            acq := sup.t262_agents.Acquire() else {
                rep.status = runtime.SvcStatusRangeError
                _ = pipe.PushRep(rep)
                return
            }
            t262.group_slot = acq.slot
            t262.group_gen = acq.epoch
        }
        grp := sup.t262_agents.SlotAt(t262.group_slot) else {
            rep.status = runtime.SvcStatusRangeError
            _ = pipe.PushRep(rep)
            return
        }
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
        _ = SvcWriteU32(alloc, mut pay, Trunc[u32](Cast[u64](t262.group_slot)))
        _ = SvcWriteU32(alloc, mut pay, t262.group_gen)
        _ = SvcWriteU32(alloc, mut pay, Trunc[u32](req.bytes.Len()))
        pay.Extend(alloc, req.bytes.Items()) else {}
        if !bpipe.SendReq(pay) {
            sup.mb.ReleaseBridgeSlot(bslot)
            rep.status = runtime.SvcStatusOutOfMemory
            _ = pipe.PushRep(rep)
            return
        }

        var g_pre := grp.state.Lock()
        st_pre := g_pre.Mut()
        prev_started := st_pre.started_workers
        st_pre.active_workers += 1
        g_pre.Unlock()

        var opts := AgentSpawnOptions.Default()
        opts.can_block = true
        opts.keep_alive = false
        sreq := SupervisorSpawnReq(
            req_id: 0,
            opts: opts,
            arg: 0,
            body: none,
            eval_off: 0,
            eval_len: 0,
            use_eval: false,
            bridge_slot: bslot,
            eval_mode: SpawnModeTest262Worker,
            snap_id: 0,
        )
        child_id := sup.mb.SendSpawnAndWait(io, sreq) else {
            {
                var g_rb := grp.state.Lock()
                defer g_rb.Unlock()
                st_rb := g_rb.Mut()
                if st_rb.epoch == t262.group_gen && st_rb.active_workers > 0 {
                    st_rb.active_workers -= 1
                    // acq_rel; pairs with Acquire loads of wake_seq in waiters
                    _ = grp.wake_seq.FetchAdd(1, atomic.AcqRel)
                }
            }
            grp.wake_seq.Wake(true)
            sup.mb.ReleaseBridgeSlot(bslot)
            rep.status = runtime.SvcStatusRangeError
            _ = pipe.PushRep(rep)
            return
        }
        {
            var g := grp.state.Lock()
            defer g.Unlock()
            _ = g.Mut().children.Push(alloc, child_id) else {}
        }

        // INTERPRETING.md: `$262.agent.start` blocks until the worker agent is running (or exited early).
        for {
            seq := ReadAtomicU32Acquire(&grp.wake_seq)
            done: bool
            {
                var g_chk := grp.state.Lock()
                defer g_chk.Unlock()
                st_chk := g_chk.Ref()
                done = st_chk.epoch != t262.group_gen || st_chk.started_workers > prev_started
            }
            if done {
                break
            }
            // acquire; pairs with Release store in SvcPipe.RequestClose
            if pipe.closed.Load(atomic.Acquire) != 0 {
                break
            }
            if sup.exits.Find(child_id.signifier).IsSome() {
                {
                    var g_ex := grp.state.Lock()
                    defer g_ex.Unlock()
                    st_ex := g_ex.Mut()
                    if st_ex.epoch == t262.group_gen && st_ex.started_workers <= prev_started && st_ex.active_workers > 0 {
                        st_ex.active_workers -= 1
                        // acq_rel; pairs with Acquire loads of wake_seq in waiters
                        _ = grp.wake_seq.FetchAdd(1, atomic.AcqRel)
                    }
                }
                grp.wake_seq.Wake(true)
                break
            }
            scope ws := io.Scope() {
                ws.CancelAfter(time.Millis(50))
                grp.wake_seq.Wait(io, seq) else {}
            }
        }
        rep.status = runtime.SvcStatusOk
        _ = pipe.PushRep(rep)
        return
    }

    if req.op == runtime.SvcOpTest262Broadcast {
        var rep := runtime.SvcPacket.Empty(sup.heap, req.op)
        if t262.is_worker || t262.group_slot < 0 {
            rep.status = runtime.SvcStatusOk
            _ = pipe.PushRep(rep)
            return
        }
        grp := sup.t262_agents.SlotAt(t262.group_slot) else {
            rep.status = runtime.SvcStatusRangeError
            _ = pipe.PushRep(rep)
            return
        }
        store_idx := trusted.StoreIndex(raw: req.target_cluster)
        if !sup.stores.Retain(store_idx) {
            rep.status = runtime.SvcStatusRangeError
            _ = pipe.PushRep(rep)
            return
        }
        defer {
            _ = sup.stores.ReleaseShared(sup.cage_val, sup.tbl, store_idx)
        }
        var my_bcast: u32 = 0
        active_ok: bool
        {
            var g := grp.state.Lock()
            defer g.Unlock()
            st := g.Mut()
            active_ok = st.epoch == t262.group_gen
            if active_ok {
                st.bcast_store_raw = req.target_cluster
                st.bcast_store_gen = req.target_slot
                st.bcast_val_kind = Trunc[u8](req.u0)
                st.bcast_val_bits = req.u1
                st.bcast_target = st.active_workers
                st.bcast_acks = 0
                st.bcast_seq = st.bcast_seq +% 1
                my_bcast = st.bcast_seq
                // acq_rel; pairs with Acquire loads of wake_seq in worker RecvBroadcast
                _ = grp.wake_seq.FetchAdd(1, atomic.AcqRel)
            }
        }
        if !active_ok {
            rep.status = runtime.SvcStatusOk
            _ = pipe.PushRep(rep)
            return
        }
        grp.wake_seq.Wake(true)

        // INTERPRETING.md: broadcast blocks until all active agents at broadcast start have retrieved it.
        for {
            seq := ReadAtomicU32Acquire(&grp.wake_seq)
            done: bool
            {
                var g_w := grp.state.Lock()
                defer g_w.Unlock()
                st_w := g_w.Ref()
                done = st_w.epoch != t262.group_gen || st_w.bcast_seq != my_bcast || st_w.bcast_acks >= st_w.bcast_target
            }
            if done {
                break
            }
            // acquire; pairs with Release store in SvcPipe.RequestClose
            if pipe.closed.Load(atomic.Acquire) != 0 {
                break
            }
            grp.wake_seq.Wait(io, seq) else { break }
        }
        rep.status = runtime.SvcStatusOk
        _ = pipe.PushRep(rep)
        return
    }

    if req.op == runtime.SvcOpTest262RecvBroadcast {
        var rep := runtime.SvcPacket.Empty(sup.heap, req.op)
        if !t262.is_worker || t262.group_slot < 0 {
            rep.status = runtime.SvcStatusClosed
            _ = pipe.PushRep(rep)
            return
        }
        grp := sup.t262_agents.SlotAt(t262.group_slot) else {
            rep.status = runtime.SvcStatusClosed
            _ = pipe.PushRep(rep)
            return
        }
        var got_seq: u32 = 0
        var raw_st: u32 = 0
        var gen_st: u32 = 0
        var vk: u8 = T262ValUndef
        var vb: u64 = 0
        for {
            seq := ReadAtomicU32Acquire(&grp.wake_seq)
            var g := grp.state.Lock()
            st := g.Ref()
            closed_grp := st.epoch != t262.group_gen
            has_new := !closed_grp && st.bcast_seq > t262.last_bcast_seq
            if has_new {
                got_seq = st.bcast_seq
                raw_st = st.bcast_store_raw
                gen_st = st.bcast_store_gen
                vk = st.bcast_val_kind
                vb = st.bcast_val_bits
            }
            g.Unlock()
            if closed_grp {
                rep.status = runtime.SvcStatusClosed
                _ = pipe.PushRep(rep)
                return
            }
            if has_new {
                break
            }
            // acquire; pairs with Release store in SvcPipe.RequestClose
            if pipe.closed.Load(atomic.Acquire) != 0 {
                rep.status = runtime.SvcStatusClosed
                _ = pipe.PushRep(rep)
                return
            }
            grp.wake_seq.Wait(io, seq) else {
                rep.status = runtime.SvcStatusClosed
                _ = pipe.PushRep(rep)
                return
            }
        }

        store_idx := trusted.StoreIndex(raw: raw_st)
        if !sup.stores.Retain(store_idx) {
            rep.status = runtime.SvcStatusClosed
            _ = pipe.PushRep(rep)
            return
        }
        _ = retained_stores.Push(raw_st) else {}
        t262.last_bcast_seq = got_seq
        {
            var g_ack := grp.state.Lock()
            defer g_ack.Unlock()
            st_ack := g_ack.Mut()
            if st_ack.epoch == t262.group_gen && st_ack.bcast_seq == got_seq {
                st_ack.bcast_acks += 1
                // acq_rel; pairs with Acquire loads of wake_seq in Broadcast waiter
                _ = grp.wake_seq.FetchAdd(1, atomic.AcqRel)
            }
        }
        grp.wake_seq.Wake(true)

        rep.status = runtime.SvcStatusOk
        rep.target_cluster = raw_st
        rep.target_slot = gen_st
        rep.u0 = u64(vk)
        rep.u1 = vb
        _ = pipe.PushRep(rep)
        return
    }

    if req.op == runtime.SvcOpTest262Report {
        var rep := runtime.SvcPacket.Empty(sup.heap, req.op)
        if t262.group_slot >= 0 {
            if grp := sup.t262_agents.SlotAt(t262.group_slot) {
                var g := grp.state.Lock()
                st := g.Mut()
                if st.epoch == t262.group_gen {
                    off := Trunc[u32](st.report_bytes.Len())
                    st.report_bytes.Extend(alloc, req.bytes.Items()) else {}
                    _ = st.report_offs.Push(alloc, off) else {}
                    _ = st.report_lens.Push(alloc, Trunc[u32](req.bytes.Len())) else {}
                }
                g.Unlock()
            }
        }
        rep.status = runtime.SvcStatusOk
        _ = pipe.PushRep(rep)
        return
    }

    if req.op == runtime.SvcOpTest262GetReport {
        var rep := runtime.SvcPacket.Empty(sup.heap, req.op)
        rep.flag = false
        if t262.group_slot >= 0 {
            if grp := sup.t262_agents.SlotAt(t262.group_slot) {
                var g := grp.state.Lock()
                st := g.Mut()
                if st.epoch == t262.group_gen && st.report_head < st.report_offs.Len() {
                    off := Cast[int](st.report_offs.Items()[st.report_head])
                    ln := Cast[int](st.report_lens.Items()[st.report_head])
                    st.report_head += 1
                    if ln > 0 {
                        _ = rep.bytes.Extend(alloc, st.report_bytes.Items()[off..off + ln]) else {}
                    }
                    rep.flag = true
                }
                g.Unlock()
            }
        }
        rep.status = runtime.SvcStatusOk
        _ = pipe.PushRep(rep)
        return
    }

    if req.op == runtime.SvcOpTest262Leaving {
        MarkTest262WorkerLeft(sup, t262)
        var rep := runtime.SvcPacket.Empty(sup.heap, req.op)
        rep.status = runtime.SvcStatusOk
        _ = pipe.PushRep(rep)
        return
    }
}

struct Test262WorkerPayload {
    group_slot: int
    group_gen: u32
    source: str
}

UnpackTest262WorkerPacket(a: &Arena, bytes: []u8): ?Test262WorkerPayload from a {
    var off := 0
    gslot := ReadU32Buf(bytes, mut off) else { return none }
    ggen := ReadU32Buf(bytes, mut off) else { return none }
    src := ReadStrBuf(a, bytes, mut off) else { return none }
    return some(Test262WorkerPayload(group_slot: Cast[int](gslot), group_gen: ggen, source: src))
}

/// Executes a `$262.agent.start(src)` spawned worker agent (`SpawnModeTest262Worker`).
RunTest262WorkerAgent(w: mut Inside, sess: mut SpawnAgentSession, group_slot: int, group_gen: u32, src: str) {
    // Notify `$262.agent.start` that this worker is now running!
    if grp := sess.sup.t262_agents.SlotAt(group_slot) {
        var wake := false
        {
            var g := grp.state.Lock()
            defer g.Unlock()
            st := g.Mut()
            if st.epoch == group_gen {
                st.started_workers += 1
                // acq_rel; pairs with Acquire loads of wake_seq in Start waiter
                _ = grp.wake_seq.FetchAdd(1, atomic.AcqRel)
                wake = true
            }
        }
        if wake {
            grp.wake_seq.Wake(true)
        }
    }
    if sess.BeginJob() {
        _ = w.Eval("test262-agent.js", src) else {}
        w.MicrotaskCheckpoint() else {}
        _ = sess.EndJob(&*w)
    }
}

CopyT262BytesToStr(a: &Arena, items: []u8): str from a {
    if items.Len() == 0 {
        return ""
    }
    var buf := a.Slice[u8](items.Len()) else { return "" }
    for i in 0..items.Len() {
        buf[i] = items[i]
    }
    return str.From(buf[..]) else { "" }
}

// Synchronous SvcPipe roundtrip returning both reply metadata and UTF-8 `rep.bytes` copied into `a`.
SvcTransactTest262(
    env: mut runtime.Env,
    a: &Arena,
    op: u32,
    t_cluster: u32,
    t_slot: u32,
    u0: u64,
    u1: u64,
    bytes: []u8,
): (ok: bool, status: u32, flag: bool, t_cluster: u32, t_slot: u32, u0: u64, u1: u64, text: str) from a {
    fail_out := (ok: false, status: runtime.SvcStatusClosed, flag: false, t_cluster: u32(0), t_slot: u32(0), u0: u64(0), u1: u64(0), text: "")
    pipe := env.jobs.ServicePipe() else { return fail_out }
    // acquire; pairs with Release store in SvcPipe.RequestClose
    if pipe.closed.Load(atomic.Acquire) != 0 {
        return fail_out
    }
    h := pipe.HeapPtr()
    alloc := h.Alloc()
    var pkt := runtime.SvcPacket.Empty(h, op)
    pkt.target_cluster = t_cluster
    pkt.target_slot = t_slot
    pkt.u0 = u0
    pkt.u1 = u1
    if bytes.Len() > 0 {
        pkt.bytes.Extend(alloc, bytes) else {
            pkt.Free()
            return fail_out
        }
    }
    if !pipe.PushReq(pkt) {
        return fail_out
    }
    io := stdrt.TaskIo() else { return fail_out }
    for {
        // acquire; pairs with AcqRel FetchAdd in SvcPipe.PushRep/RequestClose
        seq := pipe.rep_seq.Load(atomic.Acquire)
        match pipe.rep_q.Pop() {
            .Item(val: rep) {
                txt := CopyT262BytesToStr(a, rep.bytes.Items())
                res := (
                    ok: true,
                    status: rep.status,
                    flag: rep.flag,
                    t_cluster: rep.target_cluster,
                    t_slot: rep.target_slot,
                    u0: rep.u0,
                    u1: rep.u1,
                    text: txt,
                )
                rep.Free()
                return res
            }
            .InProgress {
                atomic.Pause()
                continue
            }
            .Empty {}
        }
        // acquire; pairs with Release store in SvcPipe.RequestClose
        if pipe.closed.Load(atomic.Acquire) != 0 {
            return fail_out
        }
        pipe.rep_seq.Wait(io, seq) else { return fail_out }
    }
}

// ---- JS `$262.agent.*` Host Natives (indices 43..50) ----

HostTest262AgentStart(env: mut runtime.Env, fp: u64): word.Value {
    arg0 := runtime.Arg(&*env, fp, 0)
    t := runtime.ReserveTopWith(env, &[arg0]) else {
        return runtime.InternalIn(env)
    }
    defer runtime.Release(env, t)
    sv := runtime.ToString(env, t.Load(&*env.vs, 0))
    if word.IsSentinel(sv) {
        return sv
    }
    t.Store(mut *env.vs, 0, sv)
    if !HasServicePipe(&*env) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "$262.agent.start requires a multi-agent cluster")
    }
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    src := CopyText(env, &sc, t.Load(&*env.vs, 0)) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "$262.agent.start: invalid script string")
    }
    rep := SvcTransactTest262(env, &sc, runtime.SvcOpTest262Start, 0, 0, 0, 0, src.AsBytes())
    if !rep.ok || rep.status != runtime.SvcStatusOk {
        if runtime.TermPending(&*env) {
            return word.Term
        }
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "$262.agent.start failed to spawn worker")
    }
    return word.Undefined
}

HostTest262AgentBroadcast(env: mut runtime.Env, fp: u64): word.Value {
    argc := runtime.ArgCount(&*env, fp)
    sab_v := runtime.Arg(&*env, fp, 0)
    extra_v := if argc >= 2 { runtime.Arg(&*env, fp, 1) } else { word.Undefined }
    if !buffer.IsSharedArrayBufferObj(&*env, sab_v) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "$262.agent.broadcast expects a SharedArrayBuffer")
    }
    t := runtime.ReserveTopWith(env, &[sab_v, extra_v]) else {
        return runtime.InternalIn(env)
    }
    defer runtime.Release(env, t)
    sab_idx := word.RefIndex(t.Load(&*env.vs, 0))
    store_idx := buffer.SharedBufferStoreIdx(&*env, sab_idx)
    if store_idx.raw == 0 {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "$262.agent.broadcast: invalid SharedArrayBuffer")
    }
    store_gen := env.realm.SharedStoreGeneration(store_idx)
    var vk: u8 = T262ValUndef
    var vb: u64 = 0
    ev := t.Load(&*env.vs, 1)
    if word.IsInt32(ev) {
        vk = T262ValInt32
        vb = Cast[u64](Cast[i64](word.UnboxInt32(ev)))
    } else if word.IsDouble(ev) {
        vk = T262ValDouble
        vb = word.UnboxDouble(ev).Bits()
    } else if word.IsBigInt(ev) {
        vk = T262ValBigInt
        n := bigint.ToBigInt64(env, ev) else { return word.Exc }
        vb = Cast[u64](n)
    }
    if !HasServicePipe(&*env) {
        return word.Undefined
    }
    var sc := env.scratch.Sub() else { return runtime.InternalIn(env) }
    defer sc.Free()
    var no_b: [0]u8 = []
    rep := SvcTransactTest262(env, &sc, runtime.SvcOpTest262Broadcast, store_idx.raw, store_gen, u64(vk), vb, &no_b)
    if !rep.ok && runtime.TermPending(&*env) {
        return word.Term
    }
    return word.Undefined
}

HostTest262AgentReceiveBroadcast(env: mut runtime.Env, fp: u64): word.Value {
    cb := runtime.Arg(&*env, fp, 0)
    if !word.IsObject(cb) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "$262.agent.receiveBroadcast expects a function")
    }
    t := runtime.ReserveTopWith(env, &[cb, word.Undefined, word.Undefined, word.Undefined]) else {
        return runtime.InternalIn(env)
    }
    defer runtime.Release(env, t)
    if !HasServicePipe(&*env) {
        return word.Undefined
    }
    var sc := env.scratch.Sub() else { return runtime.InternalIn(env) }
    defer sc.Free()
    var no_b: [0]u8 = []
    rep := SvcTransactTest262(env, &sc, runtime.SvcOpTest262RecvBroadcast, 0, 0, 0, 0, &no_b)
    if !rep.ok || rep.status != runtime.SvcStatusOk {
        if runtime.TermPending(&*env) {
            return word.Term
        }
        return word.Undefined
    }
    store_idx := trusted.StoreIndex(raw: rep.t_cluster)
    if !env.realm.IsValidLiveSharedStore(store_idx, rep.t_slot) {
        return word.Undefined
    }
    // Allocate a JS SharedArrayBuffer wrapping the broadcast StoreIndex (retained by service task until exit).
    t.Store(mut *env.vs, 2, word.Undefined)
    if !buffer.AllocWithProto(env, &t, 1, 2, cell.InstanceSharedArrayBuffer, 1, realm.IntrinsicId.SharedArrayBufferProto) {
        return word.Exc
    }
    if !buffer.WriteSharedBufferStoreIdx(&*env, word.RefIndex(t.Load(&*env.vs, 1)), store_idx) {
        return runtime.InternalIn(env)
    }
    vk := Trunc[u8](rep.u0)
    var val_w := word.Undefined
    if vk == T262ValInt32 {
        val_w = word.BoxInt32(Trunc[i32](rep.u1))
    } else if vk == T262ValDouble {
        val_w = word.Box(f64.FromBits(rep.u1))
    } else if vk == T262ValBigInt {
        val_w = bigint.FromInt64(env, Cast[i64](rep.u1))
        if word.IsSentinel(val_w) {
            return val_w
        }
    }
    t.Store(mut *env.vs, 3, val_w)
    var args: [2]word.Value = [t.Load(&*env.vs, 1), t.Load(&*env.vs, 3)]
    res := runtime.Call(env, t.Load(&*env.vs, 0), word.Undefined, &args)
    if word.IsSentinel(res) {
        return res
    }
    return word.Undefined
}

HostTest262AgentReport(env: mut runtime.Env, fp: u64): word.Value {
    arg0 := runtime.Arg(&*env, fp, 0)
    t := runtime.ReserveTopWith(env, &[arg0]) else {
        return runtime.InternalIn(env)
    }
    defer runtime.Release(env, t)
    sv := runtime.ToString(env, t.Load(&*env.vs, 0))
    if word.IsSentinel(sv) {
        return sv
    }
    t.Store(mut *env.vs, 0, sv)
    if !HasServicePipe(&*env) {
        return word.Undefined
    }
    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()
    msg := CopyText(env, &sc, t.Load(&*env.vs, 0)) else { "" }
    _ = SvcTransactTest262(env, &sc, runtime.SvcOpTest262Report, 0, 0, 0, 0, msg.AsBytes())
    return word.Undefined
}

HostTest262AgentGetReport(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    if !HasServicePipe(&*env) {
        return word.Null
    }
    var sc := env.scratch.Sub() else { return runtime.InternalIn(env) }
    defer sc.Free()
    var no_b: [0]u8 = []
    rep := SvcTransactTest262(env, &sc, runtime.SvcOpTest262GetReport, 0, 0, 0, 0, &no_b)
    if !rep.ok || !rep.flag {
        return word.Null
    }
    idx := env.s.NewFlat(rep.text.AsBytes()) else { return runtime.InternalIn(env) }
    return word.EncodeStringUnchecked(idx)
}

HostTest262AgentLeaving(env: mut runtime.Env, fp: u64): word.Value {
    _ = fp
    if !HasServicePipe(&*env) {
        return word.Undefined
    }
    var sc := env.scratch.Sub() else { return runtime.InternalIn(env) }
    defer sc.Free()
    var no_b: [0]u8 = []
    _ = SvcTransactTest262(env, &sc, runtime.SvcOpTest262Leaving, 0, 0, 0, 0, &no_b)
    return word.Undefined
}

HostTest262AgentSleep(env: mut runtime.Env, fp: u64): word.Value {
    arg0 := runtime.Arg(&*env, fp, 0)
    nv := runtime.ToNumber(env, arg0)
    if word.IsSentinel(nv) {
        return nv
    }
    d := if word.IsInt32(nv) { f64(word.UnboxInt32(nv)) } else { word.UnboxDouble(nv) }
    var ms: u64 = 0
    if d == d && d > 0.0 {
        if d > 60_000.0 {
            ms = 60_000
        } else {
            ms = Cast[u64](d)
        }
    }
    if ms == 0 {
        if io := stdrt.TaskIo() {
            _ = io.Yield() else {}
        }
        return word.Undefined
    }
    if HasServicePipe(&*env) {
        var sc := env.scratch.Sub() else { return runtime.InternalIn(env) }
        defer sc.Free()
        var no_b: [0]u8 = []
        _ = SvcTransactTest262(env, &sc, runtime.SvcOpTest262Sleep, 0, 0, ms, 0, &no_b)
        if runtime.TermPending(&*env) {
            return word.Term
        }
        return word.Undefined
    }
    if io := stdrt.TaskIo() {
        scope ss := io.Scope() {
            ss.CancelAfter(time.Millis(Cast[i64](ms)))
            var w := atomic.Atomic[u32].New(0)
            w.Wait(io, 0) else {}
        }
    }
    return word.Undefined
}

HostTest262AgentMonotonicNow(env: mut runtime.Env, fp: u64): word.Value {
    _ = env
    _ = fp
    ns := native.MonotonicNowNs()
    return word.Box(Cast[f64](ns) / 1_000_000.0)
}
