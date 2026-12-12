// Why: cross-agent and foreign-thread inbox posting must enforce queueLimit backpressure and survive heavy stress.
// What: tests for AgentRef.Post, 15-agent + foreign-thread 1M message flood, queueLimit RoomAvailable wakeups, and tight spawn/terminate/reclaim stress.
// How: drives concurrent AgentRef.Post/PostWithBytes calls and verifies memory accounting and zero lost messages.

import oct_base.sync
import oct_exec.agents
import oct_heap.halo
import oct_heap.word
import oct_platform.native
import std.atomic
import std.time

// ---------------------------------------------------------------------------
// Local helpers (no var globals, all state flows via octavian.RunWithHeap).
// ---------------------------------------------------------------------------

NoOpInboxCb(ctx: u64) {
    _ = ctx
}

TargetIdFromSignifier(sess: &SpawnAgentSession, sig: u64): agents.AgentId {
    return agents.NewAgentId(sess.Id().cluster, agents.SignifierSlot(sig), sig)
}

OptInboxExitEq(a: ?AgentExitEntry, want: agents.ExitReason): bool {
    if e := a {
        return e.exit.reason == want
    }
    return false
}

WaitExit(ag: &Agent, e: &Engine): ?AgentExitEntry {
    out := ag.Wait(e, e.Io()) else {
        empty: ?AgentExitEntry = none
        return empty
    }
    return out
}

// ---------------------------------------------------------------------------
// 1. AgentRef.Post, PostWithBytes, queueLimit WouldBlock, Closed/stale
// ---------------------------------------------------------------------------

struct ApiPostTestState {
    a: &Arena
    passed: atomic.Atomic[u32]
}

ApiPostReceiverOnRecord(sess: mut SpawnAgentSession, w: mut Inside, rec: &agents.InboxRecord, ctx: u64) {
    _ = w
    _ = ctx
    if rec.Bytes().Len() == 0 {
        if rec.host_ctx != 11 && rec.host_ctx != 33 {
            sess.SetResult(word.BoxInt32(-1))
            sess.SetKeepAlive(false)
            return
        }
    }
    if rec.Bytes().Len() == 3 && rec.Bytes()[0] == 7 && rec.Bytes()[1] == 8 && rec.Bytes()[2] == 9 {
        if (rec.host_ctx == 1 || rec.host_ctx == 22) && sess.Result() != word.BoxInt32(-1) {
            // Done with verification messages.
            sess.SetResult(word.BoxInt32(999))
        } else {
            sess.SetResult(word.BoxInt32(-1))
        }
        sess.SetKeepAlive(false)
    }
}

ApiPostReceiverWorker(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = w
    _ = arg
    sess.SetRecordHandler(some(ApiPostReceiverOnRecord), 0)
    sess.SetKeepAlive(true)
}

ApiPostCountedCb(ctx: u64) {
    _ = ctx
}

VerifyGatedPost(e: &Engine, c: mut Cluster, gid: int): bool {
    var g_opts := AgentSpawnOptions.Default()
    g_opts.keep_alive = true
    g_opts.queue_limit = 200
    g_opts.start_gate_id = some(gid)
    gag := c.SpawnAgent(e, g_opts, 0, ApiPostReceiverWorker) else {
        e.FreeStartGate(gid)
        return false
    }
    _ = e.WaitStartGateEntered(gid)
    gref := gag.Ref()
    var p1: [3]u8 = [7, 8, 9]
    var ok := true
    // While held at Starting gate, 120 bytes succeeds and a second 120 bytes overflows 200 -> WouldBlock!
    if gref.PostWithBytes(e, ApiPostCountedCb, 1, p1[0..3], 120) != agents.InboxPushStatus.Ok {
        ok = false
    }
    if gref.PostWithBytes(e, ApiPostCountedCb, 2, p1[0..3], 120) != agents.InboxPushStatus.WouldBlock {
        ok = false
    }
    // Plain Post respects HostPostDefaultBytes (64): 64 + 120 = 184 <= 200 succeeds, next 64 -> WouldBlock!
    if gref.Post(e, ApiPostCountedCb, 33) != agents.InboxPushStatus.Ok {
        ok = false
    }
    if gref.Post(e, ApiPostCountedCb, 33) != agents.InboxPushStatus.WouldBlock {
        ok = false
    }
    e.ReleaseStartGate(gid)
    gex := WaitExit(&gag, e)
    if e_g := gex {
        if e_g.exit.reason != agents.ExitReason.Returned || e_g.result_word != word.BoxInt32(999) {
            ok = false
        }
    } else {
        ok = false
    }
    gag.Close()
    e.FreeStartGate(gid)

    // queue_limit = 0 immediately refuses AgentRef.Post with WouldBlock.
    var z_opts := AgentSpawnOptions.Default()
    z_opts.keep_alive = true
    z_opts.queue_limit = 0
    {
        zag := c.SpawnAgent(e, z_opts, 0, ApiPostReceiverWorker) else {
            return false
        }
        defer zag.Close()
        zref := zag.Ref()
        if zref.Post(e, ApiPostCountedCb, 33) != agents.InboxPushStatus.WouldBlock {
            ok = false
        }
        if zref.PostWithBytes(e, ApiPostCountedCb, 33, p1[0..3], 0) != agents.InboxPushStatus.WouldBlock {
            ok = false
        }
        _ = zag.Terminate(e)
        zex := WaitExit(&zag, e)
        if !OptInboxExitEq(zex, agents.ExitReason.Terminated) {
            ok = false
        }
    }

    // Closed/stale AgentRef returns Closed on Post & PostWithBytes.
    if gref.Post(e, ApiPostCountedCb, 3) != agents.InboxPushStatus.Closed {
        ok = false
    }
    if gref.PostWithBytes(e, ApiPostCountedCb, 4, p1[0..3], 16) != agents.InboxPushStatus.Closed {
        ok = false
    }
    return ok
}

BodyApiPost(e: mut Engine, sc: &Scope, st: &ApiPostTestState into sc) {
    _ = sc
    var c := e.NewCluster(st.a, ClusterOptions.Default()) else { return }

    var opts := AgentSpawnOptions.Default()
    opts.keep_alive = true
    opts.queue_limit = 200

    ag := c.SpawnAgent(&*e, opts, 0, ApiPostReceiverWorker) else {
        c.Close(e)
        return
    }
    aref := ag.Ref()

    ag_exit_gate_id := e.AllocStartGate()
    var ok := aref.Post(&*e, ApiPostCountedCb, 11) == agents.InboxPushStatus.Ok

    if gid := ag_exit_gate_id {
        if !VerifyGatedPost(&*e, mut c, gid) {
            ok = false
        }
    } else {
        ok = false
    }

    var pay: [3]u8 = [7, 8, 9]
    if aref.PostWithBytes(&*e, ApiPostCountedCb, 22, pay[0..3], 16) != agents.InboxPushStatus.Ok {
        ok = false
    }
    ex := WaitExit(&ag, &*e)
    if e_val := ex {
        if e_val.exit.reason != agents.ExitReason.Returned || e_val.result_word != word.BoxInt32(999) {
            ok = false
        }
    } else {
        ok = false
    }
    ag.Close()

    // Dead AgentRef refuses Post after agent exited.
    if aref.Post(&*e, ApiPostCountedCb, 99) != agents.InboxPushStatus.Closed {
        ok = false
    }
    if ok {
        // release; pairs with Acquire load in test
        st.passed.Store(1, atomic.Release)
    }
    c.Close(e)
}

test "L6-07 AgentRef.Post delivers callbacks/bytes, enforces queueLimit WouldBlock, and rejects Closed/stale refs" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    st := ApiPostTestState(
        a: &a,
        passed: atomic.Atomic[u32].New(0),
    )
    try RunWithHeap(&a, sys.heap, sys.io, Options.Default(), &st, BodyApiPost)
    // acquire; pairs with Release store in BodyApiPost
    Assert(st.passed.Load(atomic.Acquire) == 1)
}

// ---------------------------------------------------------------------------
// 2. A26 cluster: 15 spawned agents + 1 external foreign OS thread -> 1_000_000
// ---------------------------------------------------------------------------

const ClusterA26AgentProducers: int = 15
const ClusterA26PerProducer: int = 62_500
const ClusterA26TotalMessages: u64 = 1_000_000

A26ClusterTargetOnRecord(sess: mut SpawnAgentSession, w: mut Inside, rec: &agents.InboxRecord, ctx: u64) {
    _ = w
    _ = rec
    _ = ctx
    n := sess.ReceivedCount()
    if n >= ClusterA26TotalMessages {
        sess.SetResult(n)
        sess.SetKeepAlive(false)
    }
}

A26ClusterTargetWorker(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = w
    _ = arg
    sess.SetRecordHandler(some(A26ClusterTargetOnRecord), 0)
    sess.SetKeepAlive(true)
}

A26ClusterProducerWorker(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = w
    target_id := TargetIdFromSignifier(&*sess, arg)
    var empty: [0]u8 = []
    var i: int = 0
    for i < ClusterA26PerProducer {
        if sess.PostBytesTo(target_id, empty[0..0], 0, false) != agents.InboxPushStatus.Ok {
            sess.SetResult(0)
            return
        }
        i += 1
    }
    sess.SetResult(Cast[u64](ClusterA26PerProducer))
}

struct A26ForeignPostShared {
    reg: &agents.AgentRegistry
    inboxes: &agents.AgentInboxBank
    heap: &agents.ProcessHeap
    target_ref: AgentRef
    foreign_ok: atomic.Atomic[u32]
    wait_ok: atomic.Atomic[u32]
    received_total: atomic.Atomic[u64]
}

A26ClusterForeignProducer(sh: &A26ForeignPostShared) {
    var i: int = 0
    for i < ClusterA26PerProducer {
        if sh.target_ref.PostIn(sh.reg, sh.inboxes, sh.heap, NoOpInboxCb, 0) != agents.InboxPushStatus.Ok {
            // release; pairs with Acquire load in test
            sh.foreign_ok.Store(0, atomic.Release)
            return
        }
        i += 1
    }
}

struct A26ClusterTestState {
    a: &Arena
    passed: atomic.Atomic[u32]
    delivered: atomic.Atomic[u64]
}

struct A26LocalCtx {
    unused: u8
}

A26NoOpLocal(sh: &A26ForeignPostShared, ctx: A26LocalCtx) {
    _ = sh
    _ = ctx
}

BodyClusterA26(e: mut Engine, sc: &Scope, st: &A26ClusterTestState into sc) {
    _ = sc
    var c := e.NewCluster(st.a, ClusterOptions.Default()) else { return }

    var t_opts := AgentSpawnOptions.Default()
    t_opts.keep_alive = true
    target_ag := c.SpawnAgent(&*e, t_opts, 0, A26ClusterTargetWorker) else {
        c.Close(e)
        return
    }
    target_ref := target_ag.Ref()

    alloc := st.a.Alloc()
    var producers := HeapList[IndexedAgent].New(alloc)
    defer producers.FreeEmpty(alloc)

    var spawn_ok := true
    var p: int = 0
    for p < ClusterA26AgentProducers {
        ag := c.SpawnAgent(&*e, AgentSpawnOptions.Default(), target_ref.signifier, A26ClusterProducerWorker) else {
            spawn_ok = false
            break
        }
        item := IndexedAgent(idx: p, ag: ag)
        producers.Push(alloc, item) else {
            IndexedAgent(idx: _, ag: cur) := item
            cur.Close()
            spawn_ok = false
            break
        }
        p += 1
    }

    var foreign_ok := true
    if spawn_ok {
        if reg := e.RegistryOf(target_ref.cluster) {
            if inboxes := e.InboxesOf(target_ref.cluster) {
                if h := e.ProcessHeap() {
                    fsh := A26ForeignPostShared(
                        reg: reg,
                        inboxes: inboxes,
                        heap: h,
                        target_ref: target_ref,
                        foreign_ok: atomic.Atomic[u32].New(1),
                        wait_ok: atomic.Atomic[u32].New(1),
                        received_total: atomic.Atomic[u64].New(0),
                    )
                    if !native.WithForeignThread(&fsh, A26LocalCtx(unused: 0), A26ClusterForeignProducer, A26NoOpLocal) {
                        foreign_ok = false
                    }
                    // acquire; pairs with Release store in A26ClusterForeignProducer
                    if fsh.foreign_ok.Load(atomic.Acquire) != 1 {
                        foreign_ok = false
                    }
                } else {
                    foreign_ok = false
                }
            } else {
                foreign_ok = false
            }
        } else {
            foreign_ok = false
        }
    }

    var all_prod_ok := spawn_ok && foreign_ok
    for item := producers.Pop() {
        IndexedAgent(idx: _, ag: pag) := item
        pex := WaitExit(&pag, &*e)
        if e_val := pex {
            if e_val.exit.reason != agents.ExitReason.Returned || e_val.result_word != Cast[u64](ClusterA26PerProducer) {
                all_prod_ok = false
            }
        } else {
            all_prod_ok = false
        }
        pag.Close()
    }

    if !all_prod_ok {
        _ = target_ag.Terminate(&*e)
    }
    tex := WaitExit(&target_ag, &*e)
    target_ag.Close()

    if e_val := tex {
        // release; pairs with Acquire load in test
        st.delivered.Store(e_val.result_word, atomic.Release)
        if all_prod_ok && e_val.exit.reason == agents.ExitReason.Returned && e_val.result_word == ClusterA26TotalMessages {
            // release; pairs with Acquire load in test
            st.passed.Store(1, atomic.Release)
        }
    }
    c.Close(e)
}

test "L6-07 A26 cluster: 15 spawned agents + 1 external foreign thread post 1_000_000 messages to parked agent" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    st := A26ClusterTestState(
        a: &a,
        passed: atomic.Atomic[u32].New(0),
        delivered: atomic.Atomic[u64].New(0),
    )
    try RunWithHeap(&a, sys.heap, sys.io, Options.Default(), &st, BodyClusterA26)
    // acquire; pairs with Release store in BodyClusterA26
    Assert(st.delivered.Load(atomic.Acquire) == ClusterA26TotalMessages)
    // acquire; pairs with Release store in BodyClusterA26
    Assert(st.passed.Load(atomic.Acquire) == 1)
}

// ---------------------------------------------------------------------------
// 3. Cluster queueLimit, RoomAvailable notification & sender->receiver accounting
// ---------------------------------------------------------------------------

struct ClusterRoomState {
    a: &Arena
    passed: atomic.Atomic[u32]
    room_woken: atomic.Atomic[u32]
    s1_done: atomic.Atomic[u32]
    s2_done: atomic.Atomic[u32]
    sender2_sig: atomic.Atomic[u64]
    recv_sig: atomic.Atomic[u64]
}

ClusterRoomReceiverOnRecord2(sess: mut SpawnAgentSession, w: mut Inside, rec: &agents.InboxRecord, ctx: u64) {
    _ = w
    _ = ctx
    if rec.accounted_bytes == 40 && sess.ReceivedCount() == 2 && sess.AccountedInboundBytes() == 40 && sess.InboxQueuedBytes() == 0 {
        sess.SetResult(160)
    } else {
        sess.SetResult(9002)
    }
    sess.SetKeepAlive(false)
}

ClusterRoomReceiverOnRecord1(sess: mut SpawnAgentSession, w: mut Inside, rec: &agents.InboxRecord, ctx: u64) {
    _ = w
    _ = ctx
    if rec.accounted_bytes == 120 && sess.ReceivedCount() == 1 && sess.AccountedInboundBytes() == 120 && sess.InboxQueuedBytes() == 40 {
        sess.SetRecordHandler(some(ClusterRoomReceiverOnRecord2), 0)
    } else {
        sess.SetResult(9001)
        sess.SetKeepAlive(false)
    }
}

ClusterRoomReceiverWorker(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = w
    _ = arg
    sess.SetRecordHandler(some(ClusterRoomReceiverOnRecord1), 0)
    sess.SetKeepAlive(true)
}

ClusterRoomSender2OnRecord(sess: mut SpawnAgentSession, w: mut Inside, rec: &agents.InboxRecord, ctx: u64) {
    _ = w
    _ = ctx
    if rec.kind == agents.InboxRecordKind.RoomAvailable {
        sess.SetResult(sess.RoomSignals())
        sess.SetKeepAlive(false)
    }
}

ClusterRoomSender2Worker(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = w
    _ = arg
    sess.SetRecordHandler(some(ClusterRoomSender2OnRecord), 0)
    sess.SetKeepAlive(true)
}

BodyClusterRoomAndAccounting(e: mut Engine, sc: &Scope, st: &ClusterRoomState into sc) {
    _ = sc
    var c := e.NewCluster(st.a, ClusterOptions.Default()) else { return }
    gid := e.AllocStartGate() else {
        c.Close(e)
        return
    }

    var recv_opts := AgentSpawnOptions.Default()
    recv_opts.keep_alive = true
    recv_opts.queue_limit = 200
    recv_opts.start_gate_id = some(gid)
    recv_ag := c.SpawnAgent(&*e, recv_opts, 0, ClusterRoomReceiverWorker) else {
        e.FreeStartGate(gid)
        c.Close(e)
        return
    }

    var s1_opts := AgentSpawnOptions.Default()
    s1_opts.keep_alive = true
    s1_opts.memory_limit = 500
    s1_ag := c.SpawnAgent(&*e, s1_opts, 0, A26ClusterTargetWorker) else {
        _ = recv_ag.Terminate(&*e)
        e.ReleaseStartGate(gid)
        var ne: ?AgentExitEntry = none
        _ = recv_ag.Wait(&*e, e.Io()) else { ne }
        recv_ag.Close()
        e.FreeStartGate(gid)
        c.Close(e)
        return
    }

    var s2_opts := AgentSpawnOptions.Default()
    s2_opts.keep_alive = true
    s2_opts.memory_limit = 500
    s2_ag := c.SpawnAgent(&*e, s2_opts, 0, ClusterRoomSender2Worker) else {
        _ = s1_ag.Terminate(&*e)
        _ = recv_ag.Terminate(&*e)
        e.ReleaseStartGate(gid)
        var ne: ?AgentExitEntry = none
        _ = s1_ag.Wait(&*e, e.Io()) else { ne }
        _ = recv_ag.Wait(&*e, e.Io()) else { ne }
        s1_ag.Close()
        recv_ag.Close()
        e.FreeStartGate(gid)
        c.Close(e)
        return
    }

    _ = e.WaitStartGateEntered(gid)
    recv_ref := recv_ag.Ref()
    s1_ref := s1_ag.Ref()
    s2_ref := s2_ag.Ref()
    recv_id := agents.NewAgentId(recv_ref.cluster, recv_ref.slot, recv_ref.signifier)
    s1_id := agents.NewAgentId(s1_ref.cluster, s1_ref.slot, s1_ref.signifier)
    s2_id := agents.NewAgentId(s2_ref.cluster, s2_ref.slot, s2_ref.signifier)

    var ok := true
    if reg := e.RegistryOf(recv_ref.cluster) {
        if ib := e.InboxesOf(recv_ref.cluster) {
            if h := e.ProcessHeap() {
                var p: [4]u8 = [1, 2, 3, 4]
                r1 := agents.InboxRecord.WithBytes(h, agents.InboxRecordKind.Data, s1_id, p[0..4], 120) else {
                    ok = false
                    agents.InboxRecord.Empty(h, agents.InboxRecordKind.Data, s1_id, 0)
                }
                if ib.PushRecord(reg, recv_id, r1, false) != agents.InboxPushStatus.Ok {
                    ok = false
                }
                if sa1 := ib.AccountAt(s1_id.slot) {
                    if sa1.OutboundBytes() != 120 {
                        ok = false
                    }
                }
                if ib.Accounting().InInboxBytes() != 120 {
                    ok = false
                }

                // Sender 2 hits queueLimit (120 + 120 > 200) -> WouldBlock & registers for RoomAvailable.
                r2 := agents.InboxRecord.WithBytes(h, agents.InboxRecordKind.Data, s2_id, p[0..4], 120) else {
                    ok = false
                    agents.InboxRecord.Empty(h, agents.InboxRecordKind.Data, s2_id, 0)
                }
                if ib.PushRecord(reg, recv_id, r2, true) != agents.InboxPushStatus.WouldBlock {
                    ok = false
                }

                // Sender 1 pushes 40 more bytes (160 total <= 200) -> Ok, then fails 350 against memory_limit 500.
                r3 := agents.InboxRecord.WithBytes(h, agents.InboxRecordKind.Data, s1_id, p[0..4], 40) else {
                    ok = false
                    agents.InboxRecord.Empty(h, agents.InboxRecordKind.Data, s1_id, 0)
                }
                if ib.PushRecord(reg, recv_id, r3, false) != agents.InboxPushStatus.Ok {
                    ok = false
                }
                r_oom := agents.InboxRecord.Empty(h, agents.InboxRecordKind.Data, s1_id, 350)
                if ib.PushRecord(reg, s2_id, r_oom, false) != agents.InboxPushStatus.OutOfMemory {
                    ok = false
                }
                if ib.Accounting().InInboxBytes() != 160 {
                    ok = false
                }
            } else {
                ok = false
            }
        } else {
            ok = false
        }
    } else {
        ok = false
    }

    // Release receiver gate -> receiver drains r1 & r3 -> queued bytes drop to 0 <= 100 -> sender2 receives RoomAvailable & exits!
    e.ReleaseStartGate(gid)

    ex_r := WaitExit(&recv_ag, &*e)
    ex_s2 := WaitExit(&s2_ag, &*e)
    _ = s1_ag.Terminate(&*e)
    _ = WaitExit(&s1_ag, &*e)

    if ib := e.InboxesOf(recv_ref.cluster) {
        if ib.Accounting().InInboxBytes() != 0 || ib.Accounting().InTaskBytes() != 0 {
            ok = false
        }
    }
    if er := ex_r {
        if er.exit.reason != agents.ExitReason.Returned || er.result_word != 160 {
            ok = false
        }
    } else {
        ok = false
    }
    if es2 := ex_s2 {
        if es2.exit.reason != agents.ExitReason.Returned || es2.result_word < 1 {
            ok = false
        }
    } else {
        ok = false
    }

    s1_ag.Close()
    s2_ag.Close()
    recv_ag.Close()
    e.FreeStartGate(gid)
    c.Close(e)

    if ok {
        // release; pairs with Acquire load in test
        st.passed.Store(1, atomic.Release)
    }
}

test "L6-07 cluster queueLimit backpressure, RoomAvailable wakeup, memory_limit, and accounting" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    st := ClusterRoomState(
        a: &a,
        passed: atomic.Atomic[u32].New(0),
        room_woken: atomic.Atomic[u32].New(0),
        s1_done: atomic.Atomic[u32].New(0),
        s2_done: atomic.Atomic[u32].New(0),
        sender2_sig: atomic.Atomic[u64].New(0),
        recv_sig: atomic.Atomic[u64].New(0),
    )
    try RunWithHeap(&a, sys.heap, sys.io, Options.Default(), &st, BodyClusterRoomAndAccounting)
    // acquire; pairs with Release store in BodyClusterRoomAndAccounting
    Assert(st.passed.Load(atomic.Acquire) == 1)
}

// ---------------------------------------------------------------------------
// 4. agents-a24 cluster integration stress test
// ---------------------------------------------------------------------------

struct ApiA24StressShared {
    reg: &agents.AgentRegistry
    inboxes: &agents.AgentInboxBank
    heap: &agents.ProcessHeap
    cluster_id: u32
    cur_slot: atomic.Atomic[u32]
    cur_sig: atomic.Atomic[u64]
    stale_sig: atomic.Atomic[u64]
    cur_seq: atomic.Atomic[u32]
    stop: atomic.Atomic[u32]
    stale_wait_wins: atomic.Atomic[u64]
    posted_ok: atomic.Atomic[u64]
}

ApiA24WorkerOnRecord(sess: mut SpawnAgentSession, w: mut Inside, rec: &agents.InboxRecord, ctx: u64) {
    _ = w
    _ = ctx
    if rec.host_ctx != sess.Id().signifier {
        sess.SetResult(sess.Result() | 0x8000_0000_0000_0000)
    } else {
        sess.SetResult((sess.Result() & 0x8000_0000_0000_0000) | sess.ReceivedCount())
    }
}

ApiA24TargetWorker(w: mut Inside, sess: mut SpawnAgentSession, arg: u64) {
    _ = w
    _ = arg
    sess.SetRecordHandler(some(ApiA24WorkerOnRecord), 0)
    sess.SetKeepAlive(true)
}

ApiA24RecordDeliveredCb(ctx: u64) {
    _ = ctx
}

ApiA24WatchdogPoker(io: Io, sh: &ApiA24StressShared) {
    var sy := sync.EngineSync.New()
    var seed := u64(0xA241_0001)
    for sh.stop.Load(atomic.Acquire) == 0 {
        seed = agents.A24DelayStep(agents.StressAgentsA24, seed)
        // acquire; pairs with Release store in spawner
        slot_idx := sh.cur_slot.Load(atomic.Acquire)
        // acquire; pairs with Release store in spawner
        sig := sh.cur_sig.Load(atomic.Acquire)
        if sig != 0 {
            if sl := sh.reg.Slot(slot_idx) {
                _ = sl.Gate().Poke(mut sy, sig, agents.InterruptYieldBit)
            }
        }
        // Also poke stale signifier.
        // acquire; pairs with Release store in spawner
        st_sig := sh.stale_sig.Load(atomic.Acquire)
        if st_sig != 0 {
            if sl := sh.reg.Slot(agents.SignifierSlot(st_sig)) {
                _ = sl.Gate().Poke(mut sy, st_sig, agents.InterruptYieldBit)
            }
        }
        _ = io.Yield() else { break }
    }
}

ApiA24DelayedNotifier(io: Io, sh: &ApiA24StressShared) {
    for sh.stop.Load(atomic.Acquire) == 0 {
        // acquire; pairs with Release store in spawner
        old_sig := sh.cur_sig.Load(atomic.Acquire)
        // acquire; pairs with Release store in spawner
        old_seq := sh.cur_seq.Load(atomic.Acquire)
        slot_idx := sh.cur_slot.Load(atomic.Acquire)
        if old_sig != 0 && old_seq != 0 {
            _ = io.Sleep(time.Micros(50)) else {}
            // acquire; inspect after delay
            now_sig := sh.cur_sig.Load(atomic.Acquire)
            if now_sig != old_sig && now_sig != 0 {
                if sl := sh.reg.Slot(slot_idx) {
                    if sl.CompleteWait(old_seq, agents.WaitStatus.Ok) {
                        // acq_rel; counts stale ticket completion (must stay 0)
                        _ = sh.stale_wait_wins.FetchAdd(1, atomic.AcqRel)
                    }
                }
            }
        } else {
            _ = io.Yield() else { break }
        }
    }
}

ApiA24HammerLoop(sh: &ApiA24StressShared, yield_io: ?Io) {
    var seed := u64(0xBEEF_A240)
    for sh.stop.Load(atomic.Acquire) == 0 {
        seed = agents.A24DelayStep(agents.StressAgentsA24, seed)
        // acquire; pairs with Release store in spawner
        live_slot := sh.cur_slot.Load(atomic.Acquire)
        // acquire; pairs with Release store in spawner
        live_sig := sh.cur_sig.Load(atomic.Acquire)
        if live_sig != 0 {
            aref := AgentRef(cluster: sh.cluster_id, slot: live_slot, signifier: live_sig)
            if aref.PostIn(sh.reg, sh.inboxes, sh.heap, ApiA24RecordDeliveredCb, live_sig) == agents.InboxPushStatus.Ok {
                // acq_rel; tracks accepted pushes
                _ = sh.posted_ok.FetchAdd(1, atomic.AcqRel)
            }
        }
        // Also fire PostIn & TerminateIn on stale handle from previous occupant!
        // acquire; pairs with Release store in spawner
        old_sig := sh.stale_sig.Load(atomic.Acquire)
        if old_sig != 0 {
            stale_ref := AgentRef(cluster: sh.cluster_id, slot: agents.SignifierSlot(old_sig), signifier: old_sig)
            _ = stale_ref.PostIn(sh.reg, sh.inboxes, sh.heap, ApiA24RecordDeliveredCb, old_sig)
            _ = stale_ref.TerminateIn(sh.reg)
        }
        if io := yield_io {
            _ = io.Yield() else { break }
        } else {
            atomic.Pause()
        }
    }
}

ApiA24HammerTask(io: Io, sh: &ApiA24StressShared) {
    ApiA24HammerLoop(sh, some(io))
}

ApiA24HammerForeign(sh: &ApiA24StressShared) {
    ApiA24HammerLoop(sh, none)
}

struct ApiA24OuterState {
    a: &Arena
    passed: atomic.Atomic[u32]
}

BodyApiA24Stress(e: mut Engine, sc: &Scope, st: &ApiA24OuterState into sc) {
    _ = sc
    var c := e.NewCluster(st.a, ClusterOptions.Default()) else { return }
    cid := c.Id()
    reg := e.RegistryOf(cid) else {
        c.Close(e)
        return
    }
    inboxes := e.InboxesOf(cid) else {
        c.Close(e)
        return
    }
    h := e.ProcessHeap() else {
        c.Close(e)
        return
    }

    sh := ApiA24StressShared(
        reg: reg,
        inboxes: inboxes,
        heap: h,
        cluster_id: cid,
        cur_slot: atomic.Atomic[u32].New(0),
        cur_sig: atomic.Atomic[u64].New(0),
        stale_sig: atomic.Atomic[u64].New(0),
        cur_seq: atomic.Atomic[u32].New(0),
        stop: atomic.Atomic[u32].New(0),
        stale_wait_wins: atomic.Atomic[u64].New(0),
        posted_ok: atomic.Atomic[u64].New(0),
    )

    // Run cluster spawn/terminate/reclaim cycles in main task? Native WithForeignThread joins when local returns.
    // Spawn worker tasks + foreign OS thread via a scoped helper OR drive spawner directly inside local_body!
    var ok := true
    var delivered_total: u64 = 0
    scope workers := e.Io().Scope() {
        workers.go ApiA24WatchdogPoker(e.Io(), &sh)
        workers.go ApiA24DelayedNotifier(e.Io(), &sh)
        workers.go ApiA24HammerTask(e.Io(), &sh)
        workers.go ApiA24HammerTask(e.Io(), &sh)

        // Launch foreign OS thread via SpawnForeignThread / RunForeignForTest? No! Use WithForeignThread wrapping
        // the spawner loop OR drive spawner on one side and Wait inside workers:
        // Wait: WithForeignThread blocks until local returns! So run the spawner loop INSIDE a second scope?
        // Even cleaner: spawn a task that runs WithForeignThread(sh, A24HammerForeign, IdleWaitStop)!
        workers.go RunApiA24ForeignHammer(e.Io(), &sh)

        var opts := AgentSpawnOptions.Default()
        opts.keep_alive = true
        opts.verify_hv1 = true

        var prev_sig: u64 = 0
        var round: u32 = 0
        for round < 16 {
            ag := c.SpawnAgent(&*e, opts, 0, ApiA24TargetWorker) else {
                ok = false
                break
            }
            aref := ag.Ref()
            wseq := u32(1000) +% round
            if sl := reg.LookupLive(agents.NewAgentId(cid, aref.slot, aref.signifier)) {
                sl.OpenWait(wseq)
            }
            // release; pairs with Acquire loads in workers/pokers/notifiers/foreign
            sh.stale_sig.Store(prev_sig, atomic.Release)
            // release; pairs with Acquire loads in workers/pokers/notifiers/foreign
            sh.cur_slot.Store(aref.slot, atomic.Release)
            // release; pairs with Acquire loads in workers/pokers/notifiers/foreign
            sh.cur_seq.Store(wseq, atomic.Release)
            // release; pairs with Acquire loads in workers/pokers/notifiers/foreign
            sh.cur_sig.Store(aref.signifier, atomic.Release)

            _ = e.Io().Yield() else {}
            _ = e.Io().Sleep(time.Micros(100)) else {}

            // Close slot tracking and terminate agent while foreign/task hammers target live & stale refs.
            // release; pairs with Acquire loads
            sh.cur_sig.Store(0, atomic.Release)
            _ = ag.Terminate(&*e)
            var no_ex: ?AgentExitEntry = none
            ex := ag.Wait(&*e, e.Io()) else { no_ex }
            if e_val := ex {
                if !e_val.hv1_ok || (e_val.result_word & 0x8000_0000_0000_0000) != 0 {
                    ok = false
                } else {
                    delivered_total = delivered_total +% e_val.result_word
                }
            } else {
                ok = false
            }
            ag.Close()
            prev_sig = aref.signifier

            // Reclaim Reaped slots after each round so slot 0 recycles cleanly across generations!
            _ = e.TickWatchdogReclaim()
            _ = e.TickWatchdogReclaim()
            round += 1
        }
        // release; stops all hammer tasks, delayed notifier, poker, and foreign OS thread
        sh.stop.Store(1, atomic.Release)
    }

    if inboxes.PoisonReads() != 0 {
        ok = false
    }
    // acquire; pairs with FetchAdd in ApiA24DelayedNotifier
    if sh.stale_wait_wins.Load(atomic.Acquire) != 0 {
        ok = false
    }
    // acquire; pairs with FetchAdd in ApiA24HammerLoop
    posted := sh.posted_ok.Load(atomic.Acquire)
    if posted == 0 || (delivered_total +% inboxes.DrainedCount()) != posted {
        ok = false
    }
    if !c.AllHv1Ok(&*e) {
        ok = false
    }
    c.Close(e)

    if ok {
        // release; pairs with Acquire load in test
        st.passed.Store(1, atomic.Release)
    }
}

ApiA24ForeignLocalWait(sh: &ApiA24StressShared, io: Io) {
    for sh.stop.Load(atomic.Acquire) == 0 {
        _ = io.Sleep(time.Micros(100)) else { break }
    }
}

RunApiA24ForeignHammer(io: Io, sh: &ApiA24StressShared) {
    _ = native.WithForeignThread(sh, io, ApiA24HammerForeign, ApiA24ForeignLocalWait)
}

test "L6-07 A24 agents-a24 cluster stress: tight spawn/terminate/reclaim with StressAgentsA24, watchdog pokes, stale tickets, and foreign PostIn/TerminateIn" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    st := ApiA24OuterState(
        a: &a,
        passed: atomic.Atomic[u32].New(0),
    )
    opts := Options(
        simulated: false,
        checks: ChecksRecord(slot: 0, stress: halo.StressVerifyHeap | agents.StressAgentsA24),
        coverage: 0,
        nursery_blocks: 0,
        cluster_inbox_slots: 0,
    )
    try RunWithHeap(&a, sys.heap, sys.io, opts, &st, BodyApiA24Stress)
    // acquire; pairs with Release store in BodyApiA24Stress
    Assert(st.passed.Load(atomic.Acquire) == 1)
}
