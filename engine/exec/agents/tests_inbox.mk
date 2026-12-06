// Why: cross-agent MPSC inbox records, queueLimit back-pressure, memory accounting, and slot-reuse races must hold under heavy concurrency.
// What: 8 tests covering InboxRecord parts, queueLimit RoomAvailable wakeups, AgentMemoryAccount limits, MoveInbox/Park integration, 1M-message multi-producer stress, and StressAgentsA24 spawn/reclaim stress.
// How: drives AgentInboxBank and AgentLoop across 15 runtime tasks plus a foreign OS thread and inspects byte accounting, poison reads, and drained counts.

import oct_base.sync
import oct_heap.cage
import oct_heap.data
import oct_heap.halo
import oct_heap.trusted
import oct_heap.verify
import oct_heap.word
import oct_object_bigint = oct_object.bigint
import oct_object.cell
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_object.symbol
import oct_platform.native
import oct_platform.vm
import runtime
import std.atomic

// Acceptance tests in oct_exec.agents:
// - 15 runtime tasks + 1 foreign OS thread push 1_000_000 InboxRecords to 1 parked consumer.
// - InboxRecord: raw bytes, PublicRef (only from publish path), transferred data-cage block, immutability.
// - queueLimit, sender outbound -> receiver inbound + cluster byte accounting, memory_limit, RoomAvailable, teardown drain.
// - AgentLoop.Run() MoveInbox + Park + WakePark integration.
// - Tight spawn/terminate/reclaim loop with poisoned records, delayed stale tickets, watchdog pokers.

const A26InboxTaskProducers: int = 15
const A26InboxProducers: int = 16
const A26InboxPerProducer: int = 62_500
const A26InboxTotalMessages: u64 = 1_000_000

NoOpHostCb(ctx: u64) {
    _ = ctx
}

// =========================================================================
// 1. A27 type/publish check & TransferredBlock over AgentInboxBank
// =========================================================================

TestInboxA27Body(
    heap: &Heap,
    env: mut runtime.Env,
    a: &Arena,
    pub_pool: &halo.PublicBlockPool,
    hasher: &cell.AgentHashGen,
    ck: mut string.Checks,
) {
    _ = pub_pool
    _ = hasher
    var pub_sums := verify.PublicChecksums.New(a)
    defer pub_sums.Done()

    t := runtime.ReserveTop(env, 6) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)

    // 1. Primitives yield `none` from PublishToPublicRef (no public cell reference needed).
    ck.That(PublishToPublicRef(env, word.BoxInt32(42)).IsNone())
    ck.That(PublishToPublicRef(env, word.True).IsNone())
    ck.That(PublishToPublicRef(env, word.Undefined).IsNone())
    ck.That(PublishToPublicRef(env, word.Null).IsNone())

    // 2. Private string -> PublicRef via publish path (GcPublic & ToValue intact).
    priv_str := NewPubStr(env, "inbox_a27_public_str")
    ck.That(!word.IsSentinel(priv_str))
    t.Store(mut *env.vs, 0, priv_str)
    s_ref := PublishToPublicRef(env, t.Load(&*env.vs, 0)) else {
        ck.That(false)
        return
    }
    ck.That(s_ref.IsString())
    ck.That((env.s.Cells().Gc(s_ref.Index()) & cage.GcPublic) != 0)
    ck.That(word.IsString(s_ref.ToValue()) && word.RefIndex(s_ref.ToValue()) == s_ref.Index())

    // 3. Private nursery object -> PublicRef via publish path (A6/H7).
    priv_obj := NewNurseryObj(env)
    ck.That(!word.IsSentinel(priv_obj))
    t.Store(mut *env.vs, 1, priv_obj)
    ck.That(SetNamedData(env, t.Load(&*env.vs, 1), "answer", word.BoxInt32(77)))
    o_ref := PublishToPublicRef(env, t.Load(&*env.vs, 1)) else {
        ck.That(false)
        return
    }
    ck.That(o_ref.IsObject())
    ck.That((env.s.Cells().Gc(o_ref.Index()) & cage.GcPublic) != 0)
    ck.That(word.IsObject(o_ref.ToValue()) && word.RefIndex(o_ref.ToValue()) == o_ref.Index())

    // 3b. Private Symbol -> PublicRef via publish path (`SY4`).
    sym_desc := NewPubStr(env, "inbox_a27_sym")
    ck.That(!word.IsSentinel(sym_desc))
    t.Store(mut *env.vs, 3, sym_desc)
    var sym_alloc := halo.PinnedSymbolAllocator.New(a, PubTestAgent, 1)
    defer sym_alloc.Close()
    priv_sym := symbol.NewSymbol(mut *env.s, mut sym_alloc, hasher, t.Load(&*env.vs, 3)) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 3, word.EncodeSymbolUnchecked(priv_sym))
    sym_ref := PublishToPublicRef(env, t.Load(&*env.vs, 3)) else {
        ck.That(false)
        return
    }
    ck.That(sym_ref.IsSymbol())
    ck.That((env.s.Cells().Gc(sym_ref.Index()) & cage.GcPublic) != 0)
    ck.That(word.IsSymbol(sym_ref.ToValue()) && word.RefIndex(sym_ref.ToValue()) == sym_ref.Index())

    // 3c. Private BigInt -> PublicRef via publish path.
    var bi_mag: [2]u64 = [42, 7]
    var oh_bi := runtime.HeapOf(mut *env.s)
    priv_bi := oct_object_bigint.NewBigInt(mut oh_bi, false, bi_mag[0..2]) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 4, word.EncodeBigIntUnchecked(priv_bi))
    bi_ref := PublishToPublicRef(env, t.Load(&*env.vs, 4)) else {
        ck.That(false)
        return
    }
    ck.That(bi_ref.IsBigInt())
    ck.That((env.s.Cells().Gc(bi_ref.Index()) & cage.GcPublic) != 0)
    ck.That(word.IsBigInt(bi_ref.ToValue()) && word.RefIndex(bi_ref.ToValue()) == bi_ref.Index())

    // 3d. SharedArrayBuffer -> PublicRef via publish path (`GcPublic | GcPinned`).
    sab_sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceSharedArrayBuffer, realm.EncodeIntrinsicProto(realm.IntrinsicId.SharedArrayBufferProto), 0, 1, 0, 0)) else {
        ck.That(false)
        return
    }
    sab_rec := env.ss.GetShape(sab_sid)
    sab_ok := NewTestSab(env, sab_sid, &sab_rec)
    ck.That(!word.IsSentinel(sab_ok))
    t.Store(mut *env.vs, 5, sab_ok)
    sab_ref := PublishToPublicRef(env, t.Load(&*env.vs, 5)) else {
        ck.That(false)
        return
    }
    ck.That(sab_ref.IsObject())
    ck.That((env.s.Cells().Gc(sab_ref.Index()) & (cage.GcPublic | cage.GcPinned)) == (cage.GcPublic | cage.GcPinned))

    // 4. Unshareable object with accessor -> PublishToPublicRef rejects atomically (`A6`) without modifying it.
    bad_obj := NewOldObj(env)
    ck.That(!word.IsSentinel(bad_obj))
    t.Store(mut *env.vs, 2, bad_obj)
    ck.That(SetNamedAccessor(env, t.Load(&*env.vs, 2), "getter"))
    bad_idx0 := word.RefIndex(t.Load(&*env.vs, 2))
    bad_sid0 := env.s.bt.CellLoadShapeId(env.s.c, bad_idx0, cage.ObjectHeaderBytes)
    bad_gc0 := env.s.bt.CellLoadGc(env.s.c, bad_idx0, cage.CellHeaderBytes)
    ck.That(PublishToPublicRef(env, t.Load(&*env.vs, 2)).IsNone())
    ck.That(!word.IsUndefined(env.s.agent_cx.pending))
    env.s.agent_cx.pending = word.Undefined
    bad_idx1 := word.RefIndex(t.Load(&*env.vs, 2))
    ck.That(env.s.bt.CellLoadShapeId(env.s.c, bad_idx1, cage.ObjectHeaderBytes) == bad_sid0)
    ck.That(env.s.bt.CellLoadGc(env.s.c, bad_idx1, cage.CellHeaderBytes) == bad_gc0)

    // 5. Data-cage block transfer (`Stores.Transfer` -> `TransferredBlock`).
    var store_tbl := vm.ReservationTable.New(a)
    defer store_tbl.Close()
    var store_c := cage.Cage.Reserve(mut store_tbl, 9, vm.ClusterPreset.Compact, 0) else {
        ck.That(false)
        return
    }
    defer store_c.Release(mut store_tbl)
    var stores := data.Stores.New(a, &store_c, 64) else {
        ck.That(false)
        return
    }
    defer {
        _ = stores.ReleaseAll(&store_c, &store_tbl)
        stores.Close()
    }
    src_store := stores.Allocate(&store_c, &store_tbl, PubTestAgent, 64) else {
        ck.That(false)
        return
    }
    src_bs := stores.Table().GetExact(src_store) else {
        ck.That(false)
        return
    }
    var buf_data: [4]u8 = [0xDE, 0xAD, 0xBE, 0xEF]
    ck.That(store_c.DataCopyIn(src_bs.offset, buf_data[0..4]))
    dst_store := stores.Transfer(src_store, 2) else {
        ck.That(false)
        return
    }
    dst_bs := stores.Table().GetExact(dst_store) else {
        ck.That(false)
        return
    }
    blk_item := TransferredBlock.FromBackingStore(dst_store, dst_bs)

    // 6. Deliver InboxRecord(bytes + PublicRefs + TransferredBlock) through AgentInboxBank.
    var reg := AgentRegistry.New(a, 1, 4) else {
        ck.That(false)
        return
    }
    defer reg.Close()
    var bank := AgentInboxBank.New(heap, 4) else {
        ck.That(false)
        return
    }
    defer bank.Close()

    claim_s := reg.SpawnSlot(true, false) else {
        ck.That(false)
        return
    }
    sid := reg.IdOf(&claim_s)
    var s_blk := trusted.AgentBlock.New(claim_s)
    defer {
        _ = s_blk.Free()
    }
    bank.PrepareOccupant(sid.slot, sid.signifier, DefaultQueueLimit, 0)

    claim_r := reg.SpawnSlot(true, false) else {
        ck.That(false)
        return
    }
    rid := reg.IdOf(&claim_r)
    var r_blk := trusted.AgentBlock.New(claim_r)
    defer {
        _ = r_blk.Free()
    }
    bank.PrepareOccupant(rid.slot, rid.signifier, DefaultQueueLimit, 0)
    r_slot := reg.LookupLive(rid) else {
        ck.That(false)
        return
    }
    ck.That(r_slot.SetStartingToIdle())

    var refs: [5]PublicRef = [s_ref, o_ref, sym_ref, bi_ref, sab_ref]
    var blks: [1]TransferredBlock = [blk_item]
    var raw_payload: [5]u8 = [10, 20, 30, 40, 50]
    rec := InboxRecord.WithParts(
        heap,
        InboxRecordKind.Data,
        sid,
        raw_payload[0..5],
        refs[0..5],
        blks[0..1],
        69,
    ) else {
        ck.That(false)
        return
    }
    ck.That(bank.PushRecord(&reg, rid, rec, false) == InboxPushStatus.Ok)

    pop := bank.PopToReceiver(&reg, rid)
    match pop {
        .Item(env: env_pop) {
            InboxEnvelope(rec: got, loop_fn: _, loop_arg: _) := env_pop
            ck.That(got.kind == InboxRecordKind.Data)
            ck.That(got.Bytes().Len() == 5 && got.Bytes()[0] == 10 && got.Bytes()[4] == 50)
            got_refs := got.PublicRefs()
            ck.That(got_refs.Len() == 5)
            ck.That(got_refs[0].IsString() && got_refs[0].Index() == s_ref.Index())
            ck.That(got_refs[1].IsObject() && got_refs[1].Index() == o_ref.Index())
            ck.That(got_refs[2].IsSymbol() && got_refs[2].Index() == sym_ref.Index())
            ck.That(got_refs[3].IsBigInt() && got_refs[3].Index() == bi_ref.Index())
            ck.That(got_refs[4].IsObject() && got_refs[4].Index() == sab_ref.Index())
            got_blks := got.Blocks()
            ck.That(got_blks.Len() == 1 && got_blks[0].byte_len == 64 && got_blks[0].offset == dst_bs.offset)
            var out_bytes: [4]u8 = [0; 4]
            ck.That(store_c.DataCopyOut(mut out_bytes[0..4], got_blks[0].offset))
            ck.That(out_bytes[0] == 0xDE && out_bytes[1] == 0xAD && out_bytes[2] == 0xBE && out_bytes[3] == 0xEF)
            b_acc := got.accounted_bytes
            got.Release(heap)
            bank.CompleteConsumed(rid.slot, b_acc)
        }
        _ {
            ck.That(false)
        }
    }

    s_slot := reg.LookupLive(sid) else {
        ck.That(false)
        return
    }
    _ = s_slot.TransitionToTerminating()
    s_slot.CloseUsers()
    bank.DrainOnTeardown(sid.slot)
    _ = r_slot.TransitionToTerminating()
    r_slot.CloseUsers()
    bank.DrainOnTeardown(rid.slot)

    AssertHv1Ok(&*env, a, &pub_sums, ck)
}

test "L6-07 A27: InboxRecord carries raw bytes, PublicRef from publish only, and transferred data-cage block" (sys: &System) {
    Assert(try WithPubEnvHeap(sys, 33_554_432, 8192, 256, 4096, TestInboxA27Body))
}

// =========================================================================
// 2. queueLimit, sender->receiver accounting, memory_limit, RoomAvailable
// =========================================================================

test "L6-07 queueLimit backpressure, RoomAvailable wakeup, memory_limit, accounting, and teardown drain" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()

    var reg := try AgentRegistry.New(&a, 3, 8)
    defer reg.Close()
    var bank := try AgentInboxBank.New(sys.heap, 8)
    defer bank.Close()

    c_recv := reg.SpawnSlot(true, false).Must()
    id_recv := reg.IdOf(&c_recv)
    var b_recv := trusted.AgentBlock.New(c_recv)
    defer {
        _ = b_recv.Free()
    }
    bank.PrepareOccupant(id_recv.slot, id_recv.signifier, 200, 0)
    Assert(reg.LookupLive(id_recv).Must().SetStartingToIdle())

    c_s1 := reg.SpawnSlot(true, false).Must()
    id_s1 := reg.IdOf(&c_s1)
    var b_s1 := trusted.AgentBlock.New(c_s1)
    defer {
        _ = b_s1.Free()
    }
    bank.PrepareOccupant(id_s1.slot, id_s1.signifier, 1024, 500)
    Assert(reg.LookupLive(id_s1).Must().SetStartingToIdle())

    c_s2 := reg.SpawnSlot(true, false).Must()
    id_s2 := reg.IdOf(&c_s2)
    var b_s2 := trusted.AgentBlock.New(c_s2)
    defer {
        _ = b_s2.Free()
    }
    bank.PrepareOccupant(id_s2.slot, id_s2.signifier, 1024, 500)
    Assert(reg.LookupLive(id_s2).Must().SetStartingToIdle())

    // Sender 1 pushes 120 bytes -> Ok; accounted on sender1.outbound & cluster.in_inbox.
    r1 := InboxRecord.Empty(sys.heap, InboxRecordKind.Data, id_s1, 120)
    Assert(bank.PushRecord(&reg, id_recv, r1, false) == InboxPushStatus.Ok)
    Assert(bank.AccountAt(id_s1.slot).Must().OutboundBytes() == 120)
    Assert(bank.AccountAt(id_recv.slot).Must().InboundBytes() == 0)
    Assert(bank.InboxAt(id_recv.slot).Must().QueuedBytes() == 120)
    Assert(bank.Accounting().InInboxBytes() == 120)
    Assert(bank.Accounting().InTaskBytes() == 0)

    // Sender 2 pushes 120 bytes -> WouldBlock (120 + 120 > queue_limit 200), registering RoomAvailable waiter.
    r2 := InboxRecord.Empty(sys.heap, InboxRecordKind.Data, id_s2, 120)
    Assert(bank.PushRecord(&reg, id_recv, r2, true) == InboxPushStatus.WouldBlock)
    Assert(bank.AccountAt(id_s2.slot).Must().OutboundBytes() == 0)
    Assert(bank.Accounting().InInboxBytes() == 120)

    // Sender 1 pushes 40 more bytes (160 total <= 200) -> Ok.
    r3 := InboxRecord.Empty(sys.heap, InboxRecordKind.Data, id_s1, 40)
    Assert(bank.PushRecord(&reg, id_recv, r3, false) == InboxPushStatus.Ok)
    Assert(bank.AccountAt(id_s1.slot).Must().OutboundBytes() == 160)
    Assert(bank.InboxAt(id_recv.slot).Must().QueuedBytes() == 160)

    // Sender 1 hitting its own 500-byte memory_limit fails OutOfMemory even without touching target queueLimit.
    r_oom := InboxRecord.Empty(sys.heap, InboxRecordKind.Data, id_s1, 350)
    Assert(bank.PushRecord(&reg, id_s2, r_oom, false) == InboxPushStatus.OutOfMemory)
    Assert(bank.AccountAt(id_s1.slot).Must().OutboundBytes() == 160)

    // Receiver pops r1 (120 bytes): queued drops 160 -> 40 <= 200/2 (100), releasing sender1's 120 outbound,
    // adding 120 to receiver inbound, and pushing RoomAvailable to sender 2!
    match bank.PopToReceiver(&reg, id_recv) {
        .Item(env: env_1) {
            InboxEnvelope(rec: pop1, loop_fn: _, loop_arg: _) := env_1
            Assert(pop1.accounted_bytes == 120)
            pop1.Release(sys.heap)
        }
        _ {
            Assert(false)
        }
    }
    Assert(bank.AccountAt(id_s1.slot).Must().OutboundBytes() == 40)
    Assert(bank.AccountAt(id_recv.slot).Must().InboundBytes() == 120)
    Assert(bank.Accounting().InInboxBytes() == 40)
    Assert(bank.Accounting().InTaskBytes() == 120)
    Assert(bank.InboxAt(id_recv.slot).Must().QueuedBytes() == 40)

    // Sender 2 received RoomAvailable notification from receiver!
    match bank.PopToReceiver(&reg, id_s2) {
        .Item(env: env_rm) {
            InboxEnvelope(rec: sig_rec, loop_fn: _, loop_arg: _) := env_rm
            Assert(sig_rec.kind == InboxRecordKind.RoomAvailable)
            Assert(sig_rec.room_from.signifier == id_recv.signifier)
            Assert(sig_rec.accounted_bytes == 0)
            sig_rec.Release(sys.heap)
        }
        _ {
            Assert(false)
        }
    }

    // Complete moved record on receiver -> inbound & cluster task bytes drop to 0.
    bank.CompleteConsumed(id_recv.slot, 120)
    Assert(bank.AccountAt(id_recv.slot).Must().InboundBytes() == 0)
    Assert(bank.Accounting().InTaskBytes() == 0)

    // Teardown drains leftover unmoved r3 (40 bytes), releasing sender1's remaining 40 outbound bytes.
    _ = reg.LookupLive(id_recv).Must().TransitionToTerminating()
    reg.LookupLive(id_recv).Must().CloseUsers()
    bank.DrainOnTeardown(id_recv.slot)
    Assert(bank.AccountAt(id_s1.slot).Must().OutboundBytes() == 0)
    Assert(bank.Accounting().InInboxBytes() == 0)
    Assert(bank.InboxAt(id_recv.slot).Must().QueuedBytes() == 0)

    _ = reg.LookupLive(id_s1).Must().TransitionToTerminating()
    reg.LookupLive(id_s1).Must().CloseUsers()
    bank.DrainOnTeardown(id_s1.slot)
    _ = reg.LookupLive(id_s2).Must().TransitionToTerminating()
    reg.LookupLive(id_s2).Must().CloseUsers()
    bank.DrainOnTeardown(id_s2.slot)
}

// =========================================================================
// 3. AgentLoop MoveInbox + Park + WakePark integration
// =========================================================================

struct LoopWakeShared {
    sender: InboxSender
    id: AgentId
    reg: &AgentRegistry
    slot: &AgentSlot
    hooks: SchedulerHooks
    done_seen: atomic.Atomic[u64]
    prod_ok: atomic.Atomic[u32]
}

LoopWakeProducer(io: Io, sh: &LoopWakeShared) {
    for sh.slot.ReadState() != AgentState.Idle {
        _ = io.Yield() else { return }
    }
    var i: u64 = 1
    for i <= 64 {
        rec := InboxRecord.HostCallback(sh.sender.inbox.heap, sh.id, NoOpHostCb, i, 0)
        if sh.sender.PushRecord(rec) != InboxPushStatus.Ok {
            // release; pairs with Acquire load in test
            sh.prod_ok.Store(0, atomic.Release)
            return
        }
        if (i & 7) == 0 {
            _ = io.Yield() else {}
        }
        i = i +% 1
    }
    // acquire; wait until AgentLoop MoveInbox processed all 64 records, then wake & TERM it.
    for sh.done_seen.Load(atomic.Acquire) < 64 {
        _ = io.Yield() else { return }
    }
    if !sh.sender.PokeInterrupt(InterruptTermBit) {
        // release; pairs with Acquire load in test
        sh.prod_ok.Store(0, atomic.Release)
    }
}

LoopWakeOnRecord(loop: mut AgentLoop, rec: InboxRecord): JobStatus {
    v := rec.host_ctx
    loop.rec.user_data = loop.rec.user_data +% v
    rec.Release(loop.inbox.heap)
    return JobStatus.Continue
}

test "L6-07 AgentLoop MoveInbox wakes from Park on InboxSender.PushRecord and exits on TERM" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()

    var reg := try AgentRegistry.New(&a, 2, 4)
    defer reg.Close()
    claim := reg.SpawnSlot(true, true).Must()
    id := reg.IdOf(&claim)
    slot := reg.LookupLive(id).Must()
    var blk := trusted.AgentBlock.New(claim)
    defer {
        _ = blk.Free()
    }

    var inbox := try AgentInbox.New(sys.heap, DefaultQueueLimit)
    defer inbox.Close()

    var rec := NewAgentRecordWithOptions(id, true, true, SchedulerHooks.Default())
    var loop := AgentLoop.New(&a, rec, blk.Split(), slot, &inbox)
    loop.SetOnRecordHook(some(LoopWakeOnRecord))
    sender := inbox.Sender(id, slot)

    sh := LoopWakeShared(
        sender: sender,
        id: id,
        reg: &reg,
        slot: slot,
        hooks: SchedulerHooks.Default(),
        done_seen: atomic.Atomic[u64].New(0),
        prod_ok: atomic.Atomic[u32].New(1),
    )

    var exit := ExitRecord(reason: ExitReason.Returned, held_locks: false, tasks_run: 0, microtasks_run: 0, timers_fired: 0)
    scope sc := sys.io.Scope() {
        sc.go LoopWakeProducer(sys.io, &sh)
        _ = slot.SetStartingToIdle()
        loop.rec.state = AgentState.Idle
        for {
            if loop.HandleInterrupts() == JobStatus.Term {
                break
            }
            Assert(loop.MoveInbox())
            if loop.rec.user_data == (64 * 65) / 2 {
                // release; pairs with Acquire load in LoopWakeProducer
                sh.done_seen.Store(64, atomic.Release)
            }
            if inbox.PendingCount() > 0 {
                continue
            }
            _ = slot.SetIdle()
            if inbox.PendingCount() > 0 {
                continue
            }
            _ = loop.Park(none)
            if loop.HandleInterrupts() == JobStatus.Term {
                break
            }
        }
        exit = loop.TeardownWith(none, none)
    }
    Assert(exit.reason == ExitReason.Terminated)
    Assert(loop.rec.user_data == (64 * 65) / 2)
    Assert(loop.rec.park_count >= 1)
    // acquire; pairs with Release stores in LoopWakeProducer
    Assert(sh.prod_ok.Load(atomic.Acquire) == 1)
}

// =========================================================================
// 4. A26 over inbox: 15 runtime tasks + 1 external OS thread -> 1_000_000 records
// =========================================================================

struct A26InboxShared {
    reg: &AgentRegistry
    bank: &AgentInboxBank
    target_id: AgentId
    target_slot: &AgentSlot
    heap: &Heap
    order_ok: atomic.Atomic[u32]
    push_ok: atomic.Atomic[u32]
    received: atomic.Atomic[u64]
    parks: atomic.Atomic[u64]
}

A26InboxPushLoop(sh: &A26InboxShared, pid: int) {
    var i := 0
    for i < A26InboxPerProducer {
        packed := (Trunc[u64](pid) << 32) | Trunc[u64](i)
        rec := InboxRecord.HostCallback(sh.heap, sh.target_id, NoOpHostCb, packed, 0)
        st := sh.bank.PushRecord(sh.reg, sh.target_id, rec, false)
        if st != InboxPushStatus.Ok {
            // release; pairs with Acquire load in test
            sh.push_ok.Store(0, atomic.Release)
            return
        }
        i += 1
    }
}

A26InboxTaskProducer(sh: &A26InboxShared, pid: int) {
    A26InboxPushLoop(sh, pid)
}

A26InboxForeignProducer(sh: &A26InboxShared) {
    A26InboxPushLoop(sh, A26InboxTaskProducers)
}

A26InboxConsumer(io: Io, sh: &A26InboxShared, inbox: &AgentInbox) {
    _ = io
    hooks := SchedulerHooks.Default()
    var next_seq: [16]u32 = [0; 16]
    var count: u64 = 0
    var parks: u64 = 0
    for count < A26InboxTotalMessages {
        match sh.bank.PopToReceiver(sh.reg, sh.target_id) {
            .Item(env) {
                InboxEnvelope(rec, loop_fn: _, loop_arg: _) := env
                packed := rec.host_ctx
                pid := Trunc[int](packed >> 32)
                seq := Trunc[u32](packed & 0xFFFF_FFFF)
                if pid < 0 || pid >= A26InboxProducers || next_seq[pid] != seq {
                    // release; pairs with Acquire load in test
                    sh.order_ok.Store(0, atomic.Release)
                } else {
                    next_seq[pid] = seq +% 1
                }
                b := rec.accounted_bytes
                rec.Release(sh.heap)
                sh.bank.CompleteConsumed(sh.target_id.slot, b)
                count = count +% 1
            }
            .InProgress {
                _ = hooks.yield_fn(hooks.ctx)
            }
            .Empty {
                if inbox.PendingCount() > 0 {
                    continue
                }
                _ = sh.target_slot.SetIdle()
                if inbox.PendingCount() > 0 {
                    continue
                }
                parks = parks +% 1
                _ = hooks.park_fn(hooks.ctx, sh.target_slot.ParkWaker(), none)
            }
        }
    }
    // release; pairs with Acquire load in test
    sh.received.Store(count, atomic.Release)
    // release; pairs with Acquire load in test
    sh.parks.Store(parks, atomic.Release)
}

A26InboxLocal(sh: &A26InboxShared, io: Io) {
    inbox := sh.bank.InboxAt(sh.target_id.slot) else {
        // release; marks failure
        sh.order_ok.Store(0, atomic.Release)
        return
    }
    scope sc := io.Scope() {
        sc.go A26InboxConsumer(io, sh, inbox)
        var pid := 0
        for pid < A26InboxTaskProducers {
            p := pid
            sc.go A26InboxTaskProducer(sh, p)
            pid += 1
        }
    }
}

test "L6-07 A26 over inbox: 15 tasks + 1 external foreign thread push 1_000_000 records to parked agent" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()

    var reg := try AgentRegistry.New(&a, 4, 8)
    defer reg.Close()
    var bank := try AgentInboxBank.New(sys.heap, 8)
    defer bank.Close()

    claim := reg.SpawnSlot(true, true).Must()
    target_id := reg.IdOf(&claim)
    target_slot := reg.LookupLive(target_id).Must()
    var blk := trusted.AgentBlock.New(claim)
    defer {
        _ = blk.Free()
    }
    bank.PrepareOccupant(target_id.slot, target_id.signifier, DefaultQueueLimit, 0)
    Assert(target_slot.SetStartingToIdle())

    sh := A26InboxShared(
        reg: &reg,
        bank: &bank,
        target_id: target_id,
        target_slot: target_slot,
        heap: sys.heap,
        order_ok: atomic.Atomic[u32].New(1),
        push_ok: atomic.Atomic[u32].New(1),
        received: atomic.Atomic[u64].New(0),
        parks: atomic.Atomic[u64].New(0),
    )

    Assert(native.WithForeignThread(&sh, sys.io, A26InboxForeignProducer, A26InboxLocal))
    // acquire; pairs with Release stores in producers/consumer
    Assert(sh.push_ok.Load(atomic.Acquire) == 1)
    // acquire; pairs with Release store in consumer
    Assert(sh.order_ok.Load(atomic.Acquire) == 1)
    // acquire; pairs with Release store in consumer
    Assert(sh.received.Load(atomic.Acquire) == A26InboxTotalMessages)

    _ = target_slot.TransitionToTerminating()
    target_slot.CloseUsers()
    bank.DrainOnTeardown(target_id.slot)
}

// =========================================================================
// 5. agents-a24 stress: spawn/terminate/reclaim + poisoned records + stale tickets
// =========================================================================

const A24StressSlotCount: int = 4
const A24StressSlotCountU32: u32 = 4
const A24StressGenPerSlot: u32 = 16
const A24StressWaitSeqBase: u32 = 100

struct A24SlotTracker {
    live_sig: atomic.Atomic[u64]
    live_seq: atomic.Atomic[u32]
}

struct A24StressShared {
    reg: &AgentRegistry
    bank: &AgentInboxBank
    heap: &Heap
    slots: [4]A24SlotTracker
    stop: atomic.Atomic[u32]
    total_ok: atomic.Atomic[u64]
    total_drained: atomic.Atomic[u64]
    stale_ticket_completions: atomic.Atomic[u64]
    bad_signifier_pops: atomic.Atomic[u64]
}

A24MakeId(slot: u32, sig: u64): AgentId {
    return NewAgentId(1, slot, sig)
}

A24DrainSlotOnOwner(sh: &A24StressShared, slot_idx: u32, expected_sig: u64) {
    id := A24MakeId(slot_idx, expected_sig)
    for {
        match sh.bank.PopToReceiver(sh.reg, id) {
            .Item(env) {
                InboxEnvelope(rec, loop_fn: _, loop_arg: _) := env
                if rec.host_ctx != expected_sig {
                    // acq_rel; counts any misdelivery to wrong signifier
                    _ = sh.bad_signifier_pops.FetchAdd(1, atomic.AcqRel)
                }
                b := rec.accounted_bytes
                rec.Release(sh.heap)
                sh.bank.CompleteConsumed(slot_idx, b)
                // acq_rel; balances Ok push count
                _ = sh.total_drained.FetchAdd(1, atomic.AcqRel)
            }
            .InProgress {
                atomic.Pause()
            }
            .Empty {
                break
            }
        }
    }
}

A24CloseAndCountSlot(sh: &A24StressShared, slot: &AgentSlot, slot_idx: u32, sig: u64) {
    _ = slot.TransitionToTerminating()
    // release; pairs with Acquire loads in workers/pokers/notifiers
    sh.slots[slot_idx].live_sig.Store(0, atomic.Release)
    slot.CloseUsers()
    A24DrainSlotOnOwner(sh, slot_idx, sig)
    sh.bank.DrainOnTeardown(slot_idx)
    _ = slot.MarkDead()
    _ = slot.MarkReaped()
}

A24SpawnerTask(io: Io, sh: &A24StressShared) {
    var scan_epoch: u64 = 1
    var round: u32 = 0
    for round < A24StressGenPerSlot {
        var si: u32 = 0
        for si < A24StressSlotCountU32 {
            if claim := sh.reg.SpawnSlot(true, false) {
                id := sh.reg.IdOf(&claim)
                if slot := sh.reg.LookupLive(id) {
                    var blk := trusted.AgentBlock.New(claim)
                    var rec := NewAgentRecord(id)
                    rec.Poison()
                    if !rec.IsPoisoned() {
                        // acq_rel; pairs with Acquire load in test
                        _ = sh.bad_signifier_pops.FetchAdd(1, atomic.AcqRel)
                    }
                    rec = NewAgentRecord(id)
                    if rec.IsPoisoned() {
                        // acq_rel; pairs with Acquire load in test
                        _ = sh.bad_signifier_pops.FetchAdd(1, atomic.AcqRel)
                    }

                    sh.bank.PrepareOccupant(id.slot, id.signifier, DefaultQueueLimit, 0)
                    if !slot.SetStartingToIdle() {
                        // acq_rel; pairs with Acquire load in test
                        _ = sh.bad_signifier_pops.FetchAdd(1, atomic.AcqRel)
                    }
                    wait_seq := A24StressWaitSeqBase +% (round *% 8) +% id.slot
                    slot.OpenWait(wait_seq)
                    // release; pairs with Acquire loads in workers & delayed notifiers
                    sh.slots[id.slot].live_seq.Store(wait_seq, atomic.Release)
                    // release; pairs with Acquire loads in workers & delayed notifiers
                    sh.slots[id.slot].live_sig.Store(id.signifier, atomic.Release)

                    var y := 0
                    for y < 4 {
                        A24DrainSlotOnOwner(sh, id.slot, id.signifier)
                        _ = io.Yield() else {}
                        y += 1
                    }

                    A24CloseAndCountSlot(sh, slot, id.slot, id.signifier)
                    rec.End()
                    rec.Poison()
                    _ = blk.Free()
                } else {
                    var blk := trusted.AgentBlock.New(claim)
                    _ = blk.Free()
                }
            }
            // Two-scan watchdog reclaim recycles Reaped slots back to Free with bumped generation.
            _ = sh.reg.SweepReaped(scan_epoch)
            scan_epoch = scan_epoch +% 1
            _ = sh.reg.SweepReaped(scan_epoch)
            scan_epoch = scan_epoch +% 1
            si += 1
        }
        round += 1
    }
    // release; pairs with Acquire loads in workers/pokers/notifiers/foreign thread
    sh.stop.Store(1, atomic.Release)
}

A24WatchdogPokerTask(io: Io, sh: &A24StressShared, worker_id: u64) {
    var seed := u64(0xA240_1000) +% worker_id
    var s := sync.EngineSync.New()
    for sh.stop.Load(atomic.Acquire) == 0 {
        seed = A24DelayStep(StressAgentsA24, seed)
        si := Trunc[u32](seed & 3)
        // acquire; pairs with Release store in spawner
        sig := sh.slots[si].live_sig.Load(atomic.Acquire)
        probe_sig := if (seed & 8) == 0 && sig != 0 { sig } else { MakeSignifier(1, si) }
        target := A24MakeId(si, probe_sig)
        if slot := sh.reg.Slot(target.slot) {
            _ = slot.Gate().Poke(mut s, probe_sig, InterruptYieldBit)
        }
        _ = io.Yield() else { break }
    }
}

A24DelayedNotifierTask(io: Io, sh: &A24StressShared) {
    var seed := u64(0xD31A_9001)
    for sh.stop.Load(atomic.Acquire) == 0 {
        seed = A24DelayStep(StressAgentsA24, seed)
        si := Trunc[u32](seed & 3)
        // acquire; pairs with Release stores in spawner
        old_sig := sh.slots[si].live_sig.Load(atomic.Acquire)
        // acquire; pairs with Release store in spawner
        old_seq := sh.slots[si].live_seq.Load(atomic.Acquire)
        if old_sig != 0 && old_seq != 0 {
            _ = io.Yield() else { break }
            _ = io.Yield() else { break }
            // acquire; inspect current occupant
            cur_sig := sh.slots[si].live_sig.Load(atomic.Acquire)
            if cur_sig != old_sig && cur_sig != 0 {
                if slot := sh.reg.Slot(si) {
                    if slot.CompleteWait(old_seq, WaitStatus.Ok) {
                        // acq_rel; must remain 0: stale sequence ticket from old occupant cannot complete new wait!
                        _ = sh.stale_ticket_completions.FetchAdd(1, atomic.AcqRel)
                    }
                }
            }
        } else {
            _ = io.Yield() else { break }
        }
    }
}

A24PushWorkerLoop(sh: &A24StressShared, worker_id: u64, yield_io: ?Io) {
    var seed := u64(0x5150_0000) +% worker_id
    var last_sig: [4]u64 = [0; 4]
    for sh.stop.Load(atomic.Acquire) == 0 {
        seed = A24DelayStep(StressAgentsA24, seed)
        si := Trunc[u32](seed & 3)
        // acquire; pairs with Release store in spawner
        live := sh.slots[si].live_sig.Load(atomic.Acquire)
        if live != 0 {
            last_sig[si] = live
        }
        sig := if (seed & 4) == 0 && live != 0 { live } else { last_sig[si] }
        if sig != 0 {
            target := A24MakeId(si, sig)
            rec := InboxRecord.HostCallback(sh.heap, target, NoOpHostCb, sig, 0)
            if sh.bank.PushRecord(sh.reg, target, rec, false) == InboxPushStatus.Ok {
                // acq_rel; exact Ok push total
                _ = sh.total_ok.FetchAdd(1, atomic.AcqRel)
            }
        }
        if io := yield_io {
            _ = io.Yield() else { break }
        } else {
            atomic.Pause()
        }
    }
}

A24PushTaskWorker(io: Io, sh: &A24StressShared, wid: u64) {
    A24PushWorkerLoop(sh, wid, some(io))
}

A24PushForeignWorker(sh: &A24StressShared) {
    A24PushWorkerLoop(sh, 99, none)
}

A24LocalBody(sh: &A24StressShared, io: Io) {
    scope sc := io.Scope() {
        sc.go A24SpawnerTask(io, sh)
        sc.go A24WatchdogPokerTask(io, sh, 1)
        sc.go A24WatchdogPokerTask(io, sh, 2)
        sc.go A24DelayedNotifierTask(io, sh)
        sc.go A24PushTaskWorker(io, sh, 1)
        sc.go A24PushTaskWorker(io, sh, 2)
        sc.go A24PushTaskWorker(io, sh, 3)
    }
}

EmptySlotTracker(): A24SlotTracker {
    return A24SlotTracker(
        live_sig: atomic.Atomic[u64].New(0),
        live_seq: atomic.Atomic[u32].New(0),
    )
}

test "L6-07 A24 agents-a24 stress: tight spawn/terminate/reclaim with poisoned records, delayed stale tickets, and foreign pushes" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()

    var reg := try AgentRegistry.New(&a, 1, A24StressSlotCount)
    defer reg.Close()
    var bank := try AgentInboxBank.New(sys.heap, A24StressSlotCount)
    defer bank.Close()
    bank.SetA24Stress(true)

    sh := A24StressShared(
        reg: &reg,
        bank: &bank,
        heap: sys.heap,
        slots: [
            EmptySlotTracker(),
            EmptySlotTracker(),
            EmptySlotTracker(),
            EmptySlotTracker(),
        ],
        stop: atomic.Atomic[u32].New(0),
        total_ok: atomic.Atomic[u64].New(0),
        total_drained: atomic.Atomic[u64].New(0),
        stale_ticket_completions: atomic.Atomic[u64].New(0),
        bad_signifier_pops: atomic.Atomic[u64].New(0),
    )

    Assert(native.WithForeignThread(&sh, sys.io, A24PushForeignWorker, A24LocalBody))
    Assert(bank.PoisonReads() == 0)
    // acquire; pairs with FetchAdd in A24DelayedNotifierTask
    Assert(sh.stale_ticket_completions.Load(atomic.Acquire) == 0)
    // acquire; pairs with FetchAdd in A24DrainSlotOnOwner
    Assert(sh.bad_signifier_pops.Load(atomic.Acquire) == 0)
    // acquire; pairs with FetchAdd in A24PushWorkerLoop
    ok_n := sh.total_ok.Load(atomic.Acquire)
    // acquire; pairs with FetchAdd in A24DrainSlotOnOwner
    drained_n := sh.total_drained.Load(atomic.Acquire)
    Assert(ok_n > 0 && ok_n == drained_n)
}

// =========================================================================
// 6. Adversarial review regression tests (ABA accounting, pre-prepare slot,
//    and AgentLoop on_record_fn Term exit)
// =========================================================================

struct AbaAcctShared {
    acct: AgentMemoryAccount
    stop: atomic.Atomic[u32]
    underflow_seen: atomic.Atomic[u32]
}

AbaAcctHammerWorker(io: Io, sh: &AbaAcctShared) {
    for sh.stop.Load(atomic.Acquire) == 0 {
        // Hammer stale and rolling signifiers across ResetForOccupant / ClearOnTeardown transitions.
        old_sig := MakeSignifier(1, 0)
        _ = sh.acct.TryChargeOutbound(old_sig, 200)
        sh.acct.ReleaseOutbound(old_sig, 200)
        out_now := sh.acct.OutboundBytes()
        if out_now > 500 {
            // acq_rel; detects negative underflow wraparound
            _ = sh.underflow_seen.Swap(1, atomic.AcqRel)
        }
        _ = io.Yield() else { break }
    }
}

test "L6-07 regression: AgentMemoryAccount A24 ops guard prevents ABA underflow and DrainOnTeardown clears InboundBytes" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()

    // Part A: DrainOnTeardown clears uncompleted receiver InboundBytes and ClusterInboxAccounting.TotalBytes.
    var reg := try AgentRegistry.New(&a, 1, 4)
    defer reg.Close()
    var bank := try AgentInboxBank.New(sys.heap, 4)
    defer bank.Close()

    c1 := reg.SpawnSlot(true, false).Must()
    id1 := reg.IdOf(&c1)
    var b1 := trusted.AgentBlock.New(c1)
    defer {
        _ = b1.Free()
    }
    bank.PrepareOccupant(id1.slot, id1.signifier, 1024, 500)

    c2 := reg.SpawnSlot(true, false).Must()
    id2 := reg.IdOf(&c2)
    var b2 := trusted.AgentBlock.New(c2)
    defer {
        _ = b2.Free()
    }
    bank.PrepareOccupant(id2.slot, id2.signifier, 1024, 500)

    r1 := InboxRecord.Empty(sys.heap, InboxRecordKind.Data, id1, 100)
    r2 := InboxRecord.Empty(sys.heap, InboxRecordKind.Data, id1, 120)
    Assert(bank.PushRecord(&reg, id2, r1, false) == InboxPushStatus.Ok)
    Assert(bank.PushRecord(&reg, id2, r2, false) == InboxPushStatus.Ok)

    // Move r1 (100 bytes) into receiver task queue WITHOUT CompleteConsumed before tearing down id2.
    match bank.PopToReceiver(&reg, id2) {
        .Item(env: ev) {
            InboxEnvelope(rec: popped, loop_fn: _, loop_arg: _) := ev
            Assert(popped.accounted_bytes == 100)
            popped.Release(sys.heap)
        }
        _ {
            Assert(false)
        }
    }
    Assert(bank.AccountAt(id2.slot).Must().InboundBytes() == 100)
    Assert(bank.Accounting().InTaskBytes() == 100)

    s2 := reg.LookupLive(id2).Must()
    _ = s2.TransitionToTerminating()
    s2.CloseUsers()
    bank.DrainOnTeardown(id2.slot)
    Assert(bank.AccountAt(id1.slot).Must().OutboundBytes() == 0)
    Assert(bank.AccountAt(id2.slot).Must().InboundBytes() == 0)
    Assert(bank.Accounting().InInboxBytes() == 0)
    Assert(bank.Accounting().InTaskBytes() == 0)
    Assert(bank.Accounting().TotalBytes() == 0)

    // Tear down id1 cleanly as well.
    s1 := reg.LookupLive(id1).Must()
    _ = s1.TransitionToTerminating()
    s1.CloseUsers()
    bank.DrainOnTeardown(id1.slot)

    // Part B: Concurrent ResetForOccupant / ClearOnTeardown vs stale & active TryChargeOutbound/ReleaseOutbound never wraps.
    var sh := AbaAcctShared(
        acct: AgentMemoryAccount.New(),
        stop: atomic.Atomic[u32].New(0),
        underflow_seen: atomic.Atomic[u32].New(0),
    )
    sh.acct.ResetForOccupant(MakeSignifier(1, 0), 500)
    scope sc := sys.io.Scope() {
        sc.go AbaAcctHammerWorker(sys.io, &sh)
        sc.go AbaAcctHammerWorker(sys.io, &sh)
        var g: u64 = 2
        for g < 64 {
            _ = sys.io.Yield() else {}
            sh.acct.ClearOnTeardown()
            sh.acct.ResetForOccupant(MakeSignifier(g, 0), 500)
            Assert(sh.acct.OutboundBytes() == 0)
            g += 1
        }
        // release; stops concurrent account hammers
        sh.stop.Store(1, atomic.Release)
    }
    // acquire; pairs with Swap in AbaAcctHammerWorker
    Assert(sh.underflow_seen.Load(atomic.Acquire) == 0)
    Assert(sh.acct.OutboundBytes() == 0)
    // Stale occupant signifier still rejected; current signifier allows full 500-byte limit.
    Assert(!sh.acct.TryChargeOutbound(MakeSignifier(1, 0), 50))
    Assert(sh.acct.TryChargeOutbound(MakeSignifier(63, 0), 500))
    Assert(!sh.acct.TryChargeOutbound(MakeSignifier(63, 0), 1))
    sh.acct.ReleaseOutbound(MakeSignifier(63, 0), 500)
    sh.acct.ClearOnTeardown()
}

test "L6-07 regression: PushRecord rejects pre-PrepareOccupant slot without reading poison_magic" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var reg := try AgentRegistry.New(&a, 1, 2)
    defer reg.Close()
    var bank := try AgentInboxBank.New(sys.heap, 2)
    defer bank.Close()
    bank.SetA24Stress(true)

    c1 := reg.SpawnSlot(true, false).Must()
    id1 := reg.IdOf(&c1)
    var b1 := trusted.AgentBlock.New(c1)
    bank.PrepareOccupant(id1.slot, id1.signifier, DefaultQueueLimit, 0)
    s1 := reg.LookupLive(id1).Must()
    _ = s1.TransitionToTerminating()
    s1.CloseUsers()
    bank.DrainOnTeardown(id1.slot)
    _ = b1.Free()
    _ = s1.MarkDead()
    _ = s1.MarkReaped()
    _ = reg.SweepReaped(1)
    _ = reg.SweepReaped(2)

    // Claim slot 0 for generation 2 BEFORE PrepareOccupant clears poison_magic: PushRecord must return Closed, PoisonReads == 0.
    c2 := reg.SpawnSlot(true, false).Must()
    id2 := reg.IdOf(&c2)
    var b2 := trusted.AgentBlock.New(c2)
    defer {
        _ = b2.Free()
    }
    early := InboxRecord.HostCallback(sys.heap, id2, NoOpHostCb, 1, 0)
    Assert(bank.PushRecord(&reg, id2, early, false) == InboxPushStatus.Closed)
    Assert(bank.PoisonReads() == 0)
    Assert(bank.InboxAt(id2.slot).Must().PendingCount() == 0)

    // Once PrepareOccupant finishes, pushes succeed cleanly.
    bank.PrepareOccupant(id2.slot, id2.signifier, DefaultQueueLimit, 0)
    good := InboxRecord.HostCallback(sys.heap, id2, NoOpHostCb, 2, 0)
    Assert(bank.PushRecord(&reg, id2, good, false) == InboxPushStatus.Ok)
    Assert(bank.PoisonReads() == 0)

    s2 := reg.LookupLive(id2).Must()
    _ = s2.TransitionToTerminating()
    s2.CloseUsers()
    bank.DrainOnTeardown(id2.slot)
}

OnRecordTermImmediate(loop: mut AgentLoop, rec: InboxRecord): JobStatus {
    loop.rec.user_data = loop.rec.user_data +% 1
    rec.Free(loop.inbox.heap.Alloc())
    return JobStatus.Term
}

ShouldNotRunTimerJob(loop: mut AgentLoop, arg: u64): JobStatus {
    _ = arg
    loop.rec.user_data = 999_999
    return JobStatus.Continue
}

test "L6-07 regression: AgentLoop stops immediately when on_record_fn returns JobStatus.Term" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var reg := try AgentRegistry.New(&a, 1, 2)
    defer reg.Close()
    claim := reg.SpawnSlot(true, false).Must()
    id := reg.IdOf(&claim)
    slot := reg.LookupLive(id).Must()
    var blk := trusted.AgentBlock.New(claim)
    defer {
        _ = blk.Free()
    }
    var inbox := try AgentInbox.New(sys.heap, DefaultQueueLimit)
    defer inbox.Close()

    var rec := NewAgentRecordWithOptions(id, false, true, SchedulerHooks.Default())
    var loop := AgentLoop.New(&a, rec, blk.Split(), slot, &inbox)
    loop.SetOnRecordHook(some(OnRecordTermImmediate))
    try loop.ScheduleTimer(0, ShouldNotRunTimerJob, 0)
    try loop.EnqueueTask(ShouldNotRunTimerJob, 0)

    sender := inbox.Sender(id, slot)
    msg := InboxRecord.HostCallback(sys.heap, id, NoOpHostCb, 1, 0)
    Assert(sender.PushRecord(msg) == InboxPushStatus.Ok)

    ex := loop.Run()
    Assert(ex.reason == ExitReason.Terminated)
    Assert(loop.rec.user_data == 1)
    Assert(ex.timers_fired == 0)
    Assert(ex.tasks_run == 0)
}
