// Why: AgentRegistry demand-committed blocks, WaiterTable teardown unlinking, and >64 waiter spill/notify ordering must hold under tests.
// What: TerminateIdleTarget and three tests covering AgentRegistry block commits, WaiterTable teardown cleanup with trace emission, and dynamic HeapList spill with HeapBitset teardown.
// How: spawns and terminates agents over AgentRegistry/WaiterTable/AgentTraceSink and tests 160-waiter FIFO notify and 40-bucket teardown.

import oct_heap.trusted
import std.atomic

test "L6-06 AgentRegistry block-committed allocation bounds Slot reads by committed_count (L-295, CS17)" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()

    // Reserving max 65,536 slots commits only Block 0 (32 slots), not all 65,536.
    var reg := try AgentRegistry.New(&a, 11, 65536)
    defer reg.Close()
    Assert(reg.MaxCapacity() == 65536)
    Assert(reg.CommittedBlocks() == 1)
    Assert(reg.Capacity() == 32)
    Assert(reg.Slot(31).IsSome())
    Assert(reg.Slot(32).IsNone())

    var claims := List[AgentId].New(&a)
    for _ in 0..32 {
        if c := reg.SpawnSlot(true, false) {
            id := reg.IdOf(&c)
            var blk := trusted.AgentBlock.New(c)
            _ = blk.Free()
            try claims.Push(id)
        } else {
            Assert(false)
        }
    }
    // Block 0 is now full; SpawnSlot returns none without committing Block 1.
    Assert(reg.CommittedBlocks() == 1)
    if extra := reg.SpawnSlot(true, false) {
        var b := trusted.AgentBlock.New(extra)
        _ = b.Free()
        Assert(false)
    }

    // Commit Block 1 on demand before publishing committed_count = 64.
    Assert(try reg.CommitNextBlock())
    Assert(reg.CommittedBlocks() == 2)
    Assert(reg.Capacity() == 64)
    Assert(reg.Slot(32).IsSome())
    Assert(reg.Slot(63).IsSome())
    Assert(reg.Slot(64).IsNone())

    c32 := reg.SpawnSlot(true, false).Must()
    id32 := reg.IdOf(&c32)
    var blk32 := trusted.AgentBlock.New(c32)
    Assert(id32.slot == 32)

    // Existing Block 0 slots remained valid and live throughout Block 1's commit.
    for id0 in claims.Items() {
        Assert(reg.LookupLive(id0).IsSome())
    }
    Assert(reg.LookupLive(id32).IsSome())
    _ = blk32.Free()

    // Fill Block 1 and commit Block 2 (slots 64..95).
    for _ in 33..64 {
        if c := reg.SpawnSlot(true, false) {
            var b := trusted.AgentBlock.New(c)
            _ = b.Free()
        } else {
            Assert(false)
        }
    }
    Assert(reg.CommittedBlocks() == 2)
    Assert(try reg.CommitNextBlock())
    Assert(reg.CommittedBlocks() == 3)
    Assert(reg.Capacity() == 96)

    c64 := reg.SpawnSlot(false, true).Must()
    id64 := reg.IdOf(&c64)
    var blk64 := trusted.AgentBlock.New(c64)
    defer {
        _ = blk64.Free()
    }
    Assert(id64.slot == 64)
}

TerminateIdleTarget(io: Io, slot: &AgentSlot, sender: InboxSender, ok: &atomic.Atomic[u32]) {
    for slot.ReadState() != AgentState.Idle {
        _ = io.Yield() else { return }
    }
    if sender.PokeInterrupt(InterruptTermBit) {
        // release; pairs with Acquire load after sc.Join in test
        ok.Store(1, atomic.Release)
    }
}

test "L6-06 A41 WaiterTable teardown step 4 removes dead agent entries while keeping survivors and emits agent trace" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()

    var reg := try AgentRegistry.New(&a, 9, 8)
    defer reg.Close()
    var wt := try WaiterTable.New(sys.heap, 4)
    defer wt.Close()
    var sink := AgentTraceSink.New(&a)
    defer sink.Close()
    hooks := SchedulerHooks.Default()

    // Spawn two agents: victim (terminates with WaiterTable entries) and survivor.
    c_vic := reg.SpawnSlot(true, false).Must()
    vic_id := reg.IdOf(&c_vic)
    var vic_blk := trusted.AgentBlock.New(c_vic)
    defer {
        _ = vic_blk.Free()
    }
    vic_slot := reg.Slot(vic_id.slot).Must()
    var vic_inbox := try AgentInbox.New(sys.heap, DefaultQueueLimit)
    defer vic_inbox.Close()
    vic_rec := NewAgentRecordWithOptions(vic_id, true, true, hooks)
    var vic_lp := AgentLoop.New(&a, vic_rec, vic_blk.Split(), vic_slot, &vic_inbox)

    c_sur := reg.SpawnSlot(true, false).Must()
    sur_id := reg.IdOf(&c_sur)
    var sur_blk := trusted.AgentBlock.New(c_sur)
    defer {
        _ = sur_blk.Free()
    }
    sur_slot := reg.Slot(sur_id.slot).Must()
    var sur_inbox := try AgentInbox.New(sys.heap, DefaultQueueLimit)
    defer sur_inbox.Close()
    sur_rec := NewAgentRecordWithOptions(sur_id, true, true, hooks)
    var sur_lp := AgentLoop.New(&a, sur_rec, sur_blk.Split(), sur_slot, &sur_inbox)

    // Both append waiter entries across multiple keys & blocks.
    blk1 := BlockRef(index: 5, generation: 2)
    blk2 := BlockRef(index: 8, generation: 4)
    _ = try wt.Append(WaiterEntry(key: 64, block: blk1, agent: vic_id.signifier, kind: WaiterKind.Sync, ticket: 1, entry_id: 0, enqueued_at: 0), mut *vic_lp.BucketListMut())
    _ = try wt.Append(WaiterEntry(key: 64, block: blk1, agent: sur_id.signifier, kind: WaiterKind.Async, ticket: 2, entry_id: 0, enqueued_at: 0), mut *sur_lp.BucketListMut())
    _ = try wt.Append(WaiterEntry(key: 128, block: blk2, agent: vic_id.signifier, kind: WaiterKind.Mutex, ticket: 3, entry_id: 0, enqueued_at: 0), mut *vic_lp.BucketListMut())
    Assert(wt.TotalEntries() == 3)
    Assert(wt.ContainsAgent(vic_id.signifier))
    Assert(wt.ContainsAgent(sur_id.signifier))

    // Run victim and terminate it via InboxSender.PokeInterrupt(TERM) in another task.
    vic_sender := vic_inbox.Sender(vic_id, vic_slot)
    var poke_ok := atomic.Atomic[u32].New(0)
    var exit_rec := ExitRecord(reason: ExitReason.Returned, held_locks: false, tasks_run: 0, microtasks_run: 0, timers_fired: 0)
    scope sc := sys.io.Scope() {
        sc.go TerminateIdleTarget(sys.io, vic_slot, vic_sender, &poke_ok)
        exit_rec = vic_lp.RunWith(some(&wt), some(&sink))
    }
    Assert(poke_ok.Load(atomic.Acquire) == 1)
    Assert(exit_rec.reason == ExitReason.Terminated)
    Assert(vic_slot.ReadState() == AgentState.Reaped)

    // A41: Zero entries naming the terminated agent remain in any bucket; survivor entry remains!
    Assert(!wt.ContainsAgent(vic_id.signifier))
    Assert(wt.ContainsAgent(sur_id.signifier))
    Assert(wt.TotalEntries() == 1)

    // Survivor entry can still be notified in arrival order.
    var woken := List[WaiterEntry].New(&a)
    n_woken := try wt.Notify(64, blk1, 1, mut woken)
    Assert(n_woken == 1 && woken.Len() == 1 && woken.Items()[0].agent == sur_id.signifier)
    Assert(wt.TotalEntries() == 0)

    // Clean up survivor too.
    Assert(sur_slot.SetStartingToIdle())
    Assert(sur_slot.TransitionToTerminating())
    Assert(sur_slot.MarkDead())
    Assert(sur_slot.MarkReaped())

    // Verify `agent` trace events (`spawn` and `end`) were recorded for victim.
    var evs := List[AgentTraceEntry].New(&a)
    try sink.CopyTo(mut evs)
    Assert(evs.Len() == 2)
    Assert(evs.Items()[0].slot == vic_id.slot && evs.Items()[0].kind == AgentTraceSpawn)
    Assert(evs.Items()[1].slot == vic_id.slot && evs.Items()[1].kind == AgentTraceEnd && evs.Items()[1].detail == ExitReasonCode(ExitReason.Terminated))
}

test "O08 WaiterTable dynamic HeapList spill (> 64 waiters on one address) + FIFO notify + HeapBitset teardown" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()

    var wt := try WaiterTable.New(sys.heap, 4)
    defer wt.Close()

    var list_a := AgentBucketList.New(&a)
    var list_b := AgentBucketList.New(&a)
    blk := BlockRef(index: 7, generation: 1)

    // Enqueue 160 waiters on the SAME (key, block) -> exceeds inline 64-entry cap and spills twice (64 -> +64 -> +128).
    var i: u32 = 0
    for i < 160 {
        sig := u64(1000 +% i)
        kind := if (i & 1) == 0 { WaiterKind.Sync } else { WaiterKind.Async }
        _ = try wt.Append(WaiterEntry(
            key: 64,
            block: blk,
            agent: sig,
            kind: kind,
            ticket: i +% 1,
            entry_id: 0,
            enqueued_at: u64(i),
        ), mut list_a)
        i = i +% 1
    }
    // Also enqueue 40 entries for one dead agent across 40 distinct buckets to test HeapBitset teardown path (> 16 items).
    var j: u32 = 0
    for j < 40 {
        _ = try wt.Append(WaiterEntry(
            key: u64(j) *% 8,
            block: BlockRef(index: 9, generation: 1),
            agent: 99999,
            kind: WaiterKind.Async,
            ticket: j +% 1,
            entry_id: 0,
            enqueued_at: u64(j),
        ), mut list_b)
        j = j +% 1
    }
    Assert(wt.TotalEntries() == 200)
    Assert(wt.MaxChainLen() >= 160)

    // Teardown dead agent 99999 via HeapBitset path: removes all 40 without touching the 160 in bucket(64, blk).
    removed_dead := wt.RemoveAgentEntries(99999, mut list_b)
    Assert(removed_dead == 40)
    Assert(!wt.ContainsAgent(99999))
    Assert(wt.TotalEntries() == 160)

    // Notify 30 first (<= 64 fast-path count over > 64 spilled bucket), verify strict FIFO order 1000..1029.
    var woken1 := List[WaiterEntry].New(&a)
    n1 := try wt.Notify(64, blk, 30, mut woken1)
    Assert(n1 == 30 && woken1.Len() == 30)
    for k in 0..30 {
        Assert(woken1.Items()[k].agent == Cast[u64](1000 + k))
    }
    Assert(wt.TotalEntries() == 130)

    // Notify 200 (> 64 count over > 64 spilled bucket), verify remaining 130 arrive in strict FIFO order 1030..1159.
    var woken2 := List[WaiterEntry].New(&a)
    n2 := try wt.Notify(64, blk, 200, mut woken2)
    Assert(n2 == 130 && woken2.Len() == 130)
    for k in 0..130 {
        Assert(woken2.Items()[k].agent == Cast[u64](1030 + k))
    }
    Assert(wt.TotalEntries() == 0)
}

test "AgentRegistry.NewLazy starts uncommitted and lazily commits Block 0 on first SpawnSlot" {
    // Untouched lazy registry closes cleanly with zero committed blocks.
    {
        var unused := try AgentRegistry.NewLazy(5, 65536)
        defer unused.Close()
        Assert(unused.MaxCapacity() == 65536)
        Assert(unused.CommittedBlocks() == 0)
        Assert(unused.Capacity() == 0)
        Assert(unused.Slot(0).IsNone())
        Assert(unused.Generation(0).IsNone())
        Assert(unused.LookupLive(NewAgentId(5, 0, 1)).IsNone())
        Assert(unused.SweepReaped(1) == 0)
        unused.ResetForCluster(8)
        Assert(unused.CommittedBlocks() == 0 && unused.Capacity() == 0)
    }

    // Active lazy registry stays uncommitted across ResetForCluster / reads / sweeps until first SpawnSlot.
    var reg := try AgentRegistry.NewLazy(7, 65536)
    defer reg.Close()
    reg.ResetForCluster(9)
    Assert(reg.CommittedBlocks() == 0 && reg.Capacity() == 0)
    Assert(reg.Slot(0).IsNone() && reg.SweepReaped(1) == 0)
    Assert(reg.CommittedBlocks() == 0 && reg.Capacity() == 0)

    // First SpawnSlot lazily commits Block 0 (32 slots) with the reassigned cluster_id.
    c0 := reg.SpawnSlot(true, false).Must()
    id0 := reg.IdOf(&c0)
    Assert(id0.cluster == 9 && id0.slot == 0)
    Assert(reg.CommittedBlocks() == 1 && reg.Capacity() == 32)
    Assert(reg.Slot(0).IsSome() && reg.Slot(31).IsSome() && reg.Slot(32).IsNone())
    var blk0 := trusted.AgentBlock.New(c0)
    _ = blk0.Free()

    // Remaining 31 slots in Block 0 succeed; 33rd returns none without auto-committing Block 1.
    for _ in 1..32 {
        c := reg.SpawnSlot(true, false).Must()
        var b := trusted.AgentBlock.New(c)
        _ = b.Free()
    }
    Assert(reg.CommittedBlocks() == 1)
    if extra := reg.SpawnSlot(true, false) {
        var b := trusted.AgentBlock.New(extra)
        _ = b.Free()
        Assert(false)
    }
    Assert(reg.CommittedBlocks() == 1)
}
