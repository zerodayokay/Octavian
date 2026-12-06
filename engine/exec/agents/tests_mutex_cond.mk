// Why: Atomics.Mutex, Atomics.Condition, WaiterTable bucket overflow, and teardown lock release must match spec and fairness guarantees under simulation and contention.
// What: MockRegTarget, CountedCellAccess, and 5 unit tests covering Barging vs Fifo fairness, lockIfAvailable timeout races, Condition FIFO notify, teardown mutex handoff, and bucket spill past 64 waiters.
// How: drives Mutex/Condition helpers with CountedSync over AgentRegistry and WaiterTable and checks lock words, sequence words, and zero leaked waiter entries.

import oct_base.sync
import oct_heap.cage
import oct_heap.cx
import oct_heap.halo
import oct_heap.trusted
import oct_object.exotic
import oct_object.shape
import oct_platform.vm
import std.atomic

// Unit and generic-simulation tests for `Atomics.Mutex`, `Atomics.Condition`, `WaiterTable` mutex/condition parking,
// `MutexPolicy.Barging` (with 1 ms fairness handoff) vs `MutexPolicy.Fifo`, timeout/grant race, and teardown
// mutex release (`ReleaseHeldMutexesOnTeardown`).

/// Simulated `MutexWaiterTarget` over `AgentRegistry` using generic `S: sync.Sync`.
view struct MockRegTarget {
    reg: &AgentRegistry
}

impl MutexWaiterTarget[CountedSync] for MockRegTarget {
    IsWaiterLive(mut self, s: mut CountedSync, target_sig: u64): bool {
        _ = s
        slot_idx := SignifierSlot(target_sig)
        sl := self.reg.Slot(slot_idx) else { return false }
        return sl.ReadSignifier() == target_sig && sl.ReadState() != AgentState.Terminating
    }

    CompleteWaiter(mut self, s: mut CountedSync, target_sig: u64, ticket: u32, status: WaitStatus): bool {
        slot_idx := SignifierSlot(target_sig)
        sl := self.reg.Slot(slot_idx) else { return false }
        if sl.ReadSignifier() != target_sig {
            return false
        }
        return sl.CompleteWaitWith[CountedSync](s, ticket, status)
    }

    WakeWaiter(mut self, target_sig: u64) {
        slot_idx := SignifierSlot(target_sig)
        sl := self.reg.Slot(slot_idx) else { return }
        if sl.ReadSignifier() == target_sig {
            sl.WakePark()
        }
    }
}

/// Concrete `MutexCellAccess[CountedSync]` adapter over `SimLoadLockWord`/`SimCasLockWord`/`SimStoreLockWord`.
view struct CountedCellAccess {
    words: []atomic.Atomic[u64]
}

impl MutexCellAccess[CountedSync] for CountedCellAccess {
    LoadLockWord(mut self, s: mut CountedSync, mutex_idx: u32): u64 {
        return SimLoadLockWord[CountedSync](s, self.words, mutex_idx)
    }

    CasLockWord(mut self, s: mut CountedSync, mutex_idx: u32, expected: u64, desired: u64): (ok: bool, prev: u64) {
        return SimCasLockWord[CountedSync](s, self.words, mutex_idx, expected, desired)
    }

    StoreLockWord(mut self, s: mut CountedSync, mutex_idx: u32, val: u64) {
        SimStoreLockWord[CountedSync](s, self.words, mutex_idx, val)
    }

    LoadCondSeq(mut self, s: mut CountedSync, cond_idx: u32): u64 {
        return SimLoadCondSeq[CountedSync](s, self.words, cond_idx)
    }

    StoreCondSeq(mut self, s: mut CountedSync, cond_idx: u32, seq: u64) {
        SimStoreCondSeq[CountedSync](s, self.words, cond_idx, seq)
    }
}

test "L6-12 MutexPolicy Barging vs Fifo and 1 ms fairness handoff generic over sync.Sync (L-137, L-247)" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()

    var reg := try AgentRegistry.New(&a, 1, 4)
    defer reg.Close()
    var parking := try WaiterTable.New(sys.heap, 4)
    defer parking.Close()
    c0 := reg.SpawnSlot(true, false).Must()
    c1 := reg.SpawnSlot(true, false).Must()
    c2 := reg.SpawnSlot(true, false).Must()
    id0 := reg.IdOf(&c0)
    id1 := reg.IdOf(&c1)
    id2 := reg.IdOf(&c2)
    sl0 := reg.Slot(id0.slot).Must()
    sl1 := reg.Slot(id1.slot).Must()
    sl2 := reg.Slot(id2.slot).Must()
    _ = sl0.SetStartingToIdle()
    _ = sl1.SetStartingToIdle()
    _ = sl2.SetStartingToIdle()

    var lock_arr: [4]atomic.Atomic[u64] = [
        atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0),
    ]
    var sim := CountedCellAccess(words: lock_arr[..])
    var target := MockRegTarget(reg: &reg)
    var sy := CountedSync.New()
    var sy_c := CountedSync.New()

    // 1. Slot 0 acquires mutex 1 uncontended.
    Assert(MutexSpinAcquire[CountedSync, CountedCellAccess](mut sy_c, mut sim, 1, id0.slot, MutexSpinRounds))
    Assert((sim.LoadLockWord(mut sy_c, 1) & (LockBitLocked | LockBitParked | LockBitHandoff)) == LockBitLocked)
    Assert(LockWordOwner(sim.LoadLockWord(mut sy_c, 1)) == id0.slot)

    // 2. Slot 2 enqueues BEFORE slot 1 by enqueued_at timestamp ordering (`enqueued_at` 100 vs 200).
    var list1 := AgentBucketList.New(&a)
    var list2 := AgentBucketList.New(&a)
    p1 := MutexParkPrepareWith[CountedSync, CountedCellAccess](mut sy, mut sy_c, &parking, mut sim, 1, id1.signifier, sl1, 10, 200, mut list1)
    p2 := MutexParkPrepareWith[CountedSync, CountedCellAccess](mut sy, mut sy_c, &parking, mut sim, 1, id2.signifier, sl2, 11, 100, mut list2)
    Assert(p1.kind == MutexParkPrepKind.Parked && p2.kind == MutexParkPrepKind.Parked)
    Assert((sim.LoadLockWord(mut sy_c, 1) & LockBitParked) != 0)
    Assert(parking.TotalEntries() == 2)

    // 3. Barging unlock within < 1 ms fairness bound (`now_ns = 250`): wakes earliest (`slot 2`, ticket 11) with Retry,
    // clearing LockBitLocked while keeping LockBitParked because slot 1 remains parked.
    Assert(MutexUnlockWith[CountedSync, CountedCellAccess, MockRegTarget](mut sy, mut sy_c, &parking, mut sim, mut target, 1, id0.slot, MutexPolicy.Barging, 250))
    w2 := sl2.ReadWaitWith[CountedSync](mut sy_c)
    Assert(w2.seq == 11 && w2.status == WaitStatus.Retry)
    Assert((sim.LoadLockWord(mut sy_c, 1) & LockBitLocked) == 0)
    Assert((sim.LoadLockWord(mut sy_c, 1) & LockBitParked) != 0)
    Assert(parking.TotalEntries() == 1)

    // Slot 2 acquires on fast retry, keeping LockBitParked set for slot 1.
    Assert(MutexTryFastAcquire[CountedSync, CountedCellAccess](mut sy_c, mut sim, 1, id2.slot))
    Assert((sim.LoadLockWord(mut sy_c, 1) & (LockBitLocked | LockBitParked)) == (LockBitLocked | LockBitParked))
    Assert(LockWordOwner(sim.LoadLockWord(mut sy_c, 1)) == id2.slot)

    // 4. Slot 2 unlocks after `now_ns = 200 + MutexFairnessBoundNs`: Barging triggers fairness handoff to slot 1!
    Assert(MutexUnlockWith[CountedSync, CountedCellAccess, MockRegTarget](mut sy, mut sy_c, &parking, mut sim, mut target, 1, id2.slot, MutexPolicy.Barging, 200 +% MutexFairnessBoundNs))
    w1 := sl1.ReadWaitWith[CountedSync](mut sy_c)
    Assert(w1.seq == 10 && w1.status == WaitStatus.Ok)
    lw_after := sim.LoadLockWord(mut sy_c, 1)
    Assert((lw_after & (LockBitLocked | LockBitHandoff | LockBitParked)) == (LockBitLocked | LockBitHandoff))
    Assert(LockWordOwner(lw_after) == id1.slot)
    MutexClearHandoff[CountedSync, CountedCellAccess](mut sy_c, mut sim, 1)
    Assert(sim.LoadLockWord(mut sy_c, 1) == (LockBitLocked | MakeOwnerBits(id1.slot)))
    Assert(parking.TotalEntries() == 0)

    // 5. Strict Fifo policy hands off directly even at age == 0 (`now_ns = 500`, `enqueued_at = 500`).
    var list0 := AgentBucketList.New(&a)
    p0 := MutexParkPrepareWith[CountedSync, CountedCellAccess](mut sy, mut sy_c, &parking, mut sim, 1, id0.signifier, sl0, 12, 500, mut list0)
    Assert(p0.kind == MutexParkPrepKind.Parked)
    Assert(MutexUnlockWith[CountedSync, CountedCellAccess, MockRegTarget](mut sy, mut sy_c, &parking, mut sim, mut target, 1, id1.slot, MutexPolicy.Fifo, 500))
    w0 := sl0.ReadWaitWith[CountedSync](mut sy_c)
    Assert(w0.seq == 12 && w0.status == WaitStatus.Ok)
    Assert(LockWordOwner(sim.LoadLockWord(mut sy_c, 1)) == id0.slot)
    Assert((sim.LoadLockWord(mut sy_c, 1) & LockBitHandoff) != 0)
    MutexClearHandoff[CountedSync, CountedCellAccess](mut sy_c, mut sim, 1)
    Assert(MutexUnlockWith[CountedSync, CountedCellAccess, MockRegTarget](mut sy, mut sy_c, &parking, mut sim, mut target, 1, id0.slot, MutexPolicy.Fifo, 501))
    Assert(sim.LoadLockWord(mut sy_c, 1) == 0)
    Assert(parking.TotalEntries() == 0)
    Assert(sy.ops > 0 && sy_c.ops > 0)

    _ = c0.Abandon()
    _ = c1.Abandon()
    _ = c2.Abandon()
}

test "L6-12 A14b lockIfAvailable timeout vs unlocker grant and parked-bit cleanup" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()

    var reg := try AgentRegistry.New(&a, 1, 4)
    defer reg.Close()
    var parking := try WaiterTable.New(sys.heap, 4)
    defer parking.Close()
    c0 := reg.SpawnSlot(true, false).Must()
    c1 := reg.SpawnSlot(true, false).Must()
    id0 := reg.IdOf(&c0)
    id1 := reg.IdOf(&c1)
    sl0 := reg.Slot(id0.slot).Must()
    sl1 := reg.Slot(id1.slot).Must()
    _ = sl0.SetStartingToIdle()
    _ = sl1.SetStartingToIdle()

    var lock_arr: [2]atomic.Atomic[u64] = [atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0)]
    var sim := CountedCellAccess(words: lock_arr[..])
    var target := MockRegTarget(reg: &reg)
    var sy := CountedSync.New()
    var sy_c := CountedSync.New()

    Assert(MutexTryFastAcquire[CountedSync, CountedCellAccess](mut sy_c, mut sim, 0, id0.slot))
    var list1 := AgentBucketList.New(&a)
    p1 := MutexParkPrepareWith[CountedSync, CountedCellAccess](mut sy, mut sy_c, &parking, mut sim, 0, id1.signifier, sl1, 1, 100, mut list1)
    Assert(p1.kind == MutexParkPrepKind.Parked)
    Assert((sim.LoadLockWord(mut sy_c, 0) & LockBitParked) != 0)

    // Case A: waiter times out before unlock -> entry removed, LockBitParked cleared cleanly.
    t_res := MutexParkRemoveOrCheckWith[CountedSync, CountedCellAccess](mut sy, mut sy_c, &parking, mut sim, 0, p1.wref, id1.signifier)
    Assert(t_res == MutexTimeoutKind.TimedOut)
    Assert(parking.TotalEntries() == 0)
    Assert((sim.LoadLockWord(mut sy_c, 0) & LockBitParked) == 0)

    // Case B: unlocker grants lock under Fifo right before timeout path checks bucket -> RemovedByUnlocker + Ok!
    list1.Clear()
    p2 := MutexParkPrepareWith[CountedSync, CountedCellAccess](mut sy, mut sy_c, &parking, mut sim, 0, id1.signifier, sl1, 2, 200, mut list1)
    Assert(p2.kind == MutexParkPrepKind.Parked)
    Assert(MutexUnlockWith[CountedSync, CountedCellAccess, MockRegTarget](mut sy, mut sy_c, &parking, mut sim, mut target, 0, id0.slot, MutexPolicy.Fifo, 201))
    t_race := MutexParkRemoveOrCheckWith[CountedSync, CountedCellAccess](mut sy, mut sy_c, &parking, mut sim, 0, p2.wref, id1.signifier)
    Assert(t_race == MutexTimeoutKind.RemovedByUnlocker)
    Assert(sl1.ReadWaitWith[CountedSync](mut sy_c).status == WaitStatus.Ok)
    MutexClearHandoff[CountedSync, CountedCellAccess](mut sy_c, mut sim, 0)
    Assert(MutexUnlockWith[CountedSync, CountedCellAccess, MockRegTarget](mut sy, mut sy_c, &parking, mut sim, mut target, 0, id1.slot, MutexPolicy.Fifo, 202))
    Assert(sim.LoadLockWord(mut sy_c, 0) == 0)
    Assert(parking.TotalEntries() == 0)

    _ = c0.Abandon()
    _ = c1.Abandon()
}

test "L6-12 Condition notify wakes up to count waiters in FIFO order and bumps seq" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()

    var reg := try AgentRegistry.New(&a, 1, 4)
    defer reg.Close()
    var parking := try WaiterTable.New(sys.heap, 4)
    defer parking.Close()
    c0 := reg.SpawnSlot(true, false).Must()
    c1 := reg.SpawnSlot(true, false).Must()
    c2 := reg.SpawnSlot(true, false).Must()
    id0 := reg.IdOf(&c0)
    id1 := reg.IdOf(&c1)
    id2 := reg.IdOf(&c2)
    sl0 := reg.Slot(id0.slot).Must()
    sl1 := reg.Slot(id1.slot).Must()
    sl2 := reg.Slot(id2.slot).Must()
    _ = sl0.SetStartingToIdle()
    _ = sl1.SetStartingToIdle()
    _ = sl2.SetStartingToIdle()

    var words: [2]atomic.Atomic[u64] = [atomic.Atomic[u64].New(0), atomic.Atomic[u64].New(0)]
    var sim := CountedCellAccess(words: words[..])
    var target := MockRegTarget(reg: &reg)
    var sy := CountedSync.New()
    var sy_c := CountedSync.New()

    var l0 := AgentBucketList.New(&a)
    var l1 := AgentBucketList.New(&a)
    var l2 := AgentBucketList.New(&a)
    r0 := CondWaitPrepareWith[CountedSync, CountedCellAccess](mut sy, mut sy_c, &parking, mut sim, 0, id0.signifier, sl0, 1, 10, mut l0)
    r1 := CondWaitPrepareWith[CountedSync, CountedCellAccess](mut sy, mut sy_c, &parking, mut sim, 0, id1.signifier, sl1, 2, 20, mut l1)
    r2 := CondWaitPrepareWith[CountedSync, CountedCellAccess](mut sy, mut sy_c, &parking, mut sim, 0, id2.signifier, sl2, 3, 30, mut l2)
    Assert(r0.ok && r1.ok && r2.ok && parking.TotalEntries() == 3)

    // Notify 0 bumps seq and wakes 0 waiters.
    Assert(CondNotifyWith[CountedSync, CountedCellAccess, MockRegTarget](mut sy, mut sy_c, &parking, mut sim, mut target, 0, 0) == 0)
    Assert(sim.LoadCondSeq(mut sy_c, 0) == 1 && parking.TotalEntries() == 3)

    // Notify 2 wakes FIFO waiters 0 and 1, leaving 2 Waiting.
    woken2 := CondNotifyWith[CountedSync, CountedCellAccess, MockRegTarget](mut sy, mut sy_c, &parking, mut sim, mut target, 0, 2)
    Assert(woken2 == 2 && parking.TotalEntries() == 1)
    Assert(sl0.ReadWaitWith[CountedSync](mut sy_c).status == WaitStatus.Ok)
    Assert(sl1.ReadWaitWith[CountedSync](mut sy_c).status == WaitStatus.Ok)
    Assert(sl2.ReadWaitWith[CountedSync](mut sy_c).status == WaitStatus.Waiting)
    Assert(sim.LoadCondSeq(mut sy_c, 0) == 2)

    // Notify remaining waiter 2 (count > remaining).
    woken_last := CondNotifyWith[CountedSync, CountedCellAccess, MockRegTarget](mut sy, mut sy_c, &parking, mut sim, mut target, 0, 10)
    Assert(woken_last == 1 && parking.TotalEntries() == 0)
    Assert(sl2.ReadWaitWith[CountedSync](mut sy_c).status == WaitStatus.Ok)

    _ = c0.Abandon()
    _ = c1.Abandon()
    _ = c2.Abandon()
}

test "L6-12 04 17 step 5 + AES Q16 ReleaseHeldMutexesOnTeardown hands mutex to live waiter over real Cage" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()

    var vm_tbl := vm.ReservationTable.New(&a)
    defer vm_tbl.Close()
    var c := try cage.Cage.Reserve(mut vm_tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut vm_tbl)
    var ts := try trusted.TrustedSpace.New(&a, mut vm_tbl, 1, 8 * 1024 * 1024)
    defer {
        _ = ts.Teardown(mut vm_tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &vm_tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(1024, 128)
    defer bt.Release(&pool)
    var chunks := halo.ChunkPool.New(&a, &c)
    defer chunks.Close()
    var pub_pool := try halo.PublicBlockPool.New()
    defer pub_pool.Release()
    var pub := halo.PublicBlockAllocator.NewWithPool(&a, 1, &pub_pool)
    defer pub.Close()

    var blk := try trusted.AgentBlock.NewUnpublished()
    defer {
        _ = blk.Free()
    }
    var views := blk.Split()
    acx := views.CxMut()
    acx.cage_base = c.ObjBase()
    var ss_store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ss_store.Release()
    }
    var ss := try shape.ShapeSpace.New(&pool, &ss_store, 4096, 64, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }
    msid := try ss.GetOrCreateMutexShape(0)
    mrec := ss.GetShape(msid)
    m_uncontended := try exotic.MutexCreate(mut pub, &c, &vm_tbl, &pool, mut bt, mut chunks, &*acx, msid, &mrec)
    m_contended := try exotic.MutexCreate(mut pub, &c, &vm_tbl, &pool, mut bt, mut chunks, &*acx, msid, &mrec)

    var reg := try AgentRegistry.New(&a, 1, 4)
    defer reg.Close()
    var parking := try WaiterTable.New(sys.heap, 4)
    defer parking.Close()
    var held := HeldMutexList.New(&a)
    try held.Add(m_uncontended)
    try held.Add(m_contended)
    Assert(held.Len() == 2)

    c0 := reg.SpawnSlot(true, false).Must()
    c1 := reg.SpawnSlot(true, false).Must()
    id0 := reg.IdOf(&c0)
    id1 := reg.IdOf(&c1)
    sl0 := reg.Slot(id0.slot).Must()
    sl1 := reg.Slot(id1.slot).Must()
    _ = sl0.SetStartingToIdle()
    _ = sl1.SetStartingToIdle()
    _ = sl1.SetRunning(1000)

    var eng_park := sync.EngineSync.New()
    var eng := sync.EngineSync.New()
    var cell := CageMutexAccess.New(&c)
    Assert(MutexTryFastAcquire[sync.EngineSync, CageMutexAccess](mut eng, mut cell, m_uncontended, id0.slot))
    Assert(MutexTryFastAcquire[sync.EngineSync, CageMutexAccess](mut eng, mut cell, m_contended, id0.slot))

    // Waiter slot 1 parks on m_contended while slot 0 holds both mutexes.
    var l1 := AgentBucketList.New(&a)
    prep := MutexParkPrepareWith[sync.EngineSync, CageMutexAccess](mut eng_park, mut eng, &parking, mut cell, m_contended, id1.signifier, sl1, 77, 1000, mut l1)
    Assert(prep.kind == MutexParkPrepKind.Parked)

    // Step 5 teardown of slot 0 releases held mutexes -> returns true (`held_locks`), wakes slot 1 with Ok!
    released := ReleaseHeldMutexesOnTeardown(&parking, &c, &reg, id0.slot, MutexPolicy.Fifo, 1005, held.Items())
    Assert(released)
    Assert(cell.LoadLockWord(mut eng, m_uncontended) == 0)
    Assert(LockWordOwner(cell.LoadLockWord(mut eng, m_contended)) == id1.slot)
    Assert((cell.LoadLockWord(mut eng, m_contended) & (LockBitLocked | LockBitHandoff)) == (LockBitLocked | LockBitHandoff))
    w1 := sl1.ReadWait()
    Assert(w1.seq == 77 && w1.status == WaitStatus.Ok)
    Assert(parking.TotalEntries() == 0)

    _ = sl1.SetIdle()
    _ = sl1.TransitionToTerminating()
    sl1.CloseUsers()
    _ = c1.Abandon()
    _ = sl0.TransitionToTerminating()
    sl0.CloseUsers()
    _ = c0.Abandon()
}

test "L6-12 Mutex and Condition hash collision keeps enqueued_at fairness and dual-table cleanup" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()

    var reg := try AgentRegistry.New(&a, 1, 8)
    defer reg.Close()
    var parking := try WaiterTable.New(sys.heap, 8)
    defer parking.Close()
    var waiters := try WaiterTable.New(sys.heap, 8)
    defer waiters.Close()

    c0 := reg.SpawnSlot(true, false).Must()
    defer {
        _ = c0.Abandon()
    }
    c1 := reg.SpawnSlot(true, false).Must()
    defer {
        _ = c1.Abandon()
    }
    c2 := reg.SpawnSlot(true, false).Must()
    defer {
        _ = c2.Abandon()
    }
    c3 := reg.SpawnSlot(true, false).Must()
    defer {
        _ = c3.Abandon()
    }
    id0 := reg.IdOf(&c0)
    id1 := reg.IdOf(&c1)
    id2 := reg.IdOf(&c2)
    id3 := reg.IdOf(&c3)
    sl0 := reg.Slot(id0.slot).Must()
    sl1 := reg.Slot(id1.slot).Must()
    sl2 := reg.Slot(id2.slot).Must()
    sl3 := reg.Slot(id3.slot).Must()
    _ = sl0.SetStartingToIdle()
    _ = sl1.SetStartingToIdle()
    _ = sl2.SetStartingToIdle()
    _ = sl3.SetStartingToIdle()

    // Find a Condition key that hashes into the same WaiterBucket as mutex key 1!
    m_k := u32(1)
    m_bucket := WaiterBucketHash(u64(m_k), ZeroBlockRef)
    var cond_key: u32 = 2
    for cond_key < 100000 {
        if WaiterBucketHash(u64(cond_key), ZeroBlockRef) == m_bucket {
            break
        }
        cond_key += 1
    }
    Assert(WaiterBucketHash(u64(cond_key), ZeroBlockRef) == m_bucket)

    var lock_arr: [4]atomic.Atomic[u64] = [
        atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0),
        atomic.Atomic[u64].New(0),
    ]
    var sim := CountedCellAccess(words: lock_arr[..])
    var target := MockRegTarget(reg: &reg)
    var sy := CountedSync.New()
    var sy_c := CountedSync.New()

    Assert(MutexSpinAcquire[CountedSync, CountedCellAccess](mut sy_c, mut sim, m_k, id0.slot, MutexSpinRounds))

    // Link an arbitrary Condition entry (into same bucket as m_k using cond_key) between Mutex waiters,
    // then link an older Mutex waiter (`enqueued_at = 50`) AFTER newer Mutex waiter (`enqueued_at = 200`).
    var l1 := AgentBucketList.New(&a)
    var l2 := AgentBucketList.New(&a)
    var l3 := AgentBucketList.New(&a)
    p2 := MutexParkPrepareWith[CountedSync, CountedCellAccess](mut sy, mut sy_c, &parking, mut sim, m_k, id2.signifier, sl2, 22, 200, mut l2)
    Assert(p2.kind == MutexParkPrepKind.Parked)
    _ = try parking.AppendWith[CountedSync](mut sy, WaiterEntry(
        key: u64(cond_key),
        block: ZeroBlockRef,
        agent: id3.signifier,
        kind: WaiterKind.Condition,
        ticket: 33,
        entry_id: 0,
        enqueued_at: 150,
    ), mut l3)
    p1 := MutexParkPrepareWith[CountedSync, CountedCellAccess](mut sy, mut sy_c, &parking, mut sim, m_k, id1.signifier, sl1, 11, 50, mut l1)
    Assert(p1.kind == MutexParkPrepKind.Parked)

    // Fifo unlock MUST hand off to slot 1 (`enqueued_at = 50`) despite intervening Condition entry and slot 2 arriving first!
    Assert(MutexUnlockWith[CountedSync, CountedCellAccess, MockRegTarget](mut sy, mut sy_c, &parking, mut sim, mut target, m_k, id0.slot, MutexPolicy.Fifo, 300))
    w1 := sl1.ReadWaitWith[CountedSync](mut sy_c)
    Assert(w1.seq == 11 && w1.status == WaitStatus.Ok)
    MutexClearHandoff[CountedSync, CountedCellAccess](mut sy_c, mut sim, m_k)
    Assert(MutexUnlockWith[CountedSync, CountedCellAccess, MockRegTarget](mut sy, mut sy_c, &parking, mut sim, mut target, m_k, id1.slot, MutexPolicy.Fifo, 301))
    w2 := sl2.ReadWaitWith[CountedSync](mut sy_c)
    Assert(w2.seq == 22 && w2.status == WaitStatus.Ok)
    MutexClearHandoff[CountedSync, CountedCellAccess](mut sy_c, mut sim, m_k)
    Assert(MutexUnlockWith[CountedSync, CountedCellAccess, MockRegTarget](mut sy, mut sy_c, &parking, mut sim, mut target, m_k, id2.slot, MutexPolicy.Fifo, 302))
    Assert(sim.LoadLockWord(mut sy_c, m_k) == 0)
    // Condition waiter in same bucket was preserved undisturbed!
    Assert(parking.TotalEntries() == 1)

    // Verify dual-table teardown helper preserves shared AgentBucketList across WaiterTable then ParkingTable (`loop.mk` step 4).
    var shared_list := AgentBucketList.New(&a)
    _ = try waiters.Append(WaiterEntry(key: 7, block: ZeroBlockRef, agent: id3.signifier, kind: WaiterKind.Sync, ticket: 40, entry_id: 0, enqueued_at: 0), mut shared_list)
    _ = try parking.Append(WaiterEntry(key: 7, block: ZeroBlockRef, agent: id3.signifier, kind: WaiterKind.Mutex, ticket: 41, entry_id: 0, enqueued_at: 0), mut shared_list)
    try shared_list.RecordRef(l3.Items()[0])
    Assert(waiters.TotalEntries() == 1 && parking.TotalEntries() == 2)
    Assert(waiters.RemoveAgentEntriesNoClear(id3.signifier, &shared_list) == 1)
    Assert(parking.RemoveAgentEntries(id3.signifier, mut shared_list) == 2)
    Assert(waiters.TotalEntries() == 0 && parking.TotalEntries() == 0)

    // Verify overflow past inline BucketCap (`64`) spills cleanly into dynamic `HeapList`
    // and wakes/unlinks back to 0 cleanly on unlock and teardown.
    var cap_lists := List[AgentBucketList].New(&a)
    var k: int = 0
    for k < BucketCap {
        var kl := AgentBucketList.New(&a)
        _ = try parking.Append(WaiterEntry(key: u64(cond_key), block: ZeroBlockRef, agent: id0.signifier, kind: WaiterKind.Condition, ticket: 1, entry_id: 0, enqueued_at: 0), mut kl)
        try cap_lists.Push(kl)
        k += 1
    }
    Assert(MutexSpinAcquire[CountedSync, CountedCellAccess](mut sy_c, mut sim, m_k, id0.slot, MutexSpinRounds))
    var l_full := AgentBucketList.New(&a)
    p_full := MutexParkPrepareWith[CountedSync, CountedCellAccess](mut sy, mut sy_c, &parking, mut sim, m_k, id1.signifier, sl1, 99, 400, mut l_full)
    Assert(p_full.kind == MutexParkPrepKind.Parked)
    Assert((sim.LoadLockWord(mut sy_c, m_k) & LockBitParked) != 0)
    Assert(parking.TotalEntries() == BucketCap + 1)
    Assert(MutexUnlockWith[CountedSync, CountedCellAccess, MockRegTarget](mut sy, mut sy_c, &parking, mut sim, mut target, m_k, id0.slot, MutexPolicy.Barging, 401))
    Assert(sim.LoadLockWord(mut sy_c, m_k) == 0)
    Assert(parking.TotalEntries() == BucketCap)
    for k2 in 0..cap_lists.Len() {
        _ = parking.RemoveAgentEntries(id0.signifier, mut cap_lists.ItemsMut()[k2])
    }
    Assert(parking.TotalEntries() == 0)
}
