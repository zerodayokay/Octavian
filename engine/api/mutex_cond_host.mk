// Why: Atomics.Mutex, Atomics.Condition, and UnlockToken need cluster-wide parking, timed waits, and teardown lock release.
// What: host natives and service helpers for Atomics.Mutex, Atomics.Condition, and UnlockToken.
// How: runs uncontended acquire/release inline on shared cage words and falls back to ParkingTable + SvcPipe with GC servicing while blocked.

import oct_base.sync
import oct_exec.agents
import oct_exec.builtins.atomics
import oct_exec.runtime
import oct_heap.cx
import oct_heap.trusted
import oct_heap.word
import oct_object.exotic
import oct_object.value
import oct_platform.native
import std.atomic
import stdrt = std.runtime

const McHArg0: u64 = 0
const McHArg1: u64 = 1
const McHArg2: u64 = 2
const McHCells: u64 = 3

struct MutexSvcReply {
    ok: bool
    term: bool
    status: u32
    u0: u64
    u1: u64
    u2: u64
    flag: bool
}

FailMutexSvcReply(term: bool): MutexSvcReply {
    return MutexSvcReply(ok: false, term: term, status: runtime.SvcStatusClosed, u0: 0, u1: 0, u2: 0, flag: false)
}

/// Sends a synchronous mutex/condition `SvcPacket` request over `env.jobs.ServicePipe`, servicing `GC` and `TERM`
/// without touching `slot.ParkWaker` (`pipe.rep_seq` isolates reply wakeups from parking wakeups).
SvcPipeHasPipe(env: &runtime.Env): bool {
    _ = env.jobs.ServicePipe() else { return false }
    return true
}

SvcPipeIsClosedWhenPresent(env: &runtime.Env): bool {
    pipe := env.jobs.ServicePipe() else { return false }
    // acquire; pairs with release closed store in SvcPipe.RequestClose
    return pipe.closed.Load(atomic.Acquire) != 0
}

SvcPipeParkWaker(env: &runtime.Env): ?&stdrt.Waker from env {
    pipe := env.jobs.ServicePipe() else { return none }
    return pipe.ParkWaker()
}

MutexSvcAllowsOnTerm(op: u32): bool {
    return op != cx.AtomicsSvcOpMutexParkPrepare && op != cx.AtomicsSvcOpCondPrepare && op != cx.AtomicsSvcOpCondNotify
}

MutexSvcTransact(
    env: mut runtime.Env,
    op: u32,
    u0: u64,
    u1: u64,
    u2: u64,
    flag: bool,
): MutexSvcReply {
    allow_on_term := MutexSvcAllowsOnTerm(op)
    var seq: u32 = 0
    if pipe := env.jobs.ServicePipe() {
        // acquire; pairs with release closed store in SvcPipe.RequestClose
        if pipe.closed.Load(atomic.Acquire) != 0 {
            MarkBlockingTerminated(env)
            return FailMutexSvcReply(true)
        }
        var pkt := runtime.SvcPacket.Empty(pipe.HeapPtr(), op)
        pkt.u0 = u0
        pkt.u1 = u1
        pkt.u2 = u2
        pkt.flag = flag
        // acquire; pairs with release FetchAdd on rep_seq in SvcPipe.PushRep
        seq = pipe.rep_seq.Load(atomic.Acquire)
        if !pipe.PushReq(pkt) {
            return FailMutexSvcReply(false)
        }
    } else {
        return FailMutexSvcReply(false)
    }
    for {
        if pipe := env.jobs.ServicePipe() {
            match pipe.rep_q.Pop() {
                .Item(val: rep) {
                    res := MutexSvcReply(
                        ok: true,
                        term: false,
                        status: rep.status,
                        u0: rep.u0,
                        u1: rep.u1,
                        u2: rep.u2,
                        flag: rep.flag,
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
            // acquire; pairs with release closed store in SvcPipe.RequestClose
            if pipe.closed.Load(atomic.Acquire) != 0 {
                MarkBlockingTerminated(env)
                return FailMutexSvcReply(true)
            }
            if !allow_on_term && (env.pk.Has(agents.InterruptTermBit) || runtime.TermPending(&*env)) {
                MarkBlockingTerminated(env)
                return FailMutexSvcReply(true)
            }
        } else {
            return FailMutexSvcReply(false)
        }
        if !allow_on_term && (env.pk.Has(agents.InterruptGcBit) || env.cycle.Due(&*env.s.old, env.s.agent_cx.stress)) {
            if !ServiceGcWhileBlocked(env) {
                return FailMutexSvcReply(true)
            }
            continue
        }
        if pipe := env.jobs.ServicePipe() {
            // acquire; pairs with release FetchAdd on rep_seq in SvcPipe.PushRep
            seq = pipe.rep_seq.Load(atomic.Acquire)
            match pipe.rep_q.Pop() {
                .Item(val: rep2) {
                    res2 := MutexSvcReply(
                        ok: true,
                        term: false,
                        status: rep2.status,
                        u0: rep2.u0,
                        u1: rep2.u1,
                        u2: rep2.u2,
                        flag: rep2.flag,
                    )
                    rep2.Free()
                    return res2
                }
                .InProgress {
                    atomic.Pause()
                    continue
                }
                .Empty {}
            }
            if !agents.WaitAtomicEq(&pipe.rep_seq, seq) {
                // acquire; pairs with release closed store in SvcPipe.RequestClose
                if pipe.closed.Load(atomic.Acquire) != 0 {
                    MarkBlockingTerminated(env)
                    return FailMutexSvcReply(true)
                }
                if !allow_on_term && (env.pk.Has(agents.InterruptTermBit) || runtime.TermPending(&*env)) {
                    MarkBlockingTerminated(env)
                    return FailMutexSvcReply(true)
                }
                return FailMutexSvcReply(false)
            }
        } else {
            return FailMutexSvcReply(false)
        }
    }
}

enum ParkInterruptOutcome {
    Continue
    SoftExc
    Term
}

/// Services `TERM`, `GC`, `MEMORY`, `SOFT`, and `YIELD` interrupts during a synchronous mutex/condition park
/// (15.3 step 4), preserving unhandled bits (`HOST`, `DEBUG`, `SAMPLE`, `STEP`).
PollInterruptsWhileParked(env: mut runtime.Env): ParkInterruptOutcome {
    if SvcPipeIsClosedWhenPresent(&*env) || env.pk.Has(agents.InterruptTermBit) || runtime.TermPending(&*env) {
        MarkBlockingTerminated(env)
        return ParkInterruptOutcome.Term
    }
    has_work := env.pk.Has(agents.InterruptGcBit | agents.InterruptYieldBit | agents.InterruptMemoryBit | agents.InterruptSoftBit) ||
        env.cycle.Due(&*env.s.old, env.s.agent_cx.stress)
    if !has_work {
        return ParkInterruptOutcome.Continue
    }
    var soft_fire := false
    var gc_due := false
    if env.pk.Has(agents.InterruptGcBit | agents.InterruptYieldBit | agents.InterruptMemoryBit | agents.InterruptSoftBit) {
        if ag := trusted.LendAgent(mut *env.s.agent_cx, env.pk) {
            var ag_v := ag
            var sy := sync.EngineSync.New()
            d := agents.Dispose(ag_v.Take(mut sy), agents.PollSite.Job, false)
            if d.term || ag_v.Tail().Terminated() {
                ag_v.TailMut().MarkTerminated()
                return ParkInterruptOutcome.Term
            }
            if (d.act & agents.InterruptGcBit) != 0 || (d.act & agents.InterruptMemoryBit) != 0 {
                gc_due = true
            }
            if (d.act & agents.InterruptMemoryBit) != 0 {
                env.cycle.RequestPressure()
            }
            if (d.act & agents.InterruptSoftBit) != 0 && !env.realm.AtomicsHooks().soft_exc_thrown {
                env.realm.AtomicsHooksMut().soft_exc_thrown = true
                soft_fire = true
            }
            if (d.act & agents.InterruptYieldBit) != 0 {
                hooks := agents.SchedulerHooks.Default()
                hooks.yield_fn(hooks.ctx)
            }
            preserve := (d.act & ~(agents.InterruptGcBit | agents.InterruptYieldBit | agents.InterruptMemoryBit | agents.InterruptSoftBit)) | d.deferred
            if preserve != 0 {
                _ = ag_v.Defer(mut sy, preserve)
            }
        }
    }
    if gc_due {
        env.s.agent_cx.collect_due = 1
    }
    if env.s.agent_cx.collect_due != 0 || env.cycle.Due(&*env.s.old, env.s.agent_cx.stress) {
        runtime.Safepoint(mut *env)
    }
    if env.pk.Has(agents.InterruptTermBit) || runtime.TermPending(&*env) {
        MarkBlockingTerminated(env)
        return ParkInterruptOutcome.Term
    }
    if soft_fire {
        return ParkInterruptOutcome.SoftExc
    }
    return ParkInterruptOutcome.Continue
}

/// Checks `slot.ReadWait` without calling `pipe.PushRep` (writing result via 64-bit seq-cst `ack_idx` in `Cage`),
/// so `slot.ParkWaker` is never spuriously woken on a park re-check.
CheckParkedWaitSlot(
    env: mut runtime.Env,
    ack_idx: u32,
    ticket: u32,
): (term: bool, done: bool, status: agents.WaitStatus) {
    pipe := env.jobs.ServicePipe() else {
        return (term: false, done: true, status: agents.WaitStatus.Retry)
    }
    _ = env.s.c.StoreAlignedWordSeqCst(ack_idx, exotic.ConditionCellSize, exotic.OffConditionSeq, 0)
    var pkt := runtime.SvcPacket.Empty(pipe.HeapPtr(), cx.AtomicsSvcOpMutexParkCheck)
    pkt.u0 = u64(ack_idx)
    pkt.u1 = u64(ticket)
    if !pipe.PushReq(pkt) {
        return (term: false, done: true, status: agents.WaitStatus.Retry)
    }
    var spins := 0
    hooks := agents.SchedulerHooks.Default()
    for {
        rd := env.s.c.LoadAlignedWordSeqCst(ack_idx, exotic.ConditionCellSize, exotic.OffConditionSeq)
        if rd.ok && (rd.val & (u64(1) << 63)) != 0 {
            w := rd.val
            seq := Trunc[u32](w & 0xFFFF_FFFF)
            st_u8 := Trunc[u8]((w >> 32) & 0xFF)
            st := if st_u8 == 2 {
                agents.WaitStatus.Ok
            } else if st_u8 == 3 {
                agents.WaitStatus.Retry
            } else if st_u8 == 1 {
                agents.WaitStatus.Waiting
            } else {
                agents.WaitStatus.None
            }
            if seq == ticket && st != agents.WaitStatus.Waiting {
                return (term: false, done: true, status: st)
            }
            return (term: false, done: false, status: agents.WaitStatus.Waiting)
        }
        // acquire; pairs with release closed store in SvcPipe.RequestClose
        // acquire; pairs with release closed store in SvcPipe.RequestClose
        if pipe.closed.Load(atomic.Acquire) != 0 || env.pk.Has(agents.InterruptTermBit) || runtime.TermPending(&*env) {
            MarkBlockingTerminated(env)
            return (term: true, done: true, status: agents.WaitStatus.None)
        }
        if spins < 128 {
            spins += 1
            atomic.Pause()
        } else {
            hooks.yield_fn(hooks.ctx)
        }
    }
}

ClearMutexHandoffDirect(env: mut runtime.Env, mutex_idx: u32) {
    var s := sync.EngineSync.New()
    var cell := agents.CageMutexAccess.New(env.s.c)
    agents.MutexClearHandoff(mut s, mut cell, mutex_idx)
}

RecordHeldMutex(env: mut runtime.Env, mutex_idx: u32, preferred_seq: u32): u32 {
    seq := if preferred_seq != 0 { preferred_seq } else { env.realm.AtomicsHooksMut().NextTokenSeq() }
    if env.realm.AtomicsHooksMut().PushHeldMutexWithSeq(mutex_idx, seq) {
        return seq
    }
    rep := MutexSvcTransact(env, cx.AtomicsSvcOpMutexRecordHeld, u64(mutex_idx), u64(seq), 0, false)
    if rep.ok {
        env.realm.AtomicsHooksMut().held_overflow_count = env.realm.AtomicsHooks().held_overflow_count +% 1
    }
    return seq
}

UnrecordHeldMutex(env: mut runtime.Env, mutex_idx: u32, token_seq: u32) {
    if env.realm.AtomicsHooksMut().RemoveHeldMutexWithSeq(mutex_idx, token_seq) {
        return
    }
    if env.realm.AtomicsHooks().held_overflow_count > 0 {
        rep := MutexSvcTransact(env, cx.AtomicsSvcOpMutexUnrecordHeld, u64(mutex_idx), u64(token_seq), 0, false)
        if rep.ok && rep.flag && env.realm.AtomicsHooks().held_overflow_count > 0 {
            env.realm.AtomicsHooksMut().held_overflow_count = env.realm.AtomicsHooks().held_overflow_count -% 1
        }
    }
}

IsHeldMutexSeqValidHost(env: mut runtime.Env, mutex_idx: u32, token_seq: u32): bool {
    if token_seq == 0 {
        return true
    }
    if env.realm.AtomicsHooks().HasHeldMutexSeq(mutex_idx, token_seq) {
        return true
    }
    if env.realm.AtomicsHooks().held_overflow_count == 0 {
        return false
    }
    rep := MutexSvcTransact(env, cx.AtomicsSvcOpMutexHasHeldSeq, u64(mutex_idx), u64(token_seq), 0, false)
    return rep.ok && rep.flag
}

CopyDrainPacket(rep: &runtime.SvcPacket, out: mut List[u32], out_park_list: mut agents.AgentBucketList) {
    items := rep.bytes.Items()
    var off := 0
    for off + 4 <= items.Len() {
        m0 := u32(items[off])
        m1 := u32(items[off + 1]) << 8
        m2 := u32(items[off + 2]) << 16
        m3 := u32(items[off + 3]) << 24
        midx := m0 | m1 | m2 | m3
        if midx != 0 {
            out.Push(midx) else {}
        }
        off += 4
    }
    refs := rep.refs.Items()
    blocks := rep.blocks.Items()
    p_len := if refs.Len() < blocks.Len() { refs.Len() } else { blocks.Len() }
    for pi in 0..p_len {
        out_park_list.RecordRef(agents.AgentWaiterRef(bucket: Trunc[u32](refs[pi]), entry_id: blocks[pi])) else { break }
    }
}

/// Drains every held `Atomics.Mutex` index owned by this agent (inline fast-path list + supervisor overflow list)
/// and any remaining `ParkingTable` bucket refs prior to `svc_pipe.RequestClose()` for teardown.
DrainHeldMutexesForTeardown(env: mut runtime.Env, out: mut List[u32], out_park_list: mut agents.AgentBucketList) {
    n := env.realm.AtomicsHooks().HeldMutexCount()
    for i in 0..n {
        midx := env.realm.AtomicsHooks().HeldMutexAt(i)
        if midx != 0 {
            out.Push(midx) else {}
        }
    }
    env.realm.AtomicsHooksMut().ClearHeldMutexes()

    pipe := env.jobs.ServicePipe() else { return }
    // acquire; pairs with release closed store in SvcPipe.RequestClose
    if pipe.closed.Load(atomic.Acquire) != 0 {
        return
    }
    var pkt := runtime.SvcPacket.Empty(pipe.HeapPtr(), cx.AtomicsSvcOpMutexDrainHeld)
    // acquire; pairs with release FetchAdd on rep_seq in SvcPipe.PushRep
    var seq := pipe.rep_seq.Load(atomic.Acquire)
    if !pipe.PushReq(pkt) {
        return
    }
    hooks := agents.SchedulerHooks.Default()
    for {
        match pipe.rep_q.Pop() {
            .Item(val: rep) {
                CopyDrainPacket(&rep, out, out_park_list)
                rep.Free()
                return
            }
            .InProgress {
                atomic.Pause()
                continue
            }
            .Empty {}
        }
        // acquire; pairs with release closed store in SvcPipe.RequestClose
        if pipe.closed.Load(atomic.Acquire) != 0 {
            return
        }
        // acquire; pairs with release FetchAdd on rep_seq in SvcPipe.PushRep
        seq = pipe.rep_seq.Load(atomic.Acquire)
        match pipe.rep_q.Pop() {
            .Item(val: rep2) {
                CopyDrainPacket(&rep2, out, out_park_list)
                rep2.Free()
                return
            }
            .InProgress {
                atomic.Pause()
                continue
            }
            .Empty {}
        }
        if !agents.WaitAtomicEq(&pipe.rep_seq, seq) {
            hooks.yield_fn(hooks.ctx)
            // acquire; pairs with release closed store in SvcPipe.RequestClose
            if pipe.closed.Load(atomic.Acquire) != 0 {
                return
            }
        }
    }
}

enum HostLockOutcome {
    Acquired
    TimedOut
    Term
    SoftErr
    RangeErr
    TypeErr
}

DeadlineFromTimeoutNs(timeout_ns: f64): ?u64 {
    if timeout_ns <= 0.0 {
        return some(native.MonotonicNowNs())
    }
    dur_u64 := if timeout_ns >= 1.8e19 { 0x7FFF_FFFF_FFFF_FFFF } else { Cast[u64](timeout_ns) }
    now := native.MonotonicNowNs()
    max_u64: u64 = 0xFFFF_FFFF_FFFF_FFFF
    dl := if dur_u64 > (max_u64 -% now) { max_u64 } else { now +% dur_u64 }
    return some(dl)
}

/// Core cluster-aware `Mutex.lock` / `Mutex.lockIfAvailable` mechanism.
HostLockMutexCoreWithSeq(
    env: mut runtime.Env,
    mutex_idx: u32,
    has_timeout: bool,
    timeout_ns: f64,
    preferred_seq: u32,
): (outcome: HostLockOutcome, token_seq: u32) {
    if !has_timeout && env.realm.AtomicsHooks().mutex_lock.IsSome() {
        st := env.realm.AtomicsHooks().InvokeMutexLock(mutex_idx)
        return if st == cx.AtomicsOk {
            (outcome: HostLockOutcome.Acquired, token_seq: 0)
        } else if st == cx.AtomicsTerm {
            (outcome: HostLockOutcome.Term, token_seq: 0)
        } else if st == cx.AtomicsSoftRangeError {
            (outcome: HostLockOutcome.SoftErr, token_seq: 0)
        } else if st == cx.AtomicsRangeError {
            (outcome: HostLockOutcome.RangeErr, token_seq: 0)
        } else {
            (outcome: HostLockOutcome.TypeErr, token_seq: 0)
        }
    }
    if has_timeout && env.realm.AtomicsHooks().mutex_try_lock.IsSome() {
        st := env.realm.AtomicsHooks().InvokeMutexTryLock(mutex_idx, true, timeout_ns)
        return if st == cx.AtomicsOk {
            (outcome: HostLockOutcome.Acquired, token_seq: 0)
        } else if st == cx.AtomicsTimedOut || st == cx.AtomicsNotEqual {
            (outcome: HostLockOutcome.TimedOut, token_seq: 0)
        } else if st == cx.AtomicsTerm {
            (outcome: HostLockOutcome.Term, token_seq: 0)
        } else if st == cx.AtomicsSoftRangeError {
            (outcome: HostLockOutcome.SoftErr, token_seq: 0)
        } else if st == cx.AtomicsRangeError {
            (outcome: HostLockOutcome.RangeErr, token_seq: 0)
        } else {
            (outcome: HostLockOutcome.TypeErr, token_seq: 0)
        }
    }

    my_slot := env.jobs.SelfId().slot
    var s := sync.EngineSync.New()
    var cell := agents.CageMutexAccess.New(env.s.c)
    if agents.MutexSpinAcquire(mut s, mut cell, mutex_idx, my_slot, agents.MutexSpinRounds) {
        seq := RecordHeldMutex(env, mutex_idx, preferred_seq)
        return (outcome: HostLockOutcome.Acquired, token_seq: seq)
    }
    if has_timeout && timeout_ns <= 0.0 {
        return (outcome: HostLockOutcome.TimedOut, token_seq: 0)
    }
    if !SvcPipeHasPipe(&*env) {
        if has_timeout {
            // Single-agent `Cluster.Enter` fallback with timeout.
            dl := DeadlineFromTimeoutNs(timeout_ns)
            hooks := agents.SchedulerHooks.Default()
            for {
                if atomics.FastAcquireMutexDirect(env, mutex_idx, my_slot) {
                    seq := RecordHeldMutex(env, mutex_idx, preferred_seq)
                    return (outcome: HostLockOutcome.Acquired, token_seq: seq)
                }
                if d := dl {
                    if native.MonotonicNowNs() >= d {
                        return (outcome: HostLockOutcome.TimedOut, token_seq: 0)
                    }
                }
                match PollInterruptsWhileParked(env) {
                    ParkInterruptOutcome.Term { return (outcome: HostLockOutcome.Term, token_seq: 0) }
                    ParkInterruptOutcome.SoftExc { return (outcome: HostLockOutcome.SoftErr, token_seq: 0) }
                    ParkInterruptOutcome.Continue {}
                }
                hooks.yield_fn(hooks.ctx)
            }
        }
        return (outcome: HostLockOutcome.TypeErr, token_seq: 0)
    }

    ack_idx := atomics.GetOrCreateParkAckCell(env)
    if ack_idx == 0 {
        return (outcome: HostLockOutcome.RangeErr, token_seq: 0)
    }
    enqueued_at := native.MonotonicNowNs()
    deadline_ns := if has_timeout { DeadlineFromTimeoutNs(timeout_ns) } else { none }
    hooks := agents.SchedulerHooks.Default()

    for {
        if agents.MutexSpinAcquire(mut s, mut cell, mutex_idx, my_slot, agents.MutexSpinRounds) {
            seq := RecordHeldMutex(env, mutex_idx, preferred_seq)
            return (outcome: HostLockOutcome.Acquired, token_seq: seq)
        }
        if dl := deadline_ns {
            if native.MonotonicNowNs() >= dl {
                return (outcome: HostLockOutcome.TimedOut, token_seq: 0)
            }
        }
        match PollInterruptsWhileParked(env) {
            ParkInterruptOutcome.Term { return (outcome: HostLockOutcome.Term, token_seq: 0) }
            ParkInterruptOutcome.SoftExc { return (outcome: HostLockOutcome.SoftErr, token_seq: 0) }
            ParkInterruptOutcome.Continue {}
        }

        prep := MutexSvcTransact(env, cx.AtomicsSvcOpMutexParkPrepare, u64(mutex_idx), enqueued_at, 0, false)
        if prep.term {
            return (outcome: HostLockOutcome.Term, token_seq: 0)
        }
        if !prep.ok {
            return (outcome: HostLockOutcome.RangeErr, token_seq: 0)
        }
        // u0 = MutexParkPrepKind (0=Parked, 1=RetryFast, 2=Full); u1 = bucket; u2 = entry_id; status = ticket.
        if prep.u0 == 1 {
            continue
        }
        if prep.u0 == 2 {
            return (outcome: HostLockOutcome.RangeErr, token_seq: 0)
        }
        bucket := prep.u1
        entry_id := prep.u2
        ticket := prep.status

        for {
            match PollInterruptsWhileParked(env) {
                ParkInterruptOutcome.Term {
                    _ = MutexSvcTransact(env, cx.AtomicsSvcOpMutexParkCancel, u64(mutex_idx), bucket, entry_id, false)
                    return (outcome: HostLockOutcome.Term, token_seq: 0)
                }
                ParkInterruptOutcome.SoftExc {
                    _ = MutexSvcTransact(env, cx.AtomicsSvcOpMutexParkCancel, u64(mutex_idx), bucket, entry_id, false)
                    return (outcome: HostLockOutcome.SoftErr, token_seq: 0)
                }
                ParkInterruptOutcome.Continue {}
            }
            if dl := deadline_ns {
                if native.MonotonicNowNs() >= dl {
                    tr := MutexSvcTransact(env, cx.AtomicsSvcOpMutexParkTimeout, u64(mutex_idx), bucket, entry_id, false)
                    if tr.term {
                        return (outcome: HostLockOutcome.Term, token_seq: 0)
                    }
                    // flag == false => removed cleanly (TimedOut); flag == true => RemovedByUnlocker, u0 = WaitStatus.
                    if !tr.flag {
                        return (outcome: HostLockOutcome.TimedOut, token_seq: 0)
                    }
                    if tr.u0 == 2 {
                        ClearMutexHandoffDirect(env, mutex_idx)
                        seq := RecordHeldMutex(env, mutex_idx, preferred_seq)
                        return (outcome: HostLockOutcome.Acquired, token_seq: seq)
                    }
                    if atomics.FastAcquireMutexDirect(env, mutex_idx, my_slot) {
                        seq := RecordHeldMutex(env, mutex_idx, preferred_seq)
                        return (outcome: HostLockOutcome.Acquired, token_seq: seq)
                    }
                    return (outcome: HostLockOutcome.TimedOut, token_seq: 0)
                }
            }
            pw := SvcPipeParkWaker(&*env) else {
                chk := CheckParkedWaitSlot(env, ack_idx, ticket)
                if chk.term {
                    _ = MutexSvcTransact(env, cx.AtomicsSvcOpMutexParkCancel, u64(mutex_idx), bucket, entry_id, false)
                    return (outcome: HostLockOutcome.Term, token_seq: 0)
                }
                if chk.done {
                    if chk.status == agents.WaitStatus.Ok {
                        ClearMutexHandoffDirect(env, mutex_idx)
                        seq := RecordHeldMutex(env, mutex_idx, preferred_seq)
                        return (outcome: HostLockOutcome.Acquired, token_seq: seq)
                    }
                    break
                }
                hooks.yield_fn(hooks.ctx)
                continue
            }
            pres := hooks.park_fn(hooks.ctx, pw, deadline_ns)
            if pres == agents.ParkResult.TimedOut {
                tr := MutexSvcTransact(env, cx.AtomicsSvcOpMutexParkTimeout, u64(mutex_idx), bucket, entry_id, false)
                if tr.term {
                    return (outcome: HostLockOutcome.Term, token_seq: 0)
                }
                if !tr.flag {
                    return (outcome: HostLockOutcome.TimedOut, token_seq: 0)
                }
                if tr.u0 == 2 {
                    ClearMutexHandoffDirect(env, mutex_idx)
                    seq := RecordHeldMutex(env, mutex_idx, preferred_seq)
                    return (outcome: HostLockOutcome.Acquired, token_seq: seq)
                }
                if atomics.FastAcquireMutexDirect(env, mutex_idx, my_slot) {
                    seq := RecordHeldMutex(env, mutex_idx, preferred_seq)
                    return (outcome: HostLockOutcome.Acquired, token_seq: seq)
                }
                return (outcome: HostLockOutcome.TimedOut, token_seq: 0)
            }
            if pres == agents.ParkResult.Cancelled {
                _ = MutexSvcTransact(env, cx.AtomicsSvcOpMutexParkCancel, u64(mutex_idx), bucket, entry_id, false)
                MarkBlockingTerminated(env)
                return (outcome: HostLockOutcome.Term, token_seq: 0)
            }
            chk := CheckParkedWaitSlot(env, ack_idx, ticket)
            if chk.term {
                _ = MutexSvcTransact(env, cx.AtomicsSvcOpMutexParkCancel, u64(mutex_idx), bucket, entry_id, false)
                return (outcome: HostLockOutcome.Term, token_seq: 0)
            }
            if chk.done {
                if chk.status == agents.WaitStatus.Ok {
                    ClearMutexHandoffDirect(env, mutex_idx)
                    seq := RecordHeldMutex(env, mutex_idx, preferred_seq)
                    return (outcome: HostLockOutcome.Acquired, token_seq: seq)
                }
                break
            }
        }
    }
}

/// Releases `mutex_idx` held by the calling agent, verifying `token_seq` when `token_seq != 0`.
HostUnlockMutexCore(env: mut runtime.Env, mutex_idx: u32, token_seq: u32): (ok: bool, term: bool) {
    if !IsHeldMutexSeqValidHost(env, mutex_idx, token_seq) {
        return (ok: false, term: false)
    }
    if env.realm.AtomicsHooks().mutex_unlock.IsSome() {
        st := env.realm.AtomicsHooks().InvokeMutexUnlock(mutex_idx)
        if st == cx.AtomicsTerm {
            return (ok: false, term: true)
        }
        if st != cx.AtomicsOk {
            return (ok: false, term: false)
        }
        UnrecordHeldMutex(env, mutex_idx, token_seq)
        return (ok: true, term: false)
    }
    my_slot := env.jobs.SelfId().slot
    rel := atomics.FastUnlockMutexDirect(env, mutex_idx, my_slot)
    if rel.handled {
        if !rel.ok {
            return (ok: false, term: false)
        }
        UnrecordHeldMutex(env, mutex_idx, token_seq)
        return (ok: true, term: false)
    }
    rep := MutexSvcTransact(env, cx.AtomicsSvcOpMutexUnlock, u64(mutex_idx), 0, 0, false)
    if rep.term {
        return (ok: false, term: true)
    }
    if !rep.ok || !rep.flag {
        return (ok: false, term: false)
    }
    UnrecordHeldMutex(env, mutex_idx, token_seq)
    return (ok: true, term: false)
}

enum HostCondKind {
    Ok
    Term
    SoftErr
    RangeErr
    TypeErr
}

/// Core cluster-aware `Condition.wait` step: atomically enqueues under condition bucket, unlocks `mutex_idx`,
/// parks until notified or deadline, then re-locks `mutex_idx`.
HostCondWaitOnce(
    env: mut runtime.Env,
    cond_idx: u32,
    mutex_idx: u32,
    token_seq: u32,
    has_timeout: bool,
    timeout_ns: f64,
): (kind: HostCondKind, notified: bool) {
    if env.realm.AtomicsHooks().cond_wait.IsSome() {
        st := env.realm.AtomicsHooks().InvokeCondWait(cond_idx, mutex_idx, has_timeout, timeout_ns)
        return if st == cx.AtomicsOk {
            (kind: HostCondKind.Ok, notified: true)
        } else if st == cx.AtomicsTimedOut || st == cx.AtomicsNotEqual {
            (kind: HostCondKind.Ok, notified: false)
        } else if st == cx.AtomicsTerm {
            (kind: HostCondKind.Term, notified: false)
        } else if st == cx.AtomicsSoftRangeError {
            (kind: HostCondKind.SoftErr, notified: false)
        } else if st == cx.AtomicsRangeError {
            (kind: HostCondKind.RangeErr, notified: false)
        } else {
            (kind: HostCondKind.TypeErr, notified: false)
        }
    }
    if !SvcPipeHasPipe(&*env) {
        if !has_timeout {
            return (kind: HostCondKind.TypeErr, notified: false)
        }
        un0 := HostUnlockMutexCore(env, mutex_idx, token_seq)
        if un0.term {
            return (kind: HostCondKind.Term, notified: false)
        }
        if !un0.ok {
            return (kind: HostCondKind.TypeErr, notified: false)
        }
        dl0 := DeadlineFromTimeoutNs(timeout_ns)
        hooks0 := agents.SchedulerHooks.Default()
        for {
            match PollInterruptsWhileParked(env) {
                ParkInterruptOutcome.Term { return (kind: HostCondKind.Term, notified: false) }
                ParkInterruptOutcome.SoftExc { return (kind: HostCondKind.SoftErr, notified: false) }
                ParkInterruptOutcome.Continue {}
            }
            if d0 := dl0 {
                if native.MonotonicNowNs() >= d0 {
                    break
                }
            }
            hooks0.yield_fn(hooks0.ctx)
        }
        relock0 := HostLockMutexCoreWithSeq(env, mutex_idx, false, 0.0, token_seq)
        return match relock0.outcome {
            HostLockOutcome.Acquired { (kind: HostCondKind.Ok, notified: false) }
            HostLockOutcome.Term { (kind: HostCondKind.Term, notified: false) }
            HostLockOutcome.SoftErr { (kind: HostCondKind.SoftErr, notified: false) }
            HostLockOutcome.RangeErr { (kind: HostCondKind.RangeErr, notified: false) }
            _ { (kind: HostCondKind.TypeErr, notified: false) }
        }
    }
    ack_idx := atomics.GetOrCreateParkAckCell(env)
    if ack_idx == 0 {
        return (kind: HostCondKind.RangeErr, notified: false)
    }
    enqueued_at := native.MonotonicNowNs()
    deadline_ns := if has_timeout { DeadlineFromTimeoutNs(timeout_ns) } else { none }
    // Step 1: Enqueue condition waiter BEFORE unlocking mutex.
    prep := MutexSvcTransact(env, cx.AtomicsSvcOpCondPrepare, u64(cond_idx), enqueued_at, 0, false)
    if prep.term {
        return (kind: HostCondKind.Term, notified: false)
    }
    if !prep.ok || !prep.flag {
        return (kind: HostCondKind.RangeErr, notified: false)
    }
    bucket := prep.u1
    entry_id := prep.u2
    ticket := prep.status

    // Step 2: Unlock mutex after condition bucket release.
    un := HostUnlockMutexCore(env, mutex_idx, token_seq)
    if un.term {
        _ = MutexSvcTransact(env, cx.AtomicsSvcOpCondCancel, u64(cond_idx), bucket, entry_id, false)
        return (kind: HostCondKind.Term, notified: false)
    }
    if !un.ok {
        _ = MutexSvcTransact(env, cx.AtomicsSvcOpCondCancel, u64(cond_idx), bucket, entry_id, false)
        return (kind: HostCondKind.TypeErr, notified: false)
    }

    // Step 3: Park until notified, deadline, GC safepoint, SOFT, or TERM.
    hooks := agents.SchedulerHooks.Default()
    var was_notified := false
    for {
        match PollInterruptsWhileParked(env) {
            ParkInterruptOutcome.Term {
                _ = MutexSvcTransact(env, cx.AtomicsSvcOpCondCancel, u64(cond_idx), bucket, entry_id, false)
                return (kind: HostCondKind.Term, notified: false)
            }
            ParkInterruptOutcome.SoftExc {
                _ = MutexSvcTransact(env, cx.AtomicsSvcOpCondCancel, u64(cond_idx), bucket, entry_id, false)
                return (kind: HostCondKind.SoftErr, notified: false)
            }
            ParkInterruptOutcome.Continue {}
        }
        if dl := deadline_ns {
            if native.MonotonicNowNs() >= dl {
                tr := MutexSvcTransact(env, cx.AtomicsSvcOpCondTimeout, u64(cond_idx), bucket, entry_id, false)
                if tr.term {
                    return (kind: HostCondKind.Term, notified: false)
                }
                // tr.flag == true => removed cleanly on timeout; false => notify beat us!
                was_notified = !tr.flag
                break
            }
        }
        pw := SvcPipeParkWaker(&*env) else {
            chk := CheckParkedWaitSlot(env, ack_idx, ticket)
            if chk.term {
                _ = MutexSvcTransact(env, cx.AtomicsSvcOpCondCancel, u64(cond_idx), bucket, entry_id, false)
                return (kind: HostCondKind.Term, notified: false)
            }
            if chk.done {
                was_notified = true
                break
            }
            hooks.yield_fn(hooks.ctx)
            continue
        }
        pres := hooks.park_fn(hooks.ctx, pw, deadline_ns)
        if pres == agents.ParkResult.TimedOut {
            tr := MutexSvcTransact(env, cx.AtomicsSvcOpCondTimeout, u64(cond_idx), bucket, entry_id, false)
            if tr.term {
                return (kind: HostCondKind.Term, notified: false)
            }
            was_notified = !tr.flag
            break
        }
        if pres == agents.ParkResult.Cancelled {
            _ = MutexSvcTransact(env, cx.AtomicsSvcOpCondCancel, u64(cond_idx), bucket, entry_id, false)
            MarkBlockingTerminated(env)
            return (kind: HostCondKind.Term, notified: false)
        }
        chk := CheckParkedWaitSlot(env, ack_idx, ticket)
        if chk.term {
            _ = MutexSvcTransact(env, cx.AtomicsSvcOpCondCancel, u64(cond_idx), bucket, entry_id, false)
            return (kind: HostCondKind.Term, notified: false)
        }
        if chk.done {
            was_notified = true
            break
        }
    }

    // Step 4: Re-lock mutex before returning (wait word already left Waiting).
    relock := HostLockMutexCoreWithSeq(env, mutex_idx, false, 0.0, token_seq)
    return match relock.outcome {
        HostLockOutcome.Acquired { (kind: HostCondKind.Ok, notified: was_notified) }
        HostLockOutcome.Term { (kind: HostCondKind.Term, notified: false) }
        HostLockOutcome.SoftErr { (kind: HostCondKind.SoftErr, notified: false) }
        HostLockOutcome.RangeErr { (kind: HostCondKind.RangeErr, notified: false) }
        _ { (kind: HostCondKind.TypeErr, notified: false) }
    }
}

// ---- HostNatives Entrypoints ----

HostAtomicsMutexCtor(env: mut runtime.Env, fp: u64): word.Value {
    return atomics.AtomicsMutexConstructor(env, fp)
}

HostAtomicsConditionCtor(env: mut runtime.Env, fp: u64): word.Value {
    return atomics.AtomicsConditionConstructor(env, fp)
}

HostMutexLockIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, McHArg0, runtime.Arg(&*env, fp, 0))
    if atomics.ValidateMutexArg(env, t.Load(&*env.vs, McHArg0)).IsNone() {
        return word.Exc
    }
    if !atomics.RequireCanBlock(env, "Atomics.Mutex.lock cannot block on agent with [[CanBlock]] false") {
        return word.Exc
    }
    mutex_idx := word.RefIndex(t.Load(&*env.vs, McHArg0))
    acq := HostLockMutexCoreWithSeq(env, mutex_idx, false, 0.0, 0)
    return match acq.outcome {
        HostLockOutcome.Acquired { atomics.CreateUnlockTokenWithSeq(env, t, McHArg0, acq.token_seq) }
        HostLockOutcome.Term { word.Term }
        HostLockOutcome.SoftErr { runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "soft deadline passed") }
        HostLockOutcome.RangeErr { runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Atomics.Mutex.lock parking table full") }
        _ { runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Atomics.Mutex.lock failed") }
    }
}

HostAtomicsMutexLock(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, McHCells, HostMutexLockIn)
}

HostMutexTryLockIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, McHArg0, runtime.Arg(&*env, fp, 0))
    if atomics.ValidateMutexArg(env, t.Load(&*env.vs, McHArg0)).IsNone() {
        return word.Exc
    }
    t.Store(mut *env.vs, McHArg1, runtime.Arg(&*env, fp, 1))
    parsed := atomics.ParseOptionalTimeoutMs(env, t.Load(&*env.vs, McHArg1), true) else {
        return if runtime.TermPending(&*env) { word.Term } else { word.Exc }
    }
    t.Store(mut *env.vs, McHArg1, if parsed.has_timeout { value.FromNumber(parsed.timeout_ns) } else { word.Undefined })
    tw := t.Load(&*env.vs, McHArg1)
    if word.IsUndefined(tw) || value.NumberValue(tw) > 0.0 {
        if !atomics.RequireCanBlock(env, "Atomics.Mutex.lockIfAvailable with positive timeout cannot block on agent with [[CanBlock]] false") {
            return word.Exc
        }
    }
    mutex_idx := word.RefIndex(t.Load(&*env.vs, McHArg0))
    tw2 := t.Load(&*env.vs, McHArg1)
    has_to := !word.IsUndefined(tw2)
    to_ns := if has_to { value.NumberValue(tw2) } else { 0.0 }
    acq := HostLockMutexCoreWithSeq(env, mutex_idx, has_to, to_ns, 0)
    return match acq.outcome {
        HostLockOutcome.Acquired { atomics.CreateUnlockTokenWithSeq(env, t, McHArg0, acq.token_seq) }
        HostLockOutcome.TimedOut { word.Undefined }
        HostLockOutcome.Term { word.Term }
        HostLockOutcome.SoftErr { runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "soft deadline passed") }
        HostLockOutcome.RangeErr { runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Atomics.Mutex.lockIfAvailable parking table full") }
        HostLockOutcome.TypeErr { runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Atomics.Mutex.lockIfAvailable failed") }
    }
}

HostAtomicsMutexLockIfAvailable(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, McHCells, HostMutexTryLockIn)
}

HostMutexUnlockIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, McHArg0, runtime.Arg(&*env, fp, 0))
    if tok := atomics.InspectAndDisarmUnlockToken(env, t.Load(&*env.vs, McHArg0)) {
        if !tok.was_armed {
            return word.Undefined
        }
        res := HostUnlockMutexCore(env, tok.mutex_idx, tok.token_seq)
        if res.term {
            return word.Term
        }
        if !res.ok {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Atomics.Mutex.unlock: mutex is not held by caller")
        }
        return word.Undefined
    }
    mutex_idx := atomics.ValidateMutexArg(env, t.Load(&*env.vs, McHArg0)) else {
        return word.Exc
    }
    res := HostUnlockMutexCore(env, mutex_idx, 0)
    if res.term {
        return word.Term
    }
    if !res.ok {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Atomics.Mutex.unlock: mutex is not held by caller")
    }
    return word.Undefined
}

HostAtomicsMutexUnlock(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 1, McHCells, HostMutexUnlockIn)
}

HostTokenUnlockIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    this_v := runtime.ThisArg(&*env, fp)
    t.Store(mut *env.vs, McHArg0, this_v)
    tok := atomics.InspectAndDisarmUnlockToken(env, t.Load(&*env.vs, McHArg0)) else {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Method Atomics.UnlockToken.prototype.unlock called on incompatible receiver")
    }
    if !tok.was_armed {
        return word.Undefined
    }
    res := HostUnlockMutexCore(env, tok.mutex_idx, tok.token_seq)
    if res.term {
        return word.Term
    }
    if !res.ok {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Atomics.UnlockToken.prototype.unlock: mutex is not held by caller")
    }
    return word.Undefined
}

HostAtomicsUnlockTokenUnlock(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 0, McHCells, HostTokenUnlockIn)
}

ExtractHostCondLock(env: mut runtime.Env, lock_arg: word.Value): ?(mutex_idx: u32, token_seq: u32) {
    lt := atomics.ExtractMutexForCondWait(env, lock_arg) else {
        return none
    }
    if lt.needs_overflow_check && !IsHeldMutexSeqValidHost(env, lt.mutex_idx, lt.token_seq) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "UnlockToken is no longer valid for held mutex")
        return none
    }
    return some((mutex_idx: lt.mutex_idx, token_seq: lt.token_seq))
}

HostCondWaitIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, McHArg0, runtime.Arg(&*env, fp, 0))
    t.Store(mut *env.vs, McHArg1, runtime.Arg(&*env, fp, 1))
    t.Store(mut *env.vs, McHArg2, runtime.Arg(&*env, fp, 2))
    if atomics.ValidateConditionArg(env, t.Load(&*env.vs, McHArg0)).IsNone() {
        return word.Exc
    }
    if !atomics.RequireCanBlock(env, "Atomics.Condition.wait cannot block on agent with [[CanBlock]] false") {
        return word.Exc
    }
    if ExtractHostCondLock(env, t.Load(&*env.vs, McHArg1)).IsNone() {
        return word.Exc
    }
    parsed := atomics.ParseOptionalTimeoutMs(env, t.Load(&*env.vs, McHArg2), false) else {
        return if runtime.TermPending(&*env) { word.Term } else { word.Exc }
    }
    has_to := parsed.has_timeout
    to_ns := parsed.timeout_ns
    lock_target := ExtractHostCondLock(env, t.Load(&*env.vs, McHArg1)) else {
        return word.Exc
    }
    cond_idx := word.RefIndex(t.Load(&*env.vs, McHArg0))
    wres := HostCondWaitOnce(env, cond_idx, lock_target.mutex_idx, lock_target.token_seq, has_to, to_ns)
    return match wres.kind {
        HostCondKind.Ok {
            if !word.IsUndefined(t.Load(&*env.vs, McHArg2)) { word.BoxBool(wres.notified) } else { word.Undefined }
        }
        HostCondKind.Term { word.Term }
        HostCondKind.SoftErr { runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "soft deadline passed") }
        HostCondKind.RangeErr { runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Atomics.Condition.wait parking table full") }
        HostCondKind.TypeErr { runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Atomics.Condition.wait failed") }
    }
}

HostAtomicsConditionWait(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 3, McHCells, HostCondWaitIn)
}

const HWfCv: u64 = 0
const HWfLock: u64 = 1
const HWfPred: u64 = 2
const HWfHasDl: u64 = 3
const HWfDlHi: u64 = 4
const HWfDlLo: u64 = 5
const HWfCells: u64 = 6

HostCondWaitForIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, HWfCv, runtime.Arg(&*env, fp, 0))
    t.Store(mut *env.vs, HWfLock, runtime.Arg(&*env, fp, 1))
    t.Store(mut *env.vs, HWfPred, runtime.Arg(&*env, fp, 2))
    t.Store(mut *env.vs, HWfHasDl, runtime.Arg(&*env, fp, 3))

    if atomics.ValidateConditionArg(env, t.Load(&*env.vs, HWfCv)).IsNone() {
        return word.Exc
    }
    if !runtime.IsCallable(env, t.Load(&*env.vs, HWfPred)) {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Atomics.Condition.waitFor predicate is not a function")
    }
    if !atomics.RequireCanBlock(env, "Atomics.Condition.waitFor cannot block on agent with [[CanBlock]] false") {
        return word.Exc
    }
    if ExtractHostCondLock(env, t.Load(&*env.vs, HWfLock)).IsNone() {
        return word.Exc
    }
    parsed := atomics.ParseOptionalTimeoutMs(env, t.Load(&*env.vs, HWfHasDl), false) else {
        return if runtime.TermPending(&*env) { word.Term } else { word.Exc }
    }
    if parsed.has_timeout {
        if dl := DeadlineFromTimeoutNs(parsed.timeout_ns) {
            t.Store(mut *env.vs, HWfHasDl, word.True)
            atomics.PackU64ToTemps(env, t, HWfDlHi, HWfDlLo, dl)
        } else {
            t.Store(mut *env.vs, HWfHasDl, word.False)
        }
    } else {
        t.Store(mut *env.vs, HWfHasDl, word.False)
    }
    var no_args: [0]word.Value = []

    for {
        if runtime.TermPending(&*env) {
            return word.Term
        }
        res := runtime.CallFunction(env, t.Load(&*env.vs, HWfPred), word.Undefined, no_args[..])
        if word.IsSentinel(res) {
            return res
        }
        done := runtime.ToBoolean(env, res)
        if word.IsSentinel(done) {
            return done
        }
        if done == word.True {
            return word.True
        }
        var rem_has := false
        var rem_ns: f64 = 0.0
        if t.Load(&*env.vs, HWfHasDl) == word.True {
            dl := atomics.UnpackU64FromTemps(&*env, t, HWfDlHi, HWfDlLo)
            now := native.MonotonicNowNs()
            if now >= dl {
                return word.False
            }
            rem_has = true
            rem_ns = Cast[f64](dl -% now)
        }
        lock_target := ExtractHostCondLock(env, t.Load(&*env.vs, HWfLock)) else {
            return word.Exc
        }
        cond_idx := word.RefIndex(t.Load(&*env.vs, HWfCv))
        wres := HostCondWaitOnce(env, cond_idx, lock_target.mutex_idx, lock_target.token_seq, rem_has, rem_ns)
        match wres.kind {
            HostCondKind.Ok {}
            HostCondKind.Term { return word.Term }
            HostCondKind.SoftErr { return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "soft deadline passed") }
            HostCondKind.RangeErr { return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Atomics.Condition.waitFor parking table full") }
            HostCondKind.TypeErr { return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Atomics.Condition.waitFor failed") }
        }
        if !wres.notified && t.Load(&*env.vs, HWfHasDl) == word.True {
            res2 := runtime.CallFunction(env, t.Load(&*env.vs, HWfPred), word.Undefined, no_args[..])
            if word.IsSentinel(res2) {
                return res2
            }
            return runtime.ToBoolean(env, res2)
        }
    }
}

HostAtomicsConditionWaitFor(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 4, HWfCells, HostCondWaitForIn)
}

HostCondNotifyIn(env: mut runtime.Env, fp: u64, t: &runtime.Temps): word.Value {
    t.Store(mut *env.vs, McHArg0, runtime.Arg(&*env, fp, 0))
    t.Store(mut *env.vs, McHArg1, runtime.Arg(&*env, fp, 1))
    if atomics.ValidateConditionArg(env, t.Load(&*env.vs, McHArg0)).IsNone() {
        return word.Exc
    }
    count := atomics.ParseNotifyCount(env, t.Load(&*env.vs, McHArg1)) else {
        return if runtime.TermPending(&*env) { word.Term } else { word.Exc }
    }
    cond_idx := word.RefIndex(t.Load(&*env.vs, McHArg0))
    if env.realm.AtomicsHooks().cond_notify.IsSome() {
        res := env.realm.AtomicsHooks().InvokeCondNotify(cond_idx, count)
        if res.status == cx.AtomicsTerm {
            return word.Term
        }
        if res.status != cx.AtomicsOk {
            return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Atomics.Condition.notify failed")
        }
        return value.FromNumber(Cast[f64](res.woken))
    }
    if env.jobs.ServicePipe().IsNone() {
        cur := env.s.c.LoadAlignedWordSeqCst(cond_idx, exotic.ConditionCellSize, exotic.OffConditionSeq)
        if cur.ok {
            _ = env.s.c.StoreAlignedWordSeqCst(cond_idx, exotic.ConditionCellSize, exotic.OffConditionSeq, cur.val +% 1)
        }
        return value.FromNumber(0.0)
    }
    rep := MutexSvcTransact(env, cx.AtomicsSvcOpCondNotify, u64(cond_idx), count, 0, false)
    if rep.term {
        return word.Term
    }
    if !rep.ok {
        return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "Atomics.Condition.notify failed")
    }
    return value.FromNumber(Cast[f64](rep.u0))
}

HostAtomicsConditionNotify(env: mut runtime.Env, fp: u64): word.Value {
    return runtime.WithTemps(env, fp, 2, McHCells, HostCondNotifyIn)
}
