// Why: TERM following an expired hard deadline must record ExitReason.Deadline while an unprompted TERM records ExitReason.Terminated.
// What: TermJob, EndWith, and a test covering both interrupt-poke and job-return termination paths.
// How: drives a keepAlive AgentLoop with optional NoteHardDeadline before either InterruptTermBit or a TermJob return.

// A job ending with `Term`, as one whose Ray poll took `TERM` through the hooks block's slot does (HandleAtPoll).
TermJob(loop: mut AgentLoop, arg: u64): JobStatus {
    _ = loop
    _ = arg
    return JobStatus.Term
}

// Runs a keepAlive agent on a fresh slot and inbox to its end: `deadline` notes a passed hard deadline first, as the
// watchdog does before its poke; then either a `TERM` poke (`poke`) or a job that returns `Term`.
EndWith(sys: &System, deadline: bool, poke: bool): OutOfMemory!ExitReason {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var slot := AgentSlot.New()
    id := NewAgentId(1, 0, MakeSignifier(1, 0))
    var blk := TestBlock(&slot)
    defer {
        _ = blk.Free()
    }
    var inbox := try AgentInbox.New(sys.heap, DefaultQueueLimit)
    defer inbox.Close()
    sender := inbox.Sender(id, &slot)
    if deadline {
        sender.NoteHardDeadline()
    }
    if poke {
        // INVARIANT TEST-DEADLINE-EXIT: the slot was just acquired and stays live, so the poke lands.
        Assert(sender.PokeInterrupt(InterruptTermBit))
    } else {
        // INVARIANT TEST-DEADLINE-EXIT: the fresh inbox is empty and below DefaultQueueLimit.
        Assert(sender.Push(InboxMessage(run: TermJob, arg: 0, bytes: 0)) == InboxPushStatus.Ok)
    }
    rec := NewAgentRecordWithOptions(id, true, true, SchedulerHooks.Default())
    var loop := AgentLoop.New(&a, rec, TestViews(mut blk, 0), &slot, &inbox)
    return loop.Run().reason
}

test "a TERM after the watchdog fired the hard deadline ends the agent with reason Deadline, terminate's with Terminated (16.3)" (sys: &System) {
    // The event loop's take and a job's returned Term (Ray's poll route) both record the reason.
    Assert(try EndWith(sys, true, true) == ExitReason.Deadline)
    Assert(try EndWith(sys, true, false) == ExitReason.Deadline)
    Assert(try EndWith(sys, false, true) == ExitReason.Terminated)
    Assert(try EndWith(sys, false, false) == ExitReason.Terminated)
}
