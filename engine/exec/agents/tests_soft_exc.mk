// Why: soft deadline interrupts must throw a catchable RangeError at most once per agent, defer while idle, and yield to TERM.
// What: three unit tests verifying SOFT poll behavior, idle deferral, and TERM precedence over SOFT.
// How: pokes InterruptSoftBit and InterruptTermBit onto an AgentLoop and inspects Poll/HandleInterrupts outcomes and cx.pending.

import exec_rt = runtime
import oct_heap.word

test "a job's poll that takes SOFT throws a catchable RangeError once per agent, then answers and drops it (16.1, A43)" (sys: &System) {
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
    rec := NewAgentRecordWithOptions(id, true, true, SchedulerHooks.Default())
    var loop := AgentLoop.New(&a, rec, TestViews(mut blk, 0), &slot, &inbox)

    // The first SOFT: Exc, with the RangeError pending for the job's catch.
    Assert(sender.PokeInterrupt(InterruptSoftBit))
    Assert(loop.Poll() == JobStatus.Exc)
    Assert(exec_rt.PlaceholderKind(loop.Cx().pending).Must() == exec_rt.ErrorKind.RangeError)
    // A later SOFT (a re-armed soft deadline) is taken and dropped: no second error, nothing re-armed.
    loop.CxMut().pending = word.Undefined
    Assert(sender.PokeInterrupt(InterruptSoftBit))
    Assert(loop.Poll() == JobStatus.Continue && loop.Cx().pending == word.Undefined)
    Assert(loop.Poll() == JobStatus.Continue)
}

test "SOFT waits at the event loop's turn for a job to throw into (12.3, 16.1)" (sys: &System) {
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
    rec := NewAgentRecordWithOptions(id, true, true, SchedulerHooks.Default())
    var loop := AgentLoop.New(&a, rec, TestViews(mut blk, 0), &slot, &inbox)

    // At the turn SOFT is deferred, not thrown; the job's poll after it throws.
    Assert(sender.PokeInterrupt(InterruptSoftBit))
    Assert(loop.HandleInterrupts() == JobStatus.Continue && loop.Cx().pending == word.Undefined)
    Assert(loop.Poll() == JobStatus.Exc)
}

test "TERM taken with SOFT ends the agent alone: no RangeError is thrown (16.1, A42)" (sys: &System) {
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
    rec := NewAgentRecordWithOptions(id, true, true, SchedulerHooks.Default())
    var loop := AgentLoop.New(&a, rec, TestViews(mut blk, 0), &slot, &inbox)

    Assert(sender.PokeInterrupt(InterruptSoftBit | InterruptTermBit))
    Assert(loop.Poll() == JobStatus.Term && loop.Cx().pending == word.Undefined)
}
