// Why: Implements the slow path of Ray's interrupt poll, recording crash-record state and invoking interrupt hooks.
// What: `PollSlow`.
// How: Updates the agent's crash-record slot with function index and bytecode PC, handles direct `TERM` pokes when no hook is installed, and dispatches `InterruptHooks` via `AgentPoke` and `Cx`.

import oct_base.sync
import oct_heap.cx
import oct_heap.roots
import oct_heap.trace
import oct_heap.trusted
import oct_heap.word
import oct_platform.fault
import oct_platform.native

const TermBit: u32 = 1

// The crash record's tier code for Ray (the slot's `tier` field; Ray is the first tier).
const CrashTierRay: u32 = 0

/// The poll's slow side for the frame of function `fn_index` at bytecode offset `pc`: records the poll in the agent's
/// crash-record slot, then calls the hooks block's interrupt handler `ih` on the agent's views,
/// lent from the Heap's Cx and token. Returns TERM, or EXC with `cx.pending` set (a soft deadline's
/// RangeError, a host callback's throw), for Step to raise at `pc`, where the frame's handlers catch an EXC;
/// Undefined to go on.
export PollSlow(h: mut roots.Heap, ih: &trusted.InterruptHooks, fn_index: u32, pc: u32): word.Value {
    RecordPoll(h.Cx(), fn_index, pc)
    if (h.Cx().flags & cx.FlagIntegrity) != 0 {
        return word.Term
    }
    ap := h.AgentPoke()
    // When no cluster interrupt handler is installed (`NoInterruptHooks`), fall back to handling a TERM poke directly.
    if ih.handle.IsNone() && !ap.Has(TermBit) {
        return word.Undefined
    }
    views := trusted.LendAgent(h.CxMut(), ap) else {
        // A forged Cx and token pair: nothing is lent, and nothing is handled.
        return word.Undefined
    }
    if ih.handle.IsNone() {
        var a := views
        var s := sync.EngineSync.New()
        // TERM takes the word atomically and drops the lower-priority bits in the same take.
        if (a.Take(mut s) & TermBit) != 0 {
            a.TailMut().MarkTerminated()
            return word.Term
        }
        return word.Undefined
    }
    res := ih.Invoke(views)
    return if res == word.Term || res == word.Exc { res } else { word.Undefined }
}

// Writes the poll's function and offset into the agent's crash-record slot, a transition (the record is written
// at transitions, never per instruction); nothing when no record is mapped.
RecordPoll(c: &cx.Cx, fn_index: u32, pc: u32) {
    if fault.CrashRecordBase() == 0 {
        return
    }
    trace.UpdateAgentSlot(
        c.agent_id,
        trace.AgentSlotState(
            running: true,
            agent_id: c.agent_id,
            func_index: fn_index,
            pc: pc,
            tier: CrashTierRay,
            last_gc_phase: 0,
            last_compile: 0,
            last_exit: 0,
            last_poll_ns: native.MonotonicNanos(),
        ),
    )
}
