// Why: recursive Mk runtime calls must fail gracefully with a JS RangeError before
// overflowing the native OS thread stack.
// What: StartAgentLimits and CheckStack.
// How: initializes cx.stack_limit and the paired poke record's native_limit from
// std.runtime.StackBounds and checks sp against stack_limit + reserve before recursing.

import oct_heap.cx
import oct_heap.roots
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import stdrt = std.runtime
import tuning

/// Sets the agent's limits at its start, on the agent's own task (CT1.7): `stack_limit`, and `native_limit` its
/// copy in the poke record of `pk`, the token of `c`'s block (the views' `AgentPoke`), to `runtime.StackBounds().lo` plus
/// NativeStackReserveBytes, once (the task stack never moves; a poke that landed since the spawn stays:
/// `trusted.StartStackLimit`); the VM stack's base, an empty stack and `vm_limit` from `vs`'s committed end; and the
/// depth budget if the embedder set none. With no known bounds (a foreign thread) `stack_limit` is 0 and CT1.8's
/// check passes. False, with nothing written, when `c` is not the Cx of `pk`'s block (a forged pair).
export StartAgentLimits(c: mut cx.Cx, pk: trusted.AgentPoke, vs: &stack.VmStack): bool {
    (lo, hi) := stdrt.StackBounds()
    limit: u64 = if lo == 0 && hi == 0 { 0 } else { u64(lo) +% tuning.NativeStackReserveBytes }
    if !trusted.StartStackLimit(mut *c, pk, limit) {
        return false
    }
    c.vm_base = Trunc[uint](vs.Base())
    c.vm_sp = 0
    c.lumen_fp = 0
    c.vm_limit = vs.VmLimit(tuning.VmLimitReserveBytes)
    c.js_depth = 0
    if c.js_depth_limit == 0 {
        c.js_depth_limit = tuning.DefaultJsDepthLimit
    }
    return true
}

/// Stack overflow check, called by every recursive runtime function before it recurses: throws a RangeError
/// helper) and returns EXC when the native stack pointer is below `cx.stack_limit` plus `reserve`, the caller's own
/// need; returns Undefined otherwise. The stack pointer is the stack's low bound plus `runtime.StackRemaining()`
/// (`std.raw`'s address of a local needs an unsafe grant `oct_exec` has not), so the compare is "remaining <
/// (stack_limit - lo) + reserve", never against `native_limit`, which an interrupt poke sets to all-ones.
export CheckStack(h: mut roots.Heap, reserve: u64): word.Value {
    if !NativeRoom(h.Cx().stack_limit, reserve) {
        stdrt.Cold()
        return ThrowRangeError(mut *h, "Maximum call stack size exceeded")
    }
    return word.Undefined
}

// This predicate is allocation free. Callers may inspect arguments
// before pushing a callee frame, abandoning them if the check fails.
NativeRoom(limit: u64, reserve: u64): bool {
    if limit == 0 { return true }
    lo := u64(stdrt.StackBounds().lo)
    return u64(stdrt.StackRemaining()) >= (limit -% lo) +% reserve
}
