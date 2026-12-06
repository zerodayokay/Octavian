// Why: Provides the shared `NeedsEnv()` loop exit helper and `Rt.GenericGetPending` fallback.
// What: `Rt.GenericGetPending` and internal `NeedsEnv`.
// How: Returns `Fallback` with the VM stack intact so the Ray driver reports the leaving instruction PC and executes the operation with `mut runtime.Env`.

import oct_heap.roots
import oct_heap.stack

/// Leaves Ray's loop at the running instruction for the environment to perform: the Fallback word ends the loop with
/// every frame intact, and the loop reports the instruction's offset through its `thrown` out-param (ray.Step).
NeedsEnv(): u64 {
    return Fallback
}

/// GetPending's fallback, a handler's first instruction: the environment moves the pending
/// exception into `val`, sets `kind` to throw and clears `cx.pending` (runtime/drive.mk's GetPendingAt). Decoding its
/// two destinations here would inline Lumen's decoder into RunFrame and cost every hot arm registers.
export Rt.GenericGetPending(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
    _ = h
    _ = vs
    _ = fp
    _ = pc
    _ = code
    return NeedsEnv()
}
