// Why: StartAgentLimits and CheckStack must bound native recursion before exhausting
// the thread stack and align the paired poke record's native_limit.
// What: unit test verifying StartAgentLimits and CheckStack RangeError handling.
// How: initializes agent limits, recurses until CheckStack returns word.Exc with a
// pending RangeError, and checks remaining native stack headroom.

import oct_heap.roots
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import stdrt = std.runtime
import tuning

// Where a recursion that calls CT1.8's check stopped: its depth and the stack bytes left there.
struct Stop {
    depth: int
    left: uint
}

// Recurses until CT1.8's check throws; none if the recursion ended any other way.
Descend(h: mut roots.Heap, depth: int): ?Stop {
    if CheckStack(h, tuning.RecursionReserveBytes) == word.Exc {
        return some(Stop(depth: depth, left: stdrt.StackRemaining()))
    }
    if depth > 10_000_000 {
        return none
    }
    res := Descend(h, depth + 1)
    // Prevent LLVM tail-call optimization under --release by performing a post-call stack observation.
    if stdrt.StackRemaining() == 0 {
        return none
    }
    return res
}

// The stack a frame of Descend and one of CheckStack may take: the check fires within this of its floor.
const FrameSlack: u64 = 8 << 10

test "CT1.7: agent start sets stack_limit from StackBounds' low bound, below a local; CT1.8 throws RangeError at its reserve" {
    var vs := stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes).Must()
    var blk := trusted.AgentBlock.NewUnpublished().Must()
    defer {
        _ = blk.Free()
    }
    var ag := blk.Split()
    pk_ag := ag.AgentPoke()
    Assert(StartAgentLimits(ag.CxMut(), pk_ag, &vs))
    (lo, hi) := stdrt.StackBounds()
    Assert(hi > lo)
    // The running stack pointer, the address of this frame's locals, lies between the limit and the high bound.
    sp := u64(lo) + u64(stdrt.StackRemaining())
    c := ag.Cx()
    Assert(c.stack_limit == u64(lo) + tuning.NativeStackReserveBytes)
    Assert(c.stack_limit < sp && sp < u64(hi))
    // `native_limit`, in the poke record, is the copy.
    Assert(ag.NativeLimit() == c.stack_limit)
    Assert(c.vm_base == Trunc[uint](vs.Base()) && c.vm_sp == 0 && c.vm_limit == vs.VmLimit(tuning.VmLimitReserveBytes))
    Assert(c.js_depth == 0 && c.js_depth_limit == tuning.DefaultJsDepthLimit)
    var h := roots.Heap.Of(mut ag)
    Assert(CheckStack(mut h, tuning.RecursionReserveBytes) == word.Undefined)
    // A recursive Mk function stops with a RangeError at its reserve, never on the guard page (exit 101): where
    // it stopped, the stack left is the two reserves give or take a frame, not more (a floor set too high).
    stop := Descend(mut h, 0).Must()
    floor := tuning.NativeStackReserveBytes + tuning.RecursionReserveBytes
    left := u64(stop.left)
    Assert(stop.depth > 0)
    Assert(left < floor + FrameSlack && left + FrameSlack > floor)
    Assert(PlaceholderKind(h.Cx().pending).Must() == ErrorKind.RangeError)
    // An embedder's depth budget is kept.
    var blk2 := trusted.AgentBlock.NewUnpublished().Must()
    var ag2 := blk2.Split()
    ag2.CxMut().js_depth_limit = 5
    pk_ag2 := ag2.AgentPoke()
    Assert(StartAgentLimits(ag2.CxMut(), pk_ag2, &vs))
    Assert(ag2.Cx().js_depth_limit == 5)
    Assert(blk2.Free() == 0)
    vs.Release()
}
