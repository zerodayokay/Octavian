// Why: WalkFrames must accurately reconstruct active frame PCs across mixed Ray and
// native pushes while skipping scope/marker frames and respecting stack-chain bounds.
// What: unit test verifying WalkFrames and WalkStack output and safety guards.
// How: pushes synthetic Ray and native frames onto a test VmStack and validates walked
// PCs, skipped scope frames, truncation on full buffers, and broken-link stops.

import oct_heap.cx
import oct_heap.roots
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word

// Pushes function `idx` of `ct` with no arguments and return state `rs` (0: a Mk-native push); its base, after its
// prologue when `run` (a Ray frame that started), else args-only as a native-kind frame stays.
PushWalked(h: mut roots.Heap, vs: mut stack.VmStack, ct: &trusted.CodeTable, idx: u32, rs: u64, run: bool): ?u64 {
    e := ct.GetFunction(idx) else {
        return none
    }
    fp := h.Cx().vm_sp
    f := CallFrame(
        fn_index: idx,
        arity: e.Arity(),
        regs: e.Regs(),
        argc: 0,
        return_state: rs,
        callee: word.Undefined,
        new_target: word.Undefined,
        this: word.Undefined,
        realm: h.Cx().realm,
    )
    if PushFrame(h, vs, &f) != word.Undefined {
        return none
    }
    if run {
        Prologue(vs, fp, e.Arity(), e.Regs(), 0)
    }
    return some(fp)
}

// True iff a walk of `c`'s stack into a buffer of `room` frames (at most 4) gives exactly `want`.
WalkIs(c: &cx.Cx, vs: &stack.VmStack, skip: u32, room: int, want: []FramePc): bool {
    var buf: [4]FramePc = [FramePc(fn_index: 0, pc: 0); 4]
    n := WalkFrames(c, vs, skip, mut buf[0..room])
    if n != want.Len() {
        return false
    }
    for i in 0..n {
        if buf[i].fn_index != want[i].fn_index || buf[i].pc != want[i].pc {
            return false
        }
    }
    return true
}

// No frame.
const NoFrames: [0]FramePc = []

test "RQ1 K4, K5: cell 2 at Mk-native and Ray pushes; the walk at lumen_pc, then each child's cell 2; skip, a full buffer, a broken chain" (sys: &System) {
    _ = sys
    var ct := trusted.CodeTable.New(8, 8).Must()
    fa := ct.AllocRayFunction(0, 2).Must()
    fb := ct.AllocRayFunction(0, 2).Must()
    nat := ct.AllocNativeFunction().Must()
    var vs := stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes).Must()
    var blk := trusted.AgentBlock.NewUnpublished().Must()
    defer {
        _ = blk.Free()
    }
    var c := blk.Split()
    pk_c := c.AgentPoke()
    Assert(StartAgentLimits(c.CxMut(), pk_c, &vs))
    var h := roots.Heap.Of(mut c)

    // An empty stack walks to nothing.
    Assert(WalkIs(h.Cx(), &vs, NoSkip, 4, NoFrames[..]))

    // A Mk-native push (a script's body) at base 0: its cell 2 is the lumen_pc it found (K4).
    h.CxMut().lumen_pc = 77
    a := PushWalked(mut h, mut vs, &ct, fa, 0, true).Must()
    Assert(a == 0 && vs.ReadFrameCell(a, stack.CellReturnState) == 77)
    // A runs, its arm storing 10, then calls B at 14: a Ray caller's call offset is kept whatever lumen_pc holds.
    h.CxMut().lumen_pc = 10
    b := PushWalked(mut h, mut vs, &ct, fb, 14, true).Must()
    Assert(vs.ReadFrameCell(b, stack.CellReturnState) == 14)
    // B stores 5 and calls a builtin: the native-kind frame stays args-only and its cell 2 is B's pc.
    h.CxMut().lumen_pc = 5
    n := PushWalked(mut h, mut vs, &ct, nat, 0, false).Must()
    Assert(vs.ReadFrameCell(n, stack.CellReturnState) == 5)

    // Inside the builtin: the builtin with no pc, B at its call (lumen_pc, handed down by the builtin's cell 2), A at
    // its call to B (B's cell 2), A being the bottom frame at base 0.
    want := [FramePc(fn_index: nat, pc: NoPc), FramePc(fn_index: fb, pc: 5), FramePc(fn_index: fa, pc: 14)]
    Assert(WalkIs(h.Cx(), &vs, NoSkip, 4, want[..]))
    // The skipped function's frame is passed over and still hands its cell 2 down (the runtime scope frame).
    Assert(WalkIs(h.Cx(), &vs, nat, 4, want[1..]))
    // A full buffer ends the walk.
    Assert(WalkIs(h.Cx(), &vs, NoSkip, 2, want[0..2]))

    // K5: a cell 0 that is not below its frame ends the walk after that frame.
    vs.WriteFrameCell(b, stack.CellCallerVmSp, b)
    Assert(WalkIs(h.Cx(), &vs, NoSkip, 4, want[0..2]))
    vs.WriteFrameCell(b, stack.CellCallerVmSp, b + 8)
    Assert(WalkIs(h.Cx(), &vs, NoSkip, 4, want[0..2]))
    vs.WriteFrameCell(b, stack.CellCallerVmSp, a)
    // A `lumen_fp` at or past `vm_sp`, or too close to it for a header, reads nothing.
    top := h.Cx().lumen_fp
    h.CxMut().lumen_fp = h.Cx().vm_sp
    Assert(WalkIs(h.Cx(), &vs, NoSkip, 4, NoFrames[..]))
    h.CxMut().lumen_fp = h.Cx().vm_sp - 16
    Assert(WalkIs(h.Cx(), &vs, NoSkip, 4, NoFrames[..]))
    h.CxMut().lumen_fp = 0xFFFF_FFFF_FFFF_0000
    Assert(WalkIs(h.Cx(), &vs, NoSkip, 4, NoFrames[..]))
    h.CxMut().lumen_fp = top
    Assert(WalkIs(h.Cx(), &vs, NoSkip, 4, want[..]))

    // Popping the builtin leaves B innermost, at the lumen_pc its own arm stored.
    _ = PopFrame(h.CxMut(), &vs, n)
    Assert(WalkIs(h.Cx(), &vs, NoSkip, 4, want[1..]))
    _ = PopFrame(h.CxMut(), &vs, b)
    _ = PopFrame(h.CxMut(), &vs, a)
    Assert(WalkIs(h.Cx(), &vs, NoSkip, 4, NoFrames[..]))
    vs.Release()
    ct.Release()
}
