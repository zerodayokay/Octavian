// Why: PushFrame, Prologue, PopFrame, and GrowVmStack must lay out, initialize, restore,
// and extend VM stack frames for every arity and overflow argument count.
// What: unit test verifying frame cells, prologue register fills, and stack growth.
// How: fills stack memory with a sentinel pattern before pushing frames with argc below,
// equal to, and above arity and verifies every cell and pop restoration.

import oct_heap.roots
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import tuning

// A word no value can be (CT9.1's reserved tag), written over the stack before a push so the test sees every cell
// the push and the prologue leave unwritten.
const Garbage: u64 = 0xFFFF_FFFF_FFFF_FFFD

// True iff `w` is a value word: not in the reserved tag space and, if a double, a canonical one (01 V1).
IsValueWord(w: u64): bool {
    if (w >> 48) == 0xFFFF {
        return false
    }
    return w >= word.DoubleLimit || word.IsValidBoxedDouble(w)
}

// The call frame of function `idx` (A, R from its entry) with `argc` arguments; none when `idx` has no entry.
FrameOf(ct: &trusted.CodeTable, idx: u32, argc: u32, realm: uint): ?CallFrame {
    e := ct.GetFunction(idx) else {
        return none
    }
    return some(CallFrame(
        fn_index: idx,
        arity: e.Arity(),
        regs: e.Regs(),
        argc: argc,
        return_state: 9,
        callee: word.BoxInt32(-9),
        new_target: word.Undefined,
        this: word.Null,
        realm: realm,
    ))
}

// Pushes `f`'s frame with arguments 1..argc, runs the prologue, and checks every CT1 cell and CT1.1's scan range;
// returns whether every check held, which the test asserts.
PushCallCheck(h: mut roots.Heap, vs: mut stack.VmStack, ct: &trusted.CodeTable, f: &CallFrame): bool {
    var ok := true
    fp := h.Cx().vm_sp
    a := u64(f.arity)
    r := u64(f.regs)
    n := u64(f.argc)
    top := a + r + n + 16
    for cell in 0..top {
        vs.WriteFrameCell(fp, cell, Garbage)
    }
    prev_fp := h.Cx().lumen_fp
    caller_realm := h.Cx().realm
    // A refused push left no frame to write into or check.
    if PushFrame(h, vs, f) != word.Undefined {
        return false
    }
    ok = h.Cx().lumen_fp == fp && h.Cx().realm == f.realm && ok
    ok = h.Cx().vm_sp == fp + stack.LumenFrameBytes(f.arity, f.regs, n) && ok
    for i in 0..n {
        vs.WriteFrameCell(fp, stack.CellArgsBase + i, word.BoxInt32(Cast[i32](i) + 1))
    }
    // Args-only: the scan range is the cells the caller wrote.
    pre := stack.ComputeScanRange(&*vs, fp, ct)
    ok = pre.args_only && pre.end_cell == 8 + n && ok
    Prologue(vs, fp, f.arity, f.regs, f.argc)

    hdr := vs.ReadFrameHeader(fp)
    ok = hdr.caller_vm_sp == prev_fp && hdr.return_state == 9 && hdr.argc == n && hdr.caller_realm == u64(caller_realm) && ok
    ok = !stack.IsArgsOnlyCell(hdr.code_cell) && stack.DecodeFrameFnIndex(hdr.code_cell) == f.fn_index && ok
    ok = vs.ReadFrameCell(fp, stack.CellCallee) == f.callee && vs.ReadFrameCell(fp, stack.CellThis) == f.this && ok
    // Declared arguments: passed ones kept, missing ones Undefined; the R registers Undefined (LB1); the arguments
    // past A moved above the registers, in order.
    for i in 0..a {
        want := if i < n { word.BoxInt32(Cast[i32](i) + 1) } else { word.Undefined }
        ok = vs.ReadFrameCell(fp, stack.CellArgsBase + i) == want && ok
    }
    for i in 0..r {
        ok = vs.ReadFrameCell(fp, stack.CellArgsBase + a + i) == word.Undefined && ok
    }
    for i in a..n {
        ok = vs.ReadFrameCell(fp, stack.CellArgsBase + r + i) == word.BoxInt32(Cast[i32](i) + 1) && ok
    }
    // CT1.1 at L1: inside the callee every cell of the scan range holds a value word.
    sr := stack.ComputeScanRange(&*vs, fp, ct)
    span := if n > a { n } else { a }
    ok = !sr.args_only && sr.end_cell == 8 + r + span && ok
    for cell in sr.first_cell..sr.end_cell {
        ok = IsValueWord(vs.ReadFrameCell(fp, cell)) && ok
    }
    return ok
}

test "L1-61: push, prologue and pop for argc below, equal to and above A; the depth check; committing the VM stack" (sys: &System) {
    _ = sys
    var ct := trusted.CodeTable.New(8, 8).Must()
    f23 := ct.AllocRayFunction(2, 3).Must()
    f00 := ct.AllocRayFunction(0, 0).Must()
    big := ct.AllocRayFunction(0, 4000).Must()
    var vs := stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes).Must()
    var blk := trusted.AgentBlock.NewUnpublished().Must()
    defer {
        _ = blk.Free()
    }
    var c := blk.Split()
    pk_c := c.AgentPoke()
    Assert(StartAgentLimits(c.CxMut(), pk_c, &vs))
    c.CxMut().realm = 0x1000
    var h := roots.Heap.Of(mut c)
    start_sp := h.Cx().vm_sp
    // Below A, at A, between A and A + R, at A + R, and past it, where the overflow area overlaps the arguments
    // it moves (argc - A > R) and only a top-down move keeps them.
    for argc in [0, 1, 2, 3, 5, 7] {
        f := FrameOf(&ct, f23, Cast[u32](argc), 0x2000).Must()
        fp := h.Cx().vm_sp
        Assert(PushCallCheck(mut h, mut vs, &ct, &f))
        Assert(PopFrame(h.CxMut(), &vs, fp) == 0)
        Assert(h.Cx().vm_sp == start_sp && h.Cx().realm == 0x1000 && h.Cx().lumen_fp == 0 && h.Cx().js_depth == 0)
    }
    // A frame of no parameters or registers, called with two arguments: they all go to the overflow area.
    f0 := FrameOf(&ct, f00, 2, 0x1000).Must()
    Assert(PushCallCheck(mut h, mut vs, &ct, &f0))
    _ = PopFrame(h.CxMut(), &vs, start_sp)

    // The depth check throws a RangeError at js_depth_limit and pushes nothing.
    h.CxMut().js_depth_limit = 2
    one := FrameOf(&ct, f00, 0, 0x1000).Must()
    fp1 := h.Cx().vm_sp
    Assert(PushFrame(mut h, mut vs, &one) == word.Undefined)
    fp2 := h.Cx().vm_sp
    Assert(PushFrame(mut h, mut vs, &one) == word.Undefined)
    sp2 := h.Cx().vm_sp
    Assert(PushFrame(mut h, mut vs, &one) == word.Exc)
    Assert(PlaceholderKind(h.Cx().pending).Must() == ErrorKind.RangeError)
    Assert(h.Cx().vm_sp == sp2 && h.Cx().js_depth == 2)
    Assert(PopFrame(h.CxMut(), &vs, fp2) == fp1)
    Assert(PopFrame(h.CxMut(), &vs, fp1) == 0 && h.Cx().js_depth == 0)

    // A frame larger than the reservation throws at once and commits nothing.
    h.CxMut().js_depth_limit = 1_000_000
    huge := FrameOf(&ct, f00, 1_000_000, 0x1000).Must()
    committed_before := vs.CommittedBytes()
    Assert(PushFrame(mut h, mut vs, &huge) == word.Exc && vs.CommittedBytes() == committed_before)
    Assert(PlaceholderKind(h.Cx().pending).Must() == ErrorKind.RangeError && h.Cx().vm_sp == start_sp)
    // Frames past the committed end commit the next block and raise vm_limit (CT1.7); the RangeError comes only
    // at the reservation's end.
    committed0 := vs.CommittedBytes()
    frame := FrameOf(&ct, big, 0, 0x1000).Must()
    var pushed: u64 = 0
    for PushFrame(mut h, mut vs, &frame) == word.Undefined {
        pushed += 1
        Assert(h.Cx().vm_sp <= h.Cx().vm_limit)
    }
    Assert(PlaceholderKind(h.Cx().pending).Must() == ErrorKind.RangeError)
    // The pushes committed past the initial block; the frame that cannot fit in the reservation threw without
    // committing the rest of it.
    Assert(vs.CommittedBytes() > committed0 && vs.CommittedBytes() <= vs.ReserveBytes())
    bytes := stack.LumenFrameBytes(0, 4000, 0)
    Assert(pushed == (vs.ReserveBytes() - tuning.VmLimitReserveBytes) / bytes)
    vs.Release()
    ct.Release()
}
