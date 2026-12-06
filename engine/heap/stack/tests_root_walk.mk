// Why: verifies `WalkRoots` across normal Lumen frames, args-only native frames, paired entry-record chains, and corrupted chains.
// What: tests for `WalkRoots` visiting and rewriting live cells while returning `WalkError` without panicking on corrupt chains.
// How: builds synthetic `VmStack` frames and `EntryRecord` chains, flipping visited words to confirm in-place updates and planting cycles/mismatches.

import cx
import std.raw
import trusted

// What the walk handed a visitor; every visited cell is flipped by Flip, so the tests see CT3.5's in-place rewrite.
const Flip: u64 = 0x5A5A_0000_0000_0000

struct Recorder {
    los: [8]u64
    his: [8]u64
    n: int
}

NewRecorder(): Recorder {
    return Recorder(los: [0, 0, 0, 0, 0, 0, 0, 0], his: [0, 0, 0, 0, 0, 0, 0, 0], n: 0)
}

impl RootVisitor for Recorder {
    VmCells(mut self, vs: mut VmStack, lo: u64, hi: u64) {
        if self.n < 8 {
            self.los[self.n] = lo
            self.his[self.n] = hi
        }
        self.n += 1
        var off := lo
        for off < hi {
            vs.WriteCell(off, vs.ReadCell(off) ^ Flip)
            off += 8
        }
    }
}

// Pushes a Lumen frame as PushFrame does (cell 0 the previous base, `lumen_fp` and `vm_sp` moved), with the caller's
// cells 5 to 7+argc written, and, unless `args_only`, the prologue's fill done and the bit cleared. Cell k of the
// frame holds 0x100 * (frame base) + k, so a test can tell every cell apart. Returns the frame's base.
PushTestFrame(st: mut VmStack, c: mut cx.Cx, fn_idx: u32, arity: u16, regs: u16, argc: u64, args_only: bool): u64 {
    fp := c.vm_sp
    bytes := LumenFrameBytes(arity, regs, argc)
    st.WriteFrameHeader(fp, LumenFrameHeader(
        caller_vm_sp: c.lumen_fp,
        code_cell: EncodeLumenCodeCell(fn_idx, true),
        return_state: 0,
        argc: argc,
        caller_realm: 0,
    ))
    for k in CellCallee..(bytes >> 3) {
        st.WriteFrameCell(fp, k, CellValue(fp, k))
    }
    if !args_only {
        st.ClearFrameArgsOnly(fp)
    }
    c.vm_sp = fp + bytes
    c.lumen_fp = fp
    return fp
}

// Pushes a native marker naming `entry_record` (CT1.2), linked into the chain as a Lumen frame is.
PushTestMarker(st: mut VmStack, c: mut cx.Cx, entry_record: u64): u64 {
    fp := c.vm_sp
    st.WriteNativeMarker(fp, c.lumen_fp, entry_record)
    c.vm_sp = fp + NativeMarkerCells * VmStackCellBytes
    c.lumen_fp = fp
    return fp
}

CellValue(fp: u64, k: u64): u64 {
    return 0x100 * fp + k
}

// 0 for a completed walk, else 1 BrokenFrameChain, 2 UnpairedMarker, 3 BrokenEntryChain, 4 UnpairedEntry.
WalkOutcome(c: &cx.Cx, st: mut VmStack, ct: &trusted.CodeTable): int {
    var rec := NewRecorder()
    _ = WalkRoots(c, st, ct, mut rec) else err {
        return match err {
            BrokenFrameChain { 1 }
            UnpairedMarker { 2 }
            BrokenEntryChain { 3 }
            UnpairedEntry { 4 }
        }
    }
    return 0
}

AddrOf(r: &EntryRecord): u64 {
    return u64(raw.Addr(raw.Of(r)))
}

test "root walk: the args-only rule and CT1.1's ranges, header cells skipped, value cells rewritten in place (CT3.5)" {
    var ct := trusted.CodeTable.New(256, 16) else {
        Assert(false)
        return
    }
    defer ct.Release()
    var st := VmStack.New(65_536, 65_536) else {
        Assert(false)
        return
    }
    defer st.Release()
    f := ct.AllocRayFunction(3, 4) else {
        Assert(false)
        return
    }
    var c := cx.NewCx()

    // Empty stack: nothing visited.
    var rec0 := NewRecorder()
    empty := WalkRoots(&c, mut st, &ct, mut rec0) else {
        Assert(false)
        return
    }
    Assert(empty.frames == 0 && rec0.n == 0)

    // Bottom frame, prologue done, argc 1 < A 3: cells 5..14 (R 4 + max(1, 3)). Then an args-only frame, argc 5 > A:
    // cells 5..12, the caller's cells only.
    fp0 := PushTestFrame(mut st, mut c, f, 3, 4, 1, false)
    fp1 := PushTestFrame(mut st, mut c, f, 3, 4, 5, true)
    Assert(fp0 == 0 && fp1 == 8 * 15)
    var rec := NewRecorder()
    counts := WalkRoots(&c, mut st, &ct, mut rec) else {
        Assert(false)
        return
    }
    Assert(counts.frames == 2 && counts.activations == 0 && counts.cells == 10 + 8 && rec.n == 2)
    // Innermost first.
    Assert(rec.los[0] == fp1 + 40 && rec.his[0] == fp1 + 8 * 13)
    Assert(rec.los[1] == fp0 + 40 && rec.his[1] == fp0 + 8 * 15)
    // Cells 0 to 4 of both frames untouched; every traced cell flipped once; fp1's reserved cells past 7+argc not.
    h0 := st.ReadFrameHeader(fp0)
    Assert(h0.caller_vm_sp == 0 && h0.code_cell == EncodeLumenCodeCell(f, false) && h0.return_state == 0 && h0.argc == 1 && h0.caller_realm == 0)
    h1 := st.ReadFrameHeader(fp1)
    Assert(h1.caller_vm_sp == fp0 && h1.code_cell == EncodeLumenCodeCell(f, true) && h1.return_state == 0 && h1.argc == 5 && h1.caller_realm == 0)
    for k in CellCallee..15 {
        Assert(st.ReadFrameCell(fp0, k) == (CellValue(fp0, k) ^ Flip))
    }
    for k in CellCallee..13 {
        Assert(st.ReadFrameCell(fp1, k) == (CellValue(fp1, k) ^ Flip))
    }
    for k in (CellArgsBase + 5)..17 {
        Assert(st.ReadFrameCell(fp1, k) == CellValue(fp1, k))
    }
    // The prologue clears fp1's bit: its full frame, cells 5..16 (R 4 + max(5, 3)), is traced.
    st.ClearFrameArgsOnly(fp1)
    var rec2 := NewRecorder()
    full := WalkRoots(&c, mut st, &ct, mut rec2) else {
        Assert(false)
        return
    }
    Assert(full.cells == 10 + 12 && rec2.his[0] == fp1 + 8 * 17)
}

test "root walk: markers pair with a synthetic entry-record chain, followed out to its end (CT1.2, CT1.4)" {
    var ct := trusted.CodeTable.New(256, 16) else {
        Assert(false)
        return
    }
    defer ct.Release()
    var st := VmStack.New(65_536, 65_536) else {
        Assert(false)
        return
    }
    defer st.Release()
    f := ct.AllocRayFunction(1, 2) else {
        Assert(false)
        return
    }
    // Two nested activations: recs[0] is the inner one's record, deeper (lower) on the native stack than recs[1].
    var recs: [2]EntryRecord = [
        EntryRecord(caller_vm_sp: 0, prev_entry_top: 0, prev_exit_fp: 0, prev_exit_pc: 0, caller_realm: 0, start_rbp: 0, env: 0),
        EntryRecord(caller_vm_sp: 0, prev_entry_top: 0, prev_exit_fp: 0, prev_exit_pc: 0, caller_realm: 0, start_rbp: 0, env: 0),
    ]
    inner := AddrOf(&recs[0])
    outer := AddrOf(&recs[1])
    Assert(inner < outer)
    recs[0].prev_entry_top = outer
    // The outermost record saved the 0 that `entry_top` held before any activation (CT1.4; A2's in-job flag is the
    // Stack-allocated entry record belongs to the activation, never a `Cx` word.
    recs[1].prev_entry_top = 0

    var c := cx.NewCx()
    _ = PushTestFrame(mut st, mut c, f, 1, 2, 1, false)
    _ = PushTestMarker(mut st, mut c, outer)
    _ = PushTestFrame(mut st, mut c, f, 1, 2, 0, true)
    _ = PushTestFrame(mut st, mut c, f, 1, 2, 2, false)
    m_inner := PushTestMarker(mut st, mut c, inner)
    top := PushTestFrame(mut st, mut c, f, 1, 2, 1, true)
    c.entry_top = Trunc[uint](inner)

    var rec := NewRecorder()
    counts := WalkRoots(&c, mut st, &ct, mut rec) else {
        Assert(false)
        return
    }
    Assert(counts.frames == 4 && counts.activations == 2 && rec.n == 4)
    // The markers' cells are not values: untouched, and between the frames on either side of them.
    Assert(IsNativeMarkerCell(st.ReadFrameCell(m_inner, CellCodeRecord)) && st.ReadFrameCell(m_inner, CellReturnState) == inner)
    Assert(st.ReadFrameCell(top, CellCallerVmSp) == m_inner)

    // `entry_top` holds only a record address: `1` names no record of the chain.
    var c2 := cx.NewCx()
    c2.entry_top = 1
    Assert(WalkOutcome(&c2, mut st, &ct) == 4)
}

test "root walk: unpaired markers and entries and a misaligned entry record are reported, never followed (CT1.2, CT1.4)" {
    var ct := trusted.CodeTable.New(256, 16) else {
        Assert(false)
        return
    }
    defer ct.Release()
    var st := VmStack.New(65_536, 65_536) else {
        Assert(false)
        return
    }
    defer st.Release()
    f := ct.AllocRayFunction(0, 1) else {
        Assert(false)
        return
    }
    var recs: [2]EntryRecord = [
        EntryRecord(caller_vm_sp: 0, prev_entry_top: 0, prev_exit_fp: 0, prev_exit_pc: 0, caller_realm: 0, start_rbp: 0, env: 0),
        EntryRecord(caller_vm_sp: 0, prev_entry_top: 0, prev_exit_fp: 0, prev_exit_pc: 0, caller_realm: 0, start_rbp: 0, env: 0),
    ]
    a := AddrOf(&recs[0])
    b := AddrOf(&recs[1])

    // One marker naming b while the chain starts at a.
    var c := cx.NewCx()
    _ = PushTestFrame(mut st, mut c, f, 0, 1, 0, false)
    _ = PushTestMarker(mut st, mut c, b)
    _ = PushTestFrame(mut st, mut c, f, 0, 1, 0, false)
    c.entry_top = Trunc[uint](a)
    Assert(WalkOutcome(&c, mut st, &ct) == 2)
    // No entry record at all for the marker.
    c.entry_top = 0
    Assert(WalkOutcome(&c, mut st, &ct) == 2)
    // Paired, but b's chain goes on to a, a record no marker stands for.
    c.entry_top = Trunc[uint](b)
    recs[1].prev_entry_top = a
    Assert(WalkOutcome(&c, mut st, &ct) == 4)
    // Paired and ended, but a misaligned record address.
    recs[1].prev_entry_top = 0
    Assert(WalkOutcome(&c, mut st, &ct) == 0)
    st.WriteFrameCell(c.lumen_fp - 24, CellReturnState, b + 4)
    c.entry_top = Trunc[uint](b + 4)
    Assert(WalkOutcome(&c, mut st, &ct) == 3)
    // An entry record with no marker.
    var c2 := cx.NewCx()
    _ = PushTestFrame(mut st, mut c2, f, 0, 1, 0, false)
    c2.entry_top = Trunc[uint](a)
    Assert(WalkOutcome(&c2, mut st, &ct) == 4)
    // A paired marker and `entry_top` that safe code forged to name an address off the running task's stack: refused
    // before any read; a read at 0x1000 would fault and end the test.
    forged: [2]u64 = [0x1000, st.Base()]
    for i in 0..forged.Len() {
        var c3 := cx.NewCx()
        _ = PushTestFrame(mut st, mut c3, f, 0, 1, 0, false)
        _ = PushTestMarker(mut st, mut c3, forged[i])
        _ = PushTestFrame(mut st, mut c3, f, 0, 1, 0, false)
        c3.entry_top = Trunc[uint](forged[i])
        Assert(WalkOutcome(&c3, mut st, &ct) == 3)
    }
}

test "root walk: a corrupt frame chain or argc stops the walk with an error, never a panic or a scan past the stack" {
    var ct := trusted.CodeTable.New(256, 16) else {
        Assert(false)
        return
    }
    defer ct.Release()
    var st := VmStack.New(65_536, 65_536) else {
        Assert(false)
        return
    }
    defer st.Release()
    f := ct.AllocRayFunction(2, 2) else {
        Assert(false)
        return
    }
    var c := cx.NewCx()
    _ = PushTestFrame(mut st, mut c, f, 2, 2, 2, false)
    fp1 := PushTestFrame(mut st, mut c, f, 2, 2, 2, false)
    Assert(WalkOutcome(&c, mut st, &ct) == 0)

    // Cell 0 not below the frame's base.
    st.WriteFrameCell(fp1, CellCallerVmSp, fp1)
    Assert(WalkOutcome(&c, mut st, &ct) == 1)
    st.WriteFrameCell(fp1, CellCallerVmSp, fp1 + 8)
    Assert(WalkOutcome(&c, mut st, &ct) == 1)
    st.WriteFrameCell(fp1, CellCallerVmSp, 0)
    Assert(WalkOutcome(&c, mut st, &ct) == 0)

    // A huge argc saturates the scan range; the walk refuses it rather than scan past the frame.
    st.WriteFrameCell(fp1, CellArgc, 0xFFFF_FFFF_FFFF_FFFF)
    var rec := NewRecorder()
    _ = WalkRoots(&c, mut st, &ct, mut rec) else {
        Assert(rec.n == 0)
    }
    Assert(WalkOutcome(&c, mut st, &ct) == 1)
    // An args-only argc reaching past `vm_sp` likewise.
    st.WriteFrameCell(fp1, CellArgc, 5)
    st.WriteFrameCell(fp1, CellCodeRecord, EncodeLumenCodeCell(f, true))
    Assert(WalkOutcome(&c, mut st, &ct) == 1)
    st.WriteFrameCell(fp1, CellArgc, 2)
    Assert(WalkOutcome(&c, mut st, &ct) == 0)
    // An outer frame's range reaching into the frame above it (bottom frame argc 5: cells to 14, fp1 at cell 12).
    st.WriteFrameCell(0, CellArgc, 5)
    Assert(WalkOutcome(&c, mut st, &ct) == 1)
    st.WriteFrameCell(0, CellArgc, 2)
    Assert(WalkOutcome(&c, mut st, &ct) == 0)

    // `lumen_fp` at or past `vm_sp`, and a marker cut off by the frame above it.
    saved := c.lumen_fp
    c.lumen_fp = c.vm_sp
    Assert(WalkOutcome(&c, mut st, &ct) == 1)
    c.lumen_fp = saved
    st.WriteNativeMarker(c.vm_sp - 16, fp1, 0)
    c.lumen_fp = c.vm_sp - 16
    Assert(WalkOutcome(&c, mut st, &ct) == 1)
}
