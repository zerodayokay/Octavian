// Why: Helios O1 linear-scan register allocation must split critical edges, spill across may-collect calls, preserve non-reference callee-saved values across shims, resolve parallel moves, and enforce fixed/ABI constraints.
// What: `LsraTestArgs`, `LsraSameOutcomes`, `LsraTestValid`, `LsraParse`, `LsraTestRun`, `LsraInstOf`, `LsraSameAlloc`, `LsraSameMoves`, `LsraStepInvariant`, `LsraUsesScratch`, `LsraRefused`, `LsraLoopContiguous`, and 12 `test` blocks.
// How: Runs linear scan on text-IR fixtures, validates every allocation against post-alloc verifier/checker rules, compares budget-1 vs unstepped results, and checks interpreter outcome parity.

import helios_ir
import layout
import oct_heap.word
import verify_rel

// Argument 0's boundary values (int32 edges, small counts, a non-number).
LsraTestArgs(): [8]u64 {
    return [HtW(0), HtW(1), HtW(2), HtW(3), HtW(-1), HtW(-2147483648), HtW(2147483647), word.Undefined]
}

// True when `g1` and `g2` run to the same outcome and model state on every boundary input (argument 1 is 5).
LsraSameOutcomes(sys: &System, a: &Arena, g1: &helios_ir.Graph, g2: &helios_ir.Graph): layout.CompileError!bool {
    for x in LsraTestArgs() {
        inputs := HtInputs(x, HtW(5))
        var m1 := try Model.New(a, 7, 20000)
        var m2 := try Model.New(a, 7, 20000)
        o1 := try Run(a, g1, inputs[..], mut m1)
        o2 := try Run(a, g2, inputs[..], mut m2)
        if o1.kind == OutcomeKind.Malformed || o1.kind == OutcomeKind.Unsupported || !o1.Same(&o2) || !m1.SameState(&m2) {
            _ = sys.Print("input {x:x}, fuel exhausted {f1}/{f2}: before n{n1} {w1}, after n{n2} {w2}\n", (x: x, f1: o1.kind == OutcomeKind.OutOfFuel, f2: o2.kind == OutcomeKind.OutOfFuel, n1: o1.node, w1: o1.why, n2: o2.node, w2: o2.why)) else {}
            return false
        }
    }
    return true
}

// True when the allocation verifier and checker accept `l`'s allocation; prints the first finding.
LsraTestValid(sys: &System, a: &Arena, l: &Lsra): layout.CompileError!bool {
    f := l.Func()
    al := l.Alloc()
    if x := try verify_rel.AllocFirstFinding(f, al, a) {
        _ = sys.Print("row {r} at i{i} v{v}\n", (r: u8(x.row), i: x.inst, v: x.vreg)) else {}
        return false
    }
    if y := try verify_rel.AllocCheck(f, al, a) {
        _ = sys.Print("checker {k} at i{i} v{v}\n", (k: u8(y.kind), i: y.inst, v: y.vreg)) else {}
        return false
    }
    return true
}

// The graph of `text` (a text that does not parse fails the test as an internal error).
LsraParse(a: &Arena, text: str): layout.CompileError!helios_ir.Graph from a {
    return ParseGraph(a, text) else { fail layout.CompileError.Internal() }
}

// Allocates `text`'s graph under `abi` in steps of `budget` and returns the pass; fails with `CompileError.Verify`
// unless the allocation passes the rows and the checker and the graph keeps its Outcome.
LsraTestRun(sys: &System, a: &Arena, text: str, abi: helios_ir.Abi, budget: int): layout.CompileError!Lsra from a {
    before := try LsraParse(a, text)
    var g := try LsraParse(a, text)
    l := try LsraRun(mut g, abi, a, budget)
    if !l.IsDone() || !(try LsraTestValid(sys, a, &l)) || !(try LsraSameOutcomes(sys, a, &before, &g)) {
        fail layout.CompileError.Verify()
    }
    return l
}

// The lifted instruction of IR node `n`.
LsraInstOf(f: &helios_ir.MachFunc, n: helios_ir.NodeId): layout.CompileError!u32 {
    for i in 0..f.InstCount() {
        if f.InstAt(Trunc[u32](i)).node == n {
            return Trunc[u32](i)
        }
    }
    fail layout.CompileError.Internal()
}

// True when two allocations of one function agree on every operand, range, move, edge move, stack map and the slot
// count.
LsraSameAlloc(f: &helios_ir.MachFunc, x: &helios_ir.MachAlloc, y: &helios_ir.MachAlloc): bool {
    if x.FrameSlots() != y.FrameSlots() {
        return false
    }
    for ii in 0..f.InstCount() {
        i := Trunc[u32](ii)
        for k in 0..int(f.InstAt(i).nops) {
            if !x.OperandLoc(f, i, k).Same(y.OperandLoc(f, i, k)) {
                return false
            }
        }
        if !LsraSameMoves(x.MovesAt(i * 2), y.MovesAt(i * 2)) || !LsraSameMoves(x.MovesAt(i * 2 + 1), y.MovesAt(i * 2 + 1)) {
            return false
        }
        mx := x.StackMap(i)
        my := y.StackMap(i)
        if x.HasStackMap(i) != y.HasStackMap(i) || mx.Len() != my.Len() {
            return false
        }
        for k in 0..mx.Len() {
            if mx[k].slot != my[k].slot || mx[k].index != my[k].index {
                return false
            }
        }
    }
    for e in 0..f.EdgeCount() {
        if !LsraSameMoves(x.EdgeMoves(Trunc[u32](e)), y.EdgeMoves(Trunc[u32](e))) {
            return false
        }
    }
    for vi in 0..f.VregCount() {
        rx := x.RangesOf(Trunc[u32](vi))
        ry := y.RangesOf(Trunc[u32](vi))
        if rx.Len() != ry.Len() {
            return false
        }
        for k in 0..rx.Len() {
            if rx[k].from != ry[k].from || rx[k].to != ry[k].to || !rx[k].loc.Same(ry[k].loc) {
                return false
            }
        }
    }
    return true
}

// True when two move runs are the same.
LsraSameMoves(x: []helios_ir.MachMove, y: []helios_ir.MachMove): bool {
    if x.Len() != y.Len() {
        return false
    }
    for k in 0..x.Len() {
        if !x[k].src.Same(y[k].src) || !x[k].dst.Same(y[k].dst) || x[k].rep != y[k].rep {
            return false
        }
    }
    return true
}

// True when budget 1 and an unbounded budget give one allocation of `text` under `abi`.
LsraStepInvariant(sys: &System, a: &Arena, text: str, abi: helios_ir.Abi): layout.CompileError!bool {
    one := try LsraTestRun(sys, a, text, abi, 1)
    all := try LsraTestRun(sys, a, text, abi, 1 << 30)
    t1 := helios_ir.MachText(one.Func(), some(one.Alloc()), a) else { return false }
    t2 := helios_ir.MachText(all.Func(), some(all.Alloc()), a) else { return false }
    return t1 == t2 && LsraSameAlloc(one.Func(), one.Alloc(), all.Alloc())
}

// A branch straight to a join: b0 -> b2 is a critical edge.
const LsraCritical: str = """
    b0:
      v0 = Param:T #0x4
      v1 = UnboxInt32:I32 v0
      v2 = ConstInt32:I32 #0x1
      v3 = Int32Lt:B v1, v2
      Branch v3 -> b1, b2
    b1 <- b0:
      v4 = ConstInt32:I32 #0x5
      v5 = Int32Add:I32 v1, v4
      Jump -> b2
    b2 <- b0, b1:
      v6 = Phi:I32 v1, v5
      v7 = BoxInt32:T v6
      Return v7
    """

test "L5-11 linear scan: critical edges are split, so every edge's moves have a place" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    l := try LsraTestRun(sys, &arena, LsraCritical, helios_ir.Abi.Win64, 1000)
    f := l.Func()
    // The split block: four blocks, and no edge from a block with several successors to one with several
    // predecessors.
    Assert(f.BlockCount() == 4)
    for e in 0..f.EdgeCount() {
        ed := f.EdgeAt(Trunc[u32](e))
        Assert(f.BlockAt(ed.from).nsuccs < 2 || f.BlockAt(ed.to).npreds < 2)
    }
    Assert(try LsraStepInvariant(sys, &arena, LsraCritical, helios_ir.Abi.Win64))
}

// v0 (a reference) lives across a may-collect runtime call and is used after it, as the next call's first argument
// and in the frame states.
const LsraAcrossCall: str = """
    b0:
      v0 = Param:T #0x4
      v1 = Param:T #0x5
      v2 = CallRuntime:T v1 #0x3 %0x1 @fs0
      v3 = CallRuntime:T v0, v2 #0x4 %0x1 @fs0
      Return v3
    fs0 = 0 4 - - [v0, v0, v0, v0, v1]
    """

test "L5-11 linear scan: an interval live across a may-collect call is in its slot there and reloaded at its next use" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    for abi in [helios_ir.Abi.Win64, helios_ir.Abi.SysV] {
        l := try LsraTestRun(sys, &arena, LsraAcrossCall, abi, 1000)
        f := l.Func()
        al := l.Alloc()
        call := try LsraInstOf(f, 2)
        next := try LsraInstOf(f, 3)
        across := al.LocationAt(0, helios_ir.PointAfter(call))
        Assert(across.kind == helios_ir.LocKind.Slot)
        // The call's stack map names the slot as a tagged word.
        var mapped := false
        for s in al.StackMap(call) {
            mapped = mapped || (s.slot == across.at && !s.index)
        }
        Assert(mapped)
        // The reload: a move out of the slot before the next call, into its first argument's register.
        arg := al.OperandLoc(f, next, 0)
        Assert(arg.IsReg())
        var reloaded := false
        for m in al.MovesAt(helios_ir.PointBefore(next)) {
            reloaded = reloaded || (m.src.Same(across) && m.dst.Same(arg))
        }
        Assert(reloaded)
        Assert(try LsraStepInvariant(sys, &arena, LsraAcrossCall, abi))
    }
}

// v1 (an int32) and v0 (a reference) live across a shim call that cannot collect.
const LsraAcrossShim: str = """
    b0:
      v0 = Param:T #0x4
      v1 = UnboxInt32:I32 v0
      v2 = CallRuntime:T v0 #0x3 %0x0
      v3 = Int32Add:I32 v1, v1
      v4 = BoxInt32:T v3
      v5 = CallRuntime:T v4, v0 #0x4 %0x0
      Return v5
    """

test "L5-11 linear scan: a non-reference keeps a C-ABI callee-saved register across a non-collecting shim; a reference does not" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    for abi in [helios_ir.Abi.Win64, helios_ir.Abi.SysV] {
        l := try LsraTestRun(sys, &arena, LsraAcrossShim, abi, 1000)
        f := l.Func()
        al := l.Alloc()
        call := try LsraInstOf(f, 2)
        Assert((f.InstAt(call).flags & helios_ir.InstSafepoint) == 0)
        kept := al.LocationAt(1, helios_ir.PointAfter(call))
        Assert(kept.IsReg() && helios_ir.CalleeSavedRegs(abi).Covers(kept.Regs()))
        // Invariant: no reference may live in any register across any shim.
        Assert(al.LocationAt(0, helios_ir.PointAfter(call)).kind == helios_ir.LocKind.Slot)
        Assert(try LsraStepInvariant(sys, &arena, LsraAcrossShim, abi))
    }
}

// A loop whose phis v6 and v7 swap on every back-edge.
const LsraSwapInt: str = """
    b0:
      v0 = Param:T #0x4
      v1 = UnboxInt32:I32 v0
      v2 = ConstInt32:I32 #0x0
      v3 = ConstInt32:I32 #0x1
      v4 = ConstInt32:I32 #0x2
      Jump -> b1
    b1 <- b0, b2:
      v5 = Phi:I32 v2, v8
      v6 = Phi:I32 v3, v7
      v7 = Phi:I32 v4, v6
      v9 = Int32Lt:B v5, v1
      Branch v9 -> b2, b3
    b2 <- b1:
      v8 = Int32Add:I32 v5, v3
      Jump -> b1
    b3 <- b1:
      v10 = Int32Sub:I32 v6, v7
      v11 = BoxInt32:T v10
      Return v11
    """

// The same swap over doubles.
const LsraSwapFloat: str = """
    b0:
      v0 = Param:T #0x4
      v1 = UnboxInt32:I32 v0
      v2 = ConstInt32:I32 #0x0
      v3 = ConstInt32:I32 #0x1
      v4 = ConstFloat64:F64 #0x3ff0000000000000
      v12 = ConstFloat64:F64 #0x4000000000000000
      Jump -> b1
    b1 <- b0, b2:
      v5 = Phi:I32 v2, v8
      v6 = Phi:F64 v4, v7
      v7 = Phi:F64 v12, v6
      v9 = Int32Lt:B v5, v1
      Branch v9 -> b2, b3
    b2 <- b1:
      v8 = Int32Add:I32 v5, v3
      Jump -> b1
    b3 <- b1:
      v10 = Float64Sub:F64 v6, v7
      v11 = BoxFloat64:T v10
      Return v11
    """

// True when some edge's moves go through `scratch`.
LsraUsesScratch(l: &Lsra, scratch: helios_ir.Location): bool {
    f := l.Func()
    for e in 0..f.EdgeCount() {
        for m in l.Alloc().EdgeMoves(Trunc[u32](e)) {
            if m.dst.Same(scratch) || m.src.Same(scratch) {
                return true
            }
        }
    }
    return false
}

test "L5-11 linear scan: phis that swap are resolved by parallel moves breaking the cycle with r11 and xmm15" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    ints := try LsraTestRun(sys, &arena, LsraSwapInt, helios_ir.Abi.Win64, 1000)
    Assert(LsraUsesScratch(&ints, helios_ir.Location.InGpr(helios_ir.Gpr.R11)))
    floats := try LsraTestRun(sys, &arena, LsraSwapFloat, helios_ir.Abi.SysV, 1000)
    Assert(LsraUsesScratch(&floats, helios_ir.Location.InXmm(helios_ir.XmmScratch)))
    Assert(try LsraStepInvariant(sys, &arena, LsraSwapInt, helios_ir.Abi.Win64))
    Assert(try LsraStepInvariant(sys, &arena, LsraSwapFloat, helios_ir.Abi.SysV))
}

// A JS call with values live across it, a division (rax, rdx), a variable shift (rcx), a double across a shim, an
// allocation (a safepoint that is no call) and a poll.
const LsraFixed: str = """
    b0:
      v0 = Param:T #0x4
      v1 = Param:T #0x5
      v2 = UnboxInt32:I32 v0
      v3 = UnboxInt32:I32 v1
      v4 = Int32Div:I32 v2, v3
      v5 = Int32Mod:I32 v3, v2
      v6 = Int32Shl:I32 v4, v5
      v7 = Int32ToFloat64:F64 v6
      v8 = CallRuntime:T v1 #0x3 %0x0
      v9 = Float64Add:F64 v7, v7
      v10 = CallJs:T v0, v1, v8 @fs0
      v11 = AllocObject:X #0x7
      v12 = Int32Add:I32 v6, v2
      v13 = BoxInt32:T v12
      v14 = BoxFloat64:T v9
      v15 = BoxIndex:T v11 #0x1
      v16 = CallRuntime:T v13, v14, v15, v10, v0 #0x5 %0x1 @fs0
      Return v16
    fs0 = 0 4 - - [v0, v0, v1, v1, v2]
    """

test "L5-11 linear scan: fixed registers of division, shifts and calls; JS calls spill everything (J18)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    for abi in [helios_ir.Abi.Win64, helios_ir.Abi.SysV] {
        l := try LsraTestRun(sys, &arena, LsraFixed, abi, 1000)
        f := l.Func()
        al := l.Alloc()
        div := try LsraInstOf(f, 4)
        Assert(al.OperandLoc(f, div, 0).Same(helios_ir.Location.InGpr(helios_ir.Gpr.Rax)))
        divisor := al.OperandLoc(f, div, 1)
        // The divisor has to be ready before the instruction and survive its rax/rdx writes.
        Assert(divisor.kind == helios_ir.LocKind.Gpr && divisor.Same(al.LocationAt(3, helios_ir.PointBefore(div))))
        Assert(!divisor.Same(helios_ir.Location.InGpr(helios_ir.Gpr.Rax)) && !divisor.Same(helios_ir.Location.InGpr(helios_ir.Gpr.Rdx)))
        Assert(al.OperandLoc(f, try LsraInstOf(f, 5), 2).Same(helios_ir.Location.InGpr(helios_ir.Gpr.Rdx)))
        shift := try LsraInstOf(f, 6)
        count := helios_ir.Location.InGpr(helios_ir.Gpr.Rcx)
        Assert(al.OperandLoc(f, shift, 1).Same(count) && al.LocationAt(5, helios_ir.PointBefore(shift)).Same(count))
        Assert(!al.OperandLoc(f, shift, 2).Same(count))
        js := try LsraInstOf(f, 10)
        for v in [u32(0), 2, 6, 9] {
            Assert(!al.LocationAt(v, helios_ir.PointAfter(js)).IsReg())
        }
        shim := try LsraInstOf(f, 16)
        regs := if abi == helios_ir.Abi.Win64 {
            [helios_ir.Gpr.Rdx, helios_ir.Gpr.R8, helios_ir.Gpr.R9]
        } else {
            [helios_ir.Gpr.Rsi, helios_ir.Gpr.Rdx, helios_ir.Gpr.Rcx]
        }
        for k, r in regs {
            Assert(al.OperandLoc(f, shim, k).Same(helios_ir.Location.InGpr(r)))
        }
        if abi == helios_ir.Abi.Win64 {
            Assert(al.OperandLoc(f, shim, 3).kind == helios_ir.LocKind.Slot && al.OperandLoc(f, shim, 4).kind == helios_ir.LocKind.Slot)
        } else {
            Assert(al.OperandLoc(f, shim, 3).Same(helios_ir.Location.InGpr(helios_ir.Gpr.R8)))
            Assert(al.OperandLoc(f, shim, 4).Same(helios_ir.Location.InGpr(helios_ir.Gpr.R9)))
        }
        Assert(try LsraStepInvariant(sys, &arena, LsraFixed, abi))
    }
}

test "L5-11 linear scan: a shared shift input needs one rcx and a late allocation input is rooted" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    text := """
        b0:
          v0 = Param:T #0x4
          v1 = UnboxInt32:I32 v0
          v2 = Int32Shl:I32 v1, v1
          v3 = BoxInt32:T v2
          v4 = AllocCell:X v3
          v5 = BoxIndex:T v4 #0x1
          Return v5
        """
    for abi in [helios_ir.Abi.Win64, helios_ir.Abi.SysV] {
        var g := try LsraParse(&arena, text)
        l := try LsraRun(mut g, abi, &arena, 1)
        Assert(try LsraTestValid(sys, &arena, &l))
        f := l.Func()
        al := l.Alloc()
        shift := try LsraInstOf(f, 2)
        rcx := helios_ir.Location.InGpr(helios_ir.Gpr.Rcx)
        Assert(al.OperandLoc(f, shift, 0).Same(rcx) && al.OperandLoc(f, shift, 1).Same(rcx))
        Assert(!al.OperandLoc(f, shift, 2).Same(rcx))
        alloc := try LsraInstOf(f, 4)
        loc := al.OperandLoc(f, alloc, 0)
        Assert(f.Operands(alloc)[0].pos == helios_ir.OperandPos.Late)
        Assert(loc.kind == helios_ir.LocKind.Slot)
        roots := al.StackMap(alloc)
        Assert(roots.Len() == 1 && roots[0].slot == loc.at && !roots[0].index)
    }
}

// Sixteen int32 values live across a loop: more than the general registers.
const LsraPressure: str = """
    b0:
      v0 = Param:T #0x4
      v1 = UnboxInt32:I32 v0
      v2 = Int32Add:I32 v1, v1
      v3 = Int32Add:I32 v2, v1
      v4 = Int32Add:I32 v3, v1
      v5 = Int32Add:I32 v4, v1
      v6 = Int32Add:I32 v5, v1
      v7 = Int32Add:I32 v6, v1
      v8 = Int32Add:I32 v7, v1
      v9 = Int32Add:I32 v8, v1
      v10 = Int32Add:I32 v9, v1
      v11 = Int32Add:I32 v10, v1
      v12 = Int32Add:I32 v11, v1
      v13 = Int32Add:I32 v12, v1
      v14 = Int32Add:I32 v13, v1
      v15 = Int32Add:I32 v14, v1
      v16 = Int32Add:I32 v15, v1
      v17 = ConstInt32:I32 #0x0
      v18 = ConstInt32:I32 #0x1
      Jump -> b1
    b1 <- b0, b2:
      v19 = Phi:I32 v17, v21
      v20 = Int32Lt:B v19, v1
      Branch v20 -> b2, b3
    b2 <- b1:
      v21 = Int32Add:I32 v19, v18
      Jump -> b1
    b3 <- b1:
      v22 = Int32Add:I32 v2, v3
      v23 = Int32Add:I32 v22, v4
      v24 = Int32Add:I32 v23, v5
      v25 = Int32Add:I32 v24, v6
      v26 = Int32Add:I32 v25, v7
      v27 = Int32Add:I32 v26, v8
      v28 = Int32Add:I32 v27, v9
      v29 = Int32Add:I32 v28, v10
      v30 = Int32Add:I32 v29, v11
      v31 = Int32Add:I32 v30, v12
      v32 = Int32Add:I32 v31, v13
      v33 = Int32Add:I32 v32, v14
      v34 = Int32Add:I32 v33, v15
      v35 = Int32Add:I32 v34, v16
      v36 = Int32Add:I32 v35, v19
      v37 = BoxInt32:T v36
      Return v37
    """

test "L5-11 linear scan: under register pressure some intervals are spilled whole and the result stays valid" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    l := try LsraTestRun(sys, &arena, LsraPressure, helios_ir.Abi.Win64, 1000)
    Assert(l.Alloc().FrameSlots() > 0)
    Assert(try LsraStepInvariant(sys, &arena, LsraPressure, helios_ir.Abi.Win64))
}

// True when allocating `text`'s graph fails with the given compile error.
LsraRefused(a: &Arena, text: str, kind: layout.CompileErrorKind): layout.CompileError!bool {
    var g := try LsraParse(a, text)
    return match LsraRun(mut g, helios_ir.Abi.Win64, a, 1000) {
        ok(_) { false }
        err(e) { e.kind == kind }
    }
}

test "L5-11 linear scan: shapes it cannot allocate fail as compile errors, never panics (G1)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    unsupported := layout.CompileErrorKind.Unsupported
    bad := layout.CompileErrorKind.Internal
    // A fast-path call passing one value twice: one vreg in two fixed registers at one point.
    Assert(try LsraRefused(&arena, "b0:\n  v0 = Param:T #0x4\n  v1 = Param:T #0x5\n  v2 = CallFast:T v0, v1, v1, v1 #0x0 %0xf\n  Return v2\n", unsupported))
    Assert(try LsraRefused(&arena, "b0:\n  v0 = Param:T #0x4\n  v1 = CallRuntime:T v0, v0 #0x3 %0x0\n  Return v1\n", unsupported))
    // The dividend's early rax location cannot also serve as the late divisor's register.
    Assert(try LsraRefused(&arena, "b0:\n  v0 = Param:T #0x4\n  v1 = UnboxInt32:I32 v0\n  v2 = Int32Div:I32 v1, v1\n  v3 = BoxInt32:T v2\n  Return v3\n", unsupported))
    // A vector value needs a wider home than the scalar spill allocator provides.
    Assert(try LsraRefused(&arena, "b0:\n  v0 = ConstInt32:I32 #0x1\n  v1 = VecSplat:V v0 #0x0\n  v2 = VecReduceAdd:I32 v1 #0x0\n  v3 = BoxInt32:T v2\n  Return v3\n", unsupported))
    // Malformed IR must not put an XMM value in a general fixed register or relabel a phi's incoming word.
    Assert(try LsraRefused(&arena, "b0:\n  v0 = ConstFloat64:F64 #0x3ff0000000000000\n  Return v0\n", unsupported))
    Assert(try LsraRefused(&arena, "b0:\n  v0 = ConstInt32:I32 #0x1\n  Jump -> b1\nb1 <- b0:\n  v1 = Phi:F64 v0\n  v2 = BoxFloat64:T v1\n  Return v2\n", bad))
    // A use of a detached node no def reaches.
    Assert(try LsraRefused(&arena, "b0:\n  v0 = Param:T #0x4\n  v1 = UnboxInt32:I32 v0\n  v2 = BoxInt32:T v3\n  Return v2\nfloating:\n  v3 = Int32Add:I32 v1, v1\n", bad))
    // An `Addr` live across an allocation (violates pre-allocation lowering invariants).
    Assert(try LsraRefused(&arena, "b0:\n  v0 = Param:T #0x4\n  v1 = UnboxIndex:X v0\n  v2 = DecodeIndex:A v1\n  v3 = AllocObject:X #0x7\n  v4 = LoadRaw:I32 v2 #0x8\n  v5 = BoxInt32:T v4\n  Return v5\n", bad))
    // A use before its def in its own block: in the entry, and in a later block (no value is live into its own
    // definition's block).
    Assert(try LsraRefused(&arena, "b0:\n  v0 = Param:T #0x4\n  v1 = UnboxInt32:I32 v0\n  v2 = Int32Add:I32 v1, v3\n  v3 = Int32Add:I32 v1, v1\n  v4 = BoxInt32:T v2\n  Return v4\n", bad))
    Assert(try LsraRefused(&arena, "b0:\n  v0 = Param:T #0x4\n  v1 = UnboxInt32:I32 v0\n  Jump -> b1\nb1 <- b0:\n  v2 = Int32Add:I32 v1, v3\n  v3 = Int32Add:I32 v1, v1\n  v4 = BoxInt32:T v2\n  Return v4\n", bad))
    // A use in one arm of a value defined in the other: live into the entry along the arm that skips the def.
    Assert(try LsraRefused(&arena, "b0:\n  v0 = Param:T #0x4\n  v1 = UnboxInt32:I32 v0\n  v2 = ConstInt32:I32 #0x1\n  v3 = Int32Lt:B v1, v2\n  Branch v3 -> b1, b2\nb1 <- b0:\n  v4 = Int32Add:I32 v1, v1\n  Jump -> b3\nb2 <- b0:\n  Jump -> b3\nb3 <- b1, b2:\n  v5 = Int32Add:I32 v4, v1\n  v6 = BoxInt32:T v5\n  Return v6\n", bad))
}

// v0 (a reference) crosses a may-collect call in its slot; the check after it names v0 only in its frame state, and
// the next real use is the second call's first argument.
const LsraStateOnly: str = """
    b0:
      v0 = Param:T #0x4
      v1 = Param:T #0x5
      v2 = CallRuntime:T v1 #0x3 %0x1 @fs0
      v3 = CheckTag:- v2 #0x0 !Int32 @fs1
      v4 = CallRuntime:T v0 #0x4 %0x1 @fs1
      Return v4
    fs0 = 0 4 - - [v0, v0, v1, v1, -]
    fs1 = 0 4 - - [v0, v0, v2, v2, -]
    """

test "L5-11 linear scan: a frame-state mention reads the value where it is, with no reload (5.9)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    for abi in [helios_ir.Abi.Win64, helios_ir.Abi.SysV] {
        l := try LsraTestRun(sys, &arena, LsraStateOnly, abi, 1000)
        f := l.Func()
        al := l.Alloc()
        chk := try LsraInstOf(f, 3)
        next := try LsraInstOf(f, 4)
        slot := al.LocationAt(0, helios_ir.PointAfter(try LsraInstOf(f, 2)))
        Assert(slot.kind == helios_ir.LocKind.Slot)
        // The check's frame-state operands naming v0 (its operands 1 and 2, after its input) read the slot.
        Assert(f.Operands(chk)[1].vreg == 0 && f.Operands(chk)[2].vreg == 0)
        Assert(al.OperandLoc(f, chk, 1).Same(slot) && al.OperandLoc(f, chk, 2).Same(slot))
        Assert(al.LocationAt(0, helios_ir.PointBefore(chk)).Same(slot))
        // No move reads v0's slot at the check; the one reload is into the next call's first argument register.
        for m in al.MovesAt(helios_ir.PointBefore(chk)) {
            Assert(!m.src.Same(slot))
        }
        arg := al.OperandLoc(f, next, 0)
        var reloaded := false
        for m in al.MovesAt(helios_ir.PointBefore(next)) {
            reloaded = reloaded || (m.src.Same(slot) && m.dst.Same(arg))
        }
        Assert(reloaded)
        Assert(try LsraStepInvariant(sys, &arena, LsraStateOnly, abi))
    }
}

// A counted loop with an accumulator: on the back edge v8 (i + 1) feeds v4 (i) and v7 (s + i) feeds v5 (s). v8 is
// made while v4 is still live, so it cannot share v4's register; v7 is made when both are dead.
const LsraPhiHint: str = """
    b0:
      v0 = Param:T #0x4
      v1 = UnboxInt32:I32 v0
      v2 = ConstInt32:I32 #0x0
      v3 = ConstInt32:I32 #0x1
      Jump -> b1
    b1 <- b0, b2:
      v4 = Phi:I32 v2, v8
      v5 = Phi:I32 v2, v7
      v6 = Int32Lt:B v4, v1
      Branch v6 -> b2, b3
    b2 <- b1:
      v8 = Int32Add:I32 v4, v3
      v7 = Int32Add:I32 v5, v4
      Jump -> b1
    b3 <- b1:
      v9 = BoxInt32:T v5
      Return v9
    """

test "L5-11 linear scan: a value passed to a phi takes the phi's register when it is free there (no back-edge move)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    for abi in [helios_ir.Abi.Win64, helios_ir.Abi.SysV] {
        l := try LsraTestRun(sys, &arena, LsraPhiHint, abi, 1000)
        f := l.Func()
        al := l.Alloc()
        // The header (machine block 1, IR block b1) and its back edge from the latch (IR block b2).
        Assert(f.BlockAt(1).ir_block == 1)
        sv := f.Params(1)[1]
        s := al.LocationAt(sv, helios_ir.PointBefore(f.BlockAt(1).insts_at))
        Assert(s.IsReg())
        var back := false
        for e in 0..f.EdgeCount() {
            ed := f.EdgeAt(Trunc[u32](e))
            if ed.to == 1 && f.BlockAt(ed.from).ir_block == 2 {
                back = true
                // v7 (s + i) is made in v5's register, so the back edge moves nothing into it.
                Assert(al.LocationAt(f.EdgeArgs(Trunc[u32](e))[1], helios_ir.PointBefore(f.BlockAt(ed.from).insts_at + f.BlockAt(ed.from).ninsts - 1)).Same(s))
                for m in al.EdgeMoves(Trunc[u32](e)) {
                    Assert(!m.dst.Same(s))
                }
            }
        }
        Assert(back)
        Assert(try LsraStepInvariant(sys, &arena, LsraPhiHint, abi))
    }
}

// A fast-path call with nine distinct operands (closure, this, seven arguments, one a constant): five argument
// registers, then the stack.
const LsraFastCall: str = """
    b0:
      v0 = Param:T #0x0
      v1 = Param:T #0x3
      v2 = Param:T #0x4
      v3 = Param:T #0x5
      v4 = UnboxInt32:I32 v2
      v5 = BoxInt32:T v4
      v6 = ConstTagged:T #0x7
      v7 = Int32Add:I32 v4, v4
      v8 = BoxInt32:T v7
      v9 = Param:T #0x6
      v10 = Param:T #0x7
      v11 = CallFast:T v0, v1, v2, v3, v5, v6, v8, v9, v10 #0x0 %0xf @fs0
      Return v11
    fs0 = 0 4 - - [v0, v0, v1, v1, v4]
    """

test "L5-11 linear scan: a fast-path call's closure, this and arguments go to 5.6's registers, then the stack" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    l := try LsraTestRun(sys, &arena, LsraFastCall, helios_ir.Abi.SysV, 1000)
    f := l.Func()
    al := l.Alloc()
    call := try LsraInstOf(f, 11)
    regs := [helios_ir.Gpr.R10, helios_ir.Gpr.Rdi, helios_ir.Gpr.Rsi, helios_ir.Gpr.Rdx, helios_ir.Gpr.Rcx, helios_ir.Gpr.R8, helios_ir.Gpr.R9]
    for k, r in regs {
        Assert(al.OperandLoc(f, call, k).Same(helios_ir.Location.InGpr(r)))
    }
    Assert(al.OperandLoc(f, call, 7).kind == helios_ir.LocKind.Slot && al.OperandLoc(f, call, 8).kind == helios_ir.LocKind.Slot)
    Assert(try LsraStepInvariant(sys, &arena, LsraFastCall, helios_ir.Abi.SysV))
}

// A loop (b1, b2, b3) with an early exit (b2 -> b5) besides its normal one (b1 -> b4): reverse post-order puts exit
// blocks between the loop's blocks.
const LsraLoopOrder: str = """
    b0:
      v0 = Param:T #0x4
      v1 = UnboxInt32:I32 v0
      v2 = ConstInt32:I32 #0x0
      v3 = ConstInt32:I32 #0x1
      v4 = ConstInt32:I32 #0x5
      Jump -> b1
    b1 <- b0, b3:
      v5 = Phi:I32 v2, v8
      v6 = Int32Lt:B v5, v1
      Branch v6 -> b2, b4
    b2 <- b1:
      v7 = Int32Lt:B v5, v4
      Branch v7 -> b3, b5
    b3 <- b2:
      v8 = Int32Add:I32 v5, v3
      Jump -> b1
    b4 <- b1:
      v9 = Int32Add:I32 v5, v4
      Jump -> b6
    b5 <- b2:
      v10 = Int32Sub:I32 v5, v4
      Jump -> b6
    b6 <- b4, b5:
      v11 = Phi:I32 v9, v10
      v12 = BoxInt32:T v11
      Return v12
    """

// True when the loop's blocks 1, 2 and 3 are contiguous in `order` (`order[k]` the k-th block).
LsraLoopContiguous(order: []helios_ir.BlockId): bool {
    for k, b in order {
        if b == 1 {
            return k + 2 < order.Len() && order[k + 1] != 1 && order[k + 1] <= 3 && order[k + 2] <= 3 && order[k + 2] >= 2
        }
    }
    return false
}

test "L5-11 linear scan: blocks in reverse post-order with each loop contiguous after its header" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    // Plain reverse post-order interleaves the exits, so the test sees the loop order's work.
    g := try LsraParse(&arena, LsraLoopOrder)
    rpo := try helios_ir.ComputeRpo(&g, &arena)
    Assert(!LsraLoopContiguous(rpo.order))
    l := try LsraTestRun(sys, &arena, LsraLoopOrder, helios_ir.Abi.Win64, 1000)
    f := l.Func()
    var order := List[helios_ir.BlockId].New(&arena)
    for b in 0..f.BlockCount() {
        try order.Push(f.BlockAt(Trunc[u32](b)).ir_block)
    }
    Assert(order[0] == 0 && order[1] == 1 && LsraLoopContiguous(order.Items()))
    Assert(try LsraStepInvariant(sys, &arena, LsraLoopOrder, helios_ir.Abi.Win64))
}
