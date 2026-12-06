// Why: Graph building must scale cleanly on large functions without quadratic frame-state interning or slow liveness convergence.
// What: Frame-state/liveness complexity test on a 1,000-bytecode function and a 256-bytecode nested-loop build benchmark (BldEmitBig, BldBenchBuild).
// How: Verifies at most one frame state per bytecode plus back-edge polls, bounds liveness sweeps by loop depth + 2, and benchmarks full build phases inside a fixed stack arena.

import helios_ir
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import std.mem
import std.testing

/// A two-deep loop nest whose inner body is `n` guarded adds in a `try`, A = 1, registers r2 to r5:
/// `LdInt r2, 0; L1: Lt r3, r2, r1; JmpFalse r3, X1; LdInt r4, 0; L2: Lt r3, r4, r1; JmpFalse r3, X2;
/// [try: AddImm r5, r5, 1 (n times)] AddImm r4, r4, 1; Loop L2; X2: AddImm r2, r2, 1; Loop L1; X1: Return r2;
/// H: Return r5`. 12 + n instructions.
BldEmitBig(cb: mut lumen.CodeBuilder, n: int): lumen.LumenError!void {
    cb.SetRegisters(4, 4)
    s := try cb.AllocSlot(sem.SlotKind.Arith)
    c := try cb.AllocSlot(sem.SlotKind.Compare)
    l := try cb.AllocSlot(sem.SlotKind.Loop)
    l1 := try cb.NewLabel()
    x1 := try cb.NewLabel()
    l2 := try cb.NewLabel()
    x2 := try cb.NewLabel()
    t0 := try cb.NewLabel()
    t1 := try cb.NewLabel()
    h := try cb.NewLabel()
    try cb.AddHandler(t0, t1, h, lumen.HandlerKind.Catch)
    _ = try cb.Emit(ops.Op.LdInt, [lumen.OpReg(2), lumen.OpImm(0)][..])
    try cb.BindLabel(l1)
    _ = try cb.Emit(ops.Op.Lt, [lumen.OpReg(3), lumen.OpReg(2), lumen.OpReg(1), lumen.OpSlot(c)][..])
    _ = try cb.EmitCondJump(ops.Op.JmpFalse, 3, x1)
    _ = try cb.Emit(ops.Op.LdInt, [lumen.OpReg(4), lumen.OpImm(0)][..])
    try cb.BindLabel(l2)
    _ = try cb.Emit(ops.Op.Lt, [lumen.OpReg(3), lumen.OpReg(4), lumen.OpReg(1), lumen.OpSlot(c)][..])
    _ = try cb.EmitCondJump(ops.Op.JmpFalse, 3, x2)
    try cb.BindLabel(t0)
    for _ in 0..n {
        _ = try cb.Emit(ops.Op.AddImm, [lumen.OpReg(5), lumen.OpReg(5), lumen.OpImm(1), lumen.OpSlot(s)][..])
    }
    try cb.BindLabel(t1)
    _ = try cb.Emit(ops.Op.AddImm, [lumen.OpReg(4), lumen.OpReg(4), lumen.OpImm(1), lumen.OpSlot(s)][..])
    _ = try cb.EmitLoop(l2, l)
    try cb.BindLabel(x2)
    _ = try cb.Emit(ops.Op.AddImm, [lumen.OpReg(2), lumen.OpReg(2), lumen.OpImm(1), lumen.OpSlot(s)][..])
    _ = try cb.EmitLoop(l1, l)
    try cb.BindLabel(x1)
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(2)][..])
    try cb.BindLabel(h)
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(5)][..])
}

test "L5-04 cost: on 1,000 bytecodes, one frame state per bytecode at most and liveness in loop depth + 2 sweeps" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var cb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    try BldEmitBig(mut cb, 988)
    rec := try cb.Build()
    profs := try BldProfiles(&arena, 3, true)
    var g := helios_ir.Graph.New(&arena)
    var b := Builder.New(&arena, CompileInput(rec: &rec, profiles: profs[..]), BuildFrame.Outer())
    try b.EnterDefault(mut g)
    var p := BuildPass.New(&arena, b, BldIntHook(unused: 0), BldCells(held: BuildNoCell), 0)
    // One unit at a time, counting the liveness phase's (one block of a sweep each).
    var live := 0
    for p.phase != BldPhase.Done {
        if p.phase == BldPhase.Live {
            live += 1
        }
        _ = try p.Step(mut g, 1)
    }
    nb := p.Builder().Cfg().BlockCount()
    Assert(live % nb == 0 && live / nb <= 2 + 2 && BldLiveAgrees(p.Builder().Cfg()))
    // Each add's guards share its eager state; the stub's calls (the compares) have one lazy state each; each
    // back-edge poll one state; the jumps none. At most one per bytecode.
    Assert(g.FrameStateCount() <= 1000)
}

// The arena buffer of one benchmark repetition.
// Benchmarks receive no `System` to allocate from the heap, so the arena wraps a
// `mem.Fixed` allocator on a stack buffer sized for one repetition.
const BldBenchBuffer: int = 1024 * 1024

// Builds the benchmark function (`BldEmitBig` with 244 adds, 256 bytecodes) n times in a fresh arena each.
BldBenchBuild(n: int) {
    var buf: [BldBenchBuffer]u8 = [0; BldBenchBuffer]
    for _ in 0..n {
        f := mem.Fixed.New(mut buf[..])
        var a := Arena.NewIn(f.Alloc()) else { return }
        built := BldBenchOnce(&a)
        // INVARIANT BB1: the buffer holds one build; a failed build would time less than it claims.
        Assert(built)
        a.Free()
    }
}

// One build of the benchmark function in `a`: true when it built.
BldBenchOnce(a: &Arena): bool {
    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 1)
    BldEmitBig(mut cb, 244) else { return false }
    rec := cb.Build() else { return false }
    profs := BldProfiles(a, 3, true) else { return false }
    var g := helios_ir.Graph.New(a)
    var b := Builder.New(a, CompileInput(rec: &rec, profiles: profs[..]), BuildFrame.Outer())
    b.EnterDefault(mut g) else { return false }
    var p := BuildPass.New(a, b, BldIntHook(unused: 0), BldCells(held: BuildNoCell), 0)
    _ = RunStepped(mut p, mut g, DefaultStepBudget) else { return false }
    return true
}

test "L5-04 bench: build a 256-bytecode loop nest with a try (prepass, build, cleanup)" {
    testing.Bench(BldBenchBuild)
}
