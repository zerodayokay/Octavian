// Why: Measures compile-time scaling of loop analysis and O1 machine-form lifting on a deep nested loop graph.
// What: `LoopBenchDepth`, `LoopBenchAdds`, `LoopBenchBuffer`, `LoopBenchRun`, `LoopBenchBuild`, `LoopBenchRepeat`, and 1 benchmark `test` block.
// How: Constructs an 8-deep loop nest with 256 chained adds in a stack-backed `mem.Fixed` arena, computes order, dominators, and loop tree, and runs `MachLift`.

import helios_ir
import layout
import std.mem
import std.testing

const LoopBenchDepth: int = 8
const LoopBenchAdds: int = 256
const LoopBenchBuffer: int = 512 * 1024

// b0 -> h0 -> ... -> h7 -> body -> latch7 -> h7; header d's other edge leaves to latch d-1 (h0's to the return). The
// number of loops built, or -1 when the arena ran out.
LoopBenchRun(a: &Arena): int {
    var g := helios_ir.Graph.New(a)
    LoopBenchBuild(mut g) else { return -1 }
    rpo := helios_ir.ComputeRpo(&g, a) else { return -1 }
    dom := helios_ir.ComputeDominators(&g, &rpo, a) else { return -1 }
    tree := LoopTree.Build(&g, &rpo, &dom, a) else { return -1 }
    f := helios_ir.MachLift(&g, rpo.order[..], helios_ir.Abi.Win64, a) else { return -1 }
    return if f.InstCount() > LoopBenchAdds { tree.Count() } else { -1 }
}

LoopBenchBuild(g: mut helios_ir.Graph): layout.CompileError!void {
    d := LoopBenchDepth
    b0 := try g.AddBlock()
    var h := [helios_ir.NoBlock; LoopBenchDepth]
    var latch := [helios_ir.NoBlock; LoopBenchDepth]
    for k in 0..d {
        h[k] = try g.AddBlock()
    }
    body := try g.AddBlock()
    for k in 0..d {
        latch[k] = try g.AddBlock()
    }
    ret := try g.AddBlock()
    p := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    n := try g.Add(b0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [p][..])
    c0 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    c1 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    _ = try g.SetJump(b0, h[0])
    var phi := [helios_ir.NoNode; LoopBenchDepth]
    for k in 0..d {
        phi[k] = try g.AddPhi(h[k], helios_ir.Rep.Int32)
        lt := try g.Add(h[k], helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [phi[k], n][..])
        down := if k + 1 < d { h[k + 1] } else { body }
        out := if k == 0 { ret } else { latch[k - 1] }
        _ = try g.SetBranch(h[k], lt, down, out)
    }
    var x := phi[d - 1]
    for _ in 0..LoopBenchAdds {
        x = try g.Add(body, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [x, n][..])
    }
    _ = try g.SetJump(body, latch[d - 1])
    for k in 0..d {
        next := try g.Add(latch[k], helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [phi[k], c1][..])
        _ = try g.SetJump(latch[k], h[k])
        above := if k == 0 { b0 } else { h[k - 1] }
        try g.SetInput(phi[k], g.PredIndex(h[k], above) else { 0 }, c0)
        try g.SetInput(phi[k], g.PredIndex(h[k], latch[k]) else { 0 }, next)
    }
    r := try g.Add(ret, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [phi[0]][..])
    _ = try g.SetReturn(ret, r)
}

LoopBenchRepeat(n: int) {
    // Zeroed once: the repetitions reuse it, so the timing is the analyses', not the fill's.
    var buf: [LoopBenchBuffer]u8 = [0; LoopBenchBuffer]
    for _ in 0..n {
        f := mem.Fixed.New(mut buf[..])
        var a := Arena.NewIn(f.Alloc()) else { return }
        // INVARIANT LB1: the buffer holds one repetition; a short run would time less than it claims.
        Assert(LoopBenchRun(&a) == LoopBenchDepth)
        a.Free()
    }
}

test "review bench: loop tree and O1 lift of an 8-deep nest with 256 adds" {
    testing.Bench(LoopBenchRepeat)
}
