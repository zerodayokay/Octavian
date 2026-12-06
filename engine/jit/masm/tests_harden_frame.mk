// Why: Verifies guarded Helios code buffers (`HeliosFrameCode` and `FrameKindHelios` prologues) enforce frame-manipulation protection without altering emitted prologue, `AdjustSp`, or cold-tail bytes.
// What: Tests comparing guarded vs unguarded Helios frame emissions and confirming protection activates for generic assemblers and entry factories.
// How: Emits identical Helios frames of sizes `8`, `136`, and `4104` through guarded and unguarded assemblers and checks byte-for-byte equality and post-prologue guard behavior.

import layout
import oct_platform.cpu
import masm_x64

test "masm L-420 R3: guarded Helios frame preserves prologue, stack adjustments and cold-tail bytes" (sys: &System) {
    a := sys.arena
    features := cpu.FeatureSet.Baseline
    for size in [8, 136, 4104] {
        var guarded := HeliosFrameCode(a, features)
        var plain := masm_x64.Asm.NewFor(a, features)
        var gf := Frame.New(layout.FrameKindHelios)
        var pf := Frame.New(layout.FrameKindHelios)
        gf.Prologue(mut guarded, 1, size)
        pf.Prologue(mut plain, 1, size)
        gf.AdjustSp(mut guarded, -32)
        pf.AdjustSp(mut plain, -32)
        gf.AdjustSp(mut guarded, 32)
        pf.AdjustSp(mut plain, 32)
        gf.Tail(mut guarded)
        pf.Tail(mut plain)
        try guarded.enc.Finish()
        try plain.enc.Finish()
        g := guarded.enc.Bytes()
        p := plain.enc.Bytes()
        Assert(g.Len() > 0 && g.Len() == p.Len())
        for i in 0..g.Len() {
            Assert(g[i] == p[i])
        }
    }
}

test "masm L-420 R3: Helios prologue enables protection even for a generic assembler" (sys: &System) {
    var code := masm_x64.Asm.NewFor(sys.arena, cpu.FeatureSet.Baseline)
    var f := Frame.New(layout.FrameKindHelios)
    f.Prologue(mut code, 1, 8)
    Assert(code.enc.Failure() == Fault.None)
    at := code.enc.Offset()
    code.enc.MovRR(Width.W64, Gpr.R14, Gpr.Rax)
    Assert(code.enc.Failure() == Fault.PinnedWrite && code.enc.Offset() == at)
}

test "masm L-420 R3: Helios factory protects entry emission before the prologue" (sys: &System) {
    var code := HeliosFrameCode(sys.arena, cpu.FeatureSet.Baseline)
    code.enc.MovRR(Width.W64, Gpr.Rbp, Gpr.Rsp)
    Assert(code.enc.Failure() == Fault.PinnedWrite && code.enc.Offset() == 0)
}
