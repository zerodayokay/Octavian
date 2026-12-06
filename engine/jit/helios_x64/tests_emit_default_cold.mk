// Why: verifies that default Helios prologue cold unwind/limit return PCs align
// exactly with the GC stack-map table entries expected by the collector.
// What: 1 test verifying closure-only stack maps at all 3 cold shim return PCs.
// How: emits a default frame with branch relaxation, adds cold return PCs to
// SmapBuild, and asserts exact call-instruction offsets and map lookups.

import helios_ir
import layout
import oct_heap.stack
import oct_platform.cpu
import masm
import masm_x64

test "HX20 default cold CT3.2: each finalized shim return PC has exactly the tagged closure map" (sys: &System) {
    a := sys.arena
    var code := masm.HeliosFrameCode(a, cpu.FeatureSet.Baseline)
    var frame := masm.Frame.New(layout.FrameKindHelios)
    frame.PrologueHeliosDefault(mut code, 19, 24)
    // Force relaxation before the cold tails, so only final return-PC offsets are meaningful.
    jump := code.enc.NewLabel()
    cont := code.enc.NewLabel()
    code.enc.Bind(jump)
    code.enc.JmpRelax(cont)
    code.enc.Nop(130)
    code.enc.Bind(cont)
    returns := frame.TailHeliosDefault(mut code).Must()
    try code.enc.Finish()
    Assert(code.enc.LabelOffset(cont).Must() - code.enc.LabelOffset(jump).Must() == 130 + 5)
    var b := try SmapBuild.New(a)
    empty: [0]helios_ir.MachMapSlot = []
    for label in returns {
        pc := code.enc.LabelOffset(label).Must()
        Assert(pc > 0 && pc < code.enc.CodeLen())
        try b.Add(a, Trunc[u32](pc), empty[..])
    }
    Assert(b.Count() == 3 && b.MapCount() == 1)
    words := try b.Finish(a)
    t := stack.StackMaps.Of(words)
    Assert(t.Count() == 3)
    var calls := 0
    for r in code.enc.Relocs() {
        if r.kind != masm_x64.RelocKind.ShimSlot {
            continue
        }
        Assert(calls < 3)
        Assert(r.arg == [masm.ShimId.Interrupt, masm.ShimId.StackRangeError, masm.ShimId.DepthRangeError][calls].Slot())
        pc := r.at + 4
        bytes := code.enc.Bytes()
        Assert(bytes[int(pc) - 6] == 0xFF && bytes[int(pc) - 5] == 0x15)
        Assert(IselTHas(&t, pc, [i64(layout.HeliosClosure)][..], [true][..]))
        Assert(t.Lookup(pc - 1).IsNone() && t.Lookup(pc + 1).IsNone())
        calls += 1
    }
    Assert(calls == 3)
}
