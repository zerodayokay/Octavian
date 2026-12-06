// Why: every verifier row must map semantic register r to frame-state slot FsThis + r consistently.
//
// What: unit test verifying FsThis + pending slot mapping across FirstFinding, CheckEffects, and
// CheckBuildFrameStates for calls writing r1 and the last register.
//
// How: compiles bytecode with calls targeting r1 and r3, verifies pending slots are NoNode, and seeds
// non-empty pending slots or missing live registers to confirm CheckEffects and CheckBuildFrameStates fire.

import helios
import helios_ir
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem

/// A = 1, R = 2 (registers r1 to r3): `AddImm r1, r1, 1; AddImm r3, r1, 2; Return r3`. Each add is the stub's
/// generic call, the first writing r1, the second r3, the last register.
BldEmitPending(cb: mut lumen.CodeBuilder): lumen.LumenError!void {
    cb.SetRegisters(2, 2)
    s0 := try cb.AllocSlot(sem.SlotKind.Arith)
    s1 := try cb.AllocSlot(sem.SlotKind.Arith)
    _ = try cb.Emit(ops.Op.AddImm, [lumen.OpReg(1), lumen.OpReg(1), lumen.OpImm(1), lumen.OpSlot(s0)][..])
    _ = try cb.Emit(ops.Op.AddImm, [lumen.OpReg(3), lumen.OpReg(1), lumen.OpImm(2), lumen.OpSlot(s1)][..])
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(3)][..])
}

// The live call node whose frame state names `pending`, or `NoNode`.
BldCallPending(g: &helios_ir.Graph, pending: u32): helios_ir.NodeId {
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if helios_ir.IsLiveNode(g, n) && g.Op(n) == helios_ir.Op.CallGeneric && g.NodeAt(n).frame_state != helios_ir.NoFrameState && g.FrameStateAt(g.NodeAt(n).frame_state).pending == pending {
            return n
        }
    }
    return helios_ir.NoNode
}

test "HI1 frame-state numbering: a call writing r1 or the last register leaves FsThis + pending empty, and every row reads that slot" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    var cb := lumen.CodeBuilder.New(&arena, lumen.FunctionKind.Normal, 1)
    try BldEmitPending(mut cb)
    rec := try cb.Build()
    profs := try BldRan(&arena, 2)
    var g := helios_ir.Graph.New(&arena)
    p := try BldBuildWith(&arena, &rec, profs[..], BldGuardHook(call_first: false), mut g)
    Assert((try FirstFinding(&g, &arena)).IsNone())
    Assert((try CheckBuildFrameStates(&g, p.Builder(), &arena)).IsNone())
    for r in [u32(1), u32(3)] {
        c := BldCallPending(&g, r)
        Assert(c != helios_ir.NoNode)
        fs := g.NodeAt(c).frame_state
        slot := helios_ir.FsThis + int(r)
        // The builder's slot of register r is FsThis + r; the frame holds FsRegs + A + R values.
        Assert(helios.BuildFsSlot(int(r)) == slot && int(g.FrameStateAt(fs).nvalues) == helios_ir.FsRegs + 3)
        Assert(g.FrameStateValue(fs, slot) == helios_ir.NoNode)
        // CT4.7's row reads that slot: a value there is a finding on the call.
        try g.SetFrameStateValue(fs, slot, g.FrameStateValue(fs, helios_ir.FsThis))
        Assert(SsaIs(CheckEffects(&g), SsaRow.Effects, c))
        try g.SetFrameStateValue(fs, slot, helios_ir.NoNode)
    }
    // The last register's slot is the frame's last value: `FsRegs + pending` would be past the frame.
    Assert(helios_ir.FsThis + 3 == helios_ir.FsRegs + 2)
    Assert(CheckEffects(&g).IsNone())
    // CT4.1's row reads register r at FsThis + r too: the first add's guard resumes before it, where r1 is live.
    gs := g.NodeAt(BldFirstOp(&g, helios_ir.Op.CheckTag)).frame_state
    Assert(g.FrameStateValue(gs, helios_ir.FsThis + 1) != helios_ir.NoNode)
    try g.SetFrameStateValue(gs, helios_ir.FsThis + 1, helios_ir.NoNode)
    Assert(BldIs(try CheckBuildFrameStates(&g, p.Builder(), &arena), BuildRow.FrameStates))
}
