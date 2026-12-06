// Why: Back-edge safepoint poll folding must eliminate polls only when a JS prologue call dominates the back-edge in a reducible loop.
// What: `ExitPollShape`, `ExitPollBuild`, `ExitPollFoldedFor`, `ExitPollIs`, and 1 `test` block verifying poll folding across dominating calls, conditional calls, shim calls, and irreducible loops.
// How: Constructs each loop shape and checks the poll plan boolean without mutating graph nodes, leaving interpreter outcomes unchanged.

import helios_ir
import layout

// Which loop the test builds.
enum ExitPollShape {
    // The header calls `op` (a CallJs, ConstructJs, CallFast or CallRuntime), then the latch polls.
    HeaderCall
    // The call is on one arm of a branch inside the loop.
    ConditionalCall
    // The latch itself calls before its poll.
    LatchCall
    // An irreducible region: the poll's back-edge target does not dominate it.
    Irreducible
}

// A loop of shape `shape` with call op `op`; returns the poll.
ExitPollBuild(g: mut helios_ir.Graph, shape: ExitPollShape, op: helios_ir.Op): layout.CompileError!helios_ir.NodeId {
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    b2 := try g.AddBlock()
    b3 := try g.AddBlock()
    p := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    fs := try g.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [p, p, p, p][..])
    t := try g.AddImm(b0, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Int32)), [p][..])
    var poll := helios_ir.NoNode
    match shape {
        .Irreducible {
            // b0 -> b1 | b2; b1 -> b2 | b3; b2: call, poll, jump b1 (b1 does not dominate b2).
            _ = try g.SetBranch(b0, t, b1, b2)
            _ = try g.SetBranch(b1, t, b2, b3)
            _ = try g.Add(b2, op, helios_ir.Rep.Tagged, [p, p][..])
            poll = try g.Add(b2, helios_ir.Op.Poll, helios_ir.Rep.None, helios_ir.NoInputs)
            _ = try g.SetJump(b2, b1)
        }
        .ConditionalCall {
            // b1 -> b2 (call) | b4; both -> b5 -> b6 (the latch: poll, jump b1) | b3 (the exit).
            b4 := try g.AddBlock()
            b5 := try g.AddBlock()
            _ = try g.SetJump(b0, b1)
            _ = try g.SetBranch(b1, t, b2, b4)
            _ = try g.Add(b2, op, helios_ir.Rep.Tagged, [p, p][..])
            _ = try g.SetJump(b2, b5)
            _ = try g.SetJump(b4, b5)
            b6 := try g.AddBlock()
            _ = try g.SetBranch(b5, t, b6, b3)
            poll = try g.Add(b6, helios_ir.Op.Poll, helios_ir.Rep.None, helios_ir.NoInputs)
            _ = try g.SetJump(b6, b1)
        }
        _ {
            // b1: (call); branch -> b2 | b3. b2: (call), poll, jump b1.
            _ = try g.SetJump(b0, b1)
            if shape == ExitPollShape.HeaderCall {
                _ = try g.Add(b1, op, helios_ir.Rep.Tagged, [p, p][..])
            }
            _ = try g.SetBranch(b1, t, b2, b3)
            if shape == ExitPollShape.LatchCall {
                _ = try g.Add(b2, op, helios_ir.Rep.Tagged, [p, p][..])
            }
            poll = try g.Add(b2, helios_ir.Op.Poll, helios_ir.Rep.None, helios_ir.NoInputs)
            _ = try g.SetJump(b2, b1)
        }
    }
    try g.SetFlags(poll, helios_ir.CallMayCollect)
    try g.SetFrameState(poll, fs)
    _ = try g.SetReturn(b3, p)
    return poll
}

// Whether the poll of the built loop is folded, or none when the plan changed the graph or miscounted.
ExitPollFoldedFor(a: &Arena, shape: ExitPollShape, op: helios_ir.Op): layout.CompileError!?bool {
    var g := helios_ir.Graph.New(a)
    poll := try ExitPollBuild(mut g, shape, op)
    nodes := g.NodeCount()
    plan := try ExitPollPlanBuild(&g, a)
    // The plan changes nothing: same node count, the poll still there with its frame state.
    if g.NodeCount() != nodes || g.Op(poll) != helios_ir.Op.Poll || g.NodeAt(poll).frame_state == helios_ir.NoFrameState {
        return none
    }
    if plan.FoldedCount() != (if plan.IsFolded(poll) { 1 } else { 0 }) {
        return none
    }
    return some(plan.IsFolded(poll))
}

test "L5-13 polls: a dominating prologue call folds the back-edge poll; a conditional, shim or irreducible one does not" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    // `for (;;) f()`: a default-form, construct or fast-path call in the header runs a prologue every iteration.
    Assert(try ExitPollIs(&arena, ExitPollShape.HeaderCall, helios_ir.Op.CallJs, true))
    Assert(try ExitPollIs(&arena, ExitPollShape.HeaderCall, helios_ir.Op.ConstructJs, true))
    Assert(try ExitPollIs(&arena, ExitPollShape.HeaderCall, helios_ir.Op.CallFast, true))
    Assert(try ExitPollIs(&arena, ExitPollShape.LatchCall, helios_ir.Op.CallJs, true))
    // A shim or IC stub call runs no prologue: the poll stays.
    Assert(try ExitPollIs(&arena, ExitPollShape.HeaderCall, helios_ir.Op.CallRuntime, false))
    Assert(try ExitPollIs(&arena, ExitPollShape.HeaderCall, helios_ir.Op.CallStub, false))
    Assert(try ExitPollIs(&arena, ExitPollShape.HeaderCall, helios_ir.Op.CallGeneric, false))
    // `while (true) { if (c) f(); }` keeps its poll.
    Assert(try ExitPollIs(&arena, ExitPollShape.ConditionalCall, helios_ir.Op.CallJs, false))
    // An irreducible back-edge keeps its poll even with a call before it.
    Assert(try ExitPollIs(&arena, ExitPollShape.Irreducible, helios_ir.Op.CallJs, false))
}

// True when the built loop's poll is folded and the plan left the graph alone.
ExitPollIs(a: &Arena, shape: ExitPollShape, op: helios_ir.Op, folded: bool): layout.CompileError!bool {
    got := try ExitPollFoldedFor(a, shape, op)
    x := got else { return false }
    return x == folded
}
