// Why: Resuming a compiled generator requires a separate entry graph that validates dependencies, checks the resume index, and dispatches to each suspend point's continuation.
// What: SuspParamIndex and SuspResumeBuild (with OsrSuspEntry and OsrSuspSwitch helpers).
// How: Builds a dependency-tested switch on SuspParamIndex that exits in-place on INVALID, loads frame headers and jumps to each point's arm where SuspLowering.Continue loads saved cells, and prunes the unreachable pre-first-yield prefix.

import helios_ir
import layout
import oct_front.lumen
import oct_front.spectrum.ops
import oct_heap.stack
import oct_heap.word

// OCT: the resume index is `Param` slot `SuspParamIndex` (`Word64`) and the frame address slot is
// `OsrParamFrame`. The entry switches on the suspend table's stored index (excluding `GenStart`), and the
// validation call uses no frame state because the re-test sequence follows immediately. Callers must validate
// the index and generator layout ownership before dispatch.

/// The `Param` slot of the resume index in a resume entry.
export const SuspParamIndex: u64 = 1

/// The resume entry's parts: its dependency test, the header's loads, and per suspend point (in table order) its arm
/// and its in-place INVALID exit.
export view struct SuspResume {
    /// The dependency test's first load (J44).
    export dep_load: helios_ir.NodeId
    /// The header cells' loads, in `Builder.SetHeader`'s order: callee, argc, new_target.
    export hdr: [3]helios_ir.NodeId
    /// Each point's arm.
    export arms: []helios_ir.BlockId
    /// Each point's in-place exit at its resume offset.
    export exits: []helios_ir.NodeId
}

// Builds the resume entry of `rec` (code index `code`) into the empty graph `g`, the arms empty and open. O(points).
OsrSuspEntry(a: &Arena, g: mut helios_ir.Graph, rec: &lumen.CodeRecord, code: u32, gen_reg: u32): layout.CompileError!SuspResume from a {
    n := rec.suspends.Len()
    if g.BlockCount() != 0 {
        fail layout.CompileError.Internal()
    }
    if n == 0 {
        fail helios_ir.UnsupportedError()
    }
    entry := try g.AddBlock()
    dep := try OsrBuildDepTest(g, entry, helios_ir.NoFrameState)
    // The switches' key, once, after the byte's load: the index `Param` (prologue) as an int32 (pure).
    var key := helios_ir.NoNode
    if n > 1 {
        p := try g.AddImm(entry, helios_ir.Op.Param, helios_ir.Rep.Word64, SuspParamIndex, helios_ir.NoInputs)
        key = try g.Add(entry, helios_ir.Op.Word64ToInt32, helios_ir.Rep.Int32, &[p])
    }
    // The header, shared by every arm: argc, callee, new_target, in cell order.
    argc := try OsrLoad(g, dep.valid, stack.CellArgc)
    callee := try OsrLoad(g, dep.valid, stack.CellCallee)
    nt := try OsrLoad(g, dep.valid, stack.CellNewTarget)
    var exits := a.Slice[helios_ir.NodeId](n) else { fail helios_ir.LimitError() }
    var inv := a.Slice[helios_ir.BlockId](n) else { fail helios_ir.LimitError() }
    var arms := a.Slice[helios_ir.BlockId](n) else { fail helios_ir.LimitError() }
    var cases := a.Slice[u32](n) else { fail helios_ir.LimitError() }
    for i in 0..n {
        row := rec.suspends.Items()[i]
        y := lumen.DecodeInstruction(rec.code.Items(), row.suspend_pc) else { fail layout.CompileError.Internal() }
        if y.op == ops.Op.Await || y.op == ops.Op.YieldResult {
            fail helios_ir.UnsupportedError()
        }
        if y.op != ops.Op.Yield || y.operands[2].val != i64(i) ||
            (i > 0 && row.suspend_pc <= rec.suspends.Items()[i - 1].suspend_pc) {
            fail layout.CompileError.Internal()
        }
        _ = try OsrSuspPoint(rec, &y, gen_reg)
        // INVALID: in place at the point's resume offset.
        inv[i] = try g.AddBlock()
        exits[i] = try OsrExitInPlace(g, inv[i], code, row.resume_pc)
        arms[i] = try g.AddBlock()
        cases[i] = Trunc[u32](i)
    }
    try OsrSuspSwitch(g, dep.invalid, key, cases[0..n - 1], inv[..])
    try OsrSuspSwitch(g, dep.valid, key, cases[0..n - 1], arms[..])
    return SuspResume(dep_load: dep.load, hdr: [callee, argc, nt], arms: arms[..], exits: exits[..])
}

// Ends block `b` with the switch on `key` to `targets` (point i to target i, `cases[i]` = i; the last is the
// default), or a jump when there is one target.
OsrSuspSwitch(g: mut helios_ir.Graph, b: helios_ir.BlockId, key: helios_ir.NodeId, cases: []u32, targets: []helios_ir.BlockId): layout.CompileError!void {
    n := targets.Len()
    if n == 1 {
        _ = try g.SetJump(b, targets[0])
        return
    }
    _ = try g.SetSwitch(b, key, cases, targets[0..n - 1], targets[n - 1])
}

// The phases of a resume entry's build.
enum OsrSuspPhase {
    Build
    Finish
    Done
}

/// The resume entry's build as a stepped pass: the entry is made at `New` (O(points)), then graph
/// building's units, then one unit that ends the arms the build did not continue (O(points)).
export view struct SuspResumeBuild[L: BuildLowering, V: ValidityCells] {
    pass: BuildPass[SuspLowering[L], V]
    entry: SuspResume
    phase: OsrSuspPhase
}

/// The resume entry of `input`'s generator into the empty graph `g`, every bytecode but the suspensions lowered by
/// `lower`, the generator object in register `gen_reg`.
export SuspResumeBuild[L, V].New(a: &Arena, g: mut helios_ir.Graph, input: CompileInput, lower: L, cells: V, gen_reg: u32): layout.CompileError!SuspResumeBuild[L, V] from a, input, lower, cells {
    return try SuspResumeBuild[L, V].NewWithDataCageMask(a, g, input, lower, cells, gen_reg, 0)
}

/// Like `SuspResumeBuild.New`, configuring `Builder.SetDataCageMask` when `data_cage_mask != 0`.
export SuspResumeBuild[L, V].NewWithDataCageMask(a: &Arena, g: mut helios_ir.Graph, input: CompileInput, lower: L, cells: V, gen_reg: u32, data_cage_mask: u64): layout.CompileError!SuspResumeBuild[L, V] from a, input, lower, cells {
    var b := Builder.New(a, CompileInput(rec: input.rec, profiles: input.profiles), BuildFrame.Outer())
    if data_cage_mask != 0 {
        b.SetDataCageMask(data_cage_mask)
    }
    e := try OsrSuspEntry(a, g, input.rec, b.Frame().code, gen_reg)
    // The cursor of the code before the first suspension: a block the entry cannot reach.
    dead := try g.AddBlock()
    try b.Enter(dead)
    b.SetHeader(e.hdr[0], e.hdr[1], e.hdr[2])
    undef := try OsrSuspConst(g, dead, word.Undefined)
    for r in 0..b.RegCount() {
        try b.InitReg(r, undef)
    }
    low := SuspLowering[L](inner: lower, gen_reg: gen_reg, arms: e.arms, mode_block: helios_ir.NoBlock, mode_pc: 0)
    p := BuildPass.New(a, b, low, cells, 0)
    return SuspResumeBuild[L, V](pass: p, entry: e, phase: OsrSuspPhase.Build)
}

impl[L: BuildLowering, V: ValidityCells] SteppedPass for SuspResumeBuild[L, V] {
    Step(mut self, g: mut helios_ir.Graph, budget: int): layout.CompileError!StepResult {
        match self.phase {
            .Build {
                if try self.pass.Step(g, budget) == StepResult.Done {
                    self.phase = OsrSuspPhase.Finish
                }
                return StepResult.More
            }
            .Finish {
                try self.Finish(g)
                self.phase = OsrSuspPhase.Done
                return StepResult.Done
            }
            .Done {
                return StepResult.Done
            }
        }
    }
}

// Ends each arm the build never continued with the in-place exit at its point's resume offset.
SuspResumeBuild[L, V].Finish(&self, g: mut helios_ir.Graph): layout.CompileError!void {
    b := self.pass.Builder()
    points := b.Record().suspends.Items()
    for i, arm in self.entry.arms {
        if g.Terminator(arm) == helios_ir.NoNode {
            _ = try OsrExitInPlace(g, arm, b.Frame().code, points[i].resume_pc)
        }
    }
}

/// The entry's parts.
export SuspResumeBuild[L, V].Entry(&self): &SuspResume from self {
    return &self.entry
}

/// The builder (the build's `deps`, ledger record and marks).
export SuspResumeBuild[L, V].Builder(&self): &Builder from self {
    return self.pass.Builder()
}
