// Why: Helios O1 needs a fast, linear-time SSA register allocator that respects safepoints, C-ABI/JS call clobbers, and fixed register constraints.
// What: Lsra (New, Func, Alloc, IsDone) and LsraRun, implementing SteppedPass over LsraPhase.
// How: Runs Wimmer-Franz SSA linear scan in six stepped phases across lsra_order, lsra_live, lsra_cross, lsra_piece, lsra_scan, and lsra_out; keeps a slot invariant so values spilled once stay current in their spill slot across safepoints and JS calls.

import helios_ir
import layout

// The phases, in order (each a sequence of units of 12 8.3's budget).
enum LsraPhase: u8 {
    // Step 1: one block's critical out-edges split per unit.
    Split
    // Step 1: the order and the lift, one unit (see Lsra.OrderAndLift).
    Order
    // Step 2: one block's definitions and non-local uses per unit.
    Uses
    // Step 2: one vreg's live-in blocks per unit.
    Live
    // Step 2: the live-in sets by block, one unit.
    LiveSort
    // Step 4: one block's instructions' crossing facts per unit.
    Facts
    // Step 2: one block's backward walk per unit: ranges and events.
    Walk
    // Steps 3 and 4: one vreg's pieces per unit.
    Pieces
    // Step 3: sorting the pieces by start, one unit.
    Sort
    // Step 3: one piece scanned per unit.
    Scan
    // Step 5: one slot event per unit.
    Slots
    // Step 6: one vreg's ranges and moves per unit.
    Ranges
    // Step 6: one point's move run per unit.
    Moves
    // Step 6: one instruction's operand locations per unit.
    Operands
    // Step 6: one safepoint's stack map per unit.
    Maps
    // Step 6: one edge's moves per unit.
    Edges
    // The result is in `Lsra.Alloc()`.
    Done
}

/// Linear scan's state over one graph, in a compile's arena (12 8.3: a stepped pass, `impl SteppedPass`). Create it
/// with `New`, run it with `RunStepped` (or `LsraRun`), then read `Func` and `Alloc`.
export view struct Lsra {
    a: &Arena
    abi: helios_ir.Abi
    phase: LsraPhase
    cursor: int
    // The lifted function (an empty placeholder until the Order phase).
    f: helios_ir.MachFunc
    // Block bounds: the first instruction of each block, and per instruction whether it starts a block.
    block_start: List[bool]
    live: LsraLive
    cross: LsraCross
    iv: LsraIntervals
    ps: LsraPieces
    scan: LsraScan
    slots: LsraSlots
    out: LsraOut
    build: helios_ir.MachAllocBuild
    alloc: helios_ir.MachAlloc
}

// No index into one of the pass's lists.
const LsraNone: u32 = 0xFFFF_FFFF

// The error an exhausted arena becomes.
LsraOom(): layout.CompileError {
    return helios_ir.LimitError()
}

// The error of a graph the pass cannot allocate (an invariant of its producer broken: a use no def dominates, an
// `Addr` live across a safepoint, constraints no location meets).
LsraBad(): layout.CompileError {
    return layout.CompileError.Internal()
}

// The error of an operand shape this allocator does not support.
LsraUnsupported(): layout.CompileError {
    return helios_ir.UnsupportedError()
}

/// A fresh allocator for shim calls under `abi`, in `a`.
export Lsra.New(a: &Arena, abi: helios_ir.Abi): layout.CompileError!Lsra from a {
    // Placeholders until the lift: an empty finished function and its empty allocation.
    var f := helios_ir.MachFunc.New(a, abi)
    try f.Finish(a)
    build := try helios_ir.MachAllocBuild.New(a, &f)
    alloc := try build.Finish(a)
    return Lsra(
        a: a,
        abi: abi,
        phase: LsraPhase.Split,
        cursor: 0,
        f: f,
        block_start: List[bool].New(a),
        live: LsraLive.New(a),
        cross: LsraCross.New(a),
        iv: LsraIntervals.New(a),
        ps: LsraPieces.New(a),
        scan: LsraScan.New(a),
        slots: LsraSlots.New(a),
        out: LsraOut.New(a),
        build: build,
        alloc: alloc,
    )
}

/// The lifted machine function the allocation is over (valid once the pass is done).
export Lsra.Func(&self): &helios_ir.MachFunc from self {
    return &self.f
}

/// The allocation (valid once the pass is done).
export Lsra.Alloc(&self): &helios_ir.MachAlloc from self {
    return &self.alloc
}

/// True once the pass has finished.
export Lsra.IsDone(&self): bool {
    return self.phase == LsraPhase.Done
}

/// Allocates `g` (an O1 graph: every node placed) for shim calls under `abi`, in `a`, in steps of `budget` units:
/// splits its critical edges, lifts it and allocates the lifted form. Read the result with `Func` and `Alloc`.
export LsraRun(g: mut helios_ir.Graph, abi: helios_ir.Abi, a: &Arena, budget: int): layout.CompileError!Lsra from a {
    var pass := try Lsra.New(a, abi)
    _ = try RunStepped(mut pass, g, budget)
    return pass
}

// Moves to the next phase.
Lsra.Next(mut self, p: LsraPhase) {
    self.phase = p
    self.cursor = 0
}

impl SteppedPass for Lsra {
    Step(mut self, g: mut helios_ir.Graph, budget: int): layout.CompileError!StepResult {
        var left := if budget < 1 { 1 } else { budget }
        for left > 0 {
            if self.phase == LsraPhase.Done {
                return StepResult.Done
            }
            try self.Unit(g)
            left -= 1
        }
        return if self.phase == LsraPhase.Done { StepResult.Done } else { StepResult.More }
    }
}

// One unit of the current phase (a phase whose work is done moves on, which costs its unit too).
Lsra.Unit(mut self, g: mut helios_ir.Graph): layout.CompileError!void {
    match self.phase {
        .Split { try self.SplitUnit(g) }
        .Order { try self.OrderAndLift(g) }
        .Uses { try self.UsesUnit() }
        .Live { try self.LiveUnit() }
        .LiveSort { try self.LiveSortUnit() }
        .Facts { try self.FactsUnit() }
        .Walk { try self.WalkUnit() }
        .Pieces { try self.PiecesUnit() }
        .Sort { try self.SortUnit() }
        .Scan { try self.ScanUnit() }
        .Slots { try self.SlotsUnit() }
        .Ranges { try self.RangesUnit() }
        .Moves { try self.MovesUnit() }
        .Operands { try self.OperandsUnit() }
        .Maps { try self.MapsUnit() }
        .Edges { try self.EdgesUnit() }
        .Done {}
    }
}
