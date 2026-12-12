// Why: On-stack replacement into a hot loop requires a dedicated entry graph that validates assumptions, unpacks the baseline frame, checks loop guards, and enters at loop header L.
// What: OsrParamFrame, OsrGuard, and OsrPass (with BuildPass integration).
// How: Emits a dependency byte test at block 0 (exiting in-place on INVALID), loads all baseline frame cells as Tagged OsrValues, runs BuildPass starting at pc L, then prunes dead cell loads, emits loop guards, and clears dead baseline cells to undefined.

import helios_ir
import layout
import oct_heap.stack
import oct_heap.word

// OCT: the frame's address is `Param` slot `OsrParamFrame` as an `Addr` (pinned to the entry block), and a
// cleared cell is `StoreRaw` at byte offset 8 * cell under `LocSet.Frame()`. Native lowering of these stores
// belongs after validation to avoid carrying an `Addr` across its safepoint (`J26`). `argc` (cell 3) is
// untagged while `OsrValue` is `Tagged`-only, and loop guards come from the caller until `CompileInput` carries
// per-register loop feedback.

/// The `Param` slot that holds the Lumen frame's address in an OSR or resume entry.
export const OsrParamFrame: u64 = 0

/// One guard the loop's feedback asks for at L: check op `op` (a check of one `Tagged` value: `CheckTag`,
/// `CheckNotHole`, `CheckFunction`, `CheckSameRealm`) with immediate `imm` on register `reg`'s value at L, of guard
/// kind `kind`, for the site at bytecode offset `site` (whose ledger word J23 reads). When `cell` holds, it proves
/// the fact instead and joins `deps` (CT12.2).
export struct OsrGuard {
    /// The register (the unified numbering: 0 `this`, then the arguments, then the locals).
    export reg: u32
    /// The guard kind: the ledger bit.
    export kind: helios_ir.CheckKind
    /// The check op.
    export op: helios_ir.Op
    /// The check's immediate.
    export imm: u64
    /// The site's bytecode offset.
    export site: u32
    /// The validity cell that proves it, or one whose `cell` is `BuildNoCell`.
    export cell: Assumption
}

// The phases of an OSR build.
enum OsrPhase {
    Build
    Finish
    Done
}

/// The OSR build (12 5.10) as a stepped pass (12 8.3): graph building's units, then one unit that finishes the
/// entry (O(registers + guards), plus one use scan of the graph).
export view struct OsrPass[L: BuildLowering, V: ValidityCells] {
    arena: &Arena
    pass: BuildPass[L, V]
    header: u32
    // The entry's straight-line block, its INVALID exit and its dependency test.
    entry: helios_ir.BlockId
    exit: helios_ir.NodeId
    dep_load: helios_ir.NodeId
    // Per register, its load (`NoNode` once removed).
    loads: List[helios_ir.NodeId]
    guards: List[OsrGuard]
    phase: OsrPhase
}

/// The OSR build of `input`'s function at the loop header at offset `header`, into the empty graph `g`: makes the
/// entry's dependency test and loads now (O(registers)) and readies graph building from `header` with `lower`.
/// Guards whose cell holds in `cells` join `deps` instead.
export OsrPass[L, V].New(a: &Arena, g: mut helios_ir.Graph, input: CompileInput, lower: L, cells: V, header: u32, guards: []OsrGuard): layout.CompileError!OsrPass[L, V] from a, input, lower, cells {
    return try OsrPass[L, V].NewWithDataCageMask(a, g, input, lower, cells, header, guards, 0)
}

/// Like `OsrPass.New`, configuring `Builder.SetDataCageMask` when `data_cage_mask != 0`.
export OsrPass[L, V].NewWithDataCageMask(a: &Arena, g: mut helios_ir.Graph, input: CompileInput, lower: L, cells: V, header: u32, guards: []OsrGuard, data_cage_mask: u64): layout.CompileError!OsrPass[L, V] from a, input, lower, cells {
    if g.BlockCount() != 0 {
        fail layout.CompileError.Internal()
    }
    var b := Builder.New(a, CompileInput(rec: input.rec, profiles: input.profiles), BuildFrame.Outer())
    if data_cage_mask != 0 {
        b.SetDataCageMask(data_cage_mask)
    }
    code := b.Frame().code
    entry := try g.AddBlock()
    // First the dependency test (J44); INVALID exits in place at L.
    fs := try OsrInPlaceState(g, code, header)
    dep := try OsrBuildDepTest(g, entry, fs)
    exit := try OsrExitInPlace(g, dep.invalid, code, header)
    // Then every cell's load, in cell order, as the cursor at L.
    try b.Enter(dep.valid)
    var loads := List[helios_ir.NodeId].New(a)
    try OsrLoadCells(g, mut b, dep.valid, mut loads)
    // A guard a held cell proves becomes an assumption (CT12.2).
    var kept := List[OsrGuard].New(a)
    for gd in guards {
        if gd.cell.cell != BuildNoCell && cells.Holds(gd.cell) {
            try b.AddDep(gd.cell)
        } else {
            kept.Push(gd) else { fail helios_ir.LimitError() }
        }
    }
    p := BuildPass.New(a, b, lower, cells, header)
    return OsrPass[L, V](arena: a, pass: p, header: header, entry: dep.valid, exit: exit, dep_load: dep.load, loads: loads, guards: kept, phase: OsrPhase.Build)
}

// The load of Lumen frame cell `cell` at the end of block `b`.
OsrLoad(g: mut helios_ir.Graph, b: helios_ir.BlockId, cell: u64): layout.CompileError!helios_ir.NodeId {
    n := try g.AddImm(b, helios_ir.Op.OsrValue, helios_ir.Rep.Tagged, cell, helios_ir.NoInputs)
    try g.SetLocs(n, helios_ir.LocSet.Frame())
    return n
}

// Loads `argc`, `callee`, `new_target` and every register's cell (register r is cell `CellThis` + r) in cell order
// into block `blk`, filling `b`'s cursor and header and `loads` (one per register).
OsrLoadCells(g: mut helios_ir.Graph, b: mut Builder, blk: helios_ir.BlockId, loads: mut List[helios_ir.NodeId]): layout.CompileError!void {
    argc := try OsrLoad(g, blk, stack.CellArgc)
    callee := try OsrLoad(g, blk, stack.CellCallee)
    nt := try OsrLoad(g, blk, stack.CellNewTarget)
    b.SetHeader(callee, argc, nt)
    for r in 0..b.RegCount() {
        n := try OsrLoad(g, blk, stack.CellThis + Trunc[u64](r))
        try b.InitReg(r, n)
        loads.Push(n) else { fail helios_ir.LimitError() }
    }
}

impl[L: BuildLowering, V: ValidityCells] SteppedPass for OsrPass[L, V] {
    Step(mut self, g: mut helios_ir.Graph, budget: int): layout.CompileError!StepResult {
        match self.phase {
            .Build {
                if try self.pass.Step(g, budget) == StepResult.Done {
                    self.phase = OsrPhase.Finish
                }
                return StepResult.More
            }
            .Finish {
                try self.Finish(g)
                self.phase = OsrPhase.Done
                return StepResult.Done
            }
            .Done {
                return StepResult.Done
            }
        }
    }
}

// True when bit `r` of `bits` is set.
OsrHas(bits: []u64, r: int): bool {
    return (bits[r >> 6] >> Trunc[u64](r & 63)) & 1 != 0
}

// Finishes the entry once graph building is done: removes the loads of registers dead at L, then appends the
// guards and the clearing stores before the entry's jump to L.
OsrPass[L, V].Finish(mut self, g: mut helios_ir.Graph): layout.CompileError!void {
    cfg := self.pass.Builder().Cfg()
    h := cfg.BlockOf(self.header)
    if h == BuildNoBc || cfg.StartPc(h) != self.header || !cfg.IsHeader(h) {
        // L must be a loop header (5.10); the pass has already refused an offset that starts no block.
        fail layout.CompileError.Internal()
    }
    // A copy: the guards and the stores below change the graph while the live set is read.
    var live := self.arena.Slice[u64](cfg.LiveIn(h).Len()) else { fail helios_ir.LimitError() }
    for j, w in cfg.LiveIn(h) {
        live[j] = w
    }
    var first_dead := self.loads.Len()
    for r in 0..self.loads.Len() {
        if !OsrHas(live[..], r) {
            first_dead = r
            break
        }
    }
    if first_dead < self.loads.Len() {
        uses := try helios_ir.BuildUseIndex(&*g, self.arena)
        for r in first_dead..self.loads.Len() {
            if OsrHas(live[..], r) {
                continue
            }
            n := self.loads[r]
            if uses.Count(n) != 0 {
                // A register dead at L has a reader: the prepass's liveness and the build disagree.
                fail layout.CompileError.Internal()
            }
            try g.Remove(n)
            self.loads[r] = helios_ir.NoNode
        }
    }
    try self.Guards(g, live[..])
    try self.Clear(g)
}

// The guards, each a check in the entry with the frame state at L; a (site, kind) the ledger held is not guarded
// (J23: the loop then runs the generic path it already has).
OsrPass[L, V].Guards(mut self, g: mut helios_ir.Graph, live: []u64): layout.CompileError!void {
    if self.guards.Len() == 0 {
        return
    }
    fs := try self.StateAtHeader(g, live)
    b := self.pass.Builder()
    code := b.Frame().code
    at := g.Terminator(self.entry)
    for gd in self.guards.Items() {
        if (BuildLedgerAt(b.Ledger(), code, gd.site) & BuildLedgerBit(gd.kind)) != 0 {
            continue
        }
        v := if int(gd.reg) < self.loads.Len() { self.loads[int(gd.reg)] } else { helios_ir.NoNode }
        if v == helios_ir.NoNode || !OsrGuardOp(gd.op) {
            // A guard on a register dead at L, or an op that is no check of one `Tagged` value.
            fail layout.CompileError.Internal()
        }
        n := try g.InsertBefore(at, gd.op, helios_ir.Rep.None, &[v])
        try g.SetImm(n, gd.imm)
        try g.SetCheckKind(n, gd.kind)
        try g.SetFrameState(n, fs)
        try g.SetSite(n, code, gd.site)
    }
}

// True when `op` checks one `Tagged` value and defines none: what a guard on a register's loaded cell can be (a
// call, a two-operand check, a value-producing check or one of an unboxed operand would make a malformed node).
OsrGuardOp(op: helios_ir.Op): bool {
    info := helios_ir.Info(op)
    one_tagged := info.fixed == 1 && !info.Variadic() && info.ins[0] == helios_ir.RepSpec.Tagged
    return info.effect == helios_ir.Effect.Check && one_tagged && info.out == helios_ir.RepSpec.None
}

// L's frame state from the entry's loads (an exit at L resumes the baseline there, 5.10): the builder's cursor,
// which graph building has moved on, is set back to them (`NoNode` for a dead register); its header is still the
// entry's (`OsrLoadCells`).
OsrPass[L, V].StateAtHeader(mut self, g: mut helios_ir.Graph, live: []u64): layout.CompileError!helios_ir.FrameStateId {
    header := self.header
    loads := self.loads.Items()
    var b := self.pass.BuilderMut()
    for r in 0..loads.Len() {
        try b.InitReg(r, loads[r])
    }
    return try b.StateAt(g, header, live, helios_ir.NoReg)
}

// Stores `undefined` into every register cell dead at L (CT5.5), after the guards and before the jump.
OsrPass[L, V].Clear(mut self, g: mut helios_ir.Graph): layout.CompileError!void {
    at := g.Terminator(self.entry)
    var fp := helios_ir.NoNode
    var undef := helios_ir.NoNode
    for r in 0..self.loads.Len() {
        if self.loads[r] != helios_ir.NoNode {
            continue
        }
        if fp == helios_ir.NoNode {
            fp = try g.InsertBefore(self.dep_load, helios_ir.Op.Param, helios_ir.Rep.Addr, helios_ir.NoInputs)
            try g.SetImm(fp, OsrParamFrame)
            undef = try g.InsertBefore(at, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, helios_ir.NoInputs)
            try g.SetImm(undef, word.Undefined)
        }
        st := try g.InsertBefore(at, helios_ir.Op.StoreRaw, helios_ir.Rep.None, &[fp, undef])
        try g.SetImm(st, 8 * (stack.CellThis + Trunc[u64](r)))
        try g.SetLocs(st, helios_ir.LocSet.Frame())
    }
}

/// The builder: the build's `deps` (with the assumptions the guards became), ledger record and marks.
export OsrPass[L, V].Builder(&self): &Builder from self {
    return self.pass.Builder()
}

/// The entry's straight-line block: its loads, guards and clearing stores, then the jump to L.
export OsrPass[L, V].EntryBlock(&self): helios_ir.BlockId {
    return self.entry
}

/// The entry's INVALID exit: in place at L (`OsrIsInPlace` of its frame state).
export OsrPass[L, V].InvalidExit(&self): helios_ir.NodeId {
    return self.exit
}

/// The entry's dependency test (J44's row checks it dominates the entry's code).
export OsrPass[L, V].DepTest(&self): helios_ir.NodeId {
    return self.dep_load
}
