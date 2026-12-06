// Why: Provides Helios O2's target-independent backtracking register allocator with live-range bundles and splitting over `MachFunc`.
// What: `BacktrackWorkLimit`, `BacktrackStats`, `BacktrackAlloc` (`New`, `Run`, `Stats`, `SteppedPass`), `BacktrackRun`, and shared allocator constants/state.
// How: Drives stepped phases (`Scan`, `Live`, `Ranges`, `Merge`, `Prepare`, `Queue`, `Slots`, `Emit`) up to `BacktrackWorkLimit`, keeping bundle transitions at block boundaries, even points, or call-crossing spill points while treating constants as rematerialized rather than allocated.

import helios_ir
import layout

/// The allocator's default work limit (a target): the units of work one compile may take before it is abandoned
/// (12 section 11's per-compile limits for Helios O2).
export const BacktrackWorkLimit: int = 4_000_000

/// What the allocator did, for tests and the benchmark: bundles evicted, split at a conflict, split into minimal
/// pieces, spilled, and pieces cut around calls.
export struct BacktrackStats {
    /// Evictions of an assigned bundle by a heavier one.
    export evictions: int
    /// Splits at a bundle's first conflict.
    export splits: int
    /// Bundles split into one piece per instruction that needs a register.
    export minimal_splits: int
    /// Bundles given their spill slot.
    export spills: int
    /// Pieces cut out around a call or safepoint and put in their slot.
    export call_splits: int
}

// The allocator's phases, in order.
enum BtaPhase: u8 {
    Scan
    Local
    Live
    Ranges
    Merge
    Prepare
    Queue
    Slots
    Emit
    Done
}

// No point, no instruction, no index.
const BtaNone: u32 = 0xFFFF_FFFF
// No register (register numbers are `RegSet` bit numbers: GPR r is r, xmm x is 16 + x).
const BtaNoReg: u8 = 0xFF
// Spill weights: a normal bundle's is at most BtaMaxNormal; an `Addr` or `Vec` bundle, which is never spilled, weighs
// BtaNoSpill; a minimal bundle (one instruction) BtaMinimal; a reservation or a clobber cannot be evicted.
const BtaMaxNormal: u32 = 0xFFFF_0000
const BtaNoSpill: u32 = 0xFFFF_FFE0
const BtaMinimal: u32 = 0xFFFF_FFF0
const BtaFixed: u32 = 0xFFFF_FFFF
// A bundle evicted this many times is split rather than evicting others.
const BtaEvictLimit: u8 = 10
// Bundles are not merged past this many ranges, which bounds the copying a chain of merges does.
const BtaMergeLimit: u32 = 512
// The loop depth a use's weight counts at most (4^8).
const BtaMaxDepth: u8 = 8

// Per-vreg flags.
const BtaVParam: u8 = 1
const BtaVUseDef: u8 = 2
// The vreg is a constant the allocator rematerializes (set after the scan).
const BtaVRemat: u8 = 4
// The vreg's def is a two-address def whose input it does not share a bundle with: it is defined early.
const BtaVEarlyReuse: u8 = 8
// The vreg is a frame-state-only object (set after the scan).
const BtaVVirtual: u8 = 16
// The vreg's def is an early def (`OperandPos.Early`), which crosses its defining instruction.
const BtaVEarlyDef: u8 = 32

// What a use asks of its place.
enum BtaReq: u8 {
    // Anything (a slot, a constant).
    Any
    // A register of its class.
    Reg
    // One register (an overlay; the bundle only takes it as a hint).
    Fixed
    // A slot (an overlay when the bundle is in a register there).
    Stack
}

// One operand of a vreg: the point it is read or written at, the instruction's operand index, what it asks.
struct BtaUse {
    point: u32
    vreg: u32
    k: u16
    req: BtaReq
    def: bool
}

// One live range of one vreg: [from, to).
struct BtaLR {
    from: u32
    to: u32
    vreg: u32
}

// A two-address def at `inst`: operand `def_k` takes the register of use operand `in_k`.
struct BtaReuse {
    inst: u32
    def_k: u16
    in_k: u16
}

/// The backtracking allocator's state for one function, in a compile's arena (see the file comment). Run it with
/// `Step` until it says `Done`, then `Finish`; or `BacktrackRun`.
export view struct BacktrackAlloc {
    phase: BtaPhase
    cursor: int
    changed: bool
    work: int
    limit: int
    nv: int
    ni: int
    nb: int
    words: int
    stats: BacktrackStats
    // Per vreg: flags, defining instruction (BtaNone for a parameter or none), first range of the build list.
    vflags: mut []u8
    vclass: mut []helios_ir.RegClass
    def_inst: mut []u32
    last: mut []u32
    // Per instruction its block; per block its loop depth.
    inst_block: mut []u32
    depth: mut []u8
    // Per global operand index: the operand reads the input of an early two-address def (an overlay).
    op_reuse_in: mut []bool
    // Uses in scan order, then grouped by vreg in point order (`uses[use_at[v]..use_at[v + 1]]`).
    use_list: List[BtaUse]
    use_at: mut []u32
    uses: mut []BtaUse
    reuses: List[BtaReuse]
    // Liveness: per block `words` u64 each.
    used: mut []u64
    kill: mut []u64
    live_in: mut []u64
    live_out: mut []u64
    // Ranges as built (backward), then grouped by vreg in increasing order (`init[init_at[v]..init_at[v + 1]]`).
    build_lrs: List[BtaLR]
    init_at: mut []u32
    init: mut []BtaLR
    // Bundles: each a run of `lrs`; the bundle of each vreg after merging.
    lrs: List[BtaLR]
    bundles: List[BtaBundle]
    bundle_of: mut []u32
    heap: List[u32]
    marks: List[u32]
    mark: u32
    // The bundles that exist when preparation starts (the merged ones); scratch lists of pieces and conflicts.
    prep_end: int
    cuts: List[BtaCut]
    pieces: List[BtaLR]
    conflicts: List[u32]
    // Per register (`RegSet` bit number): assigned ranges (threaded treap), fixed reservations, clobbering instructions.
    occ_root: mut []u32
    occ_nodes: List[BtaOccNode]
    occ_free: List[u32]
    occ_path: List[u32]
    occ_rng: u32
    res: List[List[BtaRes]]
    clob: List[List[u32]]
    // Instructions every value must cross in a slot (JS calls), references must (safepoints), and `Vec`s cannot (call-like).
    js_calls: List[u32]
    safepoints: List[u32]
    vec_barriers: List[u32]
    // Spill sets (one per merged bundle; a constant's when a `Stack` use needs one).
    spillsets: List[BtaSpillset]
    const_set: mut []u32
    // The result being built.
    emit: BtaEmit
    out: helios_ir.MachAllocBuild
    pmove: PmoveResolver
}

// The error an exhausted arena becomes.
BtaOom(): layout.CompileError {
    return helios_ir.LimitError()
}

// The error of a compile over its work limit (leaving the function in Helios O1).
BtaOverLimit(): layout.CompileError {
    return helios_ir.LimitError()
}

// The error of a function the allocator cannot place: more values need registers at one instruction than the class
// has, two values fixed in one register at once, an `Addr` or `Vec` value that would have to be spilled.
BtaUnsupported(): layout.CompileError {
    return helios_ir.UnsupportedError()
}

// The error of an input that breaks the machine form's contract, or of an allocator invariant.
BtaBad(): layout.CompileError {
    return layout.CompileError.Internal()
}

// The location of register number `r` (a `RegSet` bit number).
BtaRegLoc(r: u8): helios_ir.Location {
    if r < 16 {
        return helios_ir.Location.InGpr(Cast[helios_ir.Gpr](r))
    }
    return helios_ir.Location.InXmm(r - 16)
}

// The register number of a register location, or BtaNoReg.
BtaLocReg(loc: helios_ir.Location): u8 {
    return match loc.kind {
        .Gpr { loc.reg & 15 }
        .Xmm { 16 + (loc.reg & 15) }
        _ { BtaNoReg }
    }
}

// The registers a class allocates.
BtaClassRegs(class: helios_ir.RegClass): helios_ir.RegSet {
    all := helios_ir.AllocatableRegs()
    return match class {
        .General { all.Gprs() }
        .Xmm { all.Xmms() }
        .None { helios_ir.RegSet.None() }
    }
}

/// The allocator's state for `f` (finished), with work limit `limit` (`BacktrackWorkLimit` for a compile), in `a`.
/// Allocates the per-vreg, per-instruction and per-block arrays; the lists grow as it runs.
export BacktrackAlloc.New(a: &Arena, f: &helios_ir.MachFunc, limit: int): layout.CompileError!BacktrackAlloc from a {
    if !f.IsFinished() {
        fail BtaBad()
    }
    nv := f.VregCount()
    ni := f.InstCount()
    nb := f.BlockCount()
    words := (nv + 63) / 64
    var occ_root := a.Slice[u32](32) else { fail BtaOom() }
    occ_root.Fill(BtaNone)
    var res := List[List[BtaRes]].New(a)
    var clob := List[List[u32]].New(a)
    for _ in 0..32 {
        res.Push(List[BtaRes].New(a)) else { fail BtaOom() }
        clob.Push(List[u32].New(a)) else { fail BtaOom() }
    }
    var def_inst := a.Slice[u32](nv) else { fail BtaOom() }
    def_inst.Fill(BtaNone)
    var last := a.Slice[u32](nv) else { fail BtaOom() }
    last.Fill(BtaNone)
    var bundle_of := a.Slice[u32](nv) else { fail BtaOom() }
    bundle_of.Fill(BtaNone)
    var const_set := a.Slice[u32](nv) else { fail BtaOom() }
    const_set.Fill(BtaNone)
    vflags := a.Slice[u8](nv) else { fail BtaOom() }
    vclass := a.Slice[helios_ir.RegClass](nv) else { fail BtaOom() }
    inst_block := a.Slice[u32](ni) else { fail BtaOom() }
    depth := a.Slice[u8](nb) else { fail BtaOom() }
    op_reuse_in := a.Slice[bool](f.OperandCount()) else { fail BtaOom() }
    use_at := a.Slice[u32](nv + 1) else { fail BtaOom() }
    uses := a.Slice[BtaUse](0) else { fail BtaOom() }
    used := a.Slice[u64](nb * words) else { fail BtaOom() }
    kill := a.Slice[u64](nb * words) else { fail BtaOom() }
    live_in := a.Slice[u64](nb * words) else { fail BtaOom() }
    live_out := a.Slice[u64](nb * words) else { fail BtaOom() }
    init_at := a.Slice[u32](nv + 1) else { fail BtaOom() }
    init := a.Slice[BtaLR](0) else { fail BtaOom() }
    return BacktrackAlloc(
        phase: BtaPhase.Scan,
        cursor: 0,
        changed: false,
        work: 0,
        limit: limit,
        nv: nv,
        ni: ni,
        nb: nb,
        words: words,
        stats: BacktrackStats(evictions: 0, splits: 0, minimal_splits: 0, spills: 0, call_splits: 0),
        vflags: vflags,
        vclass: vclass,
        def_inst: def_inst,
        last: last,
        inst_block: inst_block,
        depth: depth,
        op_reuse_in: op_reuse_in,
        use_list: List[BtaUse].New(a),
        use_at: use_at,
        uses: uses,
        reuses: List[BtaReuse].New(a),
        used: used,
        kill: kill,
        live_in: live_in,
        live_out: live_out,
        build_lrs: List[BtaLR].New(a),
        init_at: init_at,
        init: init,
        lrs: List[BtaLR].New(a),
        bundles: List[BtaBundle].New(a),
        bundle_of: bundle_of,
        heap: List[u32].New(a),
        marks: List[u32].New(a),
        mark: 0,
        prep_end: 0,
        cuts: List[BtaCut].New(a),
        pieces: List[BtaLR].New(a),
        conflicts: List[u32].New(a),
        occ_root: occ_root,
        occ_nodes: List[BtaOccNode].New(a),
        occ_free: List[u32].New(a),
        occ_path: List[u32].New(a),
        occ_rng: 0x9E37_79B9,
        res: res,
        clob: clob,
        js_calls: List[u32].New(a),
        safepoints: List[u32].New(a),
        vec_barriers: List[u32].New(a),
        spillsets: List[BtaSpillset].New(a),
        const_set: const_set,
        emit: try BtaEmit.New(a, f),
        out: try helios_ir.MachAllocBuild.New(a, f),
        pmove: PmoveResolver.New(a),
    )
}

// Counts `n` units of work against the limit.
BacktrackAlloc.Spend(mut self, n: int): layout.CompileError!void {
    self.work += n
    if self.work > self.limit {
        fail BtaOverLimit()
    }
}

// Moves to the next phase.
BacktrackAlloc.Next(mut self, p: BtaPhase) {
    self.phase = p
    self.cursor = 0
    self.changed = false
}

/// Does at most `budget` (at least 1) units of work on `f`, whose exits name frame states of `g`, and says whether
/// the allocation is done. Scratch memory comes from `a`, the arena `New` was given. Fails with a `CompileError`
/// when the work limit is passed, when the function cannot be placed (see `BtaUnsupported`), or on a malformed input.
export BacktrackAlloc.Step(mut self, a: &Arena into self, f: &helios_ir.MachFunc, g: &helios_ir.Graph, budget: int): layout.CompileError!StepResult {
    var left := if budget < 1 { 1 } else { budget }
    for left > 0 {
        if self.phase == BtaPhase.Done {
            return StepResult.Done
        }
        try self.Spend(1)
        match self.phase {
            .Scan { try self.ScanStep(a, f, g) }
            .Local { try self.LocalStep(f) }
            .Live { try self.LiveStep(f) }
            .Ranges { try self.RangesStep(a, f) }
            .Merge { try self.MergeStep(f) }
            .Prepare { try self.PrepareStep(f) }
            .Queue { try self.QueueStep(f) }
            .Slots { try self.SlotsStep(a, f) }
            .Emit { try self.EmitStep(a, f, g) }
            .Done {}
        }
        left -= 1
    }
    return if self.phase == BtaPhase.Done { StepResult.Done } else { StepResult.More }
}

/// The finished allocation, in `a`, after `Step` said `Done`.
export BacktrackAlloc.Finish(&self, a: &Arena): layout.CompileError!helios_ir.MachAlloc from a {
    if self.phase != BtaPhase.Done {
        fail BtaBad()
    }
    return try self.out.Finish(a)
}

/// What the allocator did (counts for tests and the benchmark).
export BacktrackAlloc.Stats(&self): BacktrackStats {
    return self.stats
}

/// The units of work spent so far.
export BacktrackAlloc.Work(&self): int {
    return self.work
}

/// Allocates `f` (exits naming frame states of `g`) with work limit `limit`, in stepped budget units, in `a`.
export BacktrackRun(a: &Arena, f: &helios_ir.MachFunc, g: &helios_ir.Graph, limit: int): layout.CompileError!helios_ir.MachAlloc from a {
    var st := try BacktrackAlloc.New(a, f, limit)
    for {
        r := try st.Step(a, f, g, DefaultStepBudget)
        if r == StepResult.Done {
            return try st.Finish(a)
        }
    }
}
