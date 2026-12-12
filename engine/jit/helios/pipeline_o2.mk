// Helios O2 Peak pipeline driver (engine docs 6, 8.3, 11): stepped driver chaining representation lowering,
// skeleton split, loop shaping, peeling, partial escape analysis + scalar replacement, e-graph rewriting + extraction +
// elaboration, dead-store elimination, linear cleanups, range refinement + BCE, loop optimizations (overflow, strength
// reduction, LICM, unrolling), post-unroll cleanup + e-graph pass, critical-edge split, `MachLift`, backtracking
// register allocation (`BacktrackAlloc`), and release verification (`VerifyRel`).

import helios_ir
import layout
import oct_heap.stack
import tuning

// Phases of `HeliosO2PipelineWith`.
enum O2Phase: u8 {
    EntryVerify
    ReprFloat
    GlobalPromo
    Repr
    FoldPre
    ElimPre
    SkelPre
    BranchPre
    LoopShapePre
    PeelAndReshape
    Pea
    EgraphPre
    DcePre
    Elim
    Dse
    Fold
    BranchMid
    CopyMid
    RangeRefinePass
    BcePass
    Overflow
    Strength
    Licm
    GlobalSink
    UnrollAndReshape
    SkelPost
    BranchPost
    EgraphPost
    DcePost
    CopyPost
    SplitAndLift
    Verify
    Done
}

// Encapsulates O2 critical-edge split, `MachLift`, and `BacktrackAlloc` (`from a` only, matching `Lsra`'s layout).
view struct O2AllocPass {
    a: &Arena
    abi: helios_ir.Abi
    bta_limit: int
    func: helios_ir.MachFunc
    stats: BacktrackStats
    alloc: helios_ir.MachAlloc
}

O2AllocPass.New(a: &Arena, abi: helios_ir.Abi, bta_limit: int): layout.CompileError!O2AllocPass from a {
    var f := helios_ir.MachFunc.New(a, abi)
    try f.Finish(a)
    build := try helios_ir.MachAllocBuild.New(a, &f)
    alloc := try build.Finish(a)
    return O2AllocPass(
        a: a,
        abi: abi,
        bta_limit: bta_limit,
        func: f,
        stats: BacktrackStats(evictions: 0, splits: 0, minimal_splits: 0, spills: 0, call_splits: 0),
        alloc: alloc,
    )
}

O2AllocPass.RunAll(mut self, g: mut helios_ir.Graph, limits: PipelineLimits, start_work: int): layout.CompileError!int {
    var work := start_work
    nb := g.BlockCount()
    for bi in 0..nb {
        try PipelineCheckLimits(&*g, limits, work)
        work += 1
        try PipelineSplitCriticalBlock(g, Trunc[u32](bi))
    }
    if self.bta_limit <= 0 {
        fail helios_ir.LimitError()
    }
    self.func = try PipelineOrderAndLift(self.a, &*g, self.abi)
    var bta := try BacktrackAlloc.New(self.a, &self.func, self.bta_limit)
    for {
        try PipelineCheckLimits(&*g, limits, work)
        work += 1
        if try bta.Step(self.a, &self.func, &*g, 1) == StepResult.Done {
            break
        }
    }
    self.stats = bta.Stats()
    self.alloc = try bta.Finish(self.a)
    return work
}

/// Generic stepped Helios O2 optimization and backtracking-allocation pipeline parameterized by `PeaLayout` `P`.
export view struct HeliosO2PipelineWith[P: PeaLayout + Plain] {
    a: &Arena
    limits: PipelineLimits
    options: PipelineOptions
    ledger: ReprLedger
    pea_layout: P
    phase: O2Phase
    work: int
    failed: bool
    err: layout.CompileError
    bce_proofs: List[BceProof]
    pinned_entries: List[helios_ir.BlockId]
    alloc_pass: O2AllocPass
}

/// Creates a stepped O2 pipeline using `pea_layout` and `ledger`.
export HeliosO2PipelineWith[P].New(a: &Arena, abi: helios_ir.Abi, limits: PipelineLimits, ledger: &ReprLedger, pea_layout: P): layout.CompileError!HeliosO2PipelineWith[P] from a, ledger, pea_layout {
    return try HeliosO2PipelineWith[P].NewWithOptions(a, abi, limits, ledger, pea_layout, PipelineOptions.Default())
}

/// Creates a stepped O2 pipeline with explicit `PipelineOptions`.
export HeliosO2PipelineWith[P].NewWithOptions(a: &Arena, abi: helios_ir.Abi, limits: PipelineLimits, ledger: &ReprLedger, pea_layout: P, options: PipelineOptions): layout.CompileError!HeliosO2PipelineWith[P] from a, ledger, pea_layout {
    alloc_pass := try O2AllocPass.New(a, abi, limits.bta_limit)
    return HeliosO2PipelineWith[P](
        a: a,
        limits: limits,
        options: options,
        ledger: ReprLedger(sites: ledger.sites),
        pea_layout: pea_layout,
        phase: O2Phase.EntryVerify,
        work: 0,
        failed: false,
        err: layout.CompileError.Internal(),
        bce_proofs: List[BceProof].New(a),
        pinned_entries: List[helios_ir.BlockId].New(a),
        alloc_pass: alloc_pass,
    )
}

/// Creates a stepped O2 pipeline with an empty ledger.
export HeliosO2PipelineWith[P].Start(a: &Arena, abi: helios_ir.Abi, limits: PipelineLimits, pea_layout: P): layout.CompileError!HeliosO2PipelineWith[P] from a, pea_layout {
    return try HeliosO2PipelineWith[P].StartWithOptions(a, abi, limits, pea_layout, PipelineOptions.Default())
}

/// Creates a stepped O2 pipeline with an empty ledger and explicit `PipelineOptions`.
export HeliosO2PipelineWith[P].StartWithOptions(a: &Arena, abi: helios_ir.Abi, limits: PipelineLimits, pea_layout: P, options: PipelineOptions): layout.CompileError!HeliosO2PipelineWith[P] from a, pea_layout {
    alloc_pass := try O2AllocPass.New(a, abi, limits.bta_limit)
    return HeliosO2PipelineWith[P](
        a: a,
        limits: limits,
        options: options,
        ledger: ReprLedger.Empty(),
        pea_layout: pea_layout,
        phase: O2Phase.EntryVerify,
        work: 0,
        failed: false,
        err: layout.CompileError.Internal(),
        bce_proofs: List[BceProof].New(a),
        pinned_entries: List[helios_ir.BlockId].New(a),
        alloc_pass: alloc_pass,
    )
}

/// Units of work executed so far.
export HeliosO2PipelineWith[P].Work(&self): int {
    return self.work
}

/// True when the O2 pipeline finished cleanly.
export HeliosO2PipelineWith[P].IsDone(&self): bool {
    return self.phase == O2Phase.Done && !self.failed
}

/// Machine function produced once `IsDone`.
export HeliosO2PipelineWith[P].Func(&self): layout.CompileError!&helios_ir.MachFunc from self {
    if !self.IsDone() {
        fail layout.CompileError.Internal()
    }
    return &self.alloc_pass.func
}

/// Register allocation produced once `IsDone`.
export HeliosO2PipelineWith[P].Alloc(&self): layout.CompileError!&helios_ir.MachAlloc from self {
    if !self.IsDone() {
        fail layout.CompileError.Internal()
    }
    return &self.alloc_pass.alloc
}

/// Backtracking allocator statistics once `IsDone`.
export HeliosO2PipelineWith[P].BtaStats(&self): BacktrackStats {
    return self.alloc_pass.stats
}

/// Bounds-check elimination proofs recorded during `BcePass` (J34 / L8-06).
export HeliosO2PipelineWith[P].BceProofs(&self): []BceProof from self {
    return self.bce_proofs.Items()
}

// Runs dead-node sweep (clearing orphaned floating pure nodes from killed branches before intake), E-graph saturation,
// cost extraction (`OpCostsX64`), and elaboration unit-by-unit under `limits`.
O2RunEgraph(a: &Arena, g: mut helios_ir.Graph, limits: PipelineLimits, start_work: int, preserve_spectre: bool): layout.CompileError!int {
    var work := start_work
    var pre_dce := try DeadNodes.New(a, &*g)
    work = try PipelineRunLocal(mut pre_dce, g, limits, work)
    var eg := if preserve_spectre {
        prot := try HeliosSpectreProtectedNodes(a, &*g)
        try Egraph.NewWithProtected(a, &*g, RulesMatch, prot)
    } else {
        try Egraph.New(a, &*g, RulesMatch)
    }
    work = try PipelineRunLocal(mut eg, g, limits, work)
    var ext := try Extraction.New(a, eg, tuning.OpCostsX64)
    work = try PipelineRunLocal(mut ext, g, limits, work)
    var elb := try Elaborate.New(a, &*g, ext)
    return try PipelineRunLocal(mut elb, g, limits, work)
}

// Converts `StoreInit` on reference-rep `StoreField`/`StoreElement` nodes (emitted by `PeaPass` for materialized
// escapes) into `StoreBarrier` right before `SplitAndLift` so x64 ISel and `VerifyBarrier` stay 100% BR4-sound
// even when `AllocObject` allocates into old space (`tests_rows_isel.mk` / Lane live PEA).
O2LowerStoreInit(g: mut helios_ir.Graph): layout.CompileError!void {
    for ni in 0..g.NodeCount() {
        n := Trunc[u32](ni)
        if !helios_ir.IsLiveNode(&*g, n) {
            continue
        }
        nd := g.NodeAt(n)
        if (nd.flags & helios_ir.StoreInit) == 0 {
            continue
        }
        val_idx := match nd.op {
            .StoreField { 1 }
            .StoreElement { 2 }
            _ { -1 }
        }
        if val_idx < 0 || g.InputCount(n) <= val_idx {
            continue
        }
        v := g.Input(n, val_idx)
        if v != helios_ir.NoNode && g.RepOf(v).IsReference() {
            try g.SetFlags(n, (nd.flags & ~helios_ir.StoreInit) | helios_ir.StoreBarrier)
        }
    }
}

// Re-fuses `SkelSplit`'s `Guard(Int32*Fits(a, b)) !NoOverflow` + matching pure `Int32Add/Sub/Mul/Neg(a, b)` in
// the same block back into `Int32*Checked(a, b)` right before `SplitAndLift`, giving tight `add/sub/imul + jo exit`
// with zero duplicate operations or stack spills.
O2FuseCheckedArith(a: &Arena, g: mut helios_ir.Graph): layout.CompileError!void {
    nn := g.NodeCount()
    if nn == 0 {
        return
    }
    var uses := a.Slice[u32](nn) else { fail layout.CompileError(kind: layout.CompileErrorKind.Limit) }
    for ni in 0..nn {
        n := Trunc[u32](ni)
        if !helios_ir.IsLiveNode(&*g, n) {
            continue
        }
        for k in 0..g.InputCount(n) {
            x := g.Input(n, k)
            if x != helios_ir.NoNode && int(x) < nn {
                uses[int(x)] += 1
            }
        }
        var fs := g.NodeAt(n).frame_state
        for fs != helios_ir.NoFrameState {
            st := g.FrameStateAt(fs)
            for k in 0..int(st.nvalues) {
                x := g.FrameStateValue(fs, k)
                if x != helios_ir.NoNode && int(x) < nn {
                    uses[int(x)] += 1
                }
            }
            fs = st.parent
        }
    }
    var fused := 0
    for bi in 0..g.BlockCount() {
        b := Trunc[u32](bi)
        if g.BlockAt(b).dead {
            continue
        }
        var n := g.First(b)
        for n != helios_ir.NoNode {
            var next := g.Next(n)
            if int(n) >= uses.Len() || !helios_ir.IsLiveNode(&*g, n) || uses[int(n)] != 1 {
                n = next
                continue
            }
            fop := g.Op(n)
            pure_op := match fop {
                .Int32AddFits { helios_ir.Op.Int32Add }
                .Int32SubFits { helios_ir.Op.Int32Sub }
                .Int32MulFits { helios_ir.Op.Int32Mul }
                .Int32NegFits { helios_ir.Op.Int32Neg }
                _ {
                    n = next
                    continue
                }
            }
            chk_op := match fop {
                .Int32AddFits { helios_ir.Op.Int32AddChecked }
                .Int32SubFits { helios_ir.Op.Int32SubChecked }
                .Int32MulFits { helios_ir.Op.Int32MulChecked }
                _ { helios_ir.Op.Int32NegChecked }
            }
            is_unary := fop == helios_ir.Op.Int32NegFits
            if (!is_unary && g.InputCount(n) != 2) || (is_unary && g.InputCount(n) != 1) {
                n = next
                continue
            }
            in0 := g.Input(n, 0)
            in1 := if is_unary { helios_ir.NoNode } else { g.Input(n, 1) }
            // Find the single `Guard(n) !NoOverflow` in this block (only crossing pure nodes).
            var guard := helios_ir.NoNode
            var cur := next
            for cur != helios_ir.NoNode {
                if g.Op(cur) == helios_ir.Op.Guard && g.InputCount(cur) == 1 && g.Input(cur, 0) == n &&
                    g.NodeAt(cur).check == helios_ir.CheckKind.NoOverflow {
                    guard = cur
                    break
                }
                if g.NodeAt(cur).effect != helios_ir.Effect.Pure {
                    break
                }
                cur = g.Next(cur)
            }
            if guard == helios_ir.NoNode {
                n = next
                continue
            }
            // Find matching pure `Int32Add/Sub/Mul/Neg` later in the same block.
            comm := fop == helios_ir.Op.Int32AddFits || fop == helios_ir.Op.Int32MulFits
            var arith := helios_ir.NoNode
            var scan := g.Next(guard)
            for scan != helios_ir.NoNode {
                if g.Op(scan) == pure_op {
                    matched := if is_unary {
                        g.InputCount(scan) == 1 && g.Input(scan, 0) == in0
                    } else if g.InputCount(scan) == 2 {
                        (g.Input(scan, 0) == in0 && g.Input(scan, 1) == in1) ||
                            (comm && g.Input(scan, 0) == in1 && g.Input(scan, 1) == in0)
                    } else {
                        false
                    }
                    if matched {
                        arith = scan
                        break
                    }
                }
                scan = g.Next(scan)
            }
            if arith == helios_ir.NoNode {
                n = next
                continue
            }
            // Fuse `(n, guard, arith)` into `chk_op` at `guard`'s position.
            chk := if is_unary {
                try g.InsertBefore(guard, chk_op, helios_ir.Rep.Int32, &[in0])
            } else {
                try g.InsertBefore(guard, chk_op, helios_ir.Rep.Int32, &[in0, in1])
            }
            gnd := *g.NodeAt(guard)
            try g.SetCheckKind(chk, gnd.check)
            try g.SetFrameState(chk, gnd.frame_state)
            if gnd.site != helios_ir.NoSite {
                s := g.SiteOf(guard)
                try g.SetSite(chk, s.code, s.offset)
            }
            try g.ReplaceUses(arith, chk)
            if next == guard {
                next = g.Next(guard)
            }
            if next == arith {
                next = g.Next(arith)
            }
            try g.Remove(arith)
            try g.Remove(guard)
            try g.Remove(n)
            fused += 1
            n = next
        }
    }
    if fused > 0 {
        g.CompactForwarding()
    }
}

// Strips `RangeRefine` pseudo-ops (`Op.Refine(x, _)`) back to `x`, validating operand and representation invariants.
O2StripRefines(g: mut helios_ir.Graph): layout.CompileError!void {
    var stripped := 0
    for ni in 0..g.NodeCount() {
        n := Trunc[u32](ni)
        if !helios_ir.IsLiveNode(&*g, n) || g.Op(n) != helios_ir.Op.Refine {
            continue
        }
        if g.InputCount(n) < 1 {
            fail layout.CompileError.Verify()
        }
        x := g.Input(n, 0)
        if x == helios_ir.NoNode || x == n || !helios_ir.IsLiveNode(&*g, x) {
            fail layout.CompileError.Verify()
        }
        if g.RepOf(n) != g.RepOf(x) {
            fail layout.CompileError.Verify()
        }
        try g.ReplaceUses(n, x)
        try g.Remove(n)
        stripped += 1
    }
    if stripped > 0 {
        g.CompactForwarding()
    }
}

// Advances one phase of O2, stepping its subpasses unit-by-unit under `limits`.
HeliosO2PipelineWith[P].StepUnit(mut self, g: mut helios_ir.Graph): layout.CompileError!void {
    try PipelineCheckLimits(&*g, self.limits, self.work)
    match self.phase {
        .EntryVerify {
            self.work += 1
            try VerifyIrBasic(self.a, &*g)
            if self.options.spectre_index_mask {
                try HeliosVerifySpectreMask(self.a, &*g)
            }
            self.phase = O2Phase.ReprFloat
        }
        .ReprFloat {
            var p := try ReprFloatPass.New(self.a, &*g, &self.ledger)
            self.work = try PipelineRunLocal(mut p, g, self.limits, self.work)
            self.phase = O2Phase.GlobalPromo
        }
        .GlobalPromo {
            if GraphHasLoadGlobal(&*g) {
                var sh := try LoopShape.New(self.a, &*g)
                self.work = try PipelineRunLocal(mut sh, g, self.limits, self.work)
                var gp := try LoptGlobalPromo.New(self.a, &*g)
                self.work = try PipelineRunLocal(mut gp, g, self.limits, self.work)
            }
            self.phase = O2Phase.Repr
        }
        .Repr {
            var p := try ReprPass.New(self.a, &*g)
            self.work = try PipelineRunLocal(mut p, g, self.limits, self.work)
            _ = try O2UnboxFrameStates(g)
            self.phase = O2Phase.FoldPre
        }
        .FoldPre {
            var p := try LinConstFold.NewWithSpectre(self.a, &*g, self.options.spectre_index_mask)
            self.work = try PipelineRunLocal(mut p, g, self.limits, self.work)
            self.phase = O2Phase.ElimPre
        }
        .ElimPre {
            var p := try LinRedundancy.NewWithSpectre(self.a, &*g, LinScope.Block, self.options.spectre_index_mask)
            self.work = try PipelineRunLocal(mut p, g, self.limits, self.work)
            self.phase = O2Phase.SkelPre
        }
        .SkelPre {
            if self.options.spectre_index_mask {
                var p := try SkelSplitProtected.New(self.a, &*g)
                self.work = try PipelineRunLocal(mut p, g, self.limits, self.work)
            } else {
                var p := SkelSplit.New(&*g)
                self.work = try PipelineRunLocal(mut p, g, self.limits, self.work)
            }
            self.phase = O2Phase.BranchPre
        }
        .BranchPre {
            var p := LinBranchFold.NewWithPinned(self.a, &*g, self.pinned_entries.Items())
            self.work = try PipelineRunLocal(mut p, g, self.limits, self.work)
            _ = try O2CfgMerge(self.a, g, self.pinned_entries.Items())
            if (try O2UnboxBoxedPhis(self.a, g, true)) > 0 {
                _ = try O2UnboxFrameStates(g)
            }
            self.phase = O2Phase.LoopShapePre
        }
        .LoopShapePre {
            var p := try LoopShape.New(self.a, &*g)
            self.work = try PipelineRunLocal(mut p, g, self.limits, self.work)
            if GraphHasLoadGlobal(&*g) {
                var gp := try LoptGlobalPromo.New(self.a, &*g)
                self.work = try PipelineRunLocal(mut gp, g, self.limits, self.work)
                if gp.Hoisted() + gp.Promoted() > 0 {
                    if (try O2UnboxBoxedPhis(self.a, g, true)) > 0 {
                        _ = try O2UnboxFrameStates(g)
                    }
                }
            }
            self.phase = O2Phase.PeelAndReshape
        }
        .PeelAndReshape {
            var p := try LoptPeel.New(self.a, &*g)
            self.work = try PipelineRunLocal(mut p, g, self.limits, self.work)
            if p.Peeled() > 0 {
                var sh := try LoopShape.New(self.a, &*g)
                self.work = try PipelineRunLocal(mut sh, g, self.limits, self.work)
                _ = try O2UnboxBoxedPhis(self.a, g, true)
                _ = try O2UnboxFrameStates(g)
            }
            self.phase = O2Phase.Pea
        }
        .Pea {
            var p := try PeaStart(self.a, &*g, &self.pea_layout)
            self.work = try PipelineRunLocal(mut p, g, self.limits, self.work)
            self.phase = O2Phase.EgraphPre
        }
        .EgraphPre {
            self.work = try O2RunEgraph(self.a, g, self.limits, self.work, self.options.spectre_index_mask)
            self.phase = O2Phase.DcePre
        }
        .DcePre {
            _ = try O2UnboxFrameStates(g)
            var p := try DeadNodes.New(self.a, &*g)
            self.work = try PipelineRunLocal(mut p, g, self.limits, self.work)
            self.phase = O2Phase.Elim
        }
        .Elim {
            var p := try LinRedundancy.NewWithSpectre(self.a, &*g, LinScope.Extended, self.options.spectre_index_mask)
            self.work = try PipelineRunLocal(mut p, g, self.limits, self.work)
            self.phase = O2Phase.Dse
        }
        .Dse {
            var p := try DseStart(self.a, &*g)
            self.work = try PipelineRunLocal(mut p, g, self.limits, self.work)
            self.phase = O2Phase.Fold
        }
        .Fold {
            var p := try LinConstFold.NewWithSpectre(self.a, &*g, self.options.spectre_index_mask)
            self.work = try PipelineRunLocal(mut p, g, self.limits, self.work)
            self.phase = O2Phase.BranchMid
        }
        .BranchMid {
            var p := LinBranchFold.NewWithPinned(self.a, &*g, self.pinned_entries.Items())
            self.work = try PipelineRunLocal(mut p, g, self.limits, self.work)
            _ = try O2CfgMerge(self.a, g, self.pinned_entries.Items())
            var cf := try LinConstFold.NewWithSpectre(self.a, &*g, self.options.spectre_index_mask)
            self.work = try PipelineRunLocal(mut cf, g, self.limits, self.work)
            self.phase = O2Phase.CopyMid
        }
        .CopyMid {
            var p := try LinCopyProp.New(self.a, &*g)
            self.work = try PipelineRunLocal(mut p, g, self.limits, self.work)
            self.phase = O2Phase.RangeRefinePass
        }
        .RangeRefinePass {
            var p := try RangeRefine.New(self.a, &*g)
            self.work = try PipelineRunLocal(mut p, g, self.limits, self.work)
            self.phase = O2Phase.BcePass
        }
        .BcePass {
            var p := try Bce.New(self.a, &*g)
            self.work = try PipelineRunLocal(mut p, g, self.limits, self.work)
            for pf in p.Proofs() {
                self.bce_proofs.Push(pf) else { fail layout.CompileError(kind: layout.CompileErrorKind.Limit) }
            }
            if self.options.spectre_index_mask && p.Proofs().Len() > 0 {
                facts := try BceFacts.Build(self.a, &*g)
                var search := try BceSearch.New(self.a, g.NodeCount())
                for pf in p.Proofs() {
                    if !(try BceRecheck(&facts, &*g, mut search, &pf)) {
                        fail layout.CompileError.Verify()
                    }
                }
            }
            self.phase = O2Phase.Overflow
        }
        .Overflow {
            var p := try LoptOverflow.New(self.a, &*g)
            self.work = try PipelineRunLocal(mut p, g, self.limits, self.work)
            try O2StripRefines(g)
            self.phase = O2Phase.Strength
        }
        .Strength {
            var p := try LoptStrength.New(self.a, &*g)
            self.work = try PipelineRunLocal(mut p, g, self.limits, self.work)
            self.phase = O2Phase.Licm
        }
        .Licm {
            var p := try LoptLicm.NewWithSpectre(self.a, &*g, self.options.spectre_index_mask)
            self.work = try PipelineRunLocal(mut p, g, self.limits, self.work)
            if p.Moved() > 0 {
                // Deduplicate hoisted loads against peeled iteration-0 loads in the preheader so dominating
                // tag/shape guards eliminate redundant checks inside the loop body before GlobalSink/Unroll.
                var elim := try LinRedundancy.NewWithSpectre(self.a, &*g, LinScope.Extended, self.options.spectre_index_mask)
                self.work = try PipelineRunLocal(mut elim, g, self.limits, self.work)
            }
            self.phase = O2Phase.GlobalSink
        }
        .GlobalSink {
            var sunk := 0
            if self.options.spectre_index_mask && self.bce_proofs.Len() > 0 {
                nb := g.BlockCount()
                var skip := self.a.Slice[bool](nb) else { fail layout.CompileError(kind: layout.CompileErrorKind.Limit) }
                for pf in self.bce_proofs.Items() {
                    if int(pf.block) < nb {
                        skip[int(pf.block)] = true
                    }
                }
                var gs := try LoptGlobalSink.NewWithSkipBlocks(self.a, &*g, skip[..])
                self.work = try PipelineRunLocal(mut gs, g, self.limits, self.work)
                sunk = gs.Sunk()
            } else {
                var gs := try LoptGlobalSink.New(self.a, &*g)
                self.work = try PipelineRunLocal(mut gs, g, self.limits, self.work)
                sunk = gs.Sunk()
            }
            if sunk > 0 {
                // Re-run LICM + BCE on the newly safepoint-free inner chunk loops (`eff.safepoint == false`),
                // hoisting `CheckShape`, `CheckElementsKind`, `OffElements`, `OffStoreLength`, and `CheckBounds`
                // into `chunk_prep` (100% moving-GC sound because zero safepoints exist inside the chunk!).
                var sh := try LoopShape.New(self.a, &*g)
                self.work = try PipelineRunLocal(mut sh, g, self.limits, self.work)
                var licm := try LoptLicm.NewWithSpectre(self.a, &*g, self.options.spectre_index_mask)
                self.work = try PipelineRunLocal(mut licm, g, self.limits, self.work)
                if licm.Moved() > 0 || licm.Hoisted() > 0 {
                    var elim := try LinRedundancy.NewWithSpectre(self.a, &*g, LinScope.Extended, self.options.spectre_index_mask)
                    self.work = try PipelineRunLocal(mut elim, g, self.limits, self.work)
                }
                var rr := try RangeRefine.New(self.a, &*g)
                self.work = try PipelineRunLocal(mut rr, g, self.limits, self.work)
                var bce2 := try Bce.New(self.a, &*g)
                self.work = try PipelineRunLocal(mut bce2, g, self.limits, self.work)
                for pf in bce2.Proofs() {
                    self.bce_proofs.Push(pf) else { fail layout.CompileError(kind: layout.CompileErrorKind.Limit) }
                }
                if self.options.spectre_index_mask && bce2.Proofs().Len() > 0 {
                    facts := try BceFacts.Build(self.a, &*g)
                    var search := try BceSearch.New(self.a, g.NodeCount())
                    for pf in bce2.Proofs() {
                        if !(try BceRecheck(&facts, &*g, mut search, &pf)) {
                            fail layout.CompileError.Verify()
                        }
                    }
                }
                try O2StripRefines(g)
            }
            self.phase = O2Phase.UnrollAndReshape
        }
        .UnrollAndReshape {
            var pre_sh := try LoopShape.New(self.a, &*g)
            self.work = try PipelineRunLocal(mut pre_sh, g, self.limits, self.work)
            var unrolled := 0
            var masked := false
            if self.options.spectre_index_mask && self.bce_proofs.Len() > 0 {
                nb := g.BlockCount()
                var skip := self.a.Slice[bool](nb) else { fail layout.CompileError(kind: layout.CompileErrorKind.Limit) }
                for pf in self.bce_proofs.Items() {
                    if int(pf.block) < nb {
                        skip[int(pf.block)] = true
                    }
                }
                var p := try LoptUnroll.NewWithSkipBlocks(self.a, &*g, skip[..])
                self.work = try PipelineRunLocal(mut p, g, self.limits, self.work)
                unrolled = p.Unrolled()
                masked = p.masked
            } else {
                var p := try LoptUnroll.New(self.a, &*g)
                self.work = try PipelineRunLocal(mut p, g, self.limits, self.work)
                unrolled = p.Unrolled()
                masked = p.masked
            }
            if unrolled > 0 {
                var sh := try LoopShape.New(self.a, &*g)
                self.work = try PipelineRunLocal(mut sh, g, self.limits, self.work)
                var cf := try LinConstFold.NewWithSpectre(self.a, &*g, self.options.spectre_index_mask)
                self.work = try PipelineRunLocal(mut cf, g, self.limits, self.work)
                // Only these loops can expose new invariant address chains.
                // Leave the hardened pipeline and its recorded proofs alone.
                if masked && !self.options.spectre_index_mask {
                    var licm := try LoptLicm.New(self.a, &*g)
                    licm.after_mask_unroll = true
                    self.work = try PipelineRunLocal(mut licm, g, self.limits, self.work)
                }
            }
            self.phase = O2Phase.SkelPost
        }
        .SkelPost {
            if self.options.spectre_index_mask {
                var p := try SkelSplitProtected.New(self.a, &*g)
                self.work = try PipelineRunLocal(mut p, g, self.limits, self.work)
            } else {
                var p := SkelSplit.New(&*g)
                self.work = try PipelineRunLocal(mut p, g, self.limits, self.work)
            }
            self.phase = O2Phase.BranchPost
        }
        .BranchPost {
            var p := LinBranchFold.NewWithPinned(self.a, &*g, self.pinned_entries.Items())
            self.work = try PipelineRunLocal(mut p, g, self.limits, self.work)
            _ = try O2CfgMerge(self.a, g, self.pinned_entries.Items())
            self.phase = O2Phase.EgraphPost
        }
        .EgraphPost {
            self.work = try O2RunEgraph(self.a, g, self.limits, self.work, self.options.spectre_index_mask)
            self.phase = O2Phase.DcePost
        }
        .DcePost {
            _ = try O2UnboxFrameStates(g)
            var p := try DeadNodes.New(self.a, &*g)
            self.work = try PipelineRunLocal(mut p, g, self.limits, self.work)
            try O2StripRefines(g)
            self.phase = O2Phase.CopyPost
        }
        .CopyPost {
            var p := try LinCopyProp.New(self.a, &*g)
            self.work = try PipelineRunLocal(mut p, g, self.limits, self.work)
            try O2FuseCheckedArith(self.a, g)
            try O2LowerStoreInit(g)
            self.phase = O2Phase.SplitAndLift
        }
        .SplitAndLift {
            self.work = try self.alloc_pass.RunAll(g, self.limits, self.work)
            self.phase = O2Phase.Verify
        }
        .Verify {
            self.work += 1
            if self.options.spectre_index_mask {
                try HeliosVerifySpectreMaskWithProofs(self.a, &*g, some(self.bce_proofs.Items()))
            }
            try VerifyRel(self.a, &*g, &self.alloc_pass.func, &self.alloc_pass.alloc)
            self.phase = O2Phase.Done
        }
        .Done {}
    }
}

impl[P: PeaLayout + Plain] SteppedPass for HeliosO2PipelineWith[P] {
    /// Runs at most `budget` (minimum 1) phases of the O2 pipeline over `g`. Latches failures cleanly (G1).
    Step(mut self, g: mut helios_ir.Graph, budget: int): layout.CompileError!StepResult {
        if self.failed {
            fail self.err
        }
        if self.phase == O2Phase.Done {
            return StepResult.Done
        }
        var left := if budget < 1 { 1 } else { budget }
        for left > 0 && self.phase != O2Phase.Done {
            self.StepUnit(g) else e {
                self.failed = true
                self.err = e
                fail e
            }
            left -= 1
        }
        return if self.phase == O2Phase.Done { StepResult.Done } else { StepResult.More }
    }
}

/// Default stepped Helios O2 pipeline using `PipelineNoPeaLayout`.
export view struct HeliosO2Pipeline {
    inner: HeliosO2PipelineWith[PipelineNoPeaLayout]
}

/// Creates a stepped O2 pipeline for `abi` and `limits`, reading `ledger`.
export HeliosO2Pipeline.New(a: &Arena, abi: helios_ir.Abi, limits: PipelineLimits, ledger: &ReprLedger): layout.CompileError!HeliosO2Pipeline from a, ledger {
    return try HeliosO2Pipeline.NewWithOptions(a, abi, limits, ledger, PipelineOptions.Default())
}

/// Creates a stepped O2 pipeline with explicit `PipelineOptions`.
export HeliosO2Pipeline.NewWithOptions(a: &Arena, abi: helios_ir.Abi, limits: PipelineLimits, ledger: &ReprLedger, options: PipelineOptions): layout.CompileError!HeliosO2Pipeline from a, ledger {
    inner := try HeliosO2PipelineWith[PipelineNoPeaLayout].NewWithOptions(a, abi, limits, ledger, PipelineNoPeaLayout(unused: 0), options)
    return HeliosO2Pipeline(inner: inner)
}

/// Creates a stepped O2 pipeline with an empty ledger.
export HeliosO2Pipeline.Start(a: &Arena, abi: helios_ir.Abi, limits: PipelineLimits): layout.CompileError!HeliosO2Pipeline from a {
    return try HeliosO2Pipeline.StartWithOptions(a, abi, limits, PipelineOptions.Default())
}

/// Creates a stepped O2 pipeline with an empty ledger and explicit `PipelineOptions`.
export HeliosO2Pipeline.StartWithOptions(a: &Arena, abi: helios_ir.Abi, limits: PipelineLimits, options: PipelineOptions): layout.CompileError!HeliosO2Pipeline from a {
    inner := try HeliosO2PipelineWith[PipelineNoPeaLayout].StartWithOptions(a, abi, limits, PipelineNoPeaLayout(unused: 0), options)
    return HeliosO2Pipeline(inner: inner)
}

/// Units of work executed so far.
export HeliosO2Pipeline.Work(&self): int {
    return self.inner.Work()
}

/// True when the O2 pipeline finished cleanly.
export HeliosO2Pipeline.IsDone(&self): bool {
    return self.inner.IsDone()
}

/// Machine function produced once `IsDone`.
export HeliosO2Pipeline.Func(&self): layout.CompileError!&helios_ir.MachFunc from self {
    return try self.inner.Func()
}

/// Register allocation produced once `IsDone`.
export HeliosO2Pipeline.Alloc(&self): layout.CompileError!&helios_ir.MachAlloc from self {
    return try self.inner.Alloc()
}

/// Backtracking allocator statistics once `IsDone`.
export HeliosO2Pipeline.BtaStats(&self): BacktrackStats {
    return self.inner.BtaStats()
}

/// Bounds-check elimination proofs recorded during `BcePass` (J34 / L8-06).
export HeliosO2Pipeline.BceProofs(&self): []BceProof from self {
    return self.inner.BceProofs()
}

impl SteppedPass for HeliosO2Pipeline {
    /// Runs at most `budget` (minimum 1) phases of the O2 pipeline over `g`.
    Step(mut self, g: mut helios_ir.Graph, budget: int): layout.CompileError!StepResult {
        return try self.inner.Step(g, budget)
    }
}

/// Runs the O2 pipeline with `PipelineNoPeaLayout` to completion in steps of `budget`.
export HeliosO2Run(a: &Arena, g: mut helios_ir.Graph, abi: helios_ir.Abi, limits: PipelineLimits, ledger: &ReprLedger, budget: int): layout.CompileError!HeliosO2Pipeline from a, ledger {
    return try HeliosO2RunWithOptions(a, g, abi, limits, ledger, PipelineOptions.Default(), budget)
}

/// Runs the O2 pipeline with explicit `PipelineOptions` to completion in steps of `budget`.
export HeliosO2RunWithOptions(a: &Arena, g: mut helios_ir.Graph, abi: helios_ir.Abi, limits: PipelineLimits, ledger: &ReprLedger, options: PipelineOptions, budget: int): layout.CompileError!HeliosO2Pipeline from a, ledger {
    var p := try HeliosO2Pipeline.NewWithOptions(a, abi, limits, ledger, options)
    _ = try RunStepped(mut p, g, budget)
    return p
}

/// Runs the generic O2 pipeline with `pea_layout` to completion in steps of `budget`.
export HeliosO2RunWith[P: PeaLayout + Plain](a: &Arena, g: mut helios_ir.Graph, abi: helios_ir.Abi, limits: PipelineLimits, ledger: &ReprLedger, pea_layout: P, budget: int): layout.CompileError!HeliosO2PipelineWith[P] from a, ledger, pea_layout {
    var p := try HeliosO2PipelineWith[P].New(a, abi, limits, ledger, pea_layout)
    _ = try RunStepped(mut p, g, budget)
    return p
}

/// Runs the generic O2 pipeline with explicit `PipelineOptions` to completion in steps of `budget`.
export HeliosO2RunWithOptionsAndPea[P: PeaLayout + Plain](a: &Arena, g: mut helios_ir.Graph, abi: helios_ir.Abi, limits: PipelineLimits, ledger: &ReprLedger, pea_layout: P, options: PipelineOptions, budget: int): layout.CompileError!HeliosO2PipelineWith[P] from a, ledger, pea_layout {
    var p := try HeliosO2PipelineWith[P].NewWithOptions(a, abi, limits, ledger, pea_layout, options)
    _ = try RunStepped(mut p, g, budget)
    return p
}

// Phases of bytecode-to-O2 build+optimize pipeline.
enum O2BuildPhase: u8 {
    Build
    Optimize
    Done
}

/// End-to-end stepped O2 driver from bytecode (`InlinePass` with `InlineLimitsO2`) through `HeliosO2PipelineWith`.
export view struct HeliosO2BuildPipeline[L: BuildLowering + Plain, C: InlineCallees, V: ValidityCells + Plain, P: PeaLayout + Plain] {
    a: &Arena
    limits: PipelineLimits
    phase: O2BuildPhase
    work: int
    failed: bool
    err: layout.CompileError
    inl: InlinePass[L, C, V]
    pipe: HeliosO2PipelineWith[P]
}

/// Creates a stepped bytecode-to-O2 pipeline for `input` (`fn_index`, `start_pc`), entering default prologue in `g`.
export HeliosO2BuildPipeline[L, C, V, P].New(a: &Arena, g: mut helios_ir.Graph, input: &CompileInput, inner: L, callees: &C, cells: V, pea_layout: P, abi: helios_ir.Abi, limits: PipelineLimits, fn_index: u32, start_pc: u32): layout.CompileError!HeliosO2BuildPipeline[L, C, V, P] from a, input, inner, callees, cells, pea_layout {
    return try HeliosO2BuildPipeline[L, C, V, P].NewWithOptions(a, g, input, inner, callees, cells, pea_layout, abi, limits, fn_index, start_pc, PipelineOptions.Default())
}

/// Creates a stepped bytecode-to-O2 pipeline with explicit `PipelineOptions`.
export HeliosO2BuildPipeline[L, C, V, P].NewWithOptions(a: &Arena, g: mut helios_ir.Graph, input: &CompileInput, inner: L, callees: &C, cells: V, pea_layout: P, abi: helios_ir.Abi, limits: PipelineLimits, fn_index: u32, start_pc: u32, options: PipelineOptions): layout.CompileError!HeliosO2BuildPipeline[L, C, V, P] from a, input, inner, callees, cells, pea_layout {
    if g.BlockCount() != 0 {
        fail layout.CompileError.Verify()
    }
    pipe := try HeliosO2PipelineWith[P].StartWithOptions(a, abi, limits, pea_layout, options)
    var b := Builder.New(a, CompileInput(rec: input.rec, profiles: input.profiles), BuildFrame.Outer())
    b.SetSpectreMask(options.spectre_index_mask)
    b.SetDataCageMask(options.EffectiveDataCageMask())
    try b.EnterDefault(g)
    inl := InlinePass[L, C, V].New(a, b, inner, callees, cells, InlineLimitsO2(), fn_index, start_pc)
    return HeliosO2BuildPipeline[L, C, V, P](
        a: a,
        limits: limits,
        phase: O2BuildPhase.Build,
        work: 0,
        failed: false,
        err: layout.CompileError.Internal(),
        inl: inl,
        pipe: pipe,
    )
}

/// Creates a stepped OSR bytecode-to-O2 pipeline starting at loop header `loop_pc` with full `InlinePass` :
/// enters block 0 with `Param` header cells (`Keep` for `OuterArgc`) and `Op.OsrValue` live frame registers, then
/// runs `InlinePass` with `InlineLimitsO2` from `loop_pc` through `HeliosO2PipelineWith`.
export HeliosO2BuildPipeline[L, C, V, P].NewOsr(a: &Arena, g: mut helios_ir.Graph, input: &CompileInput, inner: L, callees: &C, cells: V, pea_layout: P, abi: helios_ir.Abi, limits: PipelineLimits, fn_index: u32, loop_pc: u32): layout.CompileError!HeliosO2BuildPipeline[L, C, V, P] from a, input, inner, callees, cells, pea_layout {
    return try HeliosO2BuildPipeline[L, C, V, P].NewOsrWithOptions(a, g, input, inner, callees, cells, pea_layout, abi, limits, fn_index, loop_pc, PipelineOptions.Default())
}

/// Creates a stepped OSR bytecode-to-O2 pipeline with explicit `PipelineOptions` and `InlinePass` .
export HeliosO2BuildPipeline[L, C, V, P].NewOsrWithOptions(a: &Arena, g: mut helios_ir.Graph, input: &CompileInput, inner: L, callees: &C, cells: V, pea_layout: P, abi: helios_ir.Abi, limits: PipelineLimits, fn_index: u32, loop_pc: u32, options: PipelineOptions): layout.CompileError!HeliosO2BuildPipeline[L, C, V, P] from a, input, inner, callees, cells, pea_layout {
    if g.BlockCount() != 0 {
        fail layout.CompileError.Verify()
    }
    pipe := try HeliosO2PipelineWith[P].StartWithOptions(a, abi, limits, pea_layout, options)
    b0 := try g.AddBlock()
    var b := Builder.New(a, CompileInput(rec: input.rec, profiles: input.profiles), BuildFrame.Outer())
    b.SetFnIndex(fn_index)
    b.SetSpectreMask(options.spectre_index_mask)
    b.SetDataCageMask(options.EffectiveDataCageMask())
    try b.Enter(b0)
    callee := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    nt := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamNewTarget, helios_ir.NoInputs)
    argc := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArgc, helios_ir.NoInputs)
    b.SetHeader(callee, argc, nt)
    for r in 0..b.RegCount() {
        rv := try g.AddImm(b0, helios_ir.Op.OsrValue, helios_ir.Rep.Tagged, stack.CellThis + Trunc[u64](r), helios_ir.NoInputs)
        try g.SetLocs(rv, helios_ir.LocSet.Frame())
        try b.InitReg(r, rv)
    }
    inl := InlinePass[L, C, V].New(a, b, inner, callees, cells, InlineLimitsO2(), fn_index, loop_pc)
    return HeliosO2BuildPipeline[L, C, V, P](
        a: a,
        limits: limits,
        phase: O2BuildPhase.Build,
        work: 0,
        failed: false,
        err: layout.CompileError.Internal(),
        inl: inl,
        pipe: pipe,
    )
}

/// Units of work executed so far across build and O2 passes.
export HeliosO2BuildPipeline[L, C, V, P].Work(&self): int {
    return self.work + self.pipe.Work()
}

/// True when the build and O2 optimization/allocation finished cleanly.
export HeliosO2BuildPipeline[L, C, V, P].IsDone(&self): bool {
    return self.phase == O2BuildPhase.Done && !self.failed
}

/// Machine function produced once `IsDone`.
export HeliosO2BuildPipeline[L, C, V, P].Func(&self): layout.CompileError!&helios_ir.MachFunc from self {
    return try self.pipe.Func()
}

/// Register allocation produced once `IsDone`.
export HeliosO2BuildPipeline[L, C, V, P].Alloc(&self): layout.CompileError!&helios_ir.MachAlloc from self {
    return try self.pipe.Alloc()
}

/// Backtracking allocator statistics once `IsDone`.
export HeliosO2BuildPipeline[L, C, V, P].BtaStats(&self): BacktrackStats {
    return self.pipe.BtaStats()
}

/// Assumptions recorded during graph building (J32).
export HeliosO2BuildPipeline[L, C, V, P].Deps(&self): []Assumption from self {
    return self.inl.Deps()
}

/// Inlined frame metadata recorded during graph building (J25).
export HeliosO2BuildPipeline[L, C, V, P].Frames(&self): []InlineFrame from self {
    return self.inl.Frames()
}

/// Constant-pool atom references recorded during graph building (J33).
export HeliosO2BuildPipeline[L, C, V, P].ConstRefs(&self): []u32 from self {
    return self.inl.ConstRefs()
}

/// Bounds-check elimination proofs recorded during O2 `BcePass` (J34 / L8-06).
export HeliosO2BuildPipeline[L, C, V, P].BceProofs(&self): []BceProof from self {
    return self.pipe.BceProofs()
}

HeliosO2BuildPipeline[L, C, V, P].StepUnit(mut self, g: mut helios_ir.Graph): layout.CompileError!void {
    total := self.work + self.pipe.Work()
    try PipelineCheckLimits(&*g, self.limits, total)
    match self.phase {
        .Build {
            self.work += 1
            if try self.inl.Step(g, 1) == StepResult.Done {
                try VerifyIrBasic(self.a, &*g)
                if self.pipe.options.spectre_index_mask {
                    try HeliosVerifySpectreMask(self.a, &*g)
                }
                ledger := try PipelineCopyLedger(self.a, self.inl.Ledger())
                var rf := try ReprFloatPass.New(self.a, &*g, &ledger)
                self.work = try PipelineRunLocal(mut rf, g, self.limits, self.work)
                self.pipe.limits = PipelineLimits(
                    work_limit: self.limits.work_limit - self.work,
                    max_nodes: self.limits.max_nodes,
                    bta_limit: self.limits.bta_limit,
                )
                self.pipe.pinned_entries.Clear()
                for fr in self.inl.Frames() {
                    self.pipe.pinned_entries.Push(fr.entry) else { fail helios_ir.LimitError() }
                }
                self.pipe.phase = O2Phase.GlobalPromo
                self.phase = O2BuildPhase.Optimize
            }
        }
        .Optimize {
            if try self.pipe.Step(g, 1) == StepResult.Done {
                self.phase = O2BuildPhase.Done
            }
        }
        .Done {}
    }
}

impl[L: BuildLowering + Plain, C: InlineCallees, V: ValidityCells + Plain, P: PeaLayout + Plain] SteppedPass for HeliosO2BuildPipeline[L, C, V, P] {
    /// Steps the bytecode-to-O2 compile by at most `budget` (minimum 1) units.
    Step(mut self, g: mut helios_ir.Graph, budget: int): layout.CompileError!StepResult {
        if self.failed {
            fail self.err
        }
        if self.phase == O2BuildPhase.Done {
            return StepResult.Done
        }
        var left := if budget < 1 { 1 } else { budget }
        for left > 0 && self.phase != O2BuildPhase.Done {
            self.StepUnit(g) else e {
                self.failed = true
                self.err = e
                fail e
            }
            left -= 1
        }
        return if self.phase == O2BuildPhase.Done { StepResult.Done } else { StepResult.More }
    }
}

/// Compiles `input` through `InlinePass` (O2 limits) and `HeliosO2PipelineWith` to completion.
export HeliosO2BuildRun[L: BuildLowering + Plain, C: InlineCallees, V: ValidityCells + Plain, P: PeaLayout + Plain](a: &Arena, g: mut helios_ir.Graph, input: &CompileInput, inner: L, callees: &C, cells: V, pea_layout: P, abi: helios_ir.Abi, limits: PipelineLimits, fn_index: u32, start_pc: u32, budget: int): layout.CompileError!HeliosO2BuildPipeline[L, C, V, P] from a, input, inner, callees, cells, pea_layout {
    return try HeliosO2BuildRunWithOptions(a, g, input, inner, callees, cells, pea_layout, abi, limits, fn_index, start_pc, PipelineOptions.Default(), budget)
}

/// Compiles `input` through `InlinePass` and `HeliosO2PipelineWith` with explicit `PipelineOptions`.
export HeliosO2BuildRunWithOptions[L: BuildLowering + Plain, C: InlineCallees, V: ValidityCells + Plain, P: PeaLayout + Plain](a: &Arena, g: mut helios_ir.Graph, input: &CompileInput, inner: L, callees: &C, cells: V, pea_layout: P, abi: helios_ir.Abi, limits: PipelineLimits, fn_index: u32, start_pc: u32, options: PipelineOptions, budget: int): layout.CompileError!HeliosO2BuildPipeline[L, C, V, P] from a, input, inner, callees, cells, pea_layout {
    var p := try HeliosO2BuildPipeline[L, C, V, P].NewWithOptions(a, g, input, inner, callees, cells, pea_layout, abi, limits, fn_index, start_pc, options)
    _ = try RunStepped(mut p, g, budget)
    return p
}

/// Compiles an OSR loop starting at `loop_pc` through `InlinePass` (O2 limits) and `HeliosO2PipelineWith` .
export HeliosO2OsrBuildRun[L: BuildLowering + Plain, C: InlineCallees, V: ValidityCells + Plain, P: PeaLayout + Plain](a: &Arena, g: mut helios_ir.Graph, input: &CompileInput, inner: L, callees: &C, cells: V, pea_layout: P, abi: helios_ir.Abi, limits: PipelineLimits, fn_index: u32, loop_pc: u32, budget: int): layout.CompileError!HeliosO2BuildPipeline[L, C, V, P] from a, input, inner, callees, cells, pea_layout {
    return try HeliosO2OsrBuildRunWithOptions(a, g, input, inner, callees, cells, pea_layout, abi, limits, fn_index, loop_pc, PipelineOptions.Default(), budget)
}

/// Compiles an OSR loop starting at `loop_pc` through `InlinePass` and `HeliosO2PipelineWith` with explicit `PipelineOptions` .
export HeliosO2OsrBuildRunWithOptions[L: BuildLowering + Plain, C: InlineCallees, V: ValidityCells + Plain, P: PeaLayout + Plain](a: &Arena, g: mut helios_ir.Graph, input: &CompileInput, inner: L, callees: &C, cells: V, pea_layout: P, abi: helios_ir.Abi, limits: PipelineLimits, fn_index: u32, loop_pc: u32, options: PipelineOptions, budget: int): layout.CompileError!HeliosO2BuildPipeline[L, C, V, P] from a, input, inner, callees, cells, pea_layout {
    var p := try HeliosO2BuildPipeline[L, C, V, P].NewOsrWithOptions(a, g, input, inner, callees, cells, pea_layout, abi, limits, fn_index, loop_pc, options)
    _ = try RunStepped(mut p, g, budget)
    return p
}
