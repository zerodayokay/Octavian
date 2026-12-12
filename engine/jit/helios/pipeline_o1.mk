// Why: Helios O1 Fast needs a stepped, budget-bounded pipeline from IR or bytecode all the way to machine allocation.
// What: HeliosO1Pipeline, HeliosO1Run, HeliosO1RunWithOptions, HeliosO1BuildPipeline, HeliosO1BuildRun, and HeliosO1BuildRunWithOptions.
// How: Chains ReprFloatPass, ReprPass, LinConstFold, LinGvn, DeadNodes, Lsra, Spectre verification (when enabled), and VerifyRel under SteppedPass, guaranteeing identical output for budget = 1 and unstepped runs.

import helios_ir
import layout

// Phases of `HeliosO1Pipeline`.
enum O1Phase: u8 {
    EntryVerify
    ReprFloat
    Repr
    Fold
    BranchFold
    CopyProp
    Elim
    Dce
    RegAlloc
    Verify
    Done
}

/// Stepped Helios O1 optimization and linear-scan allocation pipeline over an IR `Graph` (12 5, 8.3).
export view struct HeliosO1Pipeline {
    a: &Arena
    abi: helios_ir.Abi
    limits: PipelineLimits
    options: PipelineOptions
    ledger: ReprLedger
    phase: O1Phase
    work: int
    failed: bool
    err: layout.CompileError
    lsra: Lsra
    alloc: helios_ir.MachAlloc
}

/// Creates a stepped O1 pipeline for `abi` and `limits`, reading `ledger` for J23 Float64 rewrites.
export HeliosO1Pipeline.New(a: &Arena, abi: helios_ir.Abi, limits: PipelineLimits, ledger: &ReprLedger): layout.CompileError!HeliosO1Pipeline from a, ledger {
    return try HeliosO1Pipeline.NewWithOptions(a, abi, limits, ledger, PipelineOptions.Default())
}

/// Creates a stepped O1 pipeline with explicit `PipelineOptions` (e.g., Spectre index masking).
export HeliosO1Pipeline.NewWithOptions(a: &Arena, abi: helios_ir.Abi, limits: PipelineLimits, ledger: &ReprLedger, options: PipelineOptions): layout.CompileError!HeliosO1Pipeline from a, ledger {
    lsra := try Lsra.New(a, abi)
    alloc := try PipelineEmptyAlloc(a, abi)
    return HeliosO1Pipeline(
        a: a,
        abi: abi,
        limits: limits,
        options: options,
        ledger: ReprLedger(sites: ledger.sites),
        phase: O1Phase.EntryVerify,
        work: 0,
        failed: false,
        err: layout.CompileError.Internal(),
        lsra: lsra,
        alloc: alloc,
    )
}

/// Creates a stepped O1 pipeline with an empty ledger.
export HeliosO1Pipeline.Start(a: &Arena, abi: helios_ir.Abi, limits: PipelineLimits): layout.CompileError!HeliosO1Pipeline from a {
    return try HeliosO1Pipeline.StartWithOptions(a, abi, limits, PipelineOptions.Default())
}

/// Creates a stepped O1 pipeline with an empty ledger and explicit `PipelineOptions`.
export HeliosO1Pipeline.StartWithOptions(a: &Arena, abi: helios_ir.Abi, limits: PipelineLimits, options: PipelineOptions): layout.CompileError!HeliosO1Pipeline from a {
    lsra := try Lsra.New(a, abi)
    alloc := try PipelineEmptyAlloc(a, abi)
    return HeliosO1Pipeline(
        a: a,
        abi: abi,
        limits: limits,
        options: options,
        ledger: ReprLedger.Empty(),
        phase: O1Phase.EntryVerify,
        work: 0,
        failed: false,
        err: layout.CompileError.Internal(),
        lsra: lsra,
        alloc: alloc,
    )
}

/// Units of work executed so far.
export HeliosO1Pipeline.Work(&self): int {
    return self.work
}

/// True when the pipeline finished cleanly.
export HeliosO1Pipeline.IsDone(&self): bool {
    return self.phase == O1Phase.Done && !self.failed
}

/// Machine function produced by linear scan once `IsDone()`.
export HeliosO1Pipeline.Func(&self): layout.CompileError!&helios_ir.MachFunc from self {
    if !self.IsDone() {
        fail layout.CompileError.Internal()
    }
    return self.lsra.Func()
}

/// Register allocation produced by linear scan once `IsDone()`.
export HeliosO1Pipeline.Alloc(&self): layout.CompileError!&helios_ir.MachAlloc from self {
    if !self.IsDone() {
        fail layout.CompileError.Internal()
    }
    return &self.alloc
}

// Advances one phase of O1, stepping the phase's subpass unit-by-unit under `limits`.
HeliosO1Pipeline.StepUnit(mut self, g: mut helios_ir.Graph): layout.CompileError!void {
    try PipelineCheckLimits(&*g, self.limits, self.work)
    match self.phase {
        .EntryVerify {
            self.work += 1
            try VerifyIrPlaced(self.a, &*g)
            if self.options.spectre_index_mask {
                try HeliosVerifySpectreMask(self.a, &*g)
            }
            self.phase = O1Phase.ReprFloat
        }
        .ReprFloat {
            var p := try ReprFloatPass.New(self.a, &*g, &self.ledger)
            self.work = try PipelineRunLocal(mut p, g, self.limits, self.work)
            self.phase = O1Phase.Repr
        }
        .Repr {
            var p := try ReprPass.New(self.a, &*g)
            self.work = try PipelineRunLocal(mut p, g, self.limits, self.work)
            self.phase = O1Phase.Fold
        }
        .Fold {
            var p := try LinConstFold.NewWithSpectre(self.a, &*g, self.options.spectre_index_mask)
            self.work = try PipelineRunLocal(mut p, g, self.limits, self.work)
            self.phase = O1Phase.BranchFold
        }
        .BranchFold {
            var p := LinBranchFold.New(self.a, &*g)
            self.work = try PipelineRunLocal(mut p, g, self.limits, self.work)
            self.phase = O1Phase.CopyProp
        }
        .CopyProp {
            var p := try LinCopyProp.New(self.a, &*g)
            self.work = try PipelineRunLocal(mut p, g, self.limits, self.work)
            self.phase = O1Phase.Elim
        }
        .Elim {
            var p := try LinRedundancy.New(self.a, &*g, LinScope.Block)
            self.work = try PipelineRunLocal(mut p, g, self.limits, self.work)
            self.phase = O1Phase.Dce
        }
        .Dce {
            var p := try DeadNodes.New(self.a, &*g)
            self.work = try PipelineRunLocal(mut p, g, self.limits, self.work)
            self.phase = O1Phase.RegAlloc
        }
        .RegAlloc {
            self.work = try PipelineRunLocal(mut self.lsra, g, self.limits, self.work)
            self.alloc = try PipelineAttachExits(self.a, &*g, self.lsra.Func(), self.lsra.Alloc())
            self.phase = O1Phase.Verify
        }
        .Verify {
            self.work += 1
            if self.options.spectre_index_mask {
                try HeliosVerifySpectreMask(self.a, &*g)
            }
            try VerifyRel(self.a, &*g, self.lsra.Func(), &self.alloc)
            self.phase = O1Phase.Done
        }
        .Done {}
    }
}

impl SteppedPass for HeliosO1Pipeline {
    /// Runs at most `budget` (minimum 1) phases of the O1 pipeline over `g`. Latches failures cleanly (G1).
    Step(mut self, g: mut helios_ir.Graph, budget: int): layout.CompileError!StepResult {
        if self.failed {
            fail self.err
        }
        if self.phase == O1Phase.Done {
            return StepResult.Done
        }
        var left := if budget < 1 { 1 } else { budget }
        for left > 0 && self.phase != O1Phase.Done {
            self.StepUnit(g) else e {
                self.failed = true
                self.err = e
                fail e
            }
            left -= 1
        }
        return if self.phase == O1Phase.Done { StepResult.Done } else { StepResult.More }
    }
}

/// Runs the full O1 pipeline to completion over `g` in steps of `budget`, verifying IR and allocation invariants.
export HeliosO1Run(a: &Arena, g: mut helios_ir.Graph, abi: helios_ir.Abi, limits: PipelineLimits, ledger: &ReprLedger, budget: int): layout.CompileError!HeliosO1Pipeline from a, ledger {
    return try HeliosO1RunWithOptions(a, g, abi, limits, ledger, PipelineOptions.Default(), budget)
}

/// Runs the full O1 pipeline with explicit `PipelineOptions` to completion over `g`.
export HeliosO1RunWithOptions(a: &Arena, g: mut helios_ir.Graph, abi: helios_ir.Abi, limits: PipelineLimits, ledger: &ReprLedger, options: PipelineOptions, budget: int): layout.CompileError!HeliosO1Pipeline from a, ledger {
    var p := try HeliosO1Pipeline.NewWithOptions(a, abi, limits, ledger, options)
    _ = try RunStepped(mut p, g, budget)
    return p
}

// Phases of bytecode-to-O1 build+optimize pipeline.
enum O1BuildPhase: u8 {
    Build
    Optimize
    Done
}

/// End-to-end stepped O1 driver from bytecode (`InlinePass` with `InlineLimitsO1`) through `HeliosO1Pipeline`.
export view struct HeliosO1BuildPipeline[L: BuildLowering + Plain, C: InlineCallees, V: ValidityCells + Plain] {
    a: &Arena
    limits: PipelineLimits
    phase: O1BuildPhase
    work: int
    failed: bool
    err: layout.CompileError
    inl: InlinePass[L, C, V]
    pipe: HeliosO1Pipeline
}

/// Creates a stepped bytecode-to-O1 pipeline for `input` (`fn_index`, `start_pc`), entering default prologue in `g`.
export HeliosO1BuildPipeline[L, C, V].New(a: &Arena, g: mut helios_ir.Graph, input: &CompileInput, inner: L, callees: &C, cells: V, abi: helios_ir.Abi, limits: PipelineLimits, fn_index: u32, start_pc: u32): layout.CompileError!HeliosO1BuildPipeline[L, C, V] from a, input, inner, callees, cells {
    return try HeliosO1BuildPipeline[L, C, V].NewWithOptions(a, g, input, inner, callees, cells, abi, limits, fn_index, start_pc, PipelineOptions.Default())
}

/// Creates a stepped bytecode-to-O1 pipeline with explicit `PipelineOptions`.
export HeliosO1BuildPipeline[L, C, V].NewWithOptions(a: &Arena, g: mut helios_ir.Graph, input: &CompileInput, inner: L, callees: &C, cells: V, abi: helios_ir.Abi, limits: PipelineLimits, fn_index: u32, start_pc: u32, options: PipelineOptions): layout.CompileError!HeliosO1BuildPipeline[L, C, V] from a, input, inner, callees, cells {
    if g.BlockCount() != 0 {
        fail layout.CompileError.Verify()
    }
    pipe := try HeliosO1Pipeline.StartWithOptions(a, abi, limits, options)
    var b := Builder.New(a, CompileInput(rec: input.rec, profiles: input.profiles), BuildFrame.Outer())
    b.SetSpectreMask(options.spectre_index_mask)
    b.SetDataCageMask(options.EffectiveDataCageMask())
    try b.EnterDefault(g)
    inl := InlinePass[L, C, V].New(a, b, inner, callees, cells, InlineLimitsO1(), fn_index, start_pc)
    return HeliosO1BuildPipeline[L, C, V](
        a: a,
        limits: limits,
        phase: O1BuildPhase.Build,
        work: 0,
        failed: false,
        err: layout.CompileError.Internal(),
        inl: inl,
        pipe: pipe,
    )
}

/// Units of work executed so far across build and O1 passes.
export HeliosO1BuildPipeline[L, C, V].Work(&self): int {
    return self.work + self.pipe.Work()
}

/// True when the build and O1 optimization/allocation finished cleanly.
export HeliosO1BuildPipeline[L, C, V].IsDone(&self): bool {
    return self.phase == O1BuildPhase.Done && !self.failed
}

/// Machine function produced once `IsDone()`.
export HeliosO1BuildPipeline[L, C, V].Func(&self): layout.CompileError!&helios_ir.MachFunc from self {
    return try self.pipe.Func()
}

/// Register allocation produced once `IsDone()`.
export HeliosO1BuildPipeline[L, C, V].Alloc(&self): layout.CompileError!&helios_ir.MachAlloc from self {
    return try self.pipe.Alloc()
}

/// Assumptions recorded during graph building (J32).
export HeliosO1BuildPipeline[L, C, V].Deps(&self): []Assumption from self {
    return self.inl.Deps()
}

/// Inlined frame metadata recorded during graph building (J25).
export HeliosO1BuildPipeline[L, C, V].Frames(&self): []InlineFrame from self {
    return self.inl.Frames()
}

/// Constant-pool atom references recorded during graph building (J33).
export HeliosO1BuildPipeline[L, C, V].ConstRefs(&self): []u32 from self {
    return self.inl.ConstRefs()
}

HeliosO1BuildPipeline[L, C, V].StepUnit(mut self, g: mut helios_ir.Graph): layout.CompileError!void {
    total := self.work + self.pipe.Work()
    try PipelineCheckLimits(&*g, self.limits, total)
    match self.phase {
        .Build {
            self.work += 1
            if try self.inl.Step(g, 1) == StepResult.Done {
                try VerifyIrPlaced(self.a, &*g)
                if self.pipe.options.spectre_index_mask {
                    try HeliosVerifySpectreMask(self.a, &*g)
                }
                ledger := try PipelineCopyLedger(self.a, self.inl.Ledger())
                var rf := try ReprFloatPass.New(self.a, &*g, &ledger)
                self.work = try PipelineRunLocal(mut rf, g, self.limits, self.work)
                self.pipe.limits = PipelineLimits(
                    work_limit: self.limits.work_limit - self.work,
                    max_nodes: self.limits.max_nodes,
                    bta_limit: 0,
                )
                self.pipe.phase = O1Phase.Repr
                self.phase = O1BuildPhase.Optimize
            }
        }
        .Optimize {
            if try self.pipe.Step(g, 1) == StepResult.Done {
                self.phase = O1BuildPhase.Done
            }
        }
        .Done {}
    }
}

impl[L: BuildLowering + Plain, C: InlineCallees, V: ValidityCells + Plain] SteppedPass for HeliosO1BuildPipeline[L, C, V] {
    /// Steps the bytecode-to-O1 compile by at most `budget` (minimum 1) units.
    Step(mut self, g: mut helios_ir.Graph, budget: int): layout.CompileError!StepResult {
        if self.failed {
            fail self.err
        }
        if self.phase == O1BuildPhase.Done {
            return StepResult.Done
        }
        var left := if budget < 1 { 1 } else { budget }
        for left > 0 && self.phase != O1BuildPhase.Done {
            self.StepUnit(g) else e {
                self.failed = true
                self.err = e
                fail e
            }
            left -= 1
        }
        return if self.phase == O1BuildPhase.Done { StepResult.Done } else { StepResult.More }
    }
}

/// Compiles `input` through `InlinePass` (O1 limits) and `HeliosO1Pipeline` to completion.
export HeliosO1BuildRun[L: BuildLowering + Plain, C: InlineCallees, V: ValidityCells + Plain](a: &Arena, g: mut helios_ir.Graph, input: &CompileInput, inner: L, callees: &C, cells: V, abi: helios_ir.Abi, limits: PipelineLimits, fn_index: u32, start_pc: u32, budget: int): layout.CompileError!HeliosO1BuildPipeline[L, C, V] from a, input, inner, callees, cells {
    return try HeliosO1BuildRunWithOptions(a, g, input, inner, callees, cells, abi, limits, fn_index, start_pc, PipelineOptions.Default(), budget)
}

/// Compiles `input` through `InlinePass` and `HeliosO1Pipeline` with explicit `PipelineOptions`.
export HeliosO1BuildRunWithOptions[L: BuildLowering + Plain, C: InlineCallees, V: ValidityCells + Plain](a: &Arena, g: mut helios_ir.Graph, input: &CompileInput, inner: L, callees: &C, cells: V, abi: helios_ir.Abi, limits: PipelineLimits, fn_index: u32, start_pc: u32, options: PipelineOptions, budget: int): layout.CompileError!HeliosO1BuildPipeline[L, C, V] from a, input, inner, callees, cells {
    var p := try HeliosO1BuildPipeline[L, C, V].NewWithOptions(a, g, input, inner, callees, cells, abi, limits, fn_index, start_pc, options)
    _ = try RunStepped(mut p, g, budget)
    return p
}
