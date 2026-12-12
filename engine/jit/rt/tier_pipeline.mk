// Why: Compiler pipelines for Helios O1/O2 need safe, non-panicking wrappers coordinating verification, compilation, relocation checks, and CodeInstaller batch placement.
// What: InitialRxStackCap, MaxRxStackCap, Default*Abi, FunctionKindForPipelineMode, TierHeliosJob, TierHeliosResult, TierUpHeliosBytecode*, TierRunHeliosJob, TierInstallHelios*, and TierHeliosStepJob.
// How: Validates relocation bounds and separates executable instruction extents from trailing constant pools before sealing, keeping CodeMap limited to executable instructions.

// Safe runtime integration connecting oct_jit.tier, Helios O1/O2 (helios_x64.CompileBytecodePipeline),
// IC template compilation/caching/linking (oct_jit.icc), regex JIT compilation/yield hooks (oct_jit.rx),
// and runtime.TierHooks without unsafe, extern, or asm.

import helios
import helios_ir
import helios_x64
import icc
import layout
import masm
import oct_front.lumen
import oct_heap.trusted
import oct_platform.cpu
import masm_x64
import rx
import tier

/// `TERM` bit (bit 0) in `trusted.Poke.interrupt` (CT11.1, BI3, matching `oct_exec.runtime.TermBit`).
const RxTermBit: u32 = 1

/// Initial backtrack stack capacity allocated for a compiled regex session.
export const InitialRxStackCap: int = 16

/// Maximum backtrack stack capacity a compiled regex session may grow to before failing with Limit.
export const MaxRxStackCap: int = 1 << 20

/// True iff the host runs the live JS JIT (Glint, Helios O1/O2, OSR and the regex JIT): x86-64 Windows (Win64) or
/// Linux (SysV). Other targets keep Ray, the zero-RX oracle.
export IsJsJitSupported(): bool {
    return (Target.os == Os.Windows || Target.os == Os.Linux) && Target.arch == Arch.X64
}

/// Returns the host's shim ABI for Glint, the adapters and the route-3 entries.
export HostJsAbi(): masm.ShimAbi {
    return if Target.os == Os.Windows { masm.ShimAbi.Win64 } else { masm.ShimAbi.SysV }
}

/// Returns the default Helios IR ABI for the current host OS.
export DefaultHeliosAbi(): helios_ir.Abi {
    return if Target.os == Os.Windows { helios_ir.Abi.Win64 } else { helios_ir.Abi.SysV }
}

/// Returns the default IC template ABI for the current host OS.
export DefaultIcAbi(): icc.IcAbi {
    return if Target.os == Os.Windows { icc.IcAbi.Win64 } else { icc.IcAbi.SysV }
}

/// Returns the default regex JIT ABI for the current host OS.
export DefaultRxAbi(): rx.Abi {
    return if Target.os == Os.Windows { rx.Abi.Win64 } else { rx.Abi.SysV }
}

/// Maps a Helios compilation mode (`O1` or `O2`) to its published `CodeTable` function entry kind.
export FunctionKindForPipelineMode(mode: helios.PipelineMode): u8 {
    return match mode {
        .O1 { trusted.CodeKindFnHeliosO1 }
        .O2 { trusted.CodeKindFnHeliosO2 }
    }
}

/// Configuration for a Helios O1/O2 bytecode tier-up compilation job.
export struct TierHeliosJob {
    /// Target function index in `trusted.CodeTable`.
    export function_index: u32
    /// Helios tier (`O1` Fast or `O2` Peak).
    export mode: helios.PipelineMode
    /// Target x86-64 ABI (`Win64` or `SysV`).
    export abi: helios_ir.Abi
    /// Target CPU feature set.
    export features: cpu.FeatureSet
    /// Emit `PrologueHeliosDefault` + cold return stack maps (Win64 and SysV hosts of the live JS JIT).
    export default_entry: bool
    /// Stepped execution budget per iteration (`1` for deterministic step parity, `DefaultStepBudget` normally).
    export step_budget: int
    /// Per-compile step and graph-size limits (`CompileErrorKind.Limit` on exhaustion).
    export limits: helios.PipelineLimits
    /// Starting bytecode offset within the Lumen code record.
    export start_pc: u32
}

/// Constructs default Helios tier-up job options for `function_index` and `mode` on the host ABI.
export TierHeliosJob.Default(function_index: u32, mode: helios.PipelineMode): TierHeliosJob {
    limits := match mode {
        .O1 { helios.PipelineLimits.O1() }
        .O2 { helios.PipelineLimits.O2() }
    }
    return TierHeliosJob(
        function_index: function_index,
        mode: mode,
        abi: DefaultHeliosAbi(),
        features: cpu.FeatureSet.Baseline,
        default_entry: IsJsJitSupported(),
        step_budget: helios.DefaultStepBudget,
        limits: limits,
        start_pc: 0,
    )
}

/// Compiled Helios O1/O2 artifact and metadata ready for `ClusterCode` installation.
export view struct TierHeliosResult {
    /// Target function index in `trusted.CodeTable`.
    export function_index: u32
    /// Target function entry tier kind (`CodeKindFnHeliosO1` or `CodeKindFnHeliosO2`).
    export fn_kind: u8
    /// Code-object index baked into the descriptor prior to relocation/installation.
    export code_index: u32
    /// Compiled x86-64 machine code, relocations, exit table, stack maps, and pipeline work count.
    export artifact: helios_x64.CompiledPipelineCode
}

/// Builds an `InstallObject` for staging this compiled Helios artifact in `ClusterCode`.
export TierHeliosResult.InstallObj(&self, record_tables: []u64): InstallObject from self, record_tables {
    return InstallObject(
        kind: trusted.CodeKindHeliosFn,
        code: self.artifact.bytes,
        relocs: self.artifact.relocs,
        record_tables: record_tables,
        code_index: InstallNoIndex,
        lead_granules: 0,
    )
}

ReadCodeWord32(code: []u8, at: int): u32 {
    return u32(code[at]) | (u32(code[at + 1]) << 8) | (u32(code[at + 2]) << 16) | (u32(code[at + 3]) << 24)
}

// Validates relocation bounds/overlaps, pool extent separation (`Imm32CodeObject` strictly inside `0..code_len`),
// and prologue frame descriptor integrity before reserving or installing into `ClusterCode`.
TierValidateCodeRelocs(
    code: []u8,
    code_len: int,
    relocs: []masm_x64.Reloc,
    record_tables: []u64,
    require_descriptor: bool,
    expected_frame_kind: u32,
    expected_code_index: u32,
): layout.CompileError!void {
    if code.Len() == 0 || code_len <= 0 || code_len > code.Len() {
        fail layout.CompileError.Verify()
    }
    if expected_code_index > trusted.CodeIndexMask {
        fail layout.CompileError.Internal()
    }
    var imm_count := 0
    var first_at := code_len
    var first_word: u32 = 0
    for i in 0..relocs.Len() {
        r := relocs[i]
        w := r.kind.Width()
        if w <= 0 || r.at > 0x7FFF_FFFF {
            fail layout.CompileError.Verify()
        }
        at := Cast[int](r.at)
        end := at + w
        if at < 0 || end > code.Len() {
            fail layout.CompileError.Verify()
        }
        for j in 0..i {
            prev := relocs[j]
            p_at := Cast[int](prev.at)
            p_end := p_at + prev.kind.Width()
            if at < p_end && p_at < end {
                fail layout.CompileError.Verify()
            }
        }
        if r.kind == masm_x64.RelocKind.Abs64Record && Cast[int](r.arg) >= record_tables.Len() {
            fail layout.CompileError.Internal()
        }
        if r.kind == masm_x64.RelocKind.Imm32CodeObject {
            if end > code_len || r.aux != 0 || r.arg != expected_code_index {
                fail layout.CompileError.Verify()
            }
            w32 := ReadCodeWord32(code, at)
            if (w32 & layout.DescriptorIndexMask) != expected_code_index {
                fail layout.CompileError.Verify()
            }
            if imm_count == 0 || at < first_at {
                first_at = at
                first_word = w32
            }
            imm_count += 1
        }
    }
    if require_descriptor {
        if imm_count == 0 || (first_word & 0x8000_0000) != 0 ||
            (first_word >> layout.DescriptorKindShift) != expected_frame_kind {
            fail layout.CompileError.Verify()
        }
    }
}

FirstImmCodeObjectArg(relocs: []masm_x64.Reloc): ?u32 {
    var best_at: u32 = 0xFFFF_FFFF
    var found := false
    var best_arg: u32 = 0
    for r in relocs {
        if r.kind == masm_x64.RelocKind.Imm32CodeObject && (!found || r.at < best_at) {
            best_at = r.at
            best_arg = r.arg
            found = true
        }
    }
    return if found { some(best_arg) } else { none }
}

// Places and seals a single reserved object while recording only `exec_len` as the `CodeMap` / `CodeObjectRecord`
// instruction extent (excluding any trailing constant pool). Unlocks `inst.space` before commit acquires `table`.
ClusterCode.PlaceReservedExtent(
    mut self,
    inst: &CodeInstaller,
    table: &trusted.CodeTable,
    objs: []InstallObject,
    exec_len: int,
    code_index: u32,
    patch_code_index: bool,
): layout.CompileError!int {
    var g := inst.space.Lock()
    defer g.Unlock()
    empty_res: [0]trusted.CodeObjectReservation = []
    try self.LayoutBatch(inst, mut g, table, objs, &empty_res)
    if why := self.st.batch.placed[0].failed {
        for k in 0..self.st.batch.items.Len() {
            self.FailItem(k, why)
        }
        fail layout.CompileError(kind: why)
    }
    var k_obj := -1
    for k in 0..self.st.batch.items.Len() {
        if self.st.batch.items[k].obj == 0 {
            k_obj = k
            break
        }
    }
    if k_obj < 0 {
        for k in 0..self.st.batch.items.Len() {
            self.FailItem(k, layout.CompileErrorKind.Internal)
        }
        fail layout.CompileError.Internal()
    }
    self.st.batch.items[k_obj].length = exec_len
    self.st.batch.placed[0].length = Trunc[u32](exec_len)
    if patch_code_index {
        it := self.st.batch.items[k_obj]
        relocs := objs[0].relocs
        for j in 0..relocs.Len() {
            if relocs[j].kind == masm_x64.RelocKind.Imm32CodeObject {
                self.st.batch.targets[it.t0 + j] = u64(code_index)
            }
        }
    }
    writes := self.OrderWrites(g.FreshPages())
    self.WriteAll(mut g, objs, writes)
    if why := self.st.batch.placed[0].failed {
        for k in 0..self.st.batch.items.Len() {
            self.FailItem(k, why)
        }
        fail layout.CompileError(kind: why)
    }
    return k_obj
}

// Installs a single object against a pre-checked `CodeObjectReservation` with exact instruction extent separation
// and full rollback on failure.
ClusterCode.InstallReservedExtent(
    mut self,
    inst: &CodeInstaller,
    table: mut trusted.CodeTable,
    obj: InstallObject,
    exec_len: int,
    resv: trusted.CodeObjectReservation,
    patch_code_index: bool,
): layout.CompileError!InstallPlaced {
    if self.st.batch.open || exec_len <= 0 || exec_len > obj.code.Len() ||
        !table.HasCodeObjectReservation(resv, obj.kind) || !InstFits(obj, self.st.stubs.granules) {
        fail layout.CompileError.Internal()
    }
    var place_obj := obj
    place_obj.code_index = InstallNoIndex
    objs := [place_obj]
    empty_res: [0]trusted.CodeObjectReservation = []
    self.Prepare(&*table, &objs, &empty_res, InstallNoIndex) else {
        fail layout.CompileError.Internal()
    }
    k_obj := try self.PlaceReservedExtent(inst, &*table, &objs, exec_len, resv.Index(), patch_code_index)
    self.st.batch.items[k_obj].reservation = some(resv)
    self.st.batch.placed[0].code_index = resv.Index()
    self.st.batch.open = true
    try self.CommitBatch(inst, table)
    return self.st.batch.placed[0]
}

// Validates the live function entry and reads its verified Lumen code record from `table`.
ReadVerifiedHeliosRecord(
    a: &Arena,
    table: &trusted.CodeTable,
    function_index: u32,
): layout.CompileError!lumen.CodeRecord from a {
    if function_index >= table.AllocatedCount() {
        fail layout.CompileError.Verify()
    }
    image := table.States().Verified(function_index) else {
        fail layout.CompileError.Verify()
    }
    entry := table.GetFunction(function_index) else {
        fail layout.CompileError.Verify()
    }
    kind := entry.Kind()
    if kind != trusted.CodeKindRay && kind != trusted.CodeKindFnGlint &&
        kind != trusted.CodeKindFnHeliosO1 && kind != trusted.CodeKindFnHeliosO2 {
        fail layout.CompileError(kind: layout.CompileErrorKind.Unsupported)
    }
    record := lumen.ReadImage(a, image.Bytes()) else err {
        match err {
            OutOfMemory { fail layout.CompileError(kind: layout.CompileErrorKind.Limit) }
            _ { fail layout.CompileError.Verify() }
        }
    }
    if entry.Arity() != record.param_count || entry.Regs() != record.reg_count {
        fail layout.CompileError.Verify()
    }
    return record
}

/// Compiles verified bytecode for `job` through `helios_x64.CompileBytecodePipeline` (`O1` Fast or `O2` Peak).
/// Validates the verified `CodeTable` entry and refuses malformed or over-budget compiles cleanly without panicking (G1).
export TierUpHeliosBytecode[S: helios.LowSource + Plain, V: helios.ValidityCells + Plain](
    a: &Arena,
    table: &trusted.CodeTable,
    job: &TierHeliosJob,
    profiles: []helios.SiteProfile,
    src: S,
    cells: V,
    code_index: u32,
): layout.CompileError!TierHeliosResult from a {
    return try TierUpHeliosBytecodeWithSpectre(a, table, job, profiles, src, cells, code_index, false)
}

/// Compiles verified bytecode for `job` with explicit Spectre index-masking.
export TierUpHeliosBytecodeWithSpectre[S: helios.LowSource + Plain, V: helios.ValidityCells + Plain](
    a: &Arena,
    table: &trusted.CodeTable,
    job: &TierHeliosJob,
    profiles: []helios.SiteProfile,
    src: S,
    cells: V,
    code_index: u32,
    spectre_index_mask: bool,
): layout.CompileError!TierHeliosResult from a {
    if code_index > trusted.CodeIndexMask || job.step_budget <= 0 {
        fail layout.CompileError.Internal()
    }
    record := try ReadVerifiedHeliosRecord(a, table, job.function_index)
    input := helios.CompileInput(rec: &record, profiles: profiles)
    opts := helios_x64.CompilePipelineOptions(
        mode: job.mode,
        abi: job.abi,
        features: job.features,
        code_index: code_index,
        owner_agent: 0,
        step_budget: job.step_budget,
        default_entry: job.default_entry,
        osr_entry: false,
        dep_entry: false,
        limits: job.limits,
    )
    art := try helios_x64.CompileBytecodePipelineWithSpectre(
        a, &input, src, cells, job.start_pc,
        helios_x64.CompilePipelineSpectreOptions(base: opts, spectre_index_mask: spectre_index_mask, data_cage_mask: 0),
    )
    return TierHeliosResult(
        function_index: job.function_index,
        fn_kind: FunctionKindForPipelineMode(job.mode),
        code_index: code_index,
        artifact: art,
    )
}

/// Executes a `tier.TierCompileRequest` through `TierUpHeliosBytecode`, updating `state` with completion or failure.
export TierRunHeliosJob[S: helios.LowSource + Plain, V: helios.ValidityCells + Plain](
    a: &Arena,
    table: &trusted.CodeTable,
    request: &tier.TierCompileRequest,
    state: &tier.TierState,
    job: &TierHeliosJob,
    profiles: []helios.SiteProfile,
    src: S,
    cells: V,
    code_index: u32,
): layout.CompileError!TierHeliosResult from a {
    if request.function_index != job.function_index {
        state.TierFinishGlint(true)
        fail layout.CompileError.Internal()
    }
    res := TierUpHeliosBytecode(a, table, job, profiles, src, cells, code_index) else err {
        state.TierFinishGlint(true)
        fail err
    }
    state.TierFinishGlint(false)
    return res
}

CanInstallHeliosTarget(table: &trusted.CodeTable, function_index: u32, fn_kind: u8): bool {
    if fn_kind != trusted.CodeKindFnHeliosO1 && fn_kind != trusted.CodeKindFnHeliosO2 {
        return false
    }
    if function_index >= table.AllocatedCount() {
        return false
    }
    entry := table.GetFunction(function_index) else {
        return false
    }
    k := entry.Kind()
    return k == trusted.CodeKindRay || k == trusted.CodeKindFnGlint ||
        k == trusted.CodeKindFnHeliosO1 || k == trusted.CodeKindFnHeliosO2
}

/// Installs a compiled Helios artifact using a pre-allocated `CodeObjectReservation` matching `res.code_index`,
/// separating executable instruction extent (`code_len`) from any trailing constant pool, and rolling back on error.
export TierInstallHeliosReserved(
    cc: mut ClusterCode,
    inst: &CodeInstaller,
    table: mut trusted.CodeTable,
    reservation: trusted.CodeObjectReservation,
    res: &TierHeliosResult,
): layout.CompileError!InstallPlaced {
    if cc.st.batch.open || !CanInstallHeliosTarget(&*table, res.function_index, res.fn_kind) {
        fail layout.CompileError.Internal()
    }
    if res.artifact.exit_count < 0 || (res.artifact.exit_count > 0 && res.artifact.exit_bytes.Len() == 0) {
        fail layout.CompileError.Verify()
    }
    if !table.HasCodeObjectReservation(reservation, trusted.CodeKindHeliosFn) || res.code_index != reservation.Index() {
        fail layout.CompileError.Internal()
    }
    empty_tables: [0]u64 = []
    try TierValidateCodeRelocs(
        res.artifact.bytes,
        res.artifact.code_len,
        res.artifact.relocs,
        &empty_tables,
        true,
        layout.FrameKindHelios,
        res.code_index,
    )
    obj := res.InstallObj(&empty_tables)
    if !InstFits(obj, cc.st.stubs.granules) {
        fail layout.CompileError.Internal()
    }
    onerr { _ = table.CancelCodeObjectReservation(reservation) }
    cc.st.batch.fn_index = some(res.function_index)
    placed := try cc.InstallReservedExtent(inst, table, obj, res.artifact.code_len, reservation, false)
    try InstallFunctionEntry(table, res.function_index, res.fn_kind, placed.code_index)
    return placed
}

/// Pre-validates, reserves a fresh `CodeKindHeliosFn` slot, patches `Imm32CodeObject` descriptor/dep sites in the
/// staging buffer before sealing, installs into `cc`/`inst` (with constant pool outside `CodeMap`), and publishes
/// the function tier entry in `table`. On any failure, cancels/rolls back cleanly with zero leaked state.
export TierInstallHelios(
    cc: mut ClusterCode,
    inst: &CodeInstaller,
    table: mut trusted.CodeTable,
    res: &TierHeliosResult,
): layout.CompileError!InstallPlaced {
    if cc.st.batch.open || !CanInstallHeliosTarget(&*table, res.function_index, res.fn_kind) {
        fail layout.CompileError.Internal()
    }
    if res.artifact.exit_count < 0 || (res.artifact.exit_count > 0 && res.artifact.exit_bytes.Len() == 0) {
        fail layout.CompileError.Verify()
    }
    empty_tables: [0]u64 = []
    try TierValidateCodeRelocs(
        res.artifact.bytes,
        res.artifact.code_len,
        res.artifact.relocs,
        &empty_tables,
        true,
        layout.FrameKindHelios,
        res.code_index,
    )
    obj := res.InstallObj(&empty_tables)
    if !InstFits(obj, cc.st.stubs.granules) {
        fail layout.CompileError.Internal()
    }
    resv := table.ReserveCodeObject(trusted.CodeKindHeliosFn) else {
        fail layout.CompileError.Internal()
    }
    onerr { _ = table.CancelCodeObjectReservation(resv) }
    cc.st.batch.fn_index = some(res.function_index)
    placed := try cc.InstallReservedExtent(inst, table, obj, res.artifact.code_len, resv, true)
    try InstallFunctionEntry(table, res.function_index, res.fn_kind, placed.code_index)
    return placed
}

/// Stepped Helios IR build-and-optimize job (`O1` or `O2`) supporting bounded worker stepping and limit abandonment.
export view struct TierHeliosStepJob[L: helios.BuildLowering + Plain, C: helios.InlineCallees, V: helios.ValidityCells + Plain] {
    /// Compiled IR graph owned by this stepped job.
    export graph: helios_ir.Graph
    /// Helios pipeline mode (`O1` or `O2`).
    export mode: helios.PipelineMode
    o1: ?helios.HeliosO1BuildPipeline[L, C, V]
    o2: ?helios.HeliosO2BuildPipeline[L, C, V, helios.PipelineNoPeaLayout]
}

/// Creates an incremental stepped Helios build+optimize+allocate job for verified `function_index`.
export TierHeliosStepJob[L, C, V].New(
    a: &Arena,
    input: &helios.CompileInput,
    inner: L,
    callees: &C,
    cells: V,
    mode: helios.PipelineMode,
    abi: helios_ir.Abi,
    limits: helios.PipelineLimits,
    fn_index: u32,
    start_pc: u32,
): layout.CompileError!TierHeliosStepJob[L, C, V] from a, input, inner, callees, cells {
    var g := helios_ir.Graph.New(a)
    match mode {
        .O1 {
            p := try helios.HeliosO1BuildPipeline[L, C, V].New(a, mut g, input, inner, callees, cells, abi, limits, fn_index, start_pc)
            return TierHeliosStepJob[L, C, V](graph: g, mode: mode, o1: some(p), o2: none)
        }
        .O2 {
            lay := helios.PipelineNoPeaLayout(unused: 0)
            p := try helios.HeliosO2BuildPipeline[L, C, V, helios.PipelineNoPeaLayout].New(a, mut g, input, inner, callees, cells, lay, abi, limits, fn_index, start_pc)
            return TierHeliosStepJob[L, C, V](graph: g, mode: mode, o1: none, o2: some(p))
        }
    }
}

/// Advances the stepped Helios build job by at most `budget` units, failing cleanly with `Limit` on exhaustion.
export TierHeliosStepJob[L, C, V].Step(mut self, budget: int): layout.CompileError!helios.StepResult {
    if p1 := mut self.o1 {
        return try p1.Step(mut self.graph, budget)
    }
    if p2 := mut self.o2 {
        return try p2.Step(mut self.graph, budget)
    }
    fail layout.CompileError.Internal()
}

/// Returns true once the stepped Helios build job completed cleanly without failure.
export TierHeliosStepJob[L, C, V].IsDone(&self): bool {
    if p1 := &self.o1 {
        return p1.IsDone()
    }
    if p2 := &self.o2 {
        return p2.IsDone()
    }
    return false
}

/// Returns the total pipeline work units consumed so far by this stepped job.
export TierHeliosStepJob[L, C, V].Work(&self): int {
    if p1 := &self.o1 {
        return p1.Work()
    }
    if p2 := &self.o2 {
        return p2.Work()
    }
    return 0
}

/// Counters tracking IC template cache efficiency, stub compilation, relocation, and chain linking.
