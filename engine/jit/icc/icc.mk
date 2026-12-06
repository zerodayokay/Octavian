// Why: Defines the public IC template compiler API, `TemplateCache` interning table, bailout/megamorphic compilers, and relocation/patching helpers.
// What: `Layer`, `MaxTemplates`, `MaxProtoHops`, `IcAbi`, `IcTargets`, `IccError`, `StubOpArg`, `StubOp`, `CompiledTemplate`, `TemplateCache`, `IcCompileOptions`, `CompileStub*`, `CompileGenericBailout`, `CompileInterpretBailout`, `CompileMegamorphicProbe`, `PatchMissTarget`, `LinkStubChain`, and `RelocateTemplate`.
// How: Decodes and validates `ic.StubRecord` step lists without panicking, deduplicates compiled templates by structural FNV-1a hash up to `MaxTemplates`, lowers via `masm_x64.Enc.NewStub`, and patches `rel32` miss/chain jumps safely.

import layout
import oct_exec.ic
import oct_front.spectrum.sem
import masm_x64

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + ic.Layer() + masm_x64.Layer() + layout.Layer() + sem.Layer()
}

/// Cluster-wide cap on compiled IC templates before falling back to IcInterpret.
export const MaxTemplates: int = 4096

/// Maximum prototype-chain walk depth allowed in a single IC stub.
export const MaxProtoHops: int = 8

/// Maximum number of explicit instruction operands addressable by a StubOp argument.
export const MaxOperandInputs: u8 = 4

/// Sentinel stub-register byte indicating that a StubOp writes no stub register.
export const NoStubReg: u8 = 0xFF

/// Default SharedStubs slot id for generic IC miss handling (after EnterRay=0, EnterNative=1, Entry=2).
export const DefaultMissStubId: u32 = 3

/// Default SharedStubs slot id for IC op-list interpretation fallback.
export const DefaultInterpretStubId: u32 = 4

/// Default SharedStubs slot id for accessor closure invocation from IC templates.
export const DefaultAccessorStubId: u32 = 5

/// Default cluster-table id used by Abs64Cluster relocations naming the StubTable base.
export const DefaultStubTableClusterId: u32 = 0

/// Default power-of-two StubTable index mask (`record_cap - 1`) for table-chaining templates.
export const DefaultStubTableMask: u32 = 0x0FFF

/// Target ABI controlling register assignment for IC template compilation.
export enum IcAbi: u8 {
    /// Windows x64: inputs rcx, rdx, r8, ic_entry=r9, stub_rec=r10; scratch/stub r13, rsi, rdi, r11.
    Win64
    /// System V AMD64: inputs rdi, rsi, rdx, ic_entry=rcx, stub_rec=r10; scratch/stub r8, r9, r11, r13.
    SysV
}

/// SharedStubs slot ids and optional chaining behavior for template emission.
export struct IcTargets {
    /// SharedStubs id for the IcMiss tail target.
    export miss_stub: u32
    /// SharedStubs id for the IcInterpret tail target.
    export interpret_stub: u32
    /// SharedStubs id for the IcCallAccessor tail target.
    export accessor_stub: u32
    /// When true, emit an Abs64Cluster + code_table [r10 + StubNext] chain step before miss_stub fallback.
    export chain_via_table: bool
    /// Cluster table id recorded on Abs64Cluster relocations when chain_via_table is true.
    export stub_table_id: u32
    /// Power-of-two StubTable index mask (`record_cap - 1`, >= 3) applied when chain_via_table is true.
    export stub_table_mask: u32
}

/// Returns default SharedStubs target ids with direct patchable miss jumps (no indirect table chain).
export DefaultIcTargets(): IcTargets {
    return IcTargets(
        miss_stub: DefaultMissStubId,
        interpret_stub: DefaultInterpretStubId,
        accessor_stub: DefaultAccessorStubId,
        chain_via_table: false,
        stub_table_id: DefaultStubTableClusterId,
        stub_table_mask: DefaultStubTableMask,
    )
}

/// Failure category returned without panicking by the IC template compiler.
export enum IccErrorKind: u8 {
    /// Malformed StubRecord metadata, truncated op stream, or missable step after a mutating step.
    InvalidStub
    /// StubOp opcode is outside the IC template vocabulary.
    UnsupportedOp
    /// Out-of-range stub register index or unavailable physical scratch register.
    BadRegister
    /// Parameter index exceeds StubRecord.param_count or MaxStubParams.
    BadParam
    /// Instruction operand index exceeds MaxOperandInputs.
    BadOperand
    /// Prototype hop count or patch offset is invalid or out of bounds.
    BadOffset
    /// Underlying x86-64 stub encoder reported a fault or CompileError.
    EncoderFault
    /// A rel32 miss or chain jump does not fit in a signed 32-bit displacement.
    ReachOutOfRange
    /// Arena or buffer allocation failed.
    OutOfMemory
}

/// Non-panicking error returned by all IC template compilation and linking APIs.
export error IccError(kind: IccErrorKind)

/// Source kind of an operand passed to a StubOp in wire encoding.
export enum ArgKind: u8 {
    /// Stub register r0..r7 holding an intermediate value inside this stub run.
    Reg
    /// Instruction input operand (0=receiver/callee, 1=key, 2=value, 3=aux).
    Operand
    /// Constant parameter loaded from StubRecord.params[0..param_count] via r10.
    Param
}

/// Decoded argument reference for one StubOp input.
export struct StubOpArg {
    /// Source category of this argument.
    export kind: ArgKind
    /// Register index (0..7), operand index (0..3), or param index (0..4).
    export index: u8
}

/// Decoded intermediate IC stub operation (at most 4 explicit inputs, matching sem.Step).
export struct StubOp {
    /// Step opcode from the closed Spectrum StepOp vocabulary.
    export op: sem.StepOp
    /// Destination stub register (0..7), or NoStubReg when the step produces no register output.
    export dst: u8
    /// Number of valid entries in `args` (0..4).
    export argc: u8
    /// Input argument descriptors for this step.
    export args: [4]StubOpArg
}

/// Constructs a StubOpArg naming stub register `reg` (0..7).
export RegArg(reg: u8): StubOpArg {
    return StubOpArg(kind: ArgKind.Reg, index: reg)
}

/// Constructs a StubOpArg naming incoming IC operand `op_idx` (0..3).
export OperandArg(op_idx: u8): StubOpArg {
    return StubOpArg(kind: ArgKind.Operand, index: op_idx)
}

/// Constructs a StubOpArg naming constant slot `param_idx` (0..4) of StubRecord.params.
export ParamArg(param_idx: u8): StubOpArg {
    return StubOpArg(kind: ArgKind.Param, index: param_idx)
}

/// Constructs a validated-shape StubOp record with up to 4 inputs.
export MakeStubOp(op: sem.StepOp, dst: u8, args: []StubOpArg): StubOp {
    var packed: [4]StubOpArg = [RegArg(0); 4]
    n := if args.Len() > 4 { 4 } else { args.Len() }
    for i in 0..n {
        packed[i] = args[i]
    }
    return StubOp(op: op, dst: dst, argc: Trunc[u8](n), args: packed)
}

/// Compiled native x86-64 leaf template and its relocation/patching metadata.
export view struct CompiledTemplate {
    /// Finalized machine code (and constant pool, if any) produced by Enc.NewStub.
    bytes_buf: List[u8]
    /// Relocation records at final offsets from Finish().
    relocs_buf: List[masm_x64.Reloc]
    /// Executable instruction length excluding any trailing constant pool.
    export code_len: int
    /// Target ABI this template was compiled for.
    export abi: IcAbi
    /// IC stub kind (ic.StubKind* or StubKindGet for generic bailout).
    export kind: u8
    /// Case identifier from StubRecord.case_id.
    export case_id: u16
    /// Byte offset of the patchable 4-byte miss jmp rel32 displacement field inside `bytes`.
    export miss_site: ?u32
    /// Byte offset of an optional secondary next-stub rel32 displacement field inside `bytes`.
    export chain_site: ?u32
    /// True when the template read or wrote spill slots r4..r7 ([rbp - 32..-56]).
    export uses_spills: bool
    /// Structural FNV-1a hash of (abi, kind, normalized wire ops) used for cluster template interning.
    export op_hash: u64
}

/// Returns the finished code (and optional constant pool) byte slice of this template.
export CompiledTemplate.Bytes(&self): []u8 {
    return self.bytes_buf.Items()
}

/// Returns the finalized relocation records of this template.
export CompiledTemplate.Relocs(&self): []masm_x64.Reloc {
    return self.relocs_buf.Items()
}

/// Cluster-wide template lookup outcome returned by TemplateCache.Intern.
export enum CacheLookupKind: u8 {
    /// Template was already compiled and reused from the cache.
    Hit
    /// Template was newly inserted below the cluster cap (MaxTemplates).
    Inserted
    /// Cluster cap (MaxTemplates) is full; caller must keep IcInterpret fallback.
    InterpretFallback
}

/// Result returned by TemplateCache.Intern without panicking.
export struct CacheLookup {
    /// Whether the template was reused, newly inserted, or capped to IcInterpret.
    export kind: CacheLookupKind
    /// Code-table / cache slot id when Hit or Inserted; 0 on InterpretFallback.
    export template_id: u32
}

/// Entry stored inside TemplateCache for structural op-sequence deduplication.
export view struct TemplateEntry {
    /// ABI of this template entry.
    export abi: IcAbi
    /// IC stub kind byte.
    export kind: u8
    /// Canonical hash of (abi, kind, wire ops).
    export op_hash: u64
    /// Assigned template id.
    export template_id: u32
    /// Copy of canonical wire bytes owned by the cache arena.
    wire_buf: List[u8]
}

/// Per-cluster IC template interning table enforcing the 4,096 template cap.
export view struct TemplateCache {
    entries: List[TemplateEntry]
    next_id: u32
    cap: int
}

/// Creates a TemplateCache using the default 4,096 cluster template cap.
export TemplateCache.New(a: &Arena): TemplateCache from a {
    return TemplateCache(entries: List[TemplateEntry].New(a), next_id: ic.FirstStub, cap: MaxTemplates)
}

/// Creates a TemplateCache with an explicit cap clamped to [1, MaxTemplates].
export TemplateCache.NewWithCap(a: &Arena, cap: int): TemplateCache from a {
    bounded := if cap < 1 { 1 } else if cap > MaxTemplates { MaxTemplates } else { cap }
    return TemplateCache(entries: List[TemplateEntry].New(a), next_id: ic.FirstStub, cap: bounded)
}

/// Returns how many compiled templates are currently interned.
export TemplateCache.Len(&self): int {
    return self.entries.Len()
}

/// Returns true once the cache has reached its configured cluster template cap.
export TemplateCache.IsFull(&self): bool {
    return self.entries.Len() >= self.cap
}

/// Returns the configured maximum number of templates held by this cache.
export TemplateCache.Cap(&self): int {
    return self.cap
}

/// Looks up or interns a validated wire op sequence for `(abi, kind)`, returning InterpretFallback past cap.
export TemplateCache.Intern(mut self, a: &Arena into self, abi: IcAbi, kind: u8, wire: []u8): IccError!CacheLookup {
    if int(kind) >= ic.StubKindCount || wire.Len() < 3 {
        fail IccError(kind: IccErrorKind.InvalidStub)
    }
    h := HashTemplateKey(abi, kind, wire)
    items := self.entries.Items()
    for i in 0..items.Len() {
        e := &items[i]
        if e.op_hash == h && e.abi == abi && e.kind == kind && BytesEqual(e.wire_buf.Items(), wire) {
            return CacheLookup(kind: CacheLookupKind.Hit, template_id: e.template_id)
        }
    }
    if self.entries.Len() >= self.cap {
        return CacheLookup(kind: CacheLookupKind.InterpretFallback, template_id: 0)
    }
    owned := CopyBytes(a, wire) else {
        fail IccError(kind: IccErrorKind.OutOfMemory)
    }
    id := self.next_id
    self.next_id += 1
    self.entries.Push(TemplateEntry(abi: abi, kind: kind, op_hash: h, template_id: id, wire_buf: owned)) else {
        fail IccError(kind: IccErrorKind.OutOfMemory)
    }
    return CacheLookup(kind: CacheLookupKind.Inserted, template_id: id)
}

ValidStubTableMask(mask: u32): bool {
    // Power-of-two capacity >= 4 (StubTable.New) up to 2^31 entries, so `mask` is 2^k - 1 <= 0x7FFF_FFFF.
    m := u64(mask)
    return mask >= 3 && mask <= 0x7FFF_FFFF && (m & (m +% 1)) == 0
}

/// Optional IC template compilation settings.
export struct IcCompileOptions {
    /// Emit Spectre `pow2_ceil(ElemsCapacity) - 1` masking after element bounds checks (default false).
    export spectre_index_mask: bool
}

/// Default IC template compiler options (`spectre_index_mask: false`).
export IcCompileOptions.Default(): IcCompileOptions {
    return IcCompileOptions(spectre_index_mask: false)
}

/// Compiles `rec` from `ops_pool` for `abi` using DefaultIcTargets() without panicking.
export CompileStub(a: &Arena, rec: &ic.StubRecord, ops_pool: []u8, abi: IcAbi): IccError!CompiledTemplate from a {
    targets := DefaultIcTargets()
    return try CompileStubWithTargets(a, rec, ops_pool, abi, &targets)
}

/// Compiles `rec` from `ops_pool` for `abi` and explicit `targets` without panicking.
export CompileStubWithTargets(
    a: &Arena,
    rec: &ic.StubRecord,
    ops_pool: []u8,
    abi: IcAbi,
    targets: &IcTargets,
): IccError!CompiledTemplate from a {
    return try CompileStubWithOptions(a, rec, ops_pool, abi, targets, IcCompileOptions.Default())
}

/// Compiles `rec` from `ops_pool` for `abi`, `targets`, and explicit `IcCompileOptions` without panicking.
export CompileStubWithOptions(
    a: &Arena,
    rec: &ic.StubRecord,
    ops_pool: []u8,
    abi: IcAbi,
    targets: &IcTargets,
    options: IcCompileOptions,
): IccError!CompiledTemplate from a {
    try ValidateStubHeader(rec)
    if rec.case_id == ic.CaseGeneric {
        return try EmitBailoutTemplate(a, abi, rec.kind, ic.CaseGeneric, targets.miss_stub, b"\xFF\x00")
    }
    if rec.case_id == ic.CaseMegamorphic {
        return try CompileMegamorphicProbe(a, rec.kind, abi, targets)
    }
    ops := try DecodeStubOps(a, rec, ops_pool)
    return try CompileStubOpsWithOptions(a, rec.kind, rec.case_id, rec.param_count, ops.Items(), abi, targets, options)
}

/// Compiles a pre-decoded `StubOp` sequence into a compact leaf x86-64 template stub.
export CompileStubOps(
    a: &Arena,
    kind: u8,
    case_id: u16,
    param_count: u8,
    ops: []StubOp,
    abi: IcAbi,
    targets: &IcTargets,
): IccError!CompiledTemplate from a {
    return try CompileStubOpsWithOptions(a, kind, case_id, param_count, ops, abi, targets, IcCompileOptions.Default())
}

/// Compiles a pre-decoded `StubOp` sequence with explicit `IcCompileOptions`.
export CompileStubOpsWithOptions(
    a: &Arena,
    kind: u8,
    case_id: u16,
    param_count: u8,
    ops: []StubOp,
    abi: IcAbi,
    targets: &IcTargets,
    options: IcCompileOptions,
): IccError!CompiledTemplate from a {
    if int(kind) >= ic.StubKindCount {
        fail IccError(kind: IccErrorKind.InvalidStub)
    }
    if int(param_count) > ic.MaxStubParams {
        fail IccError(kind: IccErrorKind.BadParam)
    }
    if targets.chain_via_table && !ValidStubTableMask(targets.stub_table_mask) {
        fail IccError(kind: IccErrorKind.BadParam)
    }
    if ops.Len() == 0 || ops.Len() > ic.MaxStubOps {
        fail IccError(kind: IccErrorKind.InvalidStub)
    }
    try ValidateOpSequence(kind, param_count, ops)
    wire := try EncodeStubOps(a, ops)
    return try LowerTemplateOpsWithOptions(a, kind, case_id, abi, ops, wire.Items(), targets, options)
}

/// Emits the single-instruction `IcGeneric` leaf template (`jmp rel32` to `targets.miss_stub`).
export CompileGenericBailout(a: &Arena, abi: IcAbi, targets: &IcTargets): IccError!CompiledTemplate from a {
    return try EmitBailoutTemplate(a, abi, ic.StubKindGet, ic.CaseGeneric, targets.miss_stub, b"\xFF\x00")
}

/// Emits the `IcInterpret` leaf template (`jmp rel32` to `targets.interpret_stub`).
export CompileInterpretBailout(a: &Arena, abi: IcAbi, targets: &IcTargets): IccError!CompiledTemplate from a {
    return try EmitBailoutTemplate(a, abi, ic.StubKindGet, ic.CaseGeneric, targets.interpret_stub, b"\xFF\x01")
}

/// Emits a leaf megamorphic probe stub for `kind` with receiver/shape guard and patchable miss jump.
export CompileMegamorphicProbe(
    a: &Arena,
    kind: u8,
    abi: IcAbi,
    targets: &IcTargets,
): IccError!CompiledTemplate from a {
    if int(kind) >= ic.StubKindCount {
        fail IccError(kind: IccErrorKind.InvalidStub)
    }
    return try EmitMegamorphicTemplate(a, kind, abi, targets)
}

/// Patches a 4-byte signed rel32 miss or chain target at `site_off` inside `code` mounted at `code_base` (no panic).
export PatchMissTarget(code: mut []u8, code_base: u64, site_off: u32, target_addr: u64): IccError!void {
    if code.Len() < 4 || u64(site_off) +% 4 > Cast[u64](code.Len()) {
        fail IccError(kind: IccErrorKind.BadOffset)
    }
    off := Cast[int](site_off)
    field_addr := code_base +% u64(site_off)
    disp := masm_x64.Rel32(field_addr, target_addr) else {
        fail IccError(kind: IccErrorKind.ReachOutOfRange)
    }
    WriteLe32(mut code[off..off + 4], disp)
}

/// Links a chain of stubs laid out in `chunk` at `base_addr`: stub `i` starts at `offsets[i]` with miss site
/// `offsets[i] + sites[i]` jumping to `base_addr + offsets[i + 1]`, and the final stub jumping to `fallback_addr`.
export LinkStubChain(
    chunk: mut []u8,
    base_addr: u64,
    offsets: []u32,
    sites: []u32,
    fallback_addr: u64,
): IccError!void {
    n := offsets.Len()
    if n == 0 || sites.Len() != n {
        fail IccError(kind: IccErrorKind.InvalidStub)
    }
    chunk_len := Cast[u64](chunk.Len())
    for i in 0..n {
        off_u := u64(offsets[i])
        site_u := u64(sites[i])
        total_u := off_u +% site_u
        if off_u >= chunk_len || total_u < off_u || total_u +% 4 < total_u || total_u +% 4 > chunk_len {
            fail IccError(kind: IccErrorKind.BadOffset)
        }
        field_addr := base_addr +% total_u
        next_target := if i + 1 < n { base_addr +% u64(offsets[i + 1]) } else { fallback_addr }
        if masm_x64.Rel32(field_addr, next_target).IsNone() {
            fail IccError(kind: IccErrorKind.ReachOutOfRange)
        }
    }
    for i in 0..n {
        total_site := Trunc[u32](u64(offsets[i]) +% u64(sites[i]))
        next_target := if i + 1 < n { base_addr +% u64(offsets[i + 1]) } else { fallback_addr }
        try PatchMissTarget(chunk, base_addr, total_site, next_target)
    }
}

/// Relocates a compiled template buffer into `out_code` at `base` using `masm_x64.Relocate`.
export RelocateTemplate(
    tmpl: &CompiledTemplate,
    out_code: mut []u8,
    base: u64,
    shared_targets: []u64,
    reach: &masm_x64.Reach,
): IccError!void {
    src := tmpl.Bytes()
    if src.Len() == 0 || tmpl.code_len <= 0 || tmpl.code_len > src.Len() {
        fail IccError(kind: IccErrorKind.InvalidStub)
    }
    if out_code.Len() != src.Len() {
        fail IccError(kind: IccErrorKind.BadOffset)
    }
    for i in 0..src.Len() {
        out_code[i] = src[i]
    }
    masm_x64.Relocate(out_code, base, tmpl.Relocs(), shared_targets, reach) else err {
        if err.kind == layout.CompileErrorKind.Reach {
            fail IccError(kind: IccErrorKind.ReachOutOfRange)
        }
        fail IccError(kind: IccErrorKind.EncoderFault)
    }
}
