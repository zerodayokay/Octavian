import helios
import helios_ir
import layout
import oct_exec.regex
import oct_exec.runtime
import oct_heap.cx
import oct_heap.trusted
import oct_object.realm
import oct_platform.cpu
import oct_platform.vm
import masm
import std.atomic
import std.raw
import tier

/// Tiering execution mode for `LiveTierRuntime` (`O11`).
export enum TierMode: u8 {
    /// Live automatic tier-up (Ray -> Glint -> Helios) + OSR enabled by default.
    Default
    /// Ray interpreter only (no automatic tier-up compilation).
    RayOnly
    /// Compile functions to Glint immediately on first budget tick (threshold 1).
    GlintFirst
    /// Force Helios O1 compilation on hot functions.
    HeliosO1Forced
    /// Force Helios O2 compilation on hot functions.
    HeliosO2Forced
}

/// Configuration for a cluster's live `TierRuntime` wired into `runtime.Env.tier`.
export struct LiveTierConfig {
    export features: cpu.FeatureSet
    export cluster_id: u32
    export blinding_seed: u64
    export step_budget: int
    export spectre_index_mask: bool
}

/// Statistics and observability counters captured by `LiveTierRuntime`.
export struct LiveTierStats {
    export inlined_calls: int
    export helios_fns: int
    export helios_entries: u64
    export glint_fns: int
    export glint_entries: u64
    export osr_entries: u64
    export ic_stubs_compiled: u32
    export rx_compiled: int
    export rx_jit_runs: u64
    export validate_calls: u32
    export exit_calls: u32
    export inline_resumes: u32
    export resume_calls: u32
    export interrupt_calls: u32
    export on_budget_calls: u32
    export worker_steps: u32
    export gc_collections: u32
    export collect_ok: bool
    export recon_ok: bool
}

/// Diagnostic flags controlling optional moving nursery GC checks inside `Validate` and `Exit`.
export struct LiveTierGcPolicy {
    export on_validate: bool
    export on_exit: bool
}

struct LiveHeliosFn {
    inline_functions: []u32
    fn_index: u32
    fn_kind: u8
    code_index: u32
    owner_agent: u32
    mode: helios.PipelineMode
    range: vm.CodeRange
    smap_words: []u32
    stack_bytes: u64
    validate_return: u64
    exit_return: u64
    resume_return: u64
    dep_cell: u32
    dep_cells: []u32
    is_osr: bool
    exit_count: u32
    learned_guard: bool
    exit_save_offset: int
    image: trusted.ImageRef
    exit_bytes: []u8
    constants: []helios_ir.MachConst
    spill_words: u32
    pipeline_work: int
    fn_name: [64]u8
    fn_name_len: u8
    retired: bool
    freed: bool
}

struct LiveGlintFn {
    fn_index: u32
    code_index: u32
    range: vm.CodeRange
    osr_entry: u64
    ic_table: []atomic.Atomic[u64]
    smap_words: []u32
    stack_bytes: u64
    retired: bool
    freed: bool
}

// Native code is published in the code space. Execution needs only the
// two register counts, never the compiler's bytes or relocation tables.
struct LiveRxRegisters {
    nslots: u32
    nregs: u32
}

struct LiveRxPatternCache {
    hash: u64
    flags_mask: u32
    pat_bytes: []u8
    unsupported: bool
    registers: ?LiveRxRegisters
    range: ?vm.CodeRange
    code_index: u32
}

struct LiveRegionStubs {
    region_base: u64
    ray_range: vm.CodeRange
    native_range: vm.CodeRange
}

struct LiveCallSite {
    slot: u32
    targets: [2]u32
    ntargets: u8
    megamorphic: bool
}

struct LiveHotEntry {
    calls: List[LiveCallSite]
    fn_index: u32
    ticks: u32
    glint_refills: u32
    failures: u8
    /// The compiled Glint body and unwind data cannot fit in a code chunk.
    glint_oversize: bool
    direct_retires: u8
    helios_failures: u8
    /// Helios retirements taken for a `SlackTracker` settle exit (`V2`), bounded by `LiveMaxSlackRetires`.
    slack_retires: u8
    helios_tier: u8
    compiled: bool
    helios_entry_failed: bool
}

const OsrDirectSlots: int = 256
const OsrDirectMask: u32 = 255
const RetiredBitWords: int = 128
const MaxBgQueue: int = 64

struct LiveBgCompileReq {
    fn_index: u32
    target_tier: u8
}

struct LiveOverlayBinding {
    agent_id: u32
    fn_index: u32
    code_index: u32
    entry_addr: u64
}

struct LiveResumeEntry {
    base: u64
    cx_addr: uint
    fn_index: u32
    code_index: u32
    fp: u64
    pc: u32
}

struct LiveRxEntry {
    pat_id: u32
    prog: ?regex.Program
    registers: ?LiveRxRegisters
    range: ?vm.CodeRange
    code_index: u32
    step_limit: u64
    slice_budget: i64
    sticky: bool
    fn_name: [64]u8
    fn_name_len: u8
}

struct LiveRxInputSlot {
    token: uint
    bytes: []u8
}

struct LiveStepPlan {
    fn_index: u32
    mode: helios.PipelineMode
    dep_cell: u32
    active: bool
    done: bool
    steps: u32
}

const LiveShimIds: [16]masm.ShimId = [
    masm.ShimId.Interrupt,
    masm.ShimId.StackRangeError,
    masm.ShimId.DepthRangeError,
    masm.ShimId.FramePush,
    masm.ShimId.TierCheck,
    masm.ShimId.BarrierSlow,
    masm.ShimId.GenericOp,
    masm.ShimId.Validate,
    masm.ShimId.OsrLookup,
    masm.ShimId.Exit,
    masm.ShimId.ResumeBaseline,
    masm.ShimId.RunRay,
    masm.ShimId.CallNative,
    masm.ShimId.IcMiss,
    masm.ShimId.IcInterpret,
    masm.ShimId.AllocSlow,
]

type LiveShimExitFn = fn(uint, u64, u32): u64
type LiveShimAllocFn = fn(uint, u32, u32, u64): u64
type LiveRxNativeFn = fn(uint, u64, u64, uint): u32

struct LiveRxNativeState {
    stack_ptr: u64
    stack_top: u64
    stack_cap: u64
    vals_ptr: u64
    vals_len: u64
    poll_ptr: u64
    budget: i64
    start_loc: u64
    resume_loc: u64
    star_n: u64
    scan_at: u64
    resume_pc: u32
    resume: u32
    phase: u32
    star_live: u32
    sticky: u32
    pad: u32
}

// A runtime's code space: its own `ClusterCode` and the installer it installs through, either its own (`inst`) or the
// process's shared one through a `LiveInstHold`.
linear view struct LiveCodeSpace {
    hold: LiveInstHold
    cc: ClusterCode
}

// The installer this code space installs through.
LiveCodeSpace.Inst(&self): &CodeInstaller from self {
    return self.hold.Inst()
}

// Ends a code space on a placeholder or failed-setup path. A user of the shared installer first withdraws whatever its
// failed setup took or published: its ranges leave the shared code map and its chunks holding no
// unwind rows go back to the space, so no sibling-visible range outlives the released `ClusterCode`.
LiveCodeSpace.Discard(self) {
    LiveCodeSpace(hold, cc) := self
    if hold.Shared() {
        hold.Inst().WithdrawClusterCode(&cc)
    }
    cc.Release()
    hold.Release()
}

const LiveTierMagic: u64 = 0x4F43_5454_4945_5231

linear view struct LiveTierState {
    magic: u64
    self_addr: uint
    // lock cluster's code lock
    state_lock: atomic.Spin[u32]
    a: &Arena
    alloc: &Alloc
    pk: trusted.AgentPoke
    cfg: LiveTierConfig
    tier_mode: TierMode
    // The `LiveSharedCode` to install through, or 0 for a runtime-owned installer.
    shared_code: uint
    spaces: HeapList[?LiveCodeSpace]
    cur_chunk: ?vm.Chunk
    next_page: int
    ray_region_base: u64
    ray_range: vm.CodeRange
    native_range: vm.CodeRange
    ray_maps: [10]u32
    native_maps: [10]u32
    region_stubs: List[LiveRegionStubs]
    entry_range: vm.CodeRange
    entry_gpr_range: vm.CodeRange
    entry_start: u64
    entry_gpr_start: u64
    entry_return: u64
    entry_gpr_return: u64
    // Lock-free atomic mirrors for O(1) LiveTierEnter and LiveTierOsrEntry (`O11`).
    closed_atomic: atomic.Atomic[u32]
    tier_mode_atomic: atomic.Atomic[u32]
    entry_route_full: atomic.Atomic[u64]
    entry_route_gpr: atomic.Atomic[u64]
    helios_entries: atomic.Atomic[u64]
    glint_entries: atomic.Atomic[u64]
    osr_entries: atomic.Atomic[u64]
    ic_stubs_compiled: atomic.Atomic[u32]
    rx_jit_runs: atomic.Atomic[u64]
    osr_seqs: []atomic.Atomic[u64]
    osr_tags: []atomic.Atomic[u64]
    osr_addrs: []atomic.Atomic[u64]
    osr_pcs: []atomic.Atomic[u32]
    hot_ticks: []atomic.Atomic[u32]
    retired_bits: []atomic.Atomic[u64]
    // Lock-free compile request ring buffer for background workers (`O11`).
    bg_ring: []atomic.Atomic[u64]
    bg_head: atomic.Atomic[u32]
    bg_tail: atomic.Atomic[u32]
    etw_sink: ?EtwMethodSink
    etw_ctx: uint
    owned_codes: List[u32]
    fns: List[LiveHeliosFn]
    glint_fns: List[LiveGlintFn]
    hot_fns: List[LiveHotEntry]
    debug_disabled: List[u32]
    resumes: List[LiveResumeEntry]
    ledger: tier.ClusterLedger
    code_gc: tier.CodeGcState
    agent_overlays: List[LiveOverlayBinding]
    rx_entries: List[LiveRxEntry]
    rx_cache: List[LiveRxPatternCache]
    rx_inputs: List[LiveRxInputSlot]
    ic_stubs_installed: bool
    ic_stub_addrs: [8]u64
    budget_queue: List[u32]
    step_plan: LiveStepPlan
    gc_policy: LiveTierGcPolicy
    validate_calls: u32
    exit_calls: u32
    inline_resumes: u32
    resume_calls: u32
    interrupt_calls: u32
    on_budget_calls: u32
    worker_steps: u32
    gc_collections: u32
    collect_ok: bool
    recon_ok: bool
    last_helios_data_cage_mask: u64
    closed: bool
    wasm: LiveWasmState
}

NewAtomicU64Slice(a: &Arena, n: int): []atomic.Atomic[u64] from a {
    var list := List[atomic.Atomic[u64]].New(a)
    for _ in 0..n {
        list.Push(atomic.Atomic[u64].New(0)) else { break }
    }
    return list.Done()[..]
}

NewAtomicU32Slice(a: &Arena, n: int): []atomic.Atomic[u32] from a {
    var list := List[atomic.Atomic[u32]].New(a)
    for _ in 0..n {
        list.Push(atomic.Atomic[u32].New(0)) else { break }
    }
    return list.Done()[..]
}

ReserveOptSpace(list: mut HeapList[?LiveCodeSpace], alloc: &Alloc): layout.CompileError!void {
    var slot: ?LiveCodeSpace = none
    list.Push(alloc, slot) else {
        if item := slot {
            item.Discard()
        }
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    if popped := list.Pop() {
        if item := popped {
            item.Discard()
        }
    }
}

FreeEmptyTierState(s: LiveTierState, alloc: &Alloc) {
    LiveTierState(magic: _, self_addr: _, state_lock: _, a: _, alloc: _, pk: _, cfg: _, tier_mode: _, shared_code: _, spaces, cur_chunk: _, next_page: _,
        ray_region_base: _, ray_range: _, native_range: _, ray_maps: _, native_maps: _, region_stubs: _, entry_range: _, entry_gpr_range: _,
        entry_start: _, entry_gpr_start: _, entry_return: _, entry_gpr_return: _, closed_atomic: _, tier_mode_atomic: _, entry_route_full: _,
        entry_route_gpr: _, helios_entries: _, glint_entries: _, osr_entries: _, ic_stubs_compiled: _, rx_jit_runs: _, osr_seqs: _, osr_tags: _, osr_addrs: _, osr_pcs: _,
        hot_ticks: _, retired_bits: _, bg_ring: _, bg_head: _, bg_tail: _, etw_sink: _, etw_ctx: _,
        owned_codes: _, fns: _, glint_fns: _, hot_fns: _, debug_disabled: _, resumes: _, ledger, code_gc: _, agent_overlays: _, rx_entries: _, rx_cache: _, rx_inputs: _,
        ic_stubs_installed: _, ic_stub_addrs: _,
        budget_queue: _, step_plan: _, gc_policy: _, validate_calls: _, exit_calls: _, resume_calls: _, inline_resumes: _, interrupt_calls: _,
        on_budget_calls: _, worker_steps: _, gc_collections: _, collect_ok: _, recon_ok: _, last_helios_data_cage_mask: _, closed: _, wasm) := s
    FreeEmptyWasmState(wasm, alloc)
    ledger.Release()
    var sp := spaces
    for sp.Len() > 0 {
        if slot := sp.Pop() {
            if item := slot {
                LiveCodeSpace(hold, cc) := item
                ir := hold.Inst()
                if hold.Shared() {
                    // [B-1]: other agents keep installing through the shared installer and run code in the
                    // same regions, and `UnregisterUnwind` drops every row of a region, so this code's rows stay
                    // registered: `WithdrawClusterCode` takes its ranges out of the code map and frees its chunks
                    // holding no rows, while a chunk holding rows stays with the space (`FreeChunk`'s busy guard)
                    // until the last user releases the installer and `CodeSpace.Release` unregisters every region.
                    ir.WithdrawClusterCode(&cc)
                } else {
                    // O10 [B-2]: unregister OS unwind metadata on every owned chunk BEFORE releasing chunks/spaces.
                    var g := ir.space.Lock()
                    for ci in 0..cc.st.chunks.n {
                        if ch := cc.st.chunks.slots[ci].chunk {
                            _ = g.UnregisterUnwind(ch)
                        }
                    }
                    g.Unlock()
                }
                cc.Release()
                hold.Release()
            }
        }
    }
    sp.FreeEmpty(alloc)
}

/// Live cluster execution runtime connecting `BuildTierHooks`, `CompileBytecodePipeline`,
/// `CompileRegexProgram`, `TierRxSession`, `CodeInstaller`, and `ClusterCode` to `runtime.Env.tier`.
/// Holds its mutable state in an `Alloc`-pinned `Box` so moving a `LiveTierRuntime`
/// value on the stack cannot invalidate `TierHooks.ctx`.
/// Linear: always release via `Close` before cluster teardown.
export linear view struct LiveTierRuntime {
    alloc: &Alloc
    state: ?Box[LiveTierState]
    empty_queue: [0]u32
}

/// Allocates a lazy `LiveTierRuntime` holding no `CodeSpace` regions until the first install.
export LiveTierRuntime.New(a: &Arena, alloc: &Alloc, pk: trusted.AgentPoke, cfg: LiveTierConfig): LiveTierRuntime from a, alloc, pk {
    zero_range := vm.CodeRange(start: 0, end: 0, code_index: 0, cluster_id: 0)
    st := LiveTierState(
        magic: LiveTierMagic,
        self_addr: 0,
        state_lock: atomic.Spin[u32].New(0),
        a: a,
        alloc: alloc,
        pk: pk,
        cfg: cfg,
        tier_mode: TierMode.Default,
        shared_code: 0,
        spaces: HeapList[?LiveCodeSpace].New(alloc),
        cur_chunk: none,
        next_page: 0,
        ray_region_base: 0,
        ray_range: zero_range,
        native_range: zero_range,
        ray_maps: [0; 10],
        native_maps: [0; 10],
        region_stubs: List[LiveRegionStubs].New(a),
        entry_range: zero_range,
        entry_gpr_range: zero_range,
        entry_start: 0,
        entry_gpr_start: 0,
        entry_return: 0,
        entry_gpr_return: 0,
        closed_atomic: atomic.Atomic[u32].New(0),
        tier_mode_atomic: atomic.Atomic[u32].New(0),
        entry_route_full: atomic.Atomic[u64].New(0),
        entry_route_gpr: atomic.Atomic[u64].New(0),
        helios_entries: atomic.Atomic[u64].New(0),
        glint_entries: atomic.Atomic[u64].New(0),
        osr_entries: atomic.Atomic[u64].New(0),
        ic_stubs_compiled: atomic.Atomic[u32].New(0),
        rx_jit_runs: atomic.Atomic[u64].New(0),
        osr_seqs: NewAtomicU64Slice(a, OsrDirectSlots),
        osr_tags: NewAtomicU64Slice(a, OsrDirectSlots),
        osr_addrs: NewAtomicU64Slice(a, OsrDirectSlots),
        osr_pcs: NewAtomicU32Slice(a, OsrDirectSlots),
        hot_ticks: NewAtomicU32Slice(a, OsrDirectSlots),
        retired_bits: NewAtomicU64Slice(a, RetiredBitWords),
        bg_ring: NewAtomicU64Slice(a, MaxBgQueue),
        bg_head: atomic.Atomic[u32].New(0),
        bg_tail: atomic.Atomic[u32].New(0),
        etw_sink: none,
        etw_ctx: 0,
        owned_codes: List[u32].New(a),
        fns: List[LiveHeliosFn].New(a),
        glint_fns: List[LiveGlintFn].New(a),
        hot_fns: List[LiveHotEntry].New(a),
        debug_disabled: List[u32].New(a),
        resumes: List[LiveResumeEntry].New(a),
        ledger: tier.ClusterLedger.New(a, alloc),
        code_gc: tier.CodeGcState.New(a),
        agent_overlays: List[LiveOverlayBinding].New(a),
        rx_entries: List[LiveRxEntry].New(a),
        rx_cache: List[LiveRxPatternCache].New(a),
        rx_inputs: List[LiveRxInputSlot].New(a),
        ic_stubs_installed: false,
        ic_stub_addrs: [0; 8],
        budget_queue: List[u32].New(a),
        step_plan: LiveStepPlan(fn_index: 0, mode: helios.PipelineMode.O1, dep_cell: 0, active: false, done: false, steps: 0),
        gc_policy: LiveTierGcPolicy(on_validate: false, on_exit: false),
        validate_calls: 0,
        exit_calls: 0,
        inline_resumes: 0,
        resume_calls: 0,
        interrupt_calls: 0,
        on_budget_calls: 0,
        worker_steps: 0,
        gc_collections: 0,
        collect_ok: true,
        recon_ok: true,
        last_helios_data_cage_mask: 0,
        closed: false,
        wasm: NewLiveWasmState(a, alloc),
    )
    var box := Box[LiveTierState].New(alloc, st) else {
        FreeEmptyTierState(st, alloc)
        return LiveTierRuntime(alloc: alloc, state: none, empty_queue: [])
    }
    s := box.Mut()
    s.self_addr = raw.Addr(raw.OfMut(s))
    return LiveTierRuntime(alloc: alloc, state: some(box), empty_queue: [])
}

LiveTierRuntime.State(&self): ?&LiveTierState from self {
    if b := &self.state {
        return some(b.Ref())
    }
    return none
}

LiveTierRuntime.StateMut(mut self): ?mut LiveTierState from self {
    if b := mut self.state {
        return some(b.Mut())
    }
    return none
}

LiveTierState.GprEntryAddr(&self): uint {
    // acquire; pairs with the release in InstallBaseStubs and LiveTierRuntime.Close
    return Trunc[uint](self.entry_route_gpr.Load(atomic.Acquire))
}

/// Builds the live `runtime.TierHooks` table bound to the pinned `LiveTierState` via `BuildTierHooks`.
export LiveTierRuntime.Hooks(mut self): runtime.TierHooks {
    s := self.State() else { return TierDefaultHooks() }
    if s.closed || s.magic != LiveTierMagic || s.self_addr == 0 || s.self_addr != raw.Addr(raw.Of(s)) {
        return TierDefaultHooks()
    }
    var hooks := BuildTierHooksFull(
        s.self_addr,
        s.GprEntryAddr(),
        LiveTierOnBudget,
        LiveTierEnter,
        LiveTierOsrEntry,
        LiveTierCompileRegex,
        LiveTierRunRegex,
        LiveTierExecRegex,
        LiveTierOnHot,
        LiveTierWorkerStep,
        LiveTierSnapshotNativeRoots,
        LiveTierWriteBackNativeRoots,
    )
    hooks.sample_call_fn = some(LiveSampleCall)
    hooks.on_shape_sweep_fn = some(LiveTierOnShapeSweep)
    // Ray samples call targets that Glint or Helios can specialize before
    // the function has run any native code of its own.
    ords := helios.LowBuiltinOrdinals()
    hooks.sampled_natives = [ords.floor, ords.push, ords.string, ords.imul, ords.is_nan, ObjectHasOwnOrdinal, HasOwnPropertyOrdinal, ords.call]
    return hooks
}

/// Installs this runtime's code through the process's shared installer `owner` instead of an installer of
/// its own, so every live agent of the process can JIT. Takes effect before the runtime's first install only. `owner`
/// must outlive this runtime's `Close`.
export LiveTierRuntime.ShareCode(mut self, owner: &LiveSharedCode) {
    s := self.StateMut() else { return }
    if s.spaces.Len() == 0 {
        s.shared_code = raw.Addr(raw.Of(owner))
    }
}

/// Configures the live tiering policy mode (`default`, `ray`, `glint-first`, `helios-o1-forced`, `helios-o2-forced`; `O11`).
export LiveTierRuntime.SetTierMode(mut self, mode: TierMode) {
    s := self.StateMut() else { return }
    s.tier_mode = mode
    // release; pairs with the acquire in LiveTierOnHot
    s.tier_mode_atomic.Store(u32(u8(mode)), atomic.Release)
}

/// Agent-local linear guard owning a `TierBudgetTable` and its `CodeTable.SetBlockHook` binding (`O11`).
/// Stack-pinned for the duration of an agent run (`RunWithLiveTier` / `SpawnAgent`); serialized by `CodeTable.code_lock`.
export linear view struct LiveAgentBudget {
    tbl: ?trusted.TierBudgetTable
}

// Block-commit callback registered with `CodeTable.SetBlockHook`.
// Runs exclusively under `CodeTable.code_lock` and never acquires `LiveTierState.state_lock`.
LiveBudgetBlockHook(ctx: uint, block: u32): bool {
    if ctx == 0 || (ctx & 7) != 0 {
        return true
    }
    var ok := true
    RtWithMut[LiveAgentBudget, (block: u32, ok: mut bool)](ctx, (block: block, ok: mut ok),
        fn(b: mut LiveAgentBudget, arg: (block: u32, ok: mut bool)) {
            if t := mut b.tbl {
                *arg.ok = t.CommitBlock(arg.block, trusted.CodeIndexBlockSize)
            }
    })
    return ok
}

/// Creates an empty no-op `LiveAgentBudget` (used in lockdown mode).
export LiveAgentBudget.Empty(): LiveAgentBudget {
    return LiveAgentBudget(tbl: none)
}

/// Creates a live `LiveAgentBudget` for `pk` when `!table.IsPrepared()`, or an empty guard otherwise.
export LiveAgentBudget.New(pk: trusted.AgentPoke, table: &trusted.CodeTable): LiveAgentBudget from pk {
    if table.IsPrepared() {
        return LiveAgentBudget(tbl: none)
    }
    tbl := trusted.TierBudgetTable.New(pk, table.MaxLen(), table.CommittedLen()) else {
        return LiveAgentBudget(tbl: none)
    }
    return LiveAgentBudget(tbl: some(tbl))
}

/// Installs this budget table into `c.tier_budget` and registers `CodeTable.SetBlockHook` (`O11`).
/// Caller must keep `self` pinned at its address until `Close` clears the block hook.
export LiveAgentBudget.Attach(mut self, c: mut cx.Cx, table: mut trusted.CodeTable): bool {
    if table.IsPrepared() || c.tier_budget != 0 {
        return false
    }
    if t := &self.tbl {
        if !t.Install(c) {
            return false
        }
        table.SetBlockHook(some(LiveBudgetBlockHook), raw.Addr(raw.OfMut(self)))
        return true
    }
    return false
}

/// Clears `CodeTable.SetBlockHook`, `c.code_table`/`c.shape_table`, uninstalls `c.tier_budget`, and releases the table.
export LiveAgentBudget.Close(self, c: mut cx.Cx, table: mut trusted.CodeTable) {
    table.SetBlockHook(none, 0)
    c.code_table = 0
    c.shape_table = 0
    LiveAgentBudget(tbl) := self
    if t := tbl {
        _ = t.Uninstall(c)
        t.Release()
    }
}

/// Configures optional moving nursery GC sweeps inside live `Validate` and `Exit` shims.
export LiveTierRuntime.SetGcPolicy(mut self, policy: LiveTierGcPolicy) {
    s := self.StateMut() else { return }
    s.gc_policy = policy
}

/// Attaches or clears an optional ETW method-event capture sink on `LiveTierRuntime` (`L8-18`, `TL5`).
export LiveTierRuntime.SetEtwSink(mut self, sink: ?EtwMethodSink, ctx: uint) {
    s := self.StateMut() else { return }
    s.etw_sink = sink
    s.etw_ctx = ctx
}

/// Returns the cluster data-cage mask (`vm.CompactDataMask` / `vm.MicroDataMask` / `vm.BrowserDataMask`)
/// threaded into the most recent Helios compile (`0` if no Helios compile ran yet; `[B-1]`).
export LiveTierRuntime.LastHeliosDataCageMask(&self): u64 {
    s := self.State() else { return 0 }
    return s.last_helios_data_cage_mask
}

/// Returns current execution/GC/deopt counters.
export LiveTierRuntime.Stats(&self): LiveTierStats {
    s := self.State() else {
        return LiveTierStats(
            inlined_calls: 0,
            helios_fns: 0,
            helios_entries: 0,
            glint_fns: 0,
            glint_entries: 0,
            osr_entries: 0,
            ic_stubs_compiled: 0,
            rx_compiled: 0,
            rx_jit_runs: 0,
            validate_calls: 0,
            exit_calls: 0,
            inline_resumes: 0,
            resume_calls: 0,
            interrupt_calls: 0,
            on_budget_calls: 0,
            worker_steps: 0,
            gc_collections: 0,
            collect_ok: false,
            recon_ok: false,
        )
    }
    return s.Stats()
}

LiveTierState.Stats(&self): LiveTierStats {
    var rx_ok := 0
    for i in 0..self.rx_entries.Len() {
        e := &self.rx_entries[i]
        if e.registers.IsSome() && e.range.IsSome() {
            rx_ok += 1
        }
    }
    for i in 0..self.rx_cache.Len() {
        e := &self.rx_cache[i]
        if !e.unsupported && e.registers.IsSome() && e.range.IsSome() {
            rx_ok += 1
        }
    }
    // relaxed; monotonic telemetry counter incremented in LiveTierEnter
    helios_entries := self.helios_entries.Load(atomic.Relaxed)
    // relaxed; monotonic telemetry counter incremented in LiveTierEnter
    glint_entries := self.glint_entries.Load(atomic.Relaxed)
    // relaxed; monotonic telemetry counter incremented in LiveTierEnter
    osr_entries := self.osr_entries.Load(atomic.Relaxed)
    // acquire; pairs with the release in InstallCoreIcStubs
    ic_stubs_compiled := self.ic_stubs_compiled.Load(atomic.Acquire)
    // relaxed; monotonic telemetry counter incremented in ExecRegexNative
    rx_jit_runs := self.rx_jit_runs.Load(atomic.Relaxed)
    var inlined := 0
    for f in &self.fns { inlined += f.inline_functions.Len() - 1 }
    return LiveTierStats(
        inlined_calls: inlined,
        helios_fns: self.fns.Len(),
        helios_entries: helios_entries,
        glint_fns: self.glint_fns.Len(),
        glint_entries: glint_entries,
        osr_entries: osr_entries,
        ic_stubs_compiled: ic_stubs_compiled,
        rx_compiled: rx_ok,
        rx_jit_runs: rx_jit_runs,
        validate_calls: self.validate_calls,
        exit_calls: self.exit_calls,
        inline_resumes: self.inline_resumes,
        resume_calls: self.resume_calls,
        interrupt_calls: self.interrupt_calls,
        on_budget_calls: self.on_budget_calls,
        worker_steps: self.worker_steps,
        gc_collections: self.gc_collections,
        collect_ok: self.collect_ok,
        recon_ok: self.recon_ok,
    )
}

/// Returns the latest installed Helios code index for `fn_index`, or none.
export LiveTierRuntime.CodeIndexOf(&self, fn_index: u32): ?u32 {
    s := self.State() else { return none }
    return s.CodeIndexOf(fn_index)
}

LiveTierState.CodeIndexOf(&self, fn_index: u32): ?u32 {
    var i := self.fns.Len()
    for i > 0 {
        i -= 1
        f := &self.fns[i]
        if f.fn_index == fn_index {
            return some(f.code_index)
        }
    }
    return none
}

/// Returns the queued `fn_index` entries recorded by `OnBudget`.
export LiveTierRuntime.BudgetQueue(&self): []u32 from self {
    s := self.State() else { return &self.empty_queue }
    return s.budget_queue.Items()
}

/// Registers a compiled `regex.Program` under `pat_id` for lazy `CompileRegex` + `RunRegex` hooks.
export LiveTierRuntime.RegisterRegex(mut self, pat_id: u32, prog: regex.Program into self, sticky: bool, step_limit: u64, slice_budget: i64): bool {
    s := self.StateMut() else { return false }
    if slice_budget <= 0 || s.closed {
        return false
    }
    for i in 0..s.rx_entries.Len() {
        if s.rx_entries[i].pat_id == pat_id {
            return false
        }
    }
    s.rx_entries.Push(LiveRxEntry(
        pat_id: pat_id,
        prog: some(prog),
        registers: none,
        range: none,
        code_index: 0,
        step_limit: step_limit,
        slice_budget: slice_budget,
        sticky: sticky,
        fn_name: [0; 64],
        fn_name_len: 0,
    )) else {
        return false
    }
    return true
}

/// Stages an input byte slice (copied into the tier arena) and returns its non-zero handle token for `TierHooks.RunRegex`.
export LiveTierRuntime.StageRxInput(mut self, bytes: []u8): uint {
    s := self.StateMut() else { return 0 }
    return s.StageRxInput(bytes)
}

LiveTierState.StageRxInput(mut self, bytes: []u8): uint {
    var copy := self.a.Slice[u8](bytes.Len()) else {
        return 0
    }
    copy.CopyFrom(bytes)
    token := Cast[uint](self.rx_inputs.Len() + 1)
    self.rx_inputs.Push(LiveRxInputSlot(token: token, bytes: copy[..])) else {
        return 0
    }
    return token
}

/// Stages a background `TierHeliosJob` step plan driven by `TierHooks.WorkerStep`.
export LiveTierRuntime.StageWorkerJob(mut self, fn_index: u32, mode: helios.PipelineMode, dep_cell: u32) {
    s := self.StateMut() else { return }
    s.StageWorkerJob(fn_index, mode, dep_cell)
}

LiveTierState.StageWorkerJob(mut self, fn_index: u32, mode: helios.PipelineMode, dep_cell: u32) {
    self.step_plan = LiveStepPlan(fn_index: fn_index, mode: mode, dep_cell: dep_cell, active: true, done: false, steps: 0)
}

/// True once the staged worker job finished via `WorkerStep`.
export LiveTierRuntime.WorkerJobDone(&self): bool {
    s := self.State() else { return false }
    return s.step_plan.done
}

/// Performs compilation + installation of a regex program if not yet compiled, updating `table`.
export LiveTierRuntime.Close(self, table: mut trusted.CodeTable, r: mut realm.Realm) {
    _ = r
    LiveTierRuntime(alloc, state, empty_queue: _) := self
    if box := state {
        var s := box.Take(alloc)
        s.magic = 0
        s.self_addr = 0
        if !s.closed {
            s.closed = true
            // O10 + W1A mandatory teardown order: unregister ALL Wasm hardware trap ranges BEFORE
            // freeing code-table entries, unregistering OS unwind metadata, or releasing CodeSpace chunks.
            s.UnregisterAllWasmTraps()
            // release; pairs with the acquire in LiveTierEnter, LiveTierOsrEntry, LiveTierOnHot, and LiveTierExecRegex
            s.closed_atomic.Store(1, atomic.Release)
            // release; pairs with the acquire in LiveTierEnter
            s.entry_route_full.Store(0, atomic.Release)
            // release; pairs with the acquire in LiveTierEnter and LiveTierRuntime.Hooks
            s.entry_route_gpr.Store(0, atomic.Release)
            for i in 0..s.osr_tags.Len() {
                // relaxed; Close runs exclusively after all agents detach
                seq0 := s.osr_seqs[i].Load(atomic.Relaxed)
                // release; pairs with the acquire in LookupOsrEntryLockFree
                s.osr_seqs[i].Store(seq0 +% 1, atomic.Release)
                // release; pairs with the acquire in LookupOsrEntryAtLockFree
                s.osr_tags[i].Store(0, atomic.Release)
                // release; pairs with the acquire in LookupOsrEntryAtLockFree
                s.osr_addrs[i].Store(0, atomic.Release)
                // release; pairs with the acquire in LookupOsrEntryAtLockFree
                s.osr_pcs[i].Store(LiveNoLoopPc, atomic.Release)
                // release; pairs with the acquire in LookupOsrEntryAtLockFree
                s.osr_seqs[i].Store(seq0 +% 2, atomic.Release)
            }
            for i in 0..s.fns.Len() {
                s.RetireFnIndex(i)
            }
            for i in 0..s.glint_fns.Len() {
                gf := &s.glint_fns[i]
                if !gf.freed {
                    if cur := table.GetFunction(gf.fn_index) {
                        if cur.Kind() == trusted.CodeKindFnGlint && cur.CodeIndex() == gf.code_index {
                            _ = table.UpdateFunctionTier(gf.fn_index, trusted.CodeKindRay, 0, 0)
                        }
                    }
                }
            }
            for ri in 0..s.rx_entries.Len() {
                rx := &s.rx_entries[ri]
                if rg := rx.range {
                    rx_name := str.From(rx.fn_name[0..Cast[int](rx.fn_name_len)]) else { "oct:regex" }
                    EtwEmitMethodEvent(
                        s.etw_sink,
                        s.etw_ctx,
                        EtwMethodEventKind.Unload,
                        rg.start,
                        Trunc[u32](rg.end -% rg.start),
                        rg.code_index,
                        rx.pat_id,
                        trusted.CodeKindRegex,
                        rx_name,
                    )
                }
            }
            if s.ray_region_base != 0 {
                EtwEmitMethodEvent(
                    s.etw_sink,
                    s.etw_ctx,
                    EtwMethodEventKind.Unload,
                    s.ray_range.start,
                    Trunc[u32](s.ray_range.end -% s.ray_range.start),
                    s.ray_range.code_index,
                    0,
                    trusted.CodeKindSharedStubs,
                    "oct:jit:EnterRay",
                )
                EtwEmitMethodEvent(
                    s.etw_sink,
                    s.etw_ctx,
                    EtwMethodEventKind.Unload,
                    s.entry_range.start,
                    Trunc[u32](s.entry_range.end -% s.entry_range.start),
                    s.entry_range.code_index,
                    0,
                    trusted.CodeKindEntryStub,
                    "oct:jit:EntryRoute",
                )
            }
            for f in s.fns.Items() {
                if f.owner_agent == 0 && !f.freed {
                    if cur := table.GetFunction(f.fn_index) {
                        if cur.Kind() != trusted.CodeKindRay && cur.CodeIndex() == f.code_index {
                            _ = table.UpdateFunctionTier(f.fn_index, trusted.CodeKindRay, 0, f.fn_index)
                        }
                    }
                }
            }
            for idx in s.owned_codes.Items() {
                _ = table.FreeEntry(idx)
            }
        }
        FreeEmptyTierState(s, alloc)
    }
}
