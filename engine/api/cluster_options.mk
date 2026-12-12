// Why: embedders need a single types and options surface for configuring Engines, Clusters, proposals, and JIT/GC policies.
// What: EngineError, capability/handle re-exports (Heap, NoScript, Roots, Ref, Local, Global, WeakMember), Options, ChecksRecord, ClusterOptions, MutexPolicy, proposal bitflags, and ParseClusterProposals.
// How: re-exports core heap/runtime handles and builds the default cluster HooksBlock including verify and interrupt hooks.

import oct_exec.agents
import oct_exec.agents.watchdog
import oct_exec.builtins
import oct_exec.builtins.install
import oct_exec.ic.attach
import oct_exec.ray
import oct_exec.ray_gen
import oct_exec.runtime
import oct_exec.serialize
import oct_front.lumen.cache
import oct_front.prism.ts
import oct_heap.cage
import oct_heap.cx
import oct_heap.halo
import oct_heap.roots
import oct_heap.trace
import oct_heap.trusted
import oct_heap.word
import oct_jit.glint
import oct_jit.helios_x64
import oct_jit.rt
import oct_jit.rx
import oct_jit.tier
import oct_object.realm
import oct_platform.cpu
import oct_platform.fault
import oct_platform.native
import oct_platform.vm
import profiler

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + agents.Layer() + watchdog.Layer() + builtins.Layer() + install.Layer() + attach.Layer() + ray.Layer() + serialize.Layer() + cache.Layer() + cage.Layer() + cx.Layer() + roots.Layer() + trace.Layer() + trusted.Layer() + word.Layer() + glint.Layer() + helios_x64.Layer() + rt.Layer() + rx.Layer() + tier.Layer() + realm.Layer() + cpu.Layer() + fault.Layer() + native.Layer() + vm.Layer() + profiler.Layer()
}

/// Operation is unsupported, including starting a second concurrent engine in one process.
export error Unsupported

/// Script execution raised a JavaScript exception pending on the agent.
export error Throw

/// Error type returned by engine and cluster lifecycle operations.
export type EngineError = Unsupported | vm.Error

/// Re-exported inside-only heap capability (!Share via Cell[u8] marker).
export type Heap = roots.Heap

/// Re-exported allocation-only heap capability that cannot run script.
export type NoScript = roots.NoScript

/// Re-exported scoped handle region backing Local[T] handles.
export type Roots = roots.Roots

/// Re-exported 4-byte copyable unrooted cell reference tied to &Heap (E0501 across mut Heap).
export type Ref[T] = roots.Ref[T]

/// Re-exported 4-byte copyable rooted handle tied to &Roots (E0603 escaping Roots).
export type Local[T] = roots.Local[T]

/// Re-exported 4-byte linear persistent handle (E0402 if dropped without Release).
export type Global[T] = roots.Global[T]

/// Re-exported 8-byte copyable unrooted value word tied to &Heap.
export type RefValue = roots.RefValue

/// Re-exported persistent handle table owning Global[T] slots.
export type GlobalTable = roots.GlobalTable

/// Re-exported cell marker tag for generic handles.
export type CellTag = roots.CellTag

/// Re-exported string marker tag for handles.
export type StrTag = roots.StrTag

/// Re-exported object marker tag for handles.
export type ObjTag = roots.ObjTag

/// Re-exported 64-bit NaN-boxed JavaScript value word.
export type Value = word.Value

/// Re-exported cluster virtual-memory reservation preset (Compact or BrowserSite).
export type ClusterPreset = vm.ClusterPreset

/// Re-exported frame loop Ray runs every frame with (ClusterOptions.frame_loop).
export type FrameLoop = ray.FrameLoop

/// Re-exported live JIT tiering policy (`Default`, `RayOnly`, `GlintFirst`, `HeliosO1Forced`, `HeliosO2Forced`).
export type TierMode = rt.TierMode

/// Re-exported live JIT tier statistics snapshot.
export type LiveTierStats = rt.LiveTierStats

/// Re-exported JSX transform mode (`Classic` or `Automatic`).
export type JsxMode = ts.JsxMode

/// Re-exported runtime JSX transform options (`mode`, `factory`, `fragment_factory`, `import_source`).
export type JsxOptions = ts.JsxOptions

/// Re-exported deterministic replay event kind (`InboxDeliver`, `TimerFire`, `PromiseSettle`).
export type ReplayEventKind = runtime.ReplayEventKind

/// Re-exported deterministic replay event record (`(seq, agent_id, kind, logical_id, payload_hash)`).
export type ReplayEvent = runtime.ReplayEvent

/// Re-exported deterministic replay delivery barrier decision (`Proceed`, `Defer`, `Abort`).
export type ReplayDecision = runtime.ReplayDecision

/// Re-exported `Send + Share` cluster-wide deterministic replay hook bundle.
export type ClusterReplayHooks = runtime.ClusterReplayHooks

/// Re-exported per-agent deterministic replay hook bundle supporting `dyn.SharedRef` host state.
export type ReplayHooks = runtime.ReplayHooks

/// Empty `ReplayHooks` constant.
export const NoReplayHooks: ReplayHooks = runtime.NoReplayHooks

/// Maximum inline byte length for owned JSX factory/import-source strings stored on a `Cluster`.
const MaxOwnedJsxStrLen: int = 128

/// Owned, `Send + Share` copy of `JsxOptions` stored on `Cluster` / `EnterClusterCfg` / `ClusterSupervisorShared`.
struct OwnedJsxOptions {
    mode: JsxMode
    factory_buf: [128]u8
    factory_len: u8
    fragment_buf: [128]u8
    fragment_len: u8
    import_buf: [128]u8
    import_len: u8
    ssr_template_lowering: bool
    ssr_template_defs: bool
}

const EmptyOwnedJsxOptions: OwnedJsxOptions = OwnedJsxOptions(
    mode: JsxMode.Classic,
    factory_buf: [0; 128],
    factory_len: 0,
    fragment_buf: [0; 128],
    fragment_len: 0,
    import_buf: [0; 128],
    import_len: 0,
    ssr_template_lowering: false,
    ssr_template_defs: false,
)

CopyOwnedJsxStr(s: str, dst: mut []u8): u8 {
    b := s.AsBytes()
    n := if b.Len() > MaxOwnedJsxStrLen { MaxOwnedJsxStrLen } else { b.Len() }
    for i in 0..n {
        dst[i] = b[i]
    }
    return Trunc[u8](Cast[u64](n))
}

OwnedJsxOptions.From(opts: JsxOptions): OwnedJsxOptions {
    var out := EmptyOwnedJsxOptions
    out.mode = opts.mode
    out.factory_len = CopyOwnedJsxStr(opts.factory, mut out.factory_buf)
    out.fragment_len = CopyOwnedJsxStr(opts.fragment_factory, mut out.fragment_buf)
    out.import_len = CopyOwnedJsxStr(opts.import_source, mut out.import_buf)
    out.ssr_template_lowering = opts.ssr_template_lowering
    out.ssr_template_defs = opts.ssr_template_defs
    return out
}

OwnedJsxOptions.ToJsxOptions(&self): JsxOptions from self {
    def := JsxOptions.Default()
    fac := if self.factory_len > 0 {
        str.From(self.factory_buf[0..int(self.factory_len)]) else { def.factory }
    } else {
        def.factory
    }
    frag := if self.fragment_len > 0 {
        str.From(self.fragment_buf[0..int(self.fragment_len)]) else { def.fragment_factory }
    } else {
        def.fragment_factory
    }
    imp := if self.import_len > 0 {
        str.From(self.import_buf[0..int(self.import_len)]) else { def.import_source }
    } else {
        def.import_source
    }
    return JsxOptions(
        mode: self.mode,
        factory: fac,
        fragment_factory: frag,
        import_source: imp,
        ssr_template_lowering: self.ssr_template_lowering,
        ssr_template_defs: self.ssr_template_defs,
    )
}

/// Plain weak native-class field cleared to undefined when its referent dies.
export struct WeakMember[T] {
    /// Raw 64-bit value word stored in the native class cell.
    export raw: Value
}

/// Constructs a 4-byte Ref[T] tied to a shared borrow of Heap.
export MakeRef[T](h: &Heap, idx: u32): Ref[T] from h {
    return roots.MakeRef[T](h, idx)
}

/// Constructs an 8-byte RefValue tied to a shared borrow of Heap.
export MakeRefValue(h: &Heap, w: Value): RefValue from h {
    return roots.MakeRefValue(h, w)
}

/// Constructs a 4-byte Ref[T] tied to a shared borrow of NoScript.
export MakeRefNoScript[T](ns: &NoScript, idx: u32): Ref[T] from ns {
    return roots.MakeRefNoScript[T](ns, idx)
}

/// Constructs an 8-byte RefValue tied to a shared borrow of NoScript.
export MakeRefValueNoScript(ns: &NoScript, w: Value): RefValue from ns {
    return roots.MakeRefValueNoScript(ns, w)
}

/// Engine startup options.
export struct Options {
    /// Marks a simulated Io: the engine acquires no dedicated carriers when true.
    export simulated: bool
    /// The checks slot's record, which only the checking roots fill (`NoChecks` in shipping octavian).
    export checks: ChecksRecord
    /// Opaque coverage-table slot copied into each cluster's HooksBlock.coverage (0 outside octavian_fuzz).
    export coverage: uint
    /// Each agent's nursery fixed at this many 32 KiB blocks (`--nursery=<blocks>`, 8 to 512); 0 leaves NU1's
    /// adapted size.
    export nursery_blocks: u32
    /// Agents one cluster can hold live with an inbox (`04 A24`): every cluster slot of the engine pre-builds an inbox
    /// bank (and its in-flight `PublicRef` pin table) this large; 0 means `agents.DefaultClusterInboxSlots`.
    export cluster_inbox_slots: u32
}

/// Checking configuration installed by checking roots: the opaque checks slot in HooksBlock.checks
/// and the run stress word copied into each agent `cx.stress` on Cluster.Enter. The shipping
/// bin has no stress option: its record is `NoChecks`.
export struct ChecksRecord {
    /// Opaque checking-hooks slot copied into each cluster's HooksBlock.checks (0 in shipping octavian).
    export slot: uint
    /// The `cx.stress` word of every agent of the run (0 for none).
    export stress: u32
}

/// The shipping bin's checks record: no slot, no stress.
export const NoChecks: ChecksRecord = ChecksRecord(slot: 0, stress: 0)

/// `ChecksRecord.stress` bits an embedder's own tests may set (17 7.1): every allocation sets
/// `collect_due` (`Nursery.Request`, the path of the string, element-store and regexp-result heaps), so a moving
/// collection runs at the next safepoint, not inside the allocation. A native that holds a heap word across a
/// safepoint then reads a stale one at once.
export const StressGcEveryAlloc: u32 = halo.StressGcEveryAlloc
/// A full heap verification after every collection (17 7.1).
export const StressVerifyHeap: u32 = halo.StressVerifyHeap

/// Returns default shipping Options (non-simulated, no checks record, zero coverage slot, NU1's adapted nursery, the
/// default cluster inbox capacity).
export Options.Default(): Options {
    return Options(simulated: false, checks: NoChecks, coverage: 0, nursery_blocks: 0, cluster_inbox_slots: 0)
}

/// Per-cluster creation options.
export struct ClusterOptions {
    /// Runs this cluster in Ray-only lockdown. Process mitigations can require it.
    export lockdown: bool
    /// Address-space reservation preset (default ClusterPreset.Compact).
    export preset: ClusterPreset
    /// Image region size inside the object cage (multiple of 4 MiB, default 1 GiB).
    export image_region_size: u64
    /// Trusted-space reservation size in bytes (64 KiB aligned, default 256 MiB).
    export trusted_space_size: u64
    /// The frame loop Ray runs every frame with, installed in the hooks block's Ray slot: ray_gen's arms, or a checking
    /// bin's other dispatch shape or fallback-only arms.
    export frame_loop: ray.FrameLoop
    /// Enables Tier 0 Ray's Env-powered `$pnone` threaded `become` engine (`ray.RunInEnv`) with live GlobalCell,
    /// Property, and Array ICs + inline Ray-to-Ray calls (true by default, false under `--fallback-only`, `--dispatch`).
    export use_env_ray: bool
    /// The handle a claimed fault's diagnostic is written to (rule 2); none means standard
    /// error's, which `oct_platform.native` obtains once at cluster creation.
    export diag_handle: ?u64
    /// The most steps one RegExp match may take before it throws a RangeError naming the limit; 0, the
    /// default, is no limit.
    export regex_step_limit: u64
    /// Enables `SharedArrayBuffer` exposure on clusters (default false).
    export shared_memory: bool
    /// Enables the H9 / BR2 (d) public-to-private visibility backstop (default false, forced true in lockdown).
    export backstop: bool
    /// Enables the synthetic `"octavian:agents"` module (default false).
    export agents_module: bool
    /// Enables experimental structs / shared structs proposal seam (default false).
    export experimental_structs: bool
    /// Bitmask of flagged TC39 proposals (default `0`).
    export proposals: u32
    /// Enables JIT index masking against Spectre-v1 bounds-check bypass (`12`, default `false`).
    export spectre_index_mask: bool
    /// Contended wakeup policy for `Atomics.Mutex` (`Barging` default or `Fifo`).
    export mutex_policy: MutexPolicy
    /// Live JIT tiering policy (`Default`, `RayOnly`, `GlintFirst`, `HeliosO1Forced`, `HeliosO2Forced`).
    export tier_mode: TierMode
    /// Runtime JSX transform configuration for `.tsx`/`.jsx` sources.
    export jsx: JsxOptions
    /// Opt-in Phase-A Velox single-unit `schema<T>()` and `route.*<Req, Res>` `"VXSP"` v1 lowering.
    export velox_schema_lowering: bool
    /// Optional fixed nursery block capacity (32 KiB blocks, 0 = inherit `Options.nursery_blocks` / adaptive).
    export nursery_blocks: u32
    /// Freezes core primordial prototypes and constructors at realm startup against prototype pollution (default `false`).
    export freeze_intrinsics: bool
    /// Optional cluster-wide deterministic replay event-log & barrier hooks (zero overhead when `none`).
    export replay_hooks: ?ClusterReplayHooks
}

/// Contended wakeup scheduling policy for `Atomics.Mutex`.
export enum MutexPolicy {
    /// Barging with 1 ms fairness handoff bound (`WTF:Lock` style, default).
    Barging
    /// Strict FIFO handoff directly to the oldest queued waiter.
    Fifo
}

ToAgentsMutexPolicy(p: MutexPolicy): agents.MutexPolicy {
    return match p {
        MutexPolicy.Barging { agents.MutexPolicy.Barging }
        MutexPolicy.Fifo { agents.MutexPolicy.Fifo }
    }
}

MutexPolicyCode(p: MutexPolicy): u32 {
    return match p {
        MutexPolicy.Barging { 0 }
        MutexPolicy.Fifo { 1 }
    }
}

/// Proposal bit flag: `ShadowRealm`.
export const ProposalShadowRealm: u32 = 1 << 0
/// Proposal bit flag: `decorators`.
export const ProposalDecorators: u32 = 1 << 1
/// Proposal bit flag: `source-phase-imports`.
export const ProposalSourcePhaseImports: u32 = 1 << 2
/// Proposal bit flag: `source-phase-imports-module-source`.
export const ProposalSourcePhaseImportsModuleSource: u32 = 1 << 3
/// Proposal bit flag: `import-defer`.
export const ProposalImportDefer: u32 = 1 << 4
/// Proposal bit flag: `import-text`.
export const ProposalImportText: u32 = 1 << 5
/// Proposal bit flag: `nonextensible-applies-to-private`.
export const ProposalNonextensibleAppliesToPrivate: u32 = 1 << 6
/// Proposal bit flag: `await-dictionary`.
export const ProposalAwaitDictionary: u32 = 1 << 7

ProposalBitOfName(name: str): u32 {
    if name == "ShadowRealm" || name == "shadow-realm" { return ProposalShadowRealm }
    if name == "decorators" { return ProposalDecorators }
    if name == "source-phase-imports" { return ProposalSourcePhaseImports }
    if name == "source-phase-imports-module-source" { return ProposalSourcePhaseImportsModuleSource }
    if name == "import-defer" { return ProposalImportDefer }
    if name == "import-text" { return ProposalImportText }
    if name == "nonextensible-applies-to-private" { return ProposalNonextensibleAppliesToPrivate }
    if name == "await-dictionary" { return ProposalAwaitDictionary }
    return 0
}

TrimCsvToken(csv: str, from_i: int, to_i: int): str from csv {
    b := csv.AsBytes()
    var lo := from_i
    var hi := to_i
    for lo < hi && (b[lo] == 0x20 || b[lo] == 0x09) {
        lo += 1
    }
    for hi > lo && (b[hi - 1] == 0x20 || b[hi - 1] == 0x09) {
        hi -= 1
    }
    return csv[lo..hi]
}

/// Parses a comma-separated proposal list (`--proposals=...`) into a `ClusterOptions.proposals` bitmask.
export ParseClusterProposals(csv: str): u32 {
    b := csv.AsBytes()
    if b.Len() == 0 {
        return 0
    }
    var mask: u32 = 0
    var start := 0
    for i in 0..b.Len() {
        if b[i] == 0x2C {
            if i > start {
                tok := TrimCsvToken(csv, start, i)
                if tok.AsBytes().Len() > 0 {
                    mask = mask | ProposalBitOfName(tok)
                }
            }
            start = i + 1
        }
    }
    if start < b.Len() {
        tok := TrimCsvToken(csv, start, b.Len())
        if tok.AsBytes().Len() > 0 {
            mask = mask | ProposalBitOfName(tok)
        }
    }
    return mask
}

RealmProposalsMask(proposals: u32): u32 {
    if (proposals & ProposalShadowRealm) != 0 {
        return realm.ProposalShadowRealm
    }
    return realm.ProposalNone
}

/// Returns default ClusterOptions (ClusterPreset.Compact, 1 GiB image region, 256 MiB trusted space, diagnostics to
/// standard error, shared_memory disabled per SX18, visibility backstop off by default per H9).
export ClusterOptions.Default(): ClusterOptions {
    return ClusterOptions(
        lockdown: false,
        preset: vm.ClusterPreset.Compact,
        image_region_size: cage.DefaultImageRegionSize,
        trusted_space_size: trusted.DefaultTrustedSpaceSize,
        frame_loop: ray_gen.RunFrame,
        use_env_ray: true,
        diag_handle: none,
        regex_step_limit: 0,
        shared_memory: false,
        backstop: false,
        agents_module: false,
        experimental_structs: false,
        proposals: 0,
        spectre_index_mask: false,
        mutex_policy: MutexPolicy.Barging,
        tier_mode: TierMode.Default,
        jsx: JsxOptions.Default(),
        velox_schema_lowering: false,
        nursery_blocks: 0,
        freeze_intrinsics: false,
        replay_hooks: none,
    )
}

DefaultAtomicsHooks(): cx.AtomicsHooks {
    return cx.AtomicsHooks(
        ctx: 0,
        wait: none,
        notify: none,
        wait_async: none,
        pause_flag: false,
        on_pause: none,
        mutex_lock: none,
        mutex_try_lock: none,
        mutex_unlock: none,
        cond_wait: none,
        cond_notify: none,
        mutex_policy: 0,
        held_mutex_inline: [0; 32],
        held_token_seq_inline: [0; 32],
        held_mutex_len: 0,
        held_overflow_count: 0,
        next_token_seq: 1,
        soft_exc_thrown: false,
        unlock_token_proto_pin: 0,
        park_ack_idx: 0,
        park_ack_pin: 0,
    )
}

DefaultOnIndexBlock(ctx: uint, idx: u32): bool {
    _ = ctx
    _ = idx
    return true
}

DefaultRunHelpers(ctx: uint, count: u32) {
    _ = ctx
    _ = count
}

DefaultRetireCode(ctx: uint, idx: u32) {
    _ = ctx
    _ = idx
}

DefaultDescribeCell(ctx: uint, idx: u32, visitor: uint) {
    _ = ctx
    _ = idx
    _ = visitor
}

DefaultShapeChecksum(ctx: uint, shape_id: u32): u64 {
    _ = ctx
    return u64(shape_id)
}

DefaultCheckObject(ctx: uint, cell_idx: u32): u32 {
    _ = ctx
    _ = cell_idx
    return cx.CheckPassed
}

// Cluster hooks placeholder when PublishHooks is invoked outside an explicit `SerializeContext.publish_fn`
// (publishing requires `mut runtime.Env`, which cannot cross the `oct_heap.cx` layer boundary). Returns `0` per
// `cx.PublishHooks`'s contract (`0` on failure, unset), never the unpublished private `cell_idx`.
DefaultPublishCell(ctx: uint, cell_idx: u32): u32 {
    _ = ctx
    _ = cell_idx
    return 0
}

DefaultPublishHooks(cluster_id: u32): cx.PublishHooks {
    return cx.PublishHooks(
        ctx: uint(cluster_id),
        publish_cell: some(DefaultPublishCell),
    )
}

BuildClusterHooks(cluster_id: u32, checks_slot: uint, coverage_slot: uint): trusted.HooksBlock {
    ctx_word := uint(cluster_id)
    return trusted.HooksBlock(
        heap: cx.HeapHooks(
            ctx: ctx_word,
            on_index_block: some(DefaultOnIndexBlock),
            run_helpers: some(DefaultRunHelpers),
            retire_code: some(DefaultRetireCode),
            trace_c_host: none,
            describe_cell: some(DefaultDescribeCell),
        ),
        verify: cx.VerifyHooks(
            ctx: ctx_word,
            shape_checksum: some(DefaultShapeChecksum),
            check_object: some(DefaultCheckObject),
            // S13 verify hook reads its context word as a shape table; initialize it with VerifyCtx().
            check_shape: none,
        ),
        // Real interrupt handler: handles TERM, GC, MEMORY, SOFT, YIELD, STEP.
        interrupt: trusted.InterruptHooks(ctx: ctx_word, handle: some(agents.HandleAtPoll)),
        checks: checks_slot,
        coverage: coverage_slot,
        // Populate the Ray entry with oct_exec.ray.Run over the agent VM stack and cluster code table.
        exec: trusted.NoExecHooks,
        publish: DefaultPublishHooks(cluster_id),
    )
}
