// Why: Each agent needs a traced task queue and private state for its active realm.
// What: JobQueue, its scheduling hooks, pinned roots and microtask checkpoints.
// How: Enqueue in FIFO order, keep the active callback rooted through reentry and retire it on return.

import ic
import oct_front.prism.ts
import oct_heap.cage
import oct_heap.halo
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.realm
import regex
import std.dyn

// The agent's microtask queue and its drain (L1-111; 06 11.6 `oct_microtask_checkpoint`, 04 12.3; ECMA-262 9.5
// HostEnqueuePromiseJob, 9.9-9.12 KeptObjects / FinalizationRegistry cleanup): a FIFO of jobs, each a function called
// with `this` undefined and no arguments through the environment's call seam, or a FinalizationRegistry cleanup job.
// The queue is the environment's (`Env.jobs`), so the collector's root source reaches its jobs and `kept_objects`
// (safepoint.mk, RT1, WK5, WK6).
// SvcPipe and async metadata types live in `jobs_svc.mk` (`O13`).

/// The agent's microtask queue: jobs run in the order they were enqueued, `head` naming the next one.
/// Also holds the agent-private import-cell table (`A10`), primary-realm intrinsics (`A47`),
/// per-agent `isolated(f)` identity cache (`A11`), cluster agent/module flags, and strong pinned roots (`L6-08`).
export view struct JobQueue {
    // A register hint only. Resuming another generator may replace it.
    active_gen_reg: u32
    /// Fixed storage for native and interpreted character loads. Traced by AgentRoots.
    export ascii_units: [AsciiCount]word.Value
    frame_plans: [FramePlanSlots]FramePlan
    builtin_shapes: BuiltinShapes
    receivers: [ReceiverSites]ReceiverSize
    record_ctor: RecordConstructor
    exits: List[ExitRecord]
    exit_evictions: u32
    jobs: List[word.Value]
    job_meta: List[JobMeta]
    head: int
    draining_host: bool
    executing: bool
    /// Diagnostics collected by the opt-in shell console. No live JS references.
    export console_errors: List[u8]
    /// Optional host tasks. The host supplies the clock and runs them between checkpoints.
    export timers: List[HostTimer]
    export next_timer_id: u64
    dyn_natives: List[DynNativeSlot]
    kept_objects: List[word.Value]
    import_cells: List[ImportCellSlot]
    import_cell_index: Map[u64, u32]
    primary_realm_id: u32
    primary_intrinsics: List[word.Value]
    isolated_cache_keys: List[word.Value]
    isolated_cache_vals: List[word.Value]
    pinned_roots: List[word.Value]
    pinned_active: List[bool]
    pinned_gens: List[u32]
    pinned_free: List[u32]
    proposals: u32
    can_block: bool
    agents_module: bool
    experimental_structs: bool
    agents_module_ns: word.Value
    agents_module_ns_pin: ?u32
    oct_agents_build_fn: ?BuildOctAgentsModuleFn
    isolated_cache_hits: u64
    isolated_cache_misses: u64
    post_string_bytes_copied: u64
    post_public_ref_count: u64
    source_bytes: List[u8]
    script_spans: List[ScriptSpan]
    fn_bodies: Map[u32, FnBodyEntry]
    remote_iso_fns: Map[u32, u32]
    /// Native `fn_index -> (gen << 32) | mod_rec pin` cache mirroring every `InternalRegistry` `__mod_<fn_index>` entry,
    /// so `Op.LdModuleVar` / `Op.StModuleVar` / `Op.ImportMeta` skip the per-access key format, atom intern and registry
    /// property lookup. Written through at module link and snapshot restore; generation-checked on every
    /// hit so a recycled pin slot never resolves.
    mod_rec_pins: Map[u32, u64]
    /// The last `mod_rec_pins` entry a lookup found or a write made (`NoModRecFn` for none), checked before the map:
    /// the module-variable reads of one hot function repeat its key. Every write of the map passes here.
    mod_rec_last_fn: u32
    mod_rec_last_handle: u64
    /// Pinned-root index of the agent's `MagicInternalReg` holder cell once found or created, so `GetInternalRegistry`
    /// stops scanning every pinned root per call; `none` until first use, revalidated on every hit.
    internal_reg_pin: ?u32
    /// Per-agent embedder data words: set by the embedder through `Inside.SetEmbedderSlot`, read by its
    /// synchronous host functions through `NativeEmbedderSlotInEnv`; never interpreted by the engine.
    export embedder_slots: [EmbedderSlotCount]u64
    native_base: u32
    svc_pipe: ?&SvcPipe
    self_cluster: u32
    self_slot: u32
    self_sig: u64
    self_name: List[u8]
    self_closed: bool
    has_onmessage: bool
    onmessage_pin: ?u32
    self_obj_pin: ?u32
    pending_calls: List[PendingCallMeta]
    pending_spawns: List[PendingSpawnMeta]
    incoming_calls: List[IncomingCallMeta]
    next_call_id: u64
    next_scope_id: u64
    scopes: List[ScopeEntry]
    active_scopes: u32
    export ray_ic: ic.RayIcCache
    export slack_sites: List[SlackAllocSite]
    export cleanup_fr: ?fn(mut Env, word.Value): word.Value
    /// Native UTF-8 JSON parser hook (`builtins.json.ParseJsonUtf8`) for ECMA-262 JSON Modules.
    export json_parse_utf8: ?fn(mut Env, []u8): word.Value
    /// Agent-local persistent `JSON.parse` key-atom and shape-template cache (`W2D`).
    export json_parse_cache: JsonParseCache
    /// Agent-local persistent `JSON.stringify` clean-shape and output-size EMA cache (`W2D`).
    export json_stringify_cache: JsonStringifyCache
    /// Installed CS41 WebAssembly backend hooks (`W1D`); `none` when no Wasm backend is attached.
    export wasm_hooks: ?WasmHooks
    /// Zero-copy host external `ArrayBuffer` byte table.
    ext_bytes: trusted.ExternalBytesTable
    /// Default host context (`EnterHooks.buffer_host`) passed to callback-backed host external buffers.
    default_buffer_host: ?dyn.SharedRef
    /// Callback-backed host external `ArrayBuffer` dispatch table.
    host_ext_cbs: HostExtCbTable
    mod_link_runtime_throw: bool
    jsx_mode: ts.JsxMode
    jsx_factory: List[u8]
    jsx_fragment_factory: List[u8]
    jsx_import_source: List[u8]
    jsx_ssr_template_lowering: bool
    jsx_ssr_template_defs: bool
    velox_schema_lowering: bool
    /// Per-agent regex step limit (`0` = unlimited, wired from `ClusterOptions`/`AgentSpawnOptions`).
    regex_step_limit: u64
    /// Bounded per-agent LRU cache of compiled `regex.Program` instances backed by explicit freeable `Alloc`.
    export regex_cache: ?mut regex.ProgramCache
    /// Monotonic per-agent deterministic replay event sequence counter.
    replay_seq: u64
    /// Monotonic logical ID generator for host `PromiseHandle` replay events.
    next_promise_logical_id: u64
    /// Moving-GC-safe deferred `PromiseHandle` settlements held by `before_deliver == Defer`.
    deferred_promises: List[DeferredPromiseSettle]
    /// Registered `CodeTable` native `fn_index` of `HostBrandSlotGet` (`0` when unset).
    brand_slot_get_fn: u32
    /// Built-in TypedArray getter function indices in this cluster.
    export view_getters: ?ViewGetters
    /// Built-in Map and Set size accessors in this cluster.
    export size_getters: ?SizeGetters
    /// Function index for the standard Promise species accessor.
    export promise_species_getter: ?u32
    /// Function index for `%Promise.prototype.then%`.
    export promise_then_fn: ?u32
    /// Function index for `%Promise.resolve%`.
    export promise_resolve_fn: ?u32
    /// Registered `CodeTable` native `fn_index` of `HostBrandSlotSet` (`0` when unset).
    brand_slot_set_fn: u32
    /// Slow-path host invocation counter for `HostBrandSlotGet` / `HostBrandSlotSet`.
    export brand_slot_slow_calls: u64
    /// Registered `fast_ok` cluster host functions for live Helios `CallFast` dispatch.
    host_fast: List[HostFastMeta]
    /// Direct zero-`VmStack` fast-call dispatch counter incremented in `HeliosLeafHostFastIn`.
    export host_fast_calls: u64
    /// Builtin calls Helios O2's direct builtin leaf ran on its fast path.
    export builtin_direct_calls: u64
    /// `String(int32)` calls Helios O2's dedicated leaf formatted.
    export int32_string_calls: u64
    /// Last observed `PublicGC.ShapeSweepEpoch()` so quiescent shape sweeps invalidate cached shape IDs.
    export seen_shape_sweep_epoch: u64
}

/// An empty queue whose lists live in `a`.
export JobQueue.New(a: &Arena): JobQueue from a {
    return JobQueue.NewCore(a, none)
}

/// An empty queue whose lists live in `a` with an attached caller-owned linear `regex.ProgramCache` (`[B-3]`).
export JobQueue.NewWithRegexCache(a: &Arena, cache: mut regex.ProgramCache): JobQueue from a, cache {
    return JobQueue.NewCore(a, some(cache))
}

JobQueue.NewCore(a: &Arena, cache: ?mut regex.ProgramCache): JobQueue from a, cache {
    return JobQueue(
        active_gen_reg: 0,
        ascii_units: [word.Undefined; AsciiCount],
        frame_plans: [EmptyPlan; FramePlanSlots],
        builtin_shapes: EmptyBuiltinShapes,
        receivers: [NoReceiverSize; ReceiverSites],
        record_ctor: NoRecordConstructor,
        exits: List[ExitRecord].New(a),
        exit_evictions: 0,
        jobs: List[word.Value].New(a),
        job_meta: List[JobMeta].New(a),
        head: 0,
        draining_host: false,
        executing: false,
        console_errors: List[u8].New(a),
        timers: List[HostTimer].New(a),
        next_timer_id: 1,
        dyn_natives: List[DynNativeSlot].New(a),
        kept_objects: List[word.Value].New(a),
        import_cells: List[ImportCellSlot].New(a),
        import_cell_index: Map[u64, u32].New(a),
        primary_realm_id: realm.InvalidRealmId,
        primary_intrinsics: List[word.Value].New(a),
        isolated_cache_keys: List[word.Value].New(a),
        isolated_cache_vals: List[word.Value].New(a),
        pinned_roots: List[word.Value].New(a),
        pinned_active: List[bool].New(a),
        pinned_gens: List[u32].New(a),
        pinned_free: List[u32].New(a),
        proposals: 0,
        can_block: true,
        agents_module: false,
        experimental_structs: false,
        agents_module_ns: word.Undefined,
        agents_module_ns_pin: none,
        oct_agents_build_fn: none,
        isolated_cache_hits: 0,
        isolated_cache_misses: 0,
        post_string_bytes_copied: 0,
        post_public_ref_count: 0,
        source_bytes: List[u8].New(a),
        script_spans: List[ScriptSpan].New(a),
        fn_bodies: Map[u32, FnBodyEntry].New(a),
        remote_iso_fns: Map[u32, u32].New(a),
        mod_rec_pins: Map[u32, u64].New(a),
        mod_rec_last_fn: NoModRecFn,
        mod_rec_last_handle: 0,
        internal_reg_pin: none,
        embedder_slots: [0; EmbedderSlotCount],
        native_base: 0,
        svc_pipe: none,
        self_cluster: 0,
        self_slot: 0,
        self_sig: 0,
        self_name: List[u8].New(a),
        self_closed: false,
        has_onmessage: false,
        onmessage_pin: none,
        self_obj_pin: none,
        pending_calls: List[PendingCallMeta].New(a),
        pending_spawns: List[PendingSpawnMeta].New(a),
        incoming_calls: List[IncomingCallMeta].New(a),
        next_call_id: 1,
        next_scope_id: 1,
        scopes: List[ScopeEntry].New(a),
        active_scopes: 0,
        ray_ic: ic.RayIcCache.New(a),
        slack_sites: List[SlackAllocSite].New(a),
        cleanup_fr: none,
        json_parse_utf8: none,
        json_parse_cache: JsonParseCache.New(a),
        json_stringify_cache: JsonStringifyCache.New(a),
        wasm_hooks: none,
        ext_bytes: trusted.ExternalBytesTable.New(a),
        default_buffer_host: none,
        host_ext_cbs: HostExtCbTable.New(a),
        mod_link_runtime_throw: false,
        jsx_mode: ts.JsxMode.Classic,
        jsx_factory: List[u8].New(a),
        jsx_fragment_factory: List[u8].New(a),
        jsx_import_source: List[u8].New(a),
        jsx_ssr_template_lowering: false,
        jsx_ssr_template_defs: false,
        velox_schema_lowering: false,
        regex_step_limit: 0,
        regex_cache: cache,
        replay_seq: 0,
        next_promise_logical_id: 1,
        deferred_promises: List[DeferredPromiseSettle].New(a),
        brand_slot_get_fn: 0,
        view_getters: none,
        size_getters: none,
        promise_species_getter: none,
        promise_then_fn: none,
        promise_resolve_fn: none,
        brand_slot_set_fn: 0,
        brand_slot_slow_calls: 0,
        host_fast: List[HostFastMeta].New(a),
        host_fast_calls: 0,
        builtin_direct_calls: 0,
        int32_string_calls: 0,
        seen_shape_sweep_epoch: 0,
    )
}

/// Invalidates every agent-local shape-keyed cache (`slack_sites`, `ray_ic`, `builtin_shapes`,
/// `record_ctor`, and JSON shape caches) after a quiescent cluster shape sweep frees shape IDs.
export JobQueue.ClearShapeCaches(mut self) {
    ss := self.slack_sites.ItemsMut()
    for i in 0..ss.Len() {
        ss[i].valid = false
    }
    self.ray_ic.ClearShapeCaches()
    self.builtin_shapes = EmptyBuiltinShapes
    self.record_ctor = NoRecordConstructor
    if self.json_parse_cache.initialized && self.json_parse_cache.active_parses == 0 {
        self.json_parse_cache.ClearShapes()
    }
    if self.json_stringify_cache.initialized {
        self.json_stringify_cache.ClearShapes()
    }
}

/// Enables or disables opt-in Phase-A Velox `schema<T>()` / `route.*<Req, Res>` lowering.
export JobQueue.SetVeloxSchemaLowering(mut self, enabled: bool) {
    self.velox_schema_lowering = enabled
}

/// Returns whether Phase-A Velox schema lowering is active on this agent.
export JobQueue.VeloxSchemaLowering(&self): bool {
    return self.velox_schema_lowering
}

/// Configures runtime JSX transform options for `.tsx`/`.jsx` sources.
export JobQueue.SetJsxOptions(mut self, opts: ts.JsxOptions) {
    self.jsx_mode = opts.mode
    self.jsx_factory.Clear()
    for b in opts.factory.AsBytes() {
        self.jsx_factory.Push(b) else { break }
    }
    self.jsx_fragment_factory.Clear()
    for b in opts.fragment_factory.AsBytes() {
        self.jsx_fragment_factory.Push(b) else { break }
    }
    self.jsx_import_source.Clear()
    for b in opts.import_source.AsBytes() {
        self.jsx_import_source.Push(b) else { break }
    }
    self.jsx_ssr_template_lowering = opts.ssr_template_lowering
    self.jsx_ssr_template_defs = opts.ssr_template_defs
}

/// Returns a copy of this agent's JSX options allocated in `a` (disjoint from `self`).
export JobQueue.JsxOptionsIn(&self, a: &Arena): OutOfMemory!ts.JsxOptions from a {
    def := ts.JsxOptions.Default()
    fac := if self.jsx_factory.Len() > 0 {
        s := str.From(self.jsx_factory.Items()) else { def.factory }
        try a.Dup(s)
    } else {
        def.factory
    }
    frag := if self.jsx_fragment_factory.Len() > 0 {
        s := str.From(self.jsx_fragment_factory.Items()) else { def.fragment_factory }
        try a.Dup(s)
    } else {
        def.fragment_factory
    }
    imp := if self.jsx_import_source.Len() > 0 {
        s := str.From(self.jsx_import_source.Items()) else { def.import_source }
        try a.Dup(s)
    } else {
        def.import_source
    }
    return ts.JsxOptions(
        mode: self.jsx_mode,
        factory: fac,
        fragment_factory: frag,
        import_source: imp,
        ssr_template_lowering: self.jsx_ssr_template_lowering,
        ssr_template_defs: self.jsx_ssr_template_defs,
    )
}

/// Attaches the agent's `SvcPipe` (`into self`) and identity (`04 6`, `L6-08`).
export JobQueue.AttachServicePipe(mut self, p: &SvcPipe into self, cluster: u32, slot: u32, sig: u64, name: str) {
    self.svc_pipe = some(p)
    self.self_cluster = cluster
    self.self_slot = slot
    self.self_sig = sig
    self.self_name.Clear()
    for b in name.AsBytes() {
        self.self_name.Push(b) else { return }
    }
}

/// Borrows the attached `SvcPipe`, if any (`L6-08`).
export JobQueue.ServicePipe(&self): ?&SvcPipe from self {
    return self.svc_pipe
}

/// Returns this agent's `(cluster, slot, sig)` identity (`L6-08`).
export JobQueue.SelfId(&self): (cluster: u32, slot: u32, sig: u64) {
    return (cluster: self.self_cluster, slot: self.self_slot, sig: self.self_sig)
}

/// Returns this agent's symbolic `self.name` string (`L6-08`).
export JobQueue.SelfName(&self): str from self {
    return str.From(self.self_name.Items()) else { "" }
}

/// Records the host-native table base index for `octavian:agents` host functions (`L6-08`).
export JobQueue.SetNativeBase(mut self, base: u32) {
    self.native_base = base
}

/// Returns the host-native table base index for `octavian:agents` host functions (`L6-08`).
export JobQueue.NativeBase(&self): u32 {
    return self.native_base
}

/// Reports whether any active scopes, pending calls, pending spawns, or incoming async calls remain (`L6-08`).
export JobQueue.HasPendingAsyncWork(&self): bool {
    if self.active_scopes > 0 {
        return true
    }
    for c in self.pending_calls.Items() {
        if c.active {
            return true
        }
    }
    for s in self.pending_spawns.Items() {
        if s.active {
            return true
        }
    }
    for ic in self.incoming_calls.Items() {
        if ic.active {
            return true
        }
    }
    return false
}

/// Reports whether an active `self.onmessage` handler is installed and `self.close()` was not called (`L6-08`).
export JobQueue.HasActiveOnmessage(&self): bool {
    return self.has_onmessage && !self.self_closed
}

/// Records whether `self.onmessage` is currently a callable handler (`L6-08`).
export JobQueue.SetHasOnmessage(mut self, v: bool) {
    self.has_onmessage = v
}

/// Marks whether `self.close()` has been invoked on this agent (`L6-08`).
export JobQueue.SetSelfClosed(mut self, v: bool) {
    self.self_closed = v
}

/// Reports whether `self.close()` has been invoked on this agent (`L6-08`).
export JobQueue.SelfClosed(&self): bool {
    return self.self_closed
}

/// Looks up a remote-compiled `isolated(f)` local `fn_index` keyed by its public closure cell index (`L6-08`).
export JobQueue.LookupRemoteIsolatedFn(&self, pub_cell_idx: u32): ?u32 {
    v := self.remote_iso_fns.Get(&pub_cell_idx) else { return none }
    return some(*v)
}

/// Caches `pub_cell_idx -> local_fn_idx` after compiling a cross-agent `isolated(f)` target (`L6-08`).
export JobQueue.CacheRemoteIsolatedFn(mut self, pub_cell_idx: u32, local_fn_idx: u32) {
    self.remote_iso_fns.Set(pub_cell_idx, local_fn_idx) else {}
}

/// Allocates and returns the next unique call/spawn identifier (`L6-08`).
export JobQueue.NextCallId(mut self): u64 {
    id := self.next_call_id
    self.next_call_id = id +% 1
    return id
}

/// Records an outgoing pending `agent.call` / `scope.run` entry (`L6-08`).
export JobQueue.AddPendingCall(mut self, c: PendingCallMeta) {
    items := self.pending_calls.ItemsMut()
    for i in 0..items.Len() {
        if !items[i].active {
            items[i] = c
            return
        }
    }
    self.pending_calls.Push(c) else {}
}

/// Removes and returns the active `PendingCallMeta` for `call_id`, if any (`L6-08`).
export JobQueue.TakePendingCall(mut self, call_id: u64): ?PendingCallMeta {
    items := self.pending_calls.ItemsMut()
    for i in 0..items.Len() {
        if items[i].active && items[i].call_id == call_id {
            res := items[i]
            items[i].active = false
            return some(res)
        }
    }
    return none
}

/// Clears all tracked pending outgoing calls (`L6-08`).
export JobQueue.ClearPendingCalls(mut self) {
    self.pending_calls.Clear()
}

/// Records an in-flight `Agent.spawn` request (`L6-08`).
export JobQueue.AddPendingSpawn(mut self, s: PendingSpawnMeta) {
    items := self.pending_spawns.ItemsMut()
    for i in 0..items.Len() {
        if !items[i].active {
            items[i] = s
            return
        }
    }
    self.pending_spawns.Push(s) else {}
}

/// Removes and returns the active `PendingSpawnMeta` for `spawn_id`, if any (`L6-08`).
export JobQueue.TakePendingSpawn(mut self, spawn_id: u64): ?PendingSpawnMeta {
    items := self.pending_spawns.ItemsMut()
    for i in 0..items.Len() {
        if items[i].active && items[i].spawn_id == spawn_id {
            res := items[i]
            items[i].active = false
            return some(res)
        }
    }
    return none
}

/// Clears all tracked pending spawn entries (`L6-08`).
export JobQueue.ClearPendingSpawns(mut self) {
    self.pending_spawns.Clear()
}

/// Tracks an unsettled incoming async `call` handled by this agent (`04 17 step 6`, `L6-08`).
export JobQueue.AddIncomingCall(mut self, c: IncomingCallMeta) {
    items := self.incoming_calls.ItemsMut()
    for i in 0..items.Len() {
        if !items[i].active {
            items[i] = c
            return
        }
    }
    self.incoming_calls.Push(c) else {}
}

/// Marks incoming async `call_id` as settled (`04 17 step 6`, `L6-08`).
export JobQueue.ClearIncomingCall(mut self, call_id: u64) {
    items := self.incoming_calls.ItemsMut()
    for i in 0..items.Len() {
        if items[i].active && items[i].call_id == call_id {
            items[i].active = false
        }
    }
}

/// Borrows the slice of incoming call metadata entries for teardown draining (`04 17 step 6`, `L6-08`).
export JobQueue.ActiveIncomingCalls(&self): []IncomingCallMeta from self {
    return self.incoming_calls.Items()
}

/// Clears all incoming call metadata entries after teardown (`04 17 step 6`, `L6-08`).
export JobQueue.ClearAllIncomingCalls(mut self) {
    self.incoming_calls.Clear()
}

/// Returns the root handle of this agent's `self` object, if created (`L6-08`).
export JobQueue.SelfObjPin(&self): ?u32 {
    return self.self_obj_pin
}

/// Records the root handle of this agent's `self` object (`L6-08`).
export JobQueue.SetSelfObjPin(mut self, p: u32) {
    self.self_obj_pin = some(p)
}

/// Returns the root handle of `self.onmessage`, if set (`L6-08`).
export JobQueue.OnmessagePin(&self): ?u32 {
    return self.onmessage_pin
}

/// Updates or clears the root handle of `self.onmessage` (`L6-08`).
export JobQueue.SetOnmessagePin(mut self, p: ?u32) {
    self.onmessage_pin = p
}

/// Allocates and returns the next unique `scope(...)` identifier (`L6-08`).
export JobQueue.NextScopeId(mut self): u64 {
    id := self.next_scope_id
    self.next_scope_id = id +% 1
    return id
}

/// Registers an active `ScopeEntry` (`L6-08`).
export JobQueue.AddScope(mut self, s: ScopeEntry) {
    items := self.scopes.ItemsMut()
    for i in 0..items.Len() {
        if !items[i].active {
            items[i] = s
            return
        }
    }
    self.scopes.Push(s) else {}
}

/// Returns the backing array index of active `scope_id`, if present (`L6-08`).
export JobQueue.ScopeAtMut(mut self, scope_id: u64): ?int {
    items := self.scopes.Items()
    for i in 0..items.Len() {
        if items[i].active && items[i].scope_id == scope_id {
            return some(i)
        }
    }
    return none
}

/// Returns a value copy of the active `ScopeEntry` for `scope_id` (`L6-08`).
export JobQueue.GetScope(&self, scope_id: u64): ?ScopeEntry {
    items := self.scopes.Items()
    for i in 0..items.Len() {
        if items[i].active && items[i].scope_id == scope_id {
            return some(items[i])
        }
    }
    return none
}

/// Overwrites the active `ScopeEntry` for `scope_id` (`L6-08`).
export JobQueue.UpdateScope(mut self, scope_id: u64, updated: ScopeEntry) {
    items := self.scopes.ItemsMut()
    for i in 0..items.Len() {
        if items[i].active && items[i].scope_id == scope_id {
            items[i] = updated
            return
        }
    }
}

/// Increments the active scope counter keeping the event loop alive (`L6-08`).
export JobQueue.IncActiveScopes(mut self) {
    self.active_scopes = self.active_scopes +% 1
}

/// Decrements the active scope counter when a scope settles (`L6-08`).
export JobQueue.DecActiveScopes(mut self) {
    if self.active_scopes > 0 {
        self.active_scopes = self.active_scopes -% 1
    }
}

/// Reports whether this agent's `[[CanBlock]]` flag is true (`04 11`, `06 2`, `L6-08`).
export JobQueue.CanBlock(&self): bool {
    return self.can_block
}

/// Sets this agent's `[[CanBlock]]` flag (`L6-08`).
export JobQueue.SetCanBlock(mut self, v: bool) {
    self.can_block = v
}

/// Reports whether the synthetic `"octavian:agents"` module is enabled on this agent's cluster (`L6-08`).
export JobQueue.AgentsModule(&self): bool {
    return self.agents_module
}

/// Enables or disables the synthetic `"octavian:agents"` module on this agent's cluster (`L6-08`).
export JobQueue.SetAgentsModule(mut self, v: bool) {
    self.agents_module = v
}

/// Reports whether `experimental_structs` is enabled on this agent's cluster (`L6-08`).
export JobQueue.ExperimentalStructs(&self): bool {
    return self.experimental_structs
}

/// Enables or disables `experimental_structs` on this agent's cluster (`L6-08`).
export JobQueue.SetExperimentalStructs(mut self, v: bool) {
    self.experimental_structs = v
}

/// Returns the host-configured proposal flags bitmask on this agent's cluster (`L6-08`).
export JobQueue.Proposals(&self): u32 {
    return self.proposals
}

/// Sets the host-configured proposal flags bitmask on this agent's cluster (`L6-08`).
export JobQueue.SetProposals(mut self, p: u32) {
    self.proposals = p
}

/// Sets the builder hook invoked when `"octavian:agents"` is resolved synthetically (`L6-08`).
export JobQueue.SetOctAgentsBuilder(mut self, f: ?BuildOctAgentsModuleFn) {
    self.oct_agents_build_fn = f
}

/// Debug counters for `isolated(f)` identity cache (`A11`, `L6-08`).
export JobQueue.IsolatedCacheHits(&self): u64 {
    return self.isolated_cache_hits
}

/// Debug counter: cache misses in `isolated(f)` (`A11`, `L6-08`).
export JobQueue.IsolatedCacheMisses(&self): u64 {
    return self.isolated_cache_misses
}

/// Increments the `A11` isolated cache hit counter.
export RecordIsolatedCacheHit(env: mut Env) {
    env.jobs.isolated_cache_hits = env.jobs.isolated_cache_hits +% 1
}

/// Debug counter: string payload bytes copied during `post` (`SZ8`, `L6-08`).
export JobQueue.PostStringBytesCopied(&self): u64 {
    return self.post_string_bytes_copied
}

/// Debug counter: public heap refs emitted during `post` (`SZ8`, `L6-08`).
export JobQueue.PostPublicRefCount(&self): u64 {
    return self.post_public_ref_count
}

/// Accumulates `post` serialization counters for `SZ8` verification (`L6-08`).
export JobQueue.AddPostSerializeStats(mut self, copied_string_bytes: u64, pub_refs: u64) {
    self.post_string_bytes_copied = self.post_string_bytes_copied +% copied_string_bytes
    self.post_public_ref_count = self.post_public_ref_count +% pub_refs
}

ImportCellKey(module_id: u32, export_index: u32): u64 {
    return (u64(module_id) << 32) | u64(export_index)
}

/// Records the agent's primary realm intrinsics on `env.jobs` so secondary realms resolve public shapes in the
/// primary realm (`04-agents.md` 3, `A47`).
export AttachPrimaryRealm(env: mut Env) {
    env.jobs.primary_realm_id = env.realm.Id()
    env.jobs.primary_intrinsics.Clear()
    var i: u32 = 0
    for i < realm.IntrinsicCount {
        id := realm.IntrinsicFromIndex(i) else { break }
        v := env.realm.GetIntrinsic(id)
        young := halo.NamesNursery(&*env.s.bt, v)
        env.jobs.primary_intrinsics.Push(v) else { return }
        if young {
            env.trusted_rem.Add(RangePrimaryIntrinsics, i)
        }
        i = i +% 1
    }
}

/// Installs or updates an initialized binding `(module_id, export_index)` in this agent's private import-cell table (`04 4`, `A10`).
export LinkImportCell(env: mut Env, module_id: u32, export_index: u32, name_atom: u32, val: word.Value): bool {
    t := ReserveTopWith(env, &[val]) else {
        return false
    }
    defer Release(env, t)
    v := t.Load(&*env.vs, 0)
    young := halo.NamesNursery(&*env.s.bt, v)
    k := ImportCellKey(module_id, export_index)
    if pos := env.jobs.import_cell_index.Get(&k) {
        idx := int(*pos)
        if idx >= 0 && idx < env.jobs.import_cells.Len() {
            env.jobs.import_cells.ItemsMut()[idx] = ImportCellSlot(
                module_id: module_id,
                export_index: export_index,
                name_atom: name_atom,
                value: v,
                initialized: true,
            )
            if young {
                env.trusted_rem.Add(RangeImportCells, *pos)
            }
            return true
        }
    }
    idx := Trunc[u32](env.jobs.import_cells.Len())
    env.jobs.import_cells.Push(ImportCellSlot(
        module_id: module_id,
        export_index: export_index,
        name_atom: name_atom,
        value: v,
        initialized: true,
    )) else {
        return false
    }
    env.jobs.import_cell_index.Set(k, idx) else {
        return false
    }
    if young {
        env.trusted_rem.Add(RangeImportCells, idx)
    }
    return true
}

/// Registers an uninitialized (TDZ) slot `(module_id, export_index)` in this agent's private import-cell table (`04 4`).
export InitImportCellTdz(env: mut Env, module_id: u32, export_index: u32, name_atom: u32): bool {
    k := ImportCellKey(module_id, export_index)
    if pos := env.jobs.import_cell_index.Get(&k) {
        idx := int(*pos)
        if idx >= 0 && idx < env.jobs.import_cells.Len() {
            env.jobs.import_cells.ItemsMut()[idx] = ImportCellSlot(
                module_id: module_id,
                export_index: export_index,
                name_atom: name_atom,
                value: word.Undefined,
                initialized: false,
            )
            return true
        }
    }
    idx := Trunc[u32](env.jobs.import_cells.Len())
    env.jobs.import_cells.Push(ImportCellSlot(
        module_id: module_id,
        export_index: export_index,
        name_atom: name_atom,
        value: word.Undefined,
        initialized: false,
    )) else {
        return false
    }
    env.jobs.import_cell_index.Set(k, idx) else {
        return false
    }
    return true
}

/// Reads `(module_id, export_index)` from this agent's private import-cell table (`04 4`, `A10`).
/// Throws a `ReferenceError` naming the module and binding if the module has not been evaluated/linked or is in TDZ.
export LoadImportCell(env: mut Env, module_id: u32, export_index: u32, fallback_atom: u32): word.Value {
    k := ImportCellKey(module_id, export_index)
    var err_atom := fallback_atom
    if pos := env.jobs.import_cell_index.Get(&k) {
        idx := int(*pos)
        if idx >= 0 && idx < env.jobs.import_cells.Len() {
            slot := env.jobs.import_cells.Items()[idx]
            if slot.name_atom != 0 && slot.name_atom != NoAtom {
                err_atom = slot.name_atom
            }
            if slot.initialized && !closure.IsTdz(slot.value) {
                return slot.value
            }
        }
    }
    if err_atom != 0 && err_atom != NoAtom {
        return ThrowNamed(env, ErrorKind.ReferenceError, err_atom, " is not initialized in imported module")
    }
    return ThrowIn(env, ErrorKind.ReferenceError, "Cannot access uninitialized module import")
}

/// Enqueues `job` after every job already queued; `EnqueueJob` (safepoint.mk) is the engine's route, which also tells
/// the collector.
JobQueue.Push(mut self, job: word.Value, meta: JobMeta): OutOfMemory!void {
    // RangeJobs uses a u32 position for every word of a job.
    if self.jobs.Len() >= MaxQueueEntries { fail OutOfMemory }
    try self.jobs.Push(job)
    self.job_meta.Push(meta) else {
        // Keep parallel AsyncContext list in lockstep with `jobs` on OOM.
        _ = self.jobs.Pop()
        fail OutOfMemory
    }
}

/// The number of jobs not yet run.
export JobQueue.Len(&self): int {
    return self.jobs.Len() - self.head
}

/// Pops one microtask for a debug turn. FinishJobTurn releases its root after the call.
export PopNextJob(env: mut Env): ?word.Value {
    if env.jobs.head >= env.jobs.jobs.Len() {
        CompactJobs(env)
        return none
    }
    at := env.jobs.head
    kind := env.jobs.job_meta.Items()[at].kind
    if kind == JobKind.Settled || kind == JobKind.AwaitValue {
        v := if kind == JobKind.Settled { MaterializeReaction(env, at) } else { MaterializeAwait(env, at) }
        if word.IsSentinel(v) { return none }
    }
    job := env.jobs.jobs.Items()[at]
    env.jobs.head += 1
    return some(job)
}

/// Cleans up per-job `KeptObjects` and `FinalizationRegistry` cleanups at a microtask boundary (`WK5`, `WK6`).
export FinishJobTurn(env: mut Env) {
    RetireJob(env, env.jobs.head - 1)
    ClearKeptObjects(env)
    DrainPendingCleanups(env)
}

/// Returns true iff `job` is a `FinalizationRegistry` cleanup job (`WK6`).
export IsFinalizationJob(env: &Env, job: word.Value): bool {
    return IsFinalizationRegistryJob(env, job)
}

/// Runs the `FinalizationRegistry` cleanup hook on `job`, if installed.
export RunFinalizationJob(env: mut Env, job: word.Value): word.Value {
    if f := env.jobs.cleanup_fr {
        return f(env, job)
    }
    return word.Undefined
}

// ECMA-262 9.11 AddToKeptObjects (sec-addtokeptobjects)
/// WK5: records `target` in the agent's `KeptObjects` root list for the duration of the current job.
export AddToKeptObjects(env: mut Env, target: word.Value) {
    if !word.IsReference(target) {
        return
    }
    items := env.jobs.kept_objects.Items()
    n := items.Len()
    start := if n > 64 { n - 8 } else { 0 }
    for i in start..n {
        if items[i] == target {
            return
        }
    }
    young := halo.NamesNursery(&*env.s.bt, target)
    env.jobs.kept_objects.Push(target) else {
        return
    }
    if young {
        env.trusted_rem.Add(RangeKeptObjects, if n > Cast[int](halo.RootIndexMask) { halo.RootIndexMask +% 1 } else { Trunc[u32](n) })
    }
}

// ECMA-262 9.10 ClearKeptObjects (sec-clear-kept-objects)
/// WK5: clears the agent's `KeptObjects` root list at the end of a job / turn.
export ClearKeptObjects(env: mut Env) {
    env.jobs.kept_objects.Clear()
}

IsFinalizationRegistryJob(env: &Env, v: word.Value): bool {
    if !word.IsObject(v) {
        return false
    }
    sid := env.s.bt.CellLoadShapeId(env.s.c, word.RefIndex(v), cage.CellHeaderBytes)
    if sid < trusted.FirstDynamicShapeId {
        return false
    }
    return env.ss.Table().Ref(sid).Header().instance_type == cell.InstanceFinalizationRegistry
}

/// Runs the agent's queued jobs in order until the queue is empty, jobs a job enqueues running after it (04 12.3). A
/// job that ends abruptly stops the drain: its exception stays pending, the jobs after it stay queued, and the drain
/// fails with phase runtime (or as terminated). The list's storage is reused once the queue empties. Each job stays
/// in the list, a root, while it runs. Clears `KeptObjects` at job boundaries (WK5) and drains pending
/// FinalizationRegistry cleanups (WK6).
export DrainJobs(env: mut Env): ScriptError!void {
    if !env.jobs.draining_host {
        if hel := env.host_event_loop {
            if f := hel.drain_microtasks {
                env.jobs.draining_host = true
                handled := f(hel.host, hel.ctx, env)
                env.jobs.draining_host = false
                if handled {
                    if TermPending(&*env) {
                        fail ScriptTerminated
                    }
                    if !word.IsUndefined(env.s.agent_cx.pending) {
                        fail ScriptThrow(phase: Phase.Runtime)
                    }
                    return
                }
            }
        }
    }
    ClearKeptObjects(env)
    DrainPendingCleanups(env)
    // A nested drain owns an independent cache. A throw or termination
    // releases this drain's copies along with the successful completion.
    area := if env.jobs.head < env.jobs.jobs.Len() && env.ray.IsSome() && CanQueueAwait(&*env) {
        TryFrameArea(env.scratch)
    } else { none }
    defer {
        if owned := area { owned.Free() }
    }
    var cache: ?RayFrameCache = none
    var none_args: [0]word.Value = []
    for env.jobs.head < env.jobs.jobs.Len() {
        if TermPending(&*env) { fail ScriptTerminated }
        idx := env.jobs.head
        meta := env.jobs.job_meta.Items()[idx]
        tok := meta.token
        env.jobs.head += 1
        outer := env.jobs.executing
        env.jobs.executing = true
        var entered_ctx := false
        var prior_ctx: u64 = 0
        if tok != 0 {
            if hel := env.host_event_loop {
                prior_ctx = hel.EnterAsyncContext(tok)
                entered_ctx = true
            }
        }
        var res := word.Undefined
        job := env.jobs.jobs.Items()[idx]
        // Only internal promise operations can tag an entry. User callbacks
        // still enter through CallFunction. Multi-realm jobs need the native
        // wrapper to select the owning realm, as do debugger call frames.
        if meta.kind == JobKind.AwaitValue {
            if cache.IsNone() {
                if a := &area { cache = some(RayFrameCache.New(a, true)) }
            }
            res = DispatchAwait(env, idx, mut cache)
            if HeapLost(&*env) { res = word.Term }
        } else if meta.kind == JobKind.Settled {
            res = DispatchSettled(env, idx)
            if HeapLost(&*env) { res = word.Term }
        } else if meta.kind == JobKind.Reaction && env.realm.SecondaryRealmCount() == 0 && !env.pk.Has(InterruptStepBit) {
            res = DispatchReaction(env, idx)
            if HeapLost(&*env) { res = word.Term }
        } else if IsFinalizationRegistryJob(&*env, job) {
            if f := env.jobs.cleanup_fr {
                res = f(env, job)
            }
        } else {
            res = CallFunction(env, job, word.Undefined, &none_args)
        }
        if entered_ctx {
            if hel := env.host_event_loop {
                hel.LeaveAsyncContext(prior_ctx)
            }
        }
        env.jobs.executing = outer
        threw := res == word.Exc
        terminated := res == word.Term || TermPending(&*env)
        RetireJob(env, idx)
        ClearKeptObjects(env)
        // Short native and compiled handlers need never enter Ray or hit
        // a loop poll. Service pressure here, with the completed job gone
        // and every outer and queued job still rooted at its current index.
        if !threw && !terminated {
            SafepointIfDue(env)
        }
        DrainPendingCleanups(env)
        if terminated || HeapLost(&*env) {
            fail ScriptTerminated
        }
        if threw {
            fail ScriptThrow(phase: Phase.Runtime)
        }
    }
    CompactJobs(env)
}
