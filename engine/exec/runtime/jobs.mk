import ic
import oct_heap.cage
import oct_heap.halo
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.realm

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
    jobs: List[word.Value]
    job_async_ctxs: List[u64]
    head: int
    draining_host: bool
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
    host_load_module_fn: ?HostLoadImportedModuleFn
    host_load_module_ctx: u64
    host_load_module_calls: u64
    isolated_cache_hits: u64
    isolated_cache_misses: u64
    post_string_bytes_copied: u64
    post_public_ref_count: u64
    source_bytes: List[u8]
    script_spans: List[ScriptSpan]
    fn_bodies: Map[u32, FnBodyEntry]
    remote_iso_fns: Map[u32, u32]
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
    /// Agent-local persistent `JSON.parse` key-atom and shape-template cache (`W2D`).
    export json_parse_cache: JsonParseCache
    /// Agent-local persistent `JSON.stringify` clean-shape and output-size EMA cache (`W2D`).
    export json_stringify_cache: JsonStringifyCache
    /// Installed CS41 WebAssembly backend hooks (`W1D`, `L-677`); `none` when no Wasm backend is attached.
    export wasm_hooks: ?WasmHooks
    mod_link_runtime_throw: bool
}

/// An empty queue whose lists live in `a`.
export JobQueue.New(a: &Arena): JobQueue from a {
    return JobQueue(
        jobs: List[word.Value].New(a),
        job_async_ctxs: List[u64].New(a),
        head: 0,
        draining_host: false,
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
        host_load_module_fn: none,
        host_load_module_ctx: 0,
        host_load_module_calls: 0,
        isolated_cache_hits: 0,
        isolated_cache_misses: 0,
        post_string_bytes_copied: 0,
        post_public_ref_count: 0,
        source_bytes: List[u8].New(a),
        script_spans: List[ScriptSpan].New(a),
        fn_bodies: Map[u32, FnBodyEntry].New(a),
        remote_iso_fns: Map[u32, u32].New(a),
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
        json_parse_cache: JsonParseCache.New(a),
        json_stringify_cache: JsonStringifyCache.New(a),
        wasm_hooks: none,
        mod_link_runtime_throw: false,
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

/// Records script source bytes and maps each compiled function index to `(span_idx, body_id)` (`A10`, `L6-08`).
export JobQueue.RecordScriptSources(mut self, text: str, fns: []u32, bodies: []u32) {
    if fns.Len() != bodies.Len() || fns.Len() == 0 {
        return
    }
    start := self.source_bytes.Len()
    tb := text.AsBytes()
    for b in tb {
        self.source_bytes.Push(b) else { return }
    }
    span_idx := self.script_spans.Len()
    self.script_spans.Push(ScriptSpan(start: start, len: tb.Len())) else { return }
    for i in 0..fns.Len() {
        self.fn_bodies.Set(fns[i], FnBodyEntry(span_idx: span_idx, body_id: bodies[i])) else {}
    }
}

/// Looks up the script source slice and `body_id` for `fn_index`, if compiled via `ScriptEvaluation` (`A10`, `L6-08`).
export JobQueue.LookupFnBody(&self, fn_index: u32): ?(source: str, body_id: u32) from self {
    entry := self.fn_bodies.Get(&fn_index) else { return none }
    spans := self.script_spans.Items()
    if entry.span_idx < 0 || entry.span_idx >= spans.Len() {
        return none
    }
    sp := spans[entry.span_idx]
    all := self.source_bytes.Items()
    if sp.start < 0 || sp.start + sp.len > all.Len() {
        return none
    }
    s := str.From(all[sp.start..(sp.start + sp.len)]) else { return none }
    return some((source: s, body_id: entry.body_id))
}

/// Returns the `(span_idx, body_id)` entry for `fn_index` if registered (`L6-08`).
export JobQueue.FnBodyEntryOf(&self, fn_index: u32): ?FnBodyEntry {
    v := self.fn_bodies.Get(&fn_index) else { return none }
    return some(*v)
}

/// Registers an `(span_idx, body_id)` entry for `fn_index` (e.g. an isolated recompile, `L6-08`).
export JobQueue.RecordFnBodyEntry(mut self, fn_index: u32, entry: FnBodyEntry) {
    self.fn_bodies.Set(fn_index, entry) else {}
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

/// Sets the host `HostLoadImportedModule` hook and context word (`06 6.1`, `L6-08`).
export JobQueue.SetHostLoadImportedModule(mut self, ctx: u64, f: ?HostLoadImportedModuleFn) {
    self.host_load_module_ctx = ctx
    self.host_load_module_fn = f
}

/// Debug counter: how many times `HostLoadImportedModule` was invoked on this agent (`L6-08`).
export JobQueue.HostLoadModuleCalls(&self): u64 {
    return self.host_load_module_calls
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

// Advances a slot generation counter, skipping 0 so every valid generation tag is non-zero (`[B-9]`).
BumpPinGen(g: u32): u32 {
    next := g +% 1
    return if next == 0 { u32(1) } else { next }
}

/// Pins a JS value in `JobQueue.pinned_roots` (strong GC root) and returns its slot index (`L6-08`).
export PinJobRoot(env: mut Env, val: word.Value): ?u32 {
    t := ReserveTopWith(env, [val][..]) else {
        return none
    }
    defer Release(env, t)
    v := t.Load(&*env.vs, 0)
    young := halo.NamesNursery(&*env.s.bt, v)
    for {
        free_idx := env.jobs.pinned_free.Pop() else { break }
        at := Cast[int](free_idx)
        if at >= 0 && at < env.jobs.pinned_roots.Len() && at < env.jobs.pinned_active.Len() && at < env.jobs.pinned_gens.Len() && !env.jobs.pinned_active.Items()[at] {
            env.jobs.pinned_roots.ItemsMut()[at] = v
            env.jobs.pinned_active.ItemsMut()[at] = true
            if env.jobs.pinned_gens.Items()[at] == 0 {
                env.jobs.pinned_gens.ItemsMut()[at] = 1
            }
            if young {
                rem_i := if free_idx > halo.RootIndexMask { halo.RootIndexMask +% 1 } else { free_idx }
                env.trusted_rem.Add(RangeAgentPinned, rem_i)
            }
            return some(free_idx)
        }
    }
    idx := Trunc[u32](env.jobs.pinned_roots.Len())
    env.jobs.pinned_roots.Push(v) else {
        return none
    }
    env.jobs.pinned_active.Push(true) else {
        _ = env.jobs.pinned_roots.Pop()
        return none
    }
    env.jobs.pinned_gens.Push(1) else {
        _ = env.jobs.pinned_active.Pop()
        _ = env.jobs.pinned_roots.Pop()
        return none
    }
    if young {
        rem_i := if idx > halo.RootIndexMask { halo.RootIndexMask +% 1 } else { idx }
        env.trusted_rem.Add(RangeAgentPinned, rem_i)
    }
    return some(idx)
}

/// Reads a strongly-pinned value from `JobQueue.pinned_roots` (`L6-08`).
export GetPinnedJobRoot(env: &Env, idx: u32): word.Value {
    items := env.jobs.pinned_roots.Items()
    at := Cast[int](idx)
    return if at < items.Len() { items[at] } else { word.Undefined }
}

/// Rewrites (or clears to `undefined`) a strongly-pinned value in `JobQueue.pinned_roots` (`L6-08`).
export SetPinnedJobRoot(env: mut Env, idx: u32, val: word.Value) {
    t := ReserveTopWith(env, [val][..]) else { return }
    defer Release(env, t)
    v := t.Load(&*env.vs, 0)
    at := Cast[int](idx)
    if at < env.jobs.pinned_roots.Len() {
        items := env.jobs.pinned_roots.ItemsMut()
        items[at] = v
        if at < env.jobs.pinned_active.Len() {
            env.jobs.pinned_active.ItemsMut()[at] = true
        }
        if halo.NamesNursery(&*env.s.bt, v) {
            rem_i := if idx > halo.RootIndexMask { halo.RootIndexMask +% 1 } else { idx }
            env.trusted_rem.Add(RangeAgentPinned, rem_i)
        }
    }
}

/// Clears a strongly-pinned root slot to `undefined`, advances its generation, and recycles its index (`L6-08`, `[B-9]`).
export UnpinJobRoot(env: mut Env, idx: u32) {
    at := Cast[int](idx)
    if at >= 0 && at < env.jobs.pinned_roots.Len() {
        env.jobs.pinned_roots.ItemsMut()[at] = word.Undefined
        if at < env.jobs.pinned_active.Len() && env.jobs.pinned_active.Items()[at] {
            env.jobs.pinned_active.ItemsMut()[at] = false
            if at < env.jobs.pinned_gens.Len() {
                env.jobs.pinned_gens.ItemsMut()[at] = BumpPinGen(env.jobs.pinned_gens.Items()[at])
            }
            env.jobs.pinned_free.Push(idx) else {}
        }
    }
}

/// Pins `val` in `JobQueue.pinned_roots` and returns a generation-tagged `u64` handle `(gen << 32) | idx` (`[B-9]`).
/// Recycled slots advance their generation so stale/double-released handles across Mk or C-ABI FFI cannot corrupt live pins.
export PinJobRootGen(env: mut Env, val: word.Value): ?u64 {
    idx := PinJobRoot(env, val) else {
        return none
    }
    at := Cast[int](idx)
    slot_gen := if at < env.jobs.pinned_gens.Len() { env.jobs.pinned_gens.Items()[at] } else { u32(1) }
    return some((u64(slot_gen) << 32) | u64(idx))
}

/// Reads a generation-tagged pinned root handle `(gen << 32) | idx`, returning `undefined` on stale/invalid handle (`[B-9]`).
export GetPinnedJobRootGen(env: &Env, handle: u64): word.Value {
    slot_gen := Trunc[u32](handle >> 32)
    idx := Trunc[u32](handle)
    at := Cast[int](idx)
    if slot_gen == 0 || at < 0 || at >= env.jobs.pinned_roots.Len() || at >= env.jobs.pinned_active.Len() || at >= env.jobs.pinned_gens.Len() {
        return word.Undefined
    }
    if !env.jobs.pinned_active.Items()[at] || env.jobs.pinned_gens.Items()[at] != slot_gen {
        return word.Undefined
    }
    return env.jobs.pinned_roots.Items()[at]
}

/// Updates a generation-tagged pinned root handle `(gen << 32) | idx`; returns `false` without mutating on stale handle (`[B-9]`).
export SetPinnedJobRootGen(env: mut Env, handle: u64, val: word.Value): bool {
    t := ReserveTopWith(env, [val][..]) else { return false }
    defer Release(env, t)
    slot_gen := Trunc[u32](handle >> 32)
    idx := Trunc[u32](handle)
    at := Cast[int](idx)
    if slot_gen == 0 || at < 0 || at >= env.jobs.pinned_roots.Len() || at >= env.jobs.pinned_active.Len() || at >= env.jobs.pinned_gens.Len() {
        return false
    }
    if !env.jobs.pinned_active.Items()[at] || env.jobs.pinned_gens.Items()[at] != slot_gen {
        return false
    }
    v := t.Load(&*env.vs, 0)
    env.jobs.pinned_roots.ItemsMut()[at] = v
    if halo.NamesNursery(&*env.s.bt, v) {
        rem_i := if idx > halo.RootIndexMask { halo.RootIndexMask +% 1 } else { idx }
        env.trusted_rem.Add(RangeAgentPinned, rem_i)
    }
    return true
}

/// Unpins a generation-tagged pinned root handle `(gen << 32) | idx`, bumping its slot generation; stale/double unpin is a safe no-op (`[B-9]`).
export UnpinJobRootGen(env: mut Env, handle: u64): bool {
    slot_gen := Trunc[u32](handle >> 32)
    idx := Trunc[u32](handle)
    at := Cast[int](idx)
    if slot_gen == 0 || at < 0 || at >= env.jobs.pinned_roots.Len() || at >= env.jobs.pinned_active.Len() || at >= env.jobs.pinned_gens.Len() {
        return false
    }
    if !env.jobs.pinned_active.Items()[at] || env.jobs.pinned_gens.Items()[at] != slot_gen {
        return false
    }
    env.jobs.pinned_roots.ItemsMut()[at] = word.Undefined
    env.jobs.pinned_active.ItemsMut()[at] = false
    env.jobs.pinned_gens.ItemsMut()[at] = BumpPinGen(slot_gen)
    env.jobs.pinned_free.Push(idx) else {}
    return true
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
    t := ReserveTopWith(env, [val][..]) else {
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

/// Looks up a cached isolated function for `orig` in this agent's identity cache (`04 4`, `A11`).
export LookupIsolatedCache(env: &Env, orig: word.Value): ?word.Value {
    ks := env.jobs.isolated_cache_keys.Items()
    vs := env.jobs.isolated_cache_vals.Items()
    for i in 0..ks.Len() {
        if ks[i] == orig {
            return some(vs[i])
        }
    }
    return none
}

/// Records `orig -> iso` in this agent's identity cache (`04 4`, `A11`).
export StoreIsolatedCache(env: mut Env, orig: word.Value, iso: word.Value) {
    env.jobs.isolated_cache_misses = env.jobs.isolated_cache_misses +% 1
    t := ReserveTopWith(env, [orig, iso][..]) else { return }
    defer Release(env, t)
    idx := Trunc[u32](env.jobs.isolated_cache_keys.Len())
    env.jobs.isolated_cache_keys.Push(t.Load(&*env.vs, 0)) else { return }
    env.jobs.isolated_cache_vals.Push(t.Load(&*env.vs, 1)) else { return }
    if halo.NamesNursery(&*env.s.bt, t.Load(&*env.vs, 0)) {
        env.trusted_rem.Add(RangeIsolatedCacheKeys, idx)
    }
}

/// Enqueues `job` after every job already queued; `EnqueueJob` (safepoint.mk) is the engine's route, which also tells
/// the collector.
JobQueue.Push(mut self, job: word.Value): OutOfMemory!void {
    try self.jobs.Push(job)
    self.job_async_ctxs.Push(0) else {
        // Keep parallel AsyncContext list in lockstep with `jobs` on OOM.
        _ = self.jobs.Pop()
        fail OutOfMemory
    }
}

/// The number of jobs not yet run.
export JobQueue.Len(&self): int {
    return self.jobs.Len() - self.head
}

/// Pops the next queued microtask job (retaining queue storage until empty) for debug job draining (`L8-15`).
export PopNextJob(env: mut Env): ?word.Value {
    if env.jobs.head >= env.jobs.jobs.Len() {
        env.jobs.jobs.Clear()
        env.jobs.job_async_ctxs.Clear()
        env.jobs.head = 0
        return none
    }
    job := env.jobs.jobs.Items()[env.jobs.head]
    env.jobs.head += 1
    return some(job)
}

/// Cleans up per-job `KeptObjects` and `FinalizationRegistry` cleanups at a microtask boundary (`WK5`, `WK6`).
export FinishJobTurn(env: mut Env) {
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
    return env.ss.GetShape(sid).instance_type == cell.InstanceFinalizationRegistry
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
    var none_args: [0]word.Value = []
    for env.jobs.head < env.jobs.jobs.Len() {
        idx := env.jobs.head
        job := env.jobs.jobs.Items()[idx]
        tok := if idx < env.jobs.job_async_ctxs.Len() { env.jobs.job_async_ctxs.Items()[idx] } else { u64(0) }
        env.jobs.head += 1
        var entered_ctx := false
        var prior_ctx: u64 = 0
        if tok != 0 {
            if hel := env.host_event_loop {
                prior_ctx = hel.EnterAsyncContext(tok)
                entered_ctx = true
            }
        }
        var res := word.Undefined
        if IsFinalizationRegistryJob(&*env, job) {
            if f := env.jobs.cleanup_fr {
                res = f(env, job)
            }
        } else {
            res = CallFunction(env, job, word.Undefined, none_args[..])
        }
        if entered_ctx {
            if hel := env.host_event_loop {
                hel.LeaveAsyncContext(prior_ctx)
            }
        }
        ClearKeptObjects(env)
        DrainPendingCleanups(env)
        if res == word.Exc {
            fail ScriptThrow(phase: Phase.Runtime)
        }
        if res == word.Term {
            fail ScriptTerminated
        }
    }
    env.jobs.jobs.Clear()
    env.jobs.job_async_ctxs.Clear()
    env.jobs.head = 0
}
