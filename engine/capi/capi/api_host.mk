// Why: Exposes the C11 ABI `export extern` entry points for native classes, browser realms, `WindowProxy`, HTML script contexts, structured serialization, snapshot images, inspector, debugger, profiler, and trace events.
// What: `oct_cluster_register_class`, `oct_class_register_batch`, `oct_native_*`, `oct_alloc_old`, `oct_member_*`, `oct_visit`, `oct_realm_*`, `oct_window_proxy_*`, `oct_*_hooks`, `oct_*_realm`, `oct_*_script_context`, `oct_serialize`/`oct_deserialize`, `oct_image_*`, `oct_inspector_*`, `oct_debugger_*`, `oct_profiler_*`, `oct_heap_snapshot`, `oct_alloc_tracking`, and `oct_trace_events`.
// How: Thin zero-`unsafe` wrappers forwarding to `Bridge*` implementations with `/// c-sig:` metadata for header generation.

/// Registers a native class descriptor on `cluster`, writing its 1-based `oct_class_id` to `out_id`.
/// c-sig: oct_status (oct_cluster *cluster, const oct_class_descriptor *desc, oct_class_id *out_id)
export extern oct_cluster_register_class(cluster: *u8, desc: *u8, out_id: *u8): i32 { return BridgeClusterRegisterClass(cluster, desc, out_id) }

/// Registers a batch of `count` native class descriptors inside `agent`, writing ids into `out_ids[0..count]`.
/// c-sig: oct_status (oct_agent *agent, const oct_class_descriptor *descs, size_t count, oct_class_id *out_ids)
export extern oct_class_register_batch(agent: *u8, descs: *u8, count: uint, out_ids: *u8): i32 { return BridgeClassRegisterBatch(agent, descs, count, out_ids) }

/// Allocates a new nursery instance of native class `class_id` in `realm` (`NULL` for current).
/// c-sig: oct_status (oct_agent *agent, oct_realm *realm, oct_class_id class_id, oct_value *out)
export extern oct_native_new(agent: *u8, realm: *u8, class_id: u32, out_val: *u8): i32 { return BridgeNativeNew(agent, realm, class_id, out_val) }

/// Pre-tenures a new instance of native class `class_id` directly into private old space.
/// c-sig: oct_status (oct_agent *agent, oct_realm *realm, oct_class_id class_id, oct_value *out)
export extern oct_alloc_old(agent: *u8, realm: *u8, class_id: u32, out_val: *u8): i32 { return BridgeAllocOld(agent, realm, class_id, out_val) }

/// Brand-checks `val` against `class_id` and returns its host external-data pointer in `out_ptr`.
/// c-sig: oct_status (oct_agent *agent, oct_value val, oct_class_id class_id, void **out_ptr)
export extern oct_native_external(agent: *u8, val: u64, class_id: u32, out_ptr: *u8): i32 { return BridgeNativeExternal(agent, val, class_id, out_ptr) }

/// Reads internal JS slot `slot` from native class instance `obj`.
/// c-sig: oct_status (oct_agent *agent, oct_value obj, uint32_t slot, oct_value *out)
export extern oct_native_get_slot(agent: *u8, obj: u64, slot: u32, out_val: *u8): i32 { return BridgeNativeGetSlot(agent, obj, slot, out_val) }

/// Writes internal JS slot `slot` on native class instance `obj` through Halo write barrier.
/// c-sig: oct_status (oct_agent *agent, oct_value obj, uint32_t slot, oct_value val)
export extern oct_native_set_slot(agent: *u8, obj: u64, slot: u32, val: u64): i32 { return BridgeNativeSetSlot(agent, obj, slot, val) }

/// Reads a GC-traced `oct_member` field inside native instance `instance`'s external data.
/// c-sig: oct_status (oct_agent *agent, oct_value instance, const oct_member *m, oct_value *out)
export extern oct_member_get(agent: *u8, instance: u64, m: *u8, out_val: *u8): i32 { return BridgeMemberGet(agent, instance, m, out_val) }

/// Stores `val` into a GC-traced `oct_member` field inside `instance`'s external data with write barrier.
/// c-sig: oct_status (oct_agent *agent, oct_value instance, oct_member *m, oct_value val)
export extern oct_member_set(agent: *u8, instance: u64, m: *u8, val: u64): i32 { return BridgeMemberSet(agent, instance, m, val) }

/// Reports `oct_member *m` to the collector during an active `oct_trace_fn` callback (rejects calls outside GC).
/// c-sig: oct_status (oct_visitor *visitor, oct_member *m)
export extern oct_visit(visitor: *u8, m: *u8): i32 { return BridgeVisit(visitor, m) }

/// Creates a new secondary ECMAScript realm inside `agent` with full intrinsics.
/// c-sig: oct_status (oct_agent *agent, const oct_realm_options *options, oct_realm **out)
export extern oct_realm_new(agent: *u8, options: *u8, out_realm: *u8): i32 { return BridgeRealmNew(agent, options, out_realm) }

/// Returns the live `globalThis` object of `realm`.
/// c-sig: oct_status (oct_agent *agent, oct_realm *realm, oct_value *out)
export extern oct_realm_global(agent: *u8, realm: *u8, out_val: *u8): i32 { return BridgeRealmGlobal(agent, realm, out_val) }

/// Returns the active `oct_realm*` of `agent`.
/// c-sig: oct_status (oct_agent *agent, oct_realm **out)
export extern oct_current_realm(agent: *u8, out_realm: *u8): i32 { return BridgeCurrentRealm(agent, out_realm) }

/// Stores an opaque host 64-bit word on `realm`.
/// c-sig: oct_status (oct_agent *agent, oct_realm *realm, uint64_t data)
export extern oct_realm_set_host_data(agent: *u8, realm: *u8, data: u64): i32 { return BridgeRealmSetHostData(agent, realm, data) }

/// Reads the opaque host 64-bit word previously stored on `realm`.
/// c-sig: oct_status (oct_agent *agent, oct_realm *realm, uint64_t *out)
export extern oct_realm_get_host_data(agent: *u8, realm: *u8, out_data: *u8): i32 { return BridgeRealmGetHostData(agent, realm, out_data) }

/// Updates `realm`'s 32-bit origin-domain key (`document.domain`).
/// c-sig: oct_status (oct_agent *agent, oct_realm *realm, uint32_t origin_key)
export extern oct_realm_set_origin_key(agent: *u8, realm: *u8, origin_key: u32): i32 { return BridgeRealmSetOriginKey(agent, realm, origin_key) }

/// Allocates a `WindowProxy` delegating to `target_window`.
/// c-sig: oct_status (oct_agent *agent, oct_value target_window, oct_value *out)
export extern oct_window_proxy_new(agent: *u8, target_window: u64, out_val: *u8): i32 { return BridgeWindowProxyNew(agent, target_window, out_val) }

/// Swaps a `WindowProxy`'s target `[[Window]]` in place on navigation without invalidating proxy identity.
/// c-sig: oct_status (oct_agent *agent, oct_value proxy, oct_value new_window)
export extern oct_window_proxy_swap(agent: *u8, proxy: u64, new_window: u64): i32 { return BridgeWindowProxySwap(agent, proxy, new_window) }

/// Installs or clears (`hooks == NULL`) embedder host hooks on `agent`.
/// c-sig: oct_status (oct_agent *agent, const oct_hooks *hooks)
export extern oct_agent_set_hooks(agent: *u8, hooks: *u8): i32 { return BridgeAgentSetHooks(agent, hooks) }

/// Installs or clears (`hooks == NULL`) embedder host hooks scoped to `realm`.
/// c-sig: oct_status (oct_agent *agent, oct_realm *realm, const oct_hooks *hooks)
export extern oct_realm_set_hooks(agent: *u8, realm: *u8, hooks: *u8): i32 { return BridgeRealmSetHooks(agent, realm, hooks) }

/// HTML `#prepare-to-run-script`: pushes an entry realm marker and switches active realm.
/// c-sig: oct_status (oct_agent *agent, oct_realm *realm)
export extern oct_prepare_to_run_script(agent: *u8, realm: *u8): i32 { return BridgePrepareToRunScript(agent, realm) }

/// HTML `#clean-up-after-running-script`: pops matching entry realm and runs microtask checkpoint when empty.
/// c-sig: oct_status (oct_agent *agent, oct_realm *realm)
export extern oct_clean_up_after_running_script(agent: *u8, realm: *u8): i32 { return BridgeCleanUpAfterRunningScript(agent, realm) }

/// Reads the topmost entry realm pushed by `oct_prepare_to_run_script`.
/// c-sig: oct_status (oct_agent *agent, oct_realm **out)
export extern oct_entry_realm(agent: *u8, out_realm: *u8): i32 { return BridgeEntryRealm(agent, out_realm) }

/// Reads the incumbent realm with O(host frames above innermost script) cost.
/// c-sig: oct_status (oct_agent *agent, oct_realm **out)
export extern oct_incumbent_realm(agent: *u8, out_realm: *u8): i32 { return BridgeIncumbentRealm(agent, out_realm) }

/// Adjusts HTML's skip-when-determining-incumbent counter by `delta` (`+1`/`-1`).
/// c-sig: oct_status (oct_agent *agent, int32_t delta)
export extern oct_skip_incumbent_add(agent: *u8, delta: i32): i32 { return BridgeSkipIncumbentAdd(agent, delta) }

/// Reads the host word of the innermost active script execution context (`GetActiveScriptOrModule`).
/// c-sig: oct_status (oct_agent *agent, uint64_t *out_host_word)
export extern oct_active_script(agent: *u8, out_host_word: *u8): i32 { return BridgeActiveScript(agent, out_host_word) }

/// Pushes an HTML 8.1.6.6.1 script execution context carrying `(realm, script_word)`.
/// c-sig: oct_status (oct_agent *agent, oct_realm *realm, uint64_t script_word)
export extern oct_push_script_context(agent: *u8, realm: *u8, script_word: u64): i32 { return BridgePushScriptContext(agent, realm, script_word) }

/// Pops the topmost script execution context pushed by `oct_push_script_context`.
/// c-sig: oct_status (oct_agent *agent)
export extern oct_pop_script_context(agent: *u8): i32 { return BridgePopScriptContext(agent) }

/// Structured-serializes `val` (with optional `transfer[0..n]`) and delivers wire bytes via `writer`.
/// c-sig: oct_status (oct_agent *agent, oct_value val, const oct_value *transfer, size_t n, uint32_t flags, oct_writer writer, void *ctx)
export extern oct_serialize(agent: *u8, val: u64, transfer: *u8, n: uint, flags: u32, writer: *u8, ctx: *u8): i32 { return BridgeSerialize(agent, val, transfer, n, flags, writer, ctx) }

/// Structured-deserializes wire `bytes[0..len]` inside `realm` (`NULL` for current).
/// c-sig: oct_status (oct_agent *agent, oct_realm *realm, const void *bytes, size_t len, uint32_t flags, oct_value *out)
export extern oct_deserialize(agent: *u8, realm: *u8, bytes: *u8, len: uint, flags: u32, out_val: *u8): i32 { return BridgeDeserialize(agent, realm, bytes, len, flags, out_val) }

/// Captures a clean-state realm image header into `writer` (IG3: refuses active JS stack or pending microtasks).
/// c-sig: oct_status (oct_agent *agent, uint32_t flags, oct_writer writer, void *ctx)
export extern oct_image_capture(agent: *u8, flags: u32, writer: *u8, ctx: *u8): i32 { return BridgeImageCapture(agent, flags, writer, ctx) }

/// Validates and loads a serialized `"OCTI"` snapshot image from `bytes[0..len]` on `engine`.
/// c-sig: oct_status (oct_engine *engine, const void *bytes, size_t len, oct_image **out)
export extern oct_image_load(engine: *u8, bytes: *u8, len: uint, out_img: *u8): i32 { return BridgeImageLoad(engine, bytes, len, out_img) }

/// Maps a snapshot image file at UTF-8 NUL-terminated `path` on `engine` (returns `OCT_VERSION` if invalid/unsupported).
/// c-sig: oct_status (oct_engine *engine, const char *path, oct_image **out)
export extern oct_image_map(engine: *u8, path: *u8, out_img: *u8): i32 { return BridgeImageMap(engine, path, out_img) }

/// Releases a previously loaded `oct_image*` handle.
/// c-sig: oct_status (oct_image *image)
export extern oct_image_free(image: *u8): i32 { return BridgeImageFree(image) }

/// Connects a CDP Inspector session on `agent`, delivering JSON-RPC responses/events to `send_fn`.
/// c-sig: oct_status (oct_agent *agent, oct_send_fn send_fn, void *ctx, oct_session **out)
export extern oct_inspector_connect(agent: *u8, send_fn: *u8, ctx: *u8, out_session: *u8): i32 { return BridgeInspectorConnect(agent, send_fn, ctx, out_session) }

/// Dispatches a CDP JSON-RPC 2.0 request `msg[0..len]` to `session` (inside or from a foreign thread).
/// c-sig: oct_status (oct_session *session, const char *msg, size_t len)
export extern oct_inspector_dispatch(session: *u8, msg: *u8, len: uint): i32 { return BridgeInspectorDispatch(session, msg, len) }

/// Closes a connected CDP Inspector `session`.
/// c-sig: oct_status (oct_session *session)
export extern oct_inspector_close(session: *u8): i32 { return BridgeInspectorClose(session) }

/// Attaches the script debugger to `agent`.
/// c-sig: oct_status (oct_agent *agent)
export extern oct_debugger_attach(agent: *u8): i32 { return BridgeDebuggerAttach(agent) }

/// Detaches the script debugger from `agent`.
/// c-sig: oct_status (oct_agent *agent)
export extern oct_debugger_detach(agent: *u8): i32 { return BridgeDebuggerDetach(agent) }

/// Sets a breakpoint at `(url[0..url_len], line, col)` on `agent` and writes its id to `out_id`.
/// c-sig: oct_status (oct_agent *agent, const char *url, size_t url_len, uint32_t line, uint32_t col, uint32_t *out_id)
export extern oct_debugger_set_breakpoint(agent: *u8, url: *u8, url_len: uint, line: u32, col: u32, out_id: *u8): i32 { return BridgeDebuggerSetBreakpoint(agent, url, url_len, line, col, out_id) }

/// Removes breakpoint `bp_id` on `agent`.
/// c-sig: oct_status (oct_agent *agent, uint32_t bp_id)
export extern oct_debugger_remove_breakpoint(agent: *u8, bp_id: u32): i32 { return BridgeDebuggerRemoveBreakpoint(agent, bp_id) }

/// Configures debugger stepping mode (`OCT_STEP_INTO`/`OVER`/`OUT`) on `agent`.
/// c-sig: oct_status (oct_agent *agent, uint32_t mode)
export extern oct_debugger_step(agent: *u8, mode: u32): i32 { return BridgeDebuggerStep(agent, mode) }

/// Resumes debugger execution on `agent`.
/// c-sig: oct_status (oct_agent *agent)
export extern oct_debugger_resume(agent: *u8): i32 { return BridgeDebuggerResume(agent) }

/// Starts CPU profiling on `agent` with sampling interval `interval_us` microseconds.
/// c-sig: oct_status (oct_agent *agent, uint32_t interval_us)
export extern oct_profiler_start(agent: *u8, interval_us: u32): i32 { return BridgeProfilerStart(agent, interval_us) }

/// Stops CPU profiling on `agent` and streams `.cpuprofile` JSON to `writer`.
/// c-sig: oct_status (oct_agent *agent, oct_writer writer, void *ctx)
export extern oct_profiler_stop(agent: *u8, writer: *u8, ctx: *u8): i32 { return BridgeProfilerStop(agent, writer, ctx) }

/// Streams a single-pass `.heapsnapshot` JSON of `agent`'s live heap to `writer`.
/// c-sig: oct_status (oct_agent *agent, oct_writer writer, void *ctx)
export extern oct_heap_snapshot(agent: *u8, writer: *u8, ctx: *u8): i32 { return BridgeHeapSnapshot(agent, writer, ctx) }

/// Enables or disables allocation tracking on `agent`.
/// c-sig: oct_status (oct_agent *agent, bool enable)
export extern oct_alloc_tracking(agent: *u8, enable: u8): i32 { return BridgeAllocTracking(agent, enable) }

/// Streams Chrome trace-event JSON filtered by `categories` (`NULL` for all) from `engine` to `writer`.
/// c-sig: oct_status (oct_engine *engine, const char *categories, oct_writer writer, void *ctx)
export extern oct_trace_events(engine: *u8, categories: *u8, writer: *u8, ctx: *u8): i32 { return BridgeTraceEvents(engine, categories, writer, ctx) }
