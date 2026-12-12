// Why: Exposes the C11 ABI `export extern` entry points for JS objects, arrays, properties, prototypes, functions, compiled scripts, buffers, promises, microtasks, event-loop/AsyncContext hooks, ES modules, and CSP checks.
// What: `oct_object_new`, `oct_array_*`, `oct_get*`/`oct_set*`/`oct_has*`/`oct_delete`/`oct_*_property`/`oct_own_keys`, `oct_*_prototype`/`oct_prevent_extensions`/`oct_is_extensible`/`oct_freeze`/`oct_seal`/`oct_instance_of`, `oct_eval`/`oct_call`/`oct_construct`/`oct_function_new`, `oct_script_*`, `oct_arraybuffer_*`/`oct_shared*`/`oct_typedarray_*`/`oct_dataview_new`, `oct_promise_*`/`oct_microtask_*`/`oct_async_context_*`, and `oct_module_*`/`oct_set_module_hooks`/`oct_set_ensure_can_compile_strings_hook`.
// How: Thin zero-`unsafe` wrappers forwarding to `Bridge*` implementations with `/// c-sig:` metadata for header generation.

/// Creates a new JS object in `realm` (`NULL` for current realm) with prototype `proto` (`OCT_DEFAULT` for `%Object.prototype%`).
/// c-sig: oct_status (oct_agent *agent, oct_realm *realm, oct_value proto, oct_value *out)
export extern oct_object_new(agent: *u8, realm: *u8, proto: u64, out_val: *u8): i32 { return BridgeObjectNew(agent, realm, proto, out_val) }

/// Creates a new JS Array with initial length `length`.
/// c-sig: oct_status (oct_agent *agent, uint32_t length, oct_value *out)
export extern oct_array_new(agent: *u8, length: u32, out_val: *u8): i32 { return BridgeArrayNew(agent, length, out_val) }

/// Reads the `length` of JS Array `arr`.
/// c-sig: oct_status (oct_agent *agent, oct_value arr, uint64_t *out)
export extern oct_array_length(agent: *u8, arr: u64, out_len: *u8): i32 { return BridgeArrayLength(agent, arr, out_len) }

/// Reads property `key` from object `obj` (`Get(obj, key)`).
/// c-sig: oct_status (oct_agent *agent, oct_value obj, oct_value key, oct_value *out)
export extern oct_get(agent: *u8, obj: u64, key: u64, out_val: *u8): i32 { return BridgeGet(agent, obj, key, out_val) }

/// Sets property `key` on object `obj` (`Set(obj, key, val, false)`).
/// c-sig: oct_status (oct_agent *agent, oct_value obj, oct_value key, oct_value val, bool *out_ok)
export extern oct_set(agent: *u8, obj: u64, key: u64, val: u64, out_ok: *u8): i32 { return BridgeSet(agent, obj, key, val, out_ok) }

/// Reads integer-indexed property `index` from `obj`.
/// c-sig: oct_status (oct_agent *agent, oct_value obj, uint32_t index, oct_value *out)
export extern oct_get_index(agent: *u8, obj: u64, index: u32, out_val: *u8): i32 { return BridgeGetIndex(agent, obj, index, out_val) }

/// Sets integer-indexed property `index` on `obj`.
/// c-sig: oct_status (oct_agent *agent, oct_value obj, uint32_t index, oct_value val, bool *out_ok)
export extern oct_set_index(agent: *u8, obj: u64, index: u32, val: u64, out_ok: *u8): i32 { return BridgeSetIndex(agent, obj, index, val, out_ok) }

/// Checks whether `obj` (or its prototype chain) has property `key` (`HasProperty`).
/// c-sig: oct_status (oct_agent *agent, oct_value obj, oct_value key, bool *out)
export extern oct_has(agent: *u8, obj: u64, key: u64, out_bool: *u8): i32 { return BridgeHas(agent, obj, key, out_bool) }

/// Checks whether `obj` has own property `key` (`HasOwnProperty`).
/// c-sig: oct_status (oct_agent *agent, oct_value obj, oct_value key, bool *out)
export extern oct_has_own(agent: *u8, obj: u64, key: u64, out_bool: *u8): i32 { return BridgeHasOwn(agent, obj, key, out_bool) }

/// Deletes own property `key` from `obj`.
/// c-sig: oct_status (oct_agent *agent, oct_value obj, oct_value key, bool *out)
export extern oct_delete(agent: *u8, obj: u64, key: u64, out_bool: *u8): i32 { return BridgeDelete(agent, obj, key, out_bool) }

/// Defines own property `key` on `obj` with descriptor `desc`.
/// c-sig: oct_status (oct_agent *agent, oct_value obj, oct_value key, const oct_property_descriptor *desc, bool *out_ok)
export extern oct_define_property(agent: *u8, obj: u64, key: u64, desc: *u8, out_ok: *u8): i32 { return BridgeDefineProperty(agent, obj, key, desc, out_ok) }

/// Reads own property descriptor for `key` on `obj` into `out`.
/// c-sig: oct_status (oct_agent *agent, oct_value obj, oct_value key, oct_property_descriptor *out, bool *out_found)
export extern oct_get_own_property(agent: *u8, obj: u64, key: u64, out_desc: *u8, out_found: *u8): i32 { return BridgeGetOwnProperty(agent, obj, key, out_desc, out_found) }

/// Returns a JS Array of own property keys of `obj` filtered by `flags` (`OCT_OWN_KEYS_*`).
/// c-sig: oct_status (oct_agent *agent, oct_value obj, uint32_t flags, oct_value *out_array)
export extern oct_own_keys(agent: *u8, obj: u64, flags: u32, out_array: *u8): i32 { return BridgeOwnKeys(agent, obj, flags, out_array) }

/// Reads `[[GetPrototypeOf]]` of `obj`.
/// c-sig: oct_status (oct_agent *agent, oct_value obj, oct_value *out)
export extern oct_get_prototype(agent: *u8, obj: u64, out_val: *u8): i32 { return BridgeGetPrototype(agent, obj, out_val) }

/// Sets `[[SetPrototypeOf]]` of `obj` to `proto` (Object or `null`).
/// c-sig: oct_status (oct_agent *agent, oct_value obj, oct_value proto, bool *out_ok)
export extern oct_set_prototype(agent: *u8, obj: u64, proto: u64, out_ok: *u8): i32 { return BridgeSetPrototype(agent, obj, proto, out_ok) }

/// Calls `[[PreventExtensions]]` on `obj`.
/// c-sig: oct_status (oct_agent *agent, oct_value obj, bool *out_ok)
export extern oct_prevent_extensions(agent: *u8, obj: u64, out_ok: *u8): i32 { return BridgePreventExtensions(agent, obj, out_ok) }

/// Queries `[[IsExtensible]]` on `obj`.
/// c-sig: oct_status (oct_agent *agent, oct_value obj, bool *out)
export extern oct_is_extensible(agent: *u8, obj: u64, out_bool: *u8): i32 { return BridgeIsExtensible(agent, obj, out_bool) }

/// Freezes `obj` (`SetIntegrityLevel(obj, frozen)`).
/// c-sig: oct_status (oct_agent *agent, oct_value obj, bool *out_ok)
export extern oct_freeze(agent: *u8, obj: u64, out_ok: *u8): i32 { return BridgeFreeze(agent, obj, out_ok) }

/// Seals `obj` (`SetIntegrityLevel(obj, sealed)`).
/// c-sig: oct_status (oct_agent *agent, oct_value obj, bool *out_ok)
export extern oct_seal(agent: *u8, obj: u64, out_ok: *u8): i32 { return BridgeSeal(agent, obj, out_ok) }

/// Evaluates `val instanceof ctor`.
/// c-sig: oct_status (oct_agent *agent, oct_value val, oct_value ctor, bool *out)
export extern oct_instance_of(agent: *u8, val: u64, ctor: u64, out_bool: *u8): i32 { return BridgeInstanceOf(agent, val, ctor, out_bool) }

/// Evaluates classic script `src` named `name` in the agent's current realm.
/// c-sig: oct_status (oct_agent *agent, const char *name, size_t name_len, const char *src, size_t src_len, oct_value *out)
export extern oct_eval(agent: *u8, name: *u8, name_len: uint, src: *u8, src_len: uint, out_val: *u8): i32 { return BridgeEval(agent, name, name_len, src, src_len, out_val) }

/// Invokes callable JS value `fn_val` with `this_val` and `args[0..argc]`.
/// c-sig: oct_status (oct_agent *agent, oct_value fn_val, oct_value this_val, const oct_value *args, size_t argc, oct_value *out)
export extern oct_call(agent: *u8, fn_val: u64, this_val: u64, args: *u8, argc: uint, out_val: *u8): i32 { return BridgeCall(agent, fn_val, this_val, args, argc, out_val) }

/// Constructs via `new ctor(...args)` with optional `new_target` (`OCT_DEFAULT` for `ctor`).
/// c-sig: oct_status (oct_agent *agent, oct_value ctor, const oct_value *args, size_t argc, oct_value new_target, oct_value *out)
export extern oct_construct(agent: *u8, ctor: u64, args: *u8, argc: uint, new_target: u64, out_val: *u8): i32 { return BridgeConstruct(agent, ctor, args, argc, new_target, out_val) }

/// Creates a JS function invoking C callback `fn` with caller-thread forwarding and frame-depth guards.
/// c-sig: oct_status (oct_agent *agent, oct_realm *realm, const oct_fn_descriptor *desc, oct_host_fn fn, void *ctx, oct_value *out)
export extern oct_function_new(agent: *u8, realm: *u8, desc: *u8, fn_ptr: *u8, ctx: *u8, out_val: *u8): i32 { return BridgeFunctionNew(agent, realm, desc, fn_ptr, ctx, out_val) }

/// Compiles classic script `src` named `name` into a reusable `oct_script*` handle.
/// c-sig: oct_status (oct_agent *agent, const char *name, size_t name_len, const char *src, size_t src_len, oct_script **out)
export extern oct_script_compile(agent: *u8, name: *u8, name_len: uint, src: *u8, src_len: uint, out_script: *u8): i32 { return BridgeScriptCompile(agent, name, name_len, src, src_len, out_script) }

/// Executes a previously compiled `oct_script*` in the active realm.
/// c-sig: oct_status (oct_agent *agent, oct_script *script, oct_value *out)
export extern oct_script_run(agent: *u8, script: *u8, out_val: *u8): i32 { return BridgeScriptRun(agent, script, out_val) }

/// Releases a compiled `oct_script*` handle.
/// c-sig: oct_status (oct_agent *agent, oct_script *script)
export extern oct_script_free(agent: *u8, script: *u8): i32 { return BridgeScriptFree(agent, script) }

/// Creates a fixed (`max_len == 0`) or resizable JS `ArrayBuffer`.
/// c-sig: oct_status (oct_agent *agent, size_t len, size_t max_len, oct_value *out)
export extern oct_arraybuffer_new(agent: *u8, len: uint, max_len: uint, out_val: *u8): i32 { return BridgeArrayBufferNew(agent, len, max_len, out_val) }

/// Creates an `ArrayBuffer` initialized from `bytes[0..len]` with exact-once `free_fn(ctx, bytes, len)` on detach/GC/teardown.
/// c-sig: oct_status (oct_agent *agent, void *bytes, size_t len, oct_free_fn free_fn, void *ctx, oct_value *out)
export extern oct_arraybuffer_new_external(agent: *u8, bytes: *u8, len: uint, free_fn: *u8, ctx: *u8, out_val: *u8): i32 { return BridgeArrayBufferNewExternal(agent, bytes, len, free_fn, ctx, out_val) }

/// Returns a direct byte view into an attached unshared `ArrayBuffer`/`TypedArray`/`DataView`.
/// c-sig: oct_status (oct_agent *agent, oct_value buf, void **out_bytes, size_t *out_len)
export extern oct_arraybuffer_data(agent: *u8, buf: u64, out_bytes: *u8, out_len: *u8): i32 { return BridgeArrayBufferData(agent, buf, out_bytes, out_len) }

/// Detaches an unshared `ArrayBuffer` and invokes any registered external finalizer exact-once.
/// c-sig: oct_status (oct_agent *agent, oct_value buf)
export extern oct_arraybuffer_detach(agent: *u8, buf: u64): i32 { return BridgeArrayBufferDetach(agent, buf) }

/// Polls GC-collected external `ArrayBuffer` finalizers and writes count executed into `out_ran` (`NULL` allowed).
/// c-sig: oct_status (oct_agent *agent, uint32_t *out_ran)
export extern oct_poll_buffer_finalizers(agent: *u8, out_ran: *u8): i32 { return BridgePollBufferFinalizers(agent, out_ran) }

/// Creates a fixed (`max_len == 0`) or growable JS `SharedArrayBuffer`.
/// c-sig: oct_status (oct_agent *agent, size_t len, size_t max_len, oct_value *out)
export extern oct_sharedarraybuffer_new(agent: *u8, len: uint, max_len: uint, out_val: *u8): i32 { return BridgeSharedArrayBufferNew(agent, len, max_len, out_val) }

/// Tear-free load on a `SharedArrayBuffer` / view (`width` in `{1, 2, 4, 8}`, `order` = `OCT_ORDER_*`).
/// c-sig: oct_status (oct_agent *agent, oct_value sab, size_t offset, uint32_t width, oct_order order, uint64_t *out)
export extern oct_shared_load(agent: *u8, sab: u64, offset: uint, width: u32, order: u32, out_val: *u8): i32 { return BridgeSharedLoad(agent, sab, offset, width, order, out_val) }

/// Tear-free store on a `SharedArrayBuffer` / view (`width` in `{1, 2, 4, 8}`, `order` = `OCT_ORDER_*`).
/// c-sig: oct_status (oct_agent *agent, oct_value sab, size_t offset, uint32_t width, oct_order order, uint64_t val)
export extern oct_shared_store(agent: *u8, sab: u64, offset: uint, width: u32, order: u32, val: u64): i32 { return BridgeSharedStore(agent, sab, offset, width, order, val) }

/// Sequentially-consistent compare-exchange on a `SharedArrayBuffer` / view (`width` in `{1, 2, 4, 8}`).
/// c-sig: oct_status (oct_agent *agent, oct_value sab, size_t offset, uint32_t width, uint64_t expected, uint64_t desired, uint64_t *out_prev)
export extern oct_shared_cas(agent: *u8, sab: u64, offset: uint, width: u32, expected: u64, desired: u64, out_prev: *u8): i32 { return BridgeSharedCas(agent, sab, offset, width, expected, desired, out_prev) }

/// Creates a JS `TypedArray` of `kind` (`OCT_TA_*`) over `buffer` (`length = OCT_LENGTH_TRACKING` for tracking).
/// c-sig: oct_status (oct_agent *agent, oct_ta_kind kind, oct_value buffer, size_t byte_offset, size_t length, oct_value *out)
export extern oct_typedarray_new(agent: *u8, kind: u32, buffer: u64, byte_offset: uint, length: uint, out_val: *u8): i32 { return BridgeTypedArrayNew(agent, kind, buffer, byte_offset, length, out_val) }

/// Inspects a JS `TypedArray`'s kind, buffer, offset, byte_length, length, and length-tracking flag.
/// c-sig: oct_status (oct_agent *agent, oct_value ta, oct_typedarray_info_t *out)
export extern oct_typedarray_info(agent: *u8, ta: u64, out_info: *u8): i32 { return BridgeTypedArrayInfo(agent, ta, out_info) }

/// Creates a JS `DataView` over `buffer` at `byte_offset` with length `byte_len` (`OCT_LENGTH_TRACKING` for remainder).
/// c-sig: oct_status (oct_agent *agent, oct_value buffer, size_t byte_offset, size_t byte_len, oct_value *out)
export extern oct_dataview_new(agent: *u8, buffer: u64, byte_offset: uint, byte_len: uint, out_val: *u8): i32 { return BridgeDataViewNew(agent, buffer, byte_offset, byte_len, out_val) }

/// Creates a new pending JS Promise and its generation-checked exact-once `oct_resolver` handle.
/// c-sig: oct_status (oct_agent *agent, oct_value *out_promise, oct_resolver *out_resolver)
export extern oct_promise_new(agent: *u8, out_promise: *u8, out_resolver: *u8): i32 { return BridgePromiseNew(agent, out_promise, out_resolver) }

/// Resolves `resolver` with `val` and closes `resolver` (returns `OCT_CLOSED` if already settled).
/// c-sig: oct_status (oct_agent *agent, oct_resolver resolver, oct_value val)
export extern oct_promise_resolve(agent: *u8, resolver: u64, val: u64): i32 { return BridgePromiseResolve(agent, resolver, val) }

/// Rejects `resolver` with `reason` and closes `resolver` (returns `OCT_CLOSED` if already settled).
/// c-sig: oct_status (oct_agent *agent, oct_resolver resolver, oct_value reason)
export extern oct_promise_reject(agent: *u8, resolver: u64, reason: u64): i32 { return BridgePromiseReject(agent, resolver, reason) }

/// Reads `[[PromiseState]]` and optional `[[PromiseResult]]` (`out_result` may be `NULL`).
/// c-sig: oct_status (oct_agent *agent, oct_value promise, oct_promise_state_t *out_state, oct_value *out_result)
export extern oct_promise_state(agent: *u8, promise: u64, out_state: *u8, out_result: *u8): i32 { return BridgePromiseState(agent, promise, out_state, out_result) }

/// Performs an explicit microtask checkpoint (`MicrotaskCheckpoint`, `ClearKeptObjects`, finalizer poll).
/// c-sig: oct_status (oct_agent *agent)
export extern oct_microtask_checkpoint(agent: *u8): i32 { return BridgeMicrotaskCheckpoint(agent) }

/// Reports whether the JS execution context stack has zero active script frames.
/// c-sig: oct_status (oct_agent *agent, bool *out)
export extern oct_context_stack_empty(agent: *u8, out_bool: *u8): i32 { return BridgeContextStackEmpty(agent, out_bool) }

/// Installs or clears (`hooks == NULL`) host event-loop and AsyncContext callbacks on `agent`.
/// c-sig: oct_status (oct_agent *agent, const oct_event_loop_hooks *hooks)
export extern oct_set_event_loop_hooks(agent: *u8, hooks: *u8): i32 { return BridgeSetEventLoopHooks(agent, hooks) }

/// Installs or clears (`fn == NULL`) the `HostPromiseRejectionTracker` callback on `agent`.
/// c-sig: oct_status (oct_agent *agent, oct_promise_rejection_fn fn, void *ctx)
export extern oct_set_promise_rejection_hook(agent: *u8, fn_ptr: *u8, ctx: *u8): i32 { return BridgeSetPromiseRejectionHook(agent, fn_ptr, ctx) }

/// Captures the current host AsyncContext snapshot token.
/// c-sig: oct_status (oct_agent *agent, uint64_t *out_token)
export extern oct_async_context_snapshot(agent: *u8, out_token: *u8): i32 { return BridgeAsyncContextSnapshot(agent, out_token) }

/// Enters AsyncContext `token` and writes the previous token into `out_prior`.
/// c-sig: oct_status (oct_agent *agent, uint64_t token, uint64_t *out_prior)
export extern oct_async_context_enter(agent: *u8, token: u64, out_prior: *u8): i32 { return BridgeAsyncContextEnter(agent, token, out_prior) }

/// Restores the prior AsyncContext token returned by `oct_async_context_enter`.
/// c-sig: oct_status (oct_agent *agent, uint64_t prior)
export extern oct_async_context_leave(agent: *u8, prior: u64): i32 { return BridgeAsyncContextLeave(agent, prior) }

/// Compiles ES module source `(name, src)` into a handle `oct_module*`.
/// c-sig: oct_status (oct_agent *agent, const char *name, size_t name_len, const char *src, size_t src_len, oct_module **out)
export extern oct_module_compile(agent: *u8, name: *u8, name_len: uint, src: *u8, src_len: uint, out_mod: *u8): i32 { return BridgeModuleCompile(agent, name, name_len, src, src_len, out_mod) }

/// Links a compiled `oct_module*`.
/// c-sig: oct_status (oct_agent *agent, oct_module *mod)
export extern oct_module_link(agent: *u8, mod: *u8): i32 { return BridgeModuleLink(agent, mod) }

/// Evaluates `mod` and writes its completion Promise into `out_promise`.
/// c-sig: oct_status (oct_agent *agent, oct_module *mod, oct_value *out_promise)
export extern oct_module_evaluate(agent: *u8, mod: *u8, out_promise: *u8): i32 { return BridgeModuleEvaluate(agent, mod, out_promise) }

/// Returns the live Module Namespace exotic object of evaluated `mod`.
/// c-sig: oct_status (oct_agent *agent, oct_module *mod, oct_value *out)
export extern oct_module_namespace(agent: *u8, mod: *u8, out_val: *u8): i32 { return BridgeModuleNamespace(agent, mod, out_val) }

/// Releases a compiled `oct_module*` handle and its pinned roots.
/// c-sig: oct_status (oct_agent *agent, oct_module *mod)
export extern oct_module_free(agent: *u8, mod: *u8): i32 { return BridgeModuleFree(agent, mod) }

/// Completes a pending host module load exact-once (second call returns `OCT_INVALID_ARGUMENT`).
/// c-sig: oct_status (oct_agent *agent, oct_payload payload, oct_status status, const char *src, size_t len)
export extern oct_module_load_finish(agent: *u8, payload: u64, status: i32, src: *u8, len: uint): i32 { return BridgeModuleLoadFinish(agent, payload, status, src, len) }

/// Evaluates ES/TypeScript module `(name, src)` directly and returns its Module Namespace object.
/// c-sig: oct_status (oct_agent *agent, const char *name, size_t name_len, const char *src, size_t src_len, oct_value *out_ns)
export extern oct_eval_module(agent: *u8, name: *u8, name_len: uint, src: *u8, src_len: uint, out_ns: *u8): i32 { return BridgeEvalModule(agent, name, name_len, src, src_len, out_ns) }

/// Resolves, loads, evaluates, and caches module `spec` via installed module hooks, returning its namespace object.
/// c-sig: oct_status (oct_agent *agent, const char *spec, size_t spec_len, oct_value *out_ns)
export extern oct_import_module(agent: *u8, spec: *u8, spec_len: uint, out_ns: *u8): i32 { return BridgeImportModule(agent, spec, spec_len, out_ns) }

/// Installs or clears (`hooks == NULL`) custom ES module resolve/load/CSP hooks on `agent`.
/// c-sig: oct_status (oct_agent *agent, const oct_module_hooks *hooks)
export extern oct_set_module_hooks(agent: *u8, hooks: *u8): i32 { return BridgeSetModuleHooks(agent, hooks) }

/// Installs or clears (`fn == NULL`) the browser CSP `HostEnsureCanCompileStrings` hook on `agent`.
/// c-sig: oct_status (oct_agent *agent, oct_csp_fn fn, void *ctx)
export extern oct_set_ensure_can_compile_strings_hook(agent: *u8, fn_ptr: *u8, ctx: *u8): i32 { return BridgeSetCspHook(agent, fn_ptr, ctx) }
