// Why: Exposes the C11 ABI constants, inline header definitions, and `export extern` entry points for engine, cluster, agent, run-loop, scope, value, global, string, symbol, BigInt, and exception operations.
// What: `AbiVersion`, status, cluster, kind, error, and flag constants, `/// c-inline:` helpers, `OctAbiVersion`, `MkPanicHook`, `oct_engine_main`, `oct_set_crash_hook`, `oct_engine_*`, `oct_cluster_*`, `oct_agent_*`, `oct_run_*`, `oct_scope_*`, `oct_value_*`..`oct_error_message`, and `Layer`.
// How: Thin `export extern` wrappers validate ABI arguments and delegate to the safe `Bridge*` layer, carrying `/// c-sig:` and `/// c-inline:` annotations for header generation.

import oct_inspector.inspector
import octavian
import std.runtime

/// Octavian C ABI major version.
export const AbiVersion: u32 = 2

/// C ABI status code OCT_OK: operation completed.
export const OctOk: i32 = 0
/// C ABI status code OCT_THROWN: script threw a pending exception.
export const OctThrown: i32 = 1
/// C ABI status code OCT_TERMINATED: agent is being terminated.
export const OctTerminated: i32 = 2
/// C ABI status code OCT_CLOSED: agent, scope, or handle is closed.
export const OctClosed: i32 = 3
/// C ABI status code OCT_OUT_OF_MEMORY: engine allocation failed.
export const OctOutOfMemory: i32 = 4
/// C ABI status code OCT_INVALID_ARGUMENT: null pointer, bad length, or invalid flags.
export const OctInvalidArgument: i32 = 5
/// C ABI status code OCT_WRONG_AGENT: stale handle or handle from another agent.
export const OctWrongAgent: i32 = 6
/// C ABI status code OCT_BUSY: another thread is running oct_agent_run on this agent.
export const OctBusy: i32 = 7
/// C ABI status code OCT_NOT_INSIDE: inside-only function called outside agent task or during GC trace.
export const OctNotInside: i32 = 8
/// C ABI status code OCT_UNSUPPORTED: feature unsupported by this build or agent.
export const OctUnsupported: i32 = 9
/// C ABI status code OCT_VERSION: ABI, struct, or image version mismatch.
export const OctVersion: i32 = 10
/// C ABI status code OCT_WOULD_BLOCK: blocking call on non-blocking agent or full queue.
export const OctWouldBlock: i32 = 11
/// C ABI status code OCT_TIMEOUT: oct_agent_run timed out with active ticket.
export const OctTimeout: i32 = 12

/// Cluster reservation preset: compact cage (65 GiB object + 64 GiB data, default).
export const OctClusterCompact: u32 = 0
/// Cluster reservation preset: browser-site cage (65 GiB object + 1 TiB data).
export const OctClusterBrowserSite: u32 = 1

/// JS value kind tag for undefined.
export const OctKindUndefined: u32 = 0
/// JS value kind tag for null.
export const OctKindNull: u32 = 1
/// JS value kind tag for boolean.
export const OctKindBoolean: u32 = 2
/// JS value kind tag for number.
export const OctKindNumber: u32 = 3
/// JS value kind tag for bigint.
export const OctKindBigInt: u32 = 4
/// JS value kind tag for string.
export const OctKindString: u32 = 5
/// JS value kind tag for symbol.
export const OctKindSymbol: u32 = 6
/// JS value kind tag for non-callable object.
export const OctKindObject: u32 = 7
/// JS value kind tag for callable function object.
export const OctKindFunction: u32 = 8

/// c: #define OCT_ABI_VERSION (2)
/// c: #define OCT_NO_TIMEOUT UINT64_MAX
/// c: #define OCT_DEFAULT (0xFFFA000000000000ULL)
/// c: #define OCT_LENGTH_TRACKING SIZE_MAX
/// c: #define OCT_REQUEST_DONE (0)
/// c: #define OCT_REQUEST_FORWARD (1)
/// c: #define OCT_REQUEST_FORWARD_HOST (2)
/// c: #define OCT_GC_MINOR (0)
/// c: #define OCT_GC_MAJOR (1)
/// c: #define OCT_GC_FULL (2)
/// c: #define OCT_ERROR_GENERIC (0)
/// c: #define OCT_ERROR_EVAL (1)
/// c: #define OCT_ERROR_RANGE (2)
/// c: #define OCT_ERROR_REFERENCE (3)
/// c: #define OCT_ERROR_SYNTAX (4)
/// c: #define OCT_ERROR_TYPE (5)
/// c: #define OCT_ERROR_URI (6)
/// c: #define OCT_ERROR_AGGREGATE (7)
/// c: #define OCT_PROP_HAS_VALUE (1U << 0)
/// c: #define OCT_PROP_HAS_WRITABLE (1U << 1)
/// c: #define OCT_PROP_WRITABLE (1U << 2)
/// c: #define OCT_PROP_HAS_ENUMERABLE (1U << 3)
/// c: #define OCT_PROP_ENUMERABLE (1U << 4)
/// c: #define OCT_PROP_HAS_CONFIGURABLE (1U << 5)
/// c: #define OCT_PROP_CONFIGURABLE (1U << 6)
/// c: #define OCT_PROP_HAS_GET (1U << 7)
/// c: #define OCT_PROP_HAS_SET (1U << 8)
/// c: #define OCT_OWN_KEYS_STRINGS (1U << 0)
/// c: #define OCT_OWN_KEYS_SYMBOLS (1U << 1)
/// c: #define OCT_OWN_KEYS_ENUMERABLE_ONLY (1U << 2)
/// c: #define OCT_FN_CALLER_THREAD (1U << 0)
/// c: #define OCT_FN_CONSTRUCTOR (1U << 1)
/// c: #define OCT_ORDER_UNORDERED (0U)
/// c: #define OCT_ORDER_SEQ_CST (1U)
/// c: #define OCT_TA_INT8 (0U)
/// c: #define OCT_TA_UINT8 (1U)
/// c: #define OCT_TA_UINT8_CLAMPED (2U)
/// c: #define OCT_TA_INT16 (3U)
/// c: #define OCT_TA_UINT16 (4U)
/// c: #define OCT_TA_INT32 (5U)
/// c: #define OCT_TA_UINT32 (6U)
/// c: #define OCT_TA_FLOAT16 (7U)
/// c: #define OCT_TA_FLOAT32 (8U)
/// c: #define OCT_TA_FLOAT64 (9U)
/// c: #define OCT_TA_BIGINT64 (10U)
/// c: #define OCT_TA_BIGUINT64 (11U)
/// c: #define OCT_PROMISE_PENDING (0U)
/// c: #define OCT_PROMISE_FULFILLED (1U)
/// c: #define OCT_PROMISE_REJECTED (2U)
/// c: #define OCT_REJECTION_UNHANDLED (0U)
/// c: #define OCT_REJECTION_HANDLED (1U)
/// c: #define OCT_CLASS_HTMLDDA (1U << 0)
/// c: #define OCT_SERIALIZE_FOR_STORAGE (1U << 0)
/// c: #define OCT_STEP_INTO (0U)
/// c: #define OCT_STEP_OVER (1U)
/// c: #define OCT_STEP_OUT (2U)
/// c: typedef int32_t oct_status;
/// c: typedef uint64_t oct_value;
/// c: typedef uint64_t oct_global;
/// c: typedef uint64_t oct_run;
/// c: typedef uint64_t oct_resolver;
/// c: typedef uint64_t oct_payload;
/// c: typedef uint32_t oct_kind;
/// c: typedef uint32_t oct_error_kind;
/// c: typedef uint32_t oct_ta_kind;
/// c: typedef uint32_t oct_order;
/// c: typedef uint32_t oct_promise_state_t;
/// c: typedef uint32_t oct_class_id;
/// c: typedef struct oct_engine oct_engine;
/// c: typedef struct oct_cluster oct_cluster;
/// c: typedef struct oct_agent oct_agent;
/// c: typedef struct oct_realm oct_realm;
/// c: typedef struct oct_script oct_script;
/// c: typedef struct oct_module oct_module;
/// c: typedef struct oct_session oct_session;
/// c: typedef struct oct_visitor oct_visitor;
/// c: typedef struct oct_scope {
/// c:     uint64_t id;
/// c:     uint64_t generation;
/// c: } oct_scope;
/// c: typedef struct oct_member {
/// c:     uint64_t slot_pin;
/// c: } oct_member;
/// c: typedef oct_status (*oct_run_fn)(void *ctx, oct_agent *agent);
/// c: typedef oct_status (*oct_done_fn)(void *ctx, oct_status status);
/// c: typedef void (*oct_post_fn)(void *ctx, oct_agent *agent);
/// c: typedef void (*oct_crash_fn)(void *ctx, uint32_t code, const char *file, size_t file_len, uint32_t line, uint32_t col, const char *msg, size_t msg_len);
/// c: typedef oct_status (*oct_host_fn)(void *ctx, oct_agent *agent, oct_value this_val, const oct_value *args, size_t argc, oct_value *out);
/// c: typedef void (*oct_free_fn)(void *ctx, void *bytes, size_t len);
/// c: typedef void (*oct_weak_fn)(void *ctx, oct_global global_val);
/// c: typedef void (*oct_trace_fn)(oct_visitor *visitor, void *external_data);
/// c: typedef void (*oct_finalize_fn)(void *ctx, void *external_data);
/// c: typedef oct_status (*oct_writer)(void *ctx, const void *data, size_t len);
/// c: typedef void (*oct_send_fn)(void *ctx, const char *json, size_t len);
/// c: typedef void (*oct_promise_rejection_fn)(void *ctx, oct_agent *agent, oct_value promise, uint32_t operation);
/// c: typedef int32_t (*oct_csp_fn)(void *ctx, oct_agent *agent, const char *src, size_t len, uint32_t kind);
/// c: typedef oct_status (*oct_module_resolve_fn)(void *ctx, oct_agent *agent, uint32_t ref_id, const char *spec, size_t spec_len, char *out_key, size_t out_cap, size_t *out_len);
/// c: typedef oct_status (*oct_module_load_fn)(void *ctx, oct_agent *agent, const char *key, size_t key_len, char *out_src, size_t out_cap, size_t *out_len);
/// c: typedef oct_status (*oct_event_loop_fn)(void *ctx, oct_agent *agent, uint64_t arg);
/// c: typedef int32_t (*oct_access_check_fn)(void *ctx, uint32_t caller_origin, uint32_t target_origin, uint32_t op);
/// c: typedef struct oct_engine_options {
/// c:     uint32_t size;
/// c:     uint32_t abi_version;
/// c:     uint32_t nursery_blocks;
/// c:     uint32_t simulated;
/// c:     uint64_t checks_slot;
/// c:     uint64_t stress;
/// c: } oct_engine_options;
/// c: typedef struct oct_cluster_options {
/// c:     uint32_t size;
/// c:     uint32_t preset;
/// c:     uint32_t lockdown;
/// c:     uint32_t shared_memory;
/// c:     uint64_t image_region_size;
/// c:     uint64_t trusted_space_size;
/// c: } oct_cluster_options;
/// c: typedef struct oct_agent_options {
/// c:     uint32_t size;
/// c:     uint32_t flags;
/// c:     uint64_t hard_deadline_ns;
/// c:     uint64_t soft_deadline_ns;
/// c:     uint64_t seed;
/// c:     uint32_t has_seed;
/// c:     uint32_t reserved;
/// c:     const void *snapshot;
/// c:     size_t snapshot_len;
/// c: } oct_agent_options;
/// c: typedef struct oct_exit_info {
/// c:     uint32_t size;
/// c:     uint32_t reason;
/// c:     uint64_t collections;
/// c: } oct_exit_info;
/// c: typedef struct oct_stats {
/// c:     uint32_t size;
/// c:     uint32_t collections;
/// c:     uint32_t live_external_buffers;
/// c:     uint32_t native_classes;
/// c:     uint64_t pending_microtasks;
/// c:     uint32_t heap_lost;
/// c:     uint32_t c_frame_depth;
/// c:     uint64_t trace_visited;
/// c: } oct_stats;
/// c: typedef struct oct_request {
/// c:     uint32_t size;
/// c:     uint32_t kind;
/// c:     void *fn;
/// c:     void *args;
/// c:     uint32_t depth;
/// c:     uint32_t reserved;
/// c: } oct_request;
/// c: typedef struct oct_forward_host_args {
/// c:     void *ctx;
/// c:     oct_agent *agent;
/// c:     oct_value this_val;
/// c:     const oct_value *args;
/// c:     size_t argc;
/// c:     oct_value *out;
/// c: } oct_forward_host_args;
/// c: typedef struct oct_property_descriptor {
/// c:     uint32_t size;
/// c:     uint32_t flags;
/// c:     oct_value value;
/// c:     oct_value get;
/// c:     oct_value set;
/// c: } oct_property_descriptor;
/// c: typedef struct oct_fn_descriptor {
/// c:     uint32_t size;
/// c:     uint32_t arity;
/// c:     const char *name;
/// c:     size_t name_len;
/// c:     uint32_t flags;
/// c:     uint32_t reserved;
/// c: } oct_fn_descriptor;
/// c: typedef struct oct_typedarray_info_t {
/// c:     uint32_t size;
/// c:     uint32_t kind;
/// c:     oct_value buffer;
/// c:     size_t byte_offset;
/// c:     size_t byte_length;
/// c:     size_t length;
/// c:     uint32_t length_tracking;
/// c:     uint32_t reserved;
/// c: } oct_typedarray_info_t;
/// c: typedef struct oct_event_loop_hooks {
/// c:     uint32_t size;
/// c:     uint32_t reserved;
/// c:     oct_event_loop_fn wake;
/// c:     oct_event_loop_fn on_enqueue_microtask;
/// c:     oct_event_loop_fn drain_microtasks;
/// c:     oct_event_loop_fn async_snapshot;
/// c:     oct_event_loop_fn async_enter;
/// c:     oct_event_loop_fn async_leave;
/// c:     void *ctx;
/// c: } oct_event_loop_hooks;
/// c: typedef struct oct_module_hooks {
/// c:     uint32_t size;
/// c:     uint32_t reserved;
/// c:     oct_module_resolve_fn resolve;
/// c:     oct_module_load_fn load;
/// c:     oct_csp_fn ensure_can_compile_strings;
/// c:     void *ctx;
/// c: } oct_module_hooks;
/// c: typedef struct oct_class_descriptor {
/// c:     uint32_t size;
/// c:     uint32_t reserved;
/// c:     const char *name;
/// c:     size_t name_len;
/// c:     oct_class_id parent_id;
/// c:     uint32_t slot_count;
/// c:     uint32_t external_bytes;
/// c:     uint32_t flags;
/// c:     oct_trace_fn trace;
/// c:     oct_finalize_fn finalize;
/// c:     void *finalize_ctx;
/// c: } oct_class_descriptor;
/// c: typedef struct oct_realm_options {
/// c:     uint32_t size;
/// c:     uint32_t origin_key;
/// c:     uint64_t host_data;
/// c: } oct_realm_options;
/// c: typedef struct oct_hooks {
/// c:     uint32_t size;
/// c:     uint32_t reserved;
/// c:     oct_access_check_fn access_check;
/// c:     oct_csp_fn ensure_can_compile_strings;
/// c:     oct_promise_rejection_fn promise_rejection;
/// c:     oct_event_loop_fn event_loop_wake;
/// c:     void *ctx;
/// c: } oct_hooks;

/// c-inline: static inline oct_value oct_value_undefined(void) { return 0xFFFA000000000000ULL; }
/// c-inline: static inline oct_value oct_value_null(void) { return 0xFFFA000000000001ULL; }
/// c-inline: static inline oct_value oct_value_bool(bool b) { return b ? 0xFFFA000000000003ULL : 0xFFFA000000000002ULL; }
/// c-inline: static inline oct_value oct_value_int32(int32_t n) { return 0xFFF9000000000000ULL | (uint64_t)(uint32_t)n; }
/// c-inline: static inline oct_value oct_value_double(double d) {
/// c-inline:     if (d != d) { return 0xFFF8000000000000ULL; }
/// c-inline:     union { double d; uint64_t u; } pun;
/// c-inline:     pun.d = d;
/// c-inline:     return pun.u;
/// c-inline: }
/// c-inline: static inline oct_status oct_value_get_double(oct_value v, double *out) {
/// c-inline:     if (out == NULL) { return OCT_INVALID_ARGUMENT; }
/// c-inline:     if (v < 0xFFF9000000000000ULL) {
/// c-inline:         union { uint64_t u; double d; } pun;
/// c-inline:         pun.u = v;
/// c-inline:         *out = pun.d;
/// c-inline:         return OCT_OK;
/// c-inline:     }
/// c-inline:     if ((v >> 32) == 0xFFF90000ULL) {
/// c-inline:         int32_t i = (int32_t)(uint32_t)v;
/// c-inline:         *out = (double)i;
/// c-inline:         return OCT_OK;
/// c-inline:     }
/// c-inline:     return OCT_INVALID_ARGUMENT;
/// c-inline: }
/// c-inline: static inline oct_status oct_value_get_bool(oct_value v, bool *out) {
/// c-inline:     if (out == NULL) { return OCT_INVALID_ARGUMENT; }
/// c-inline:     if (v == 0xFFFA000000000003ULL) { *out = true; return OCT_OK; }
/// c-inline:     if (v == 0xFFFA000000000002ULL) { *out = false; return OCT_OK; }
/// c-inline:     return OCT_INVALID_ARGUMENT;
/// c-inline: }
/// c-inline: static inline oct_status oct_run_wait(oct_run run, uint64_t timeout_ns) {
/// c-inline:     oct_request req;
/// c-inline:     for (;;) {
/// c-inline:         req.size = (uint32_t)sizeof(req);
/// c-inline:         req.kind = 0;
/// c-inline:         req.fn = NULL;
/// c-inline:         req.args = NULL;
/// c-inline:         req.depth = 0;
/// c-inline:         req.reserved = 0;
/// c-inline:         oct_status st = oct_run_next(run, timeout_ns, &req);
/// c-inline:         if (st == OCT_OK && req.kind == OCT_REQUEST_FORWARD && req.fn != NULL) {
/// c-inline:             oct_run_fn cb = (oct_run_fn)req.fn;
/// c-inline:             oct_status cb_st = cb(req.args, NULL);
/// c-inline:             oct_status rst = oct_run_reply(run, cb_st);
/// c-inline:             if (rst != OCT_OK) { return rst; }
/// c-inline:             continue;
/// c-inline:         }
/// c-inline:         if (st == OCT_OK && req.kind == OCT_REQUEST_FORWARD_HOST && req.fn != NULL && req.args != NULL) {
/// c-inline:             oct_host_fn cb = (oct_host_fn)req.fn;
/// c-inline:             oct_forward_host_args *fa = (oct_forward_host_args *)req.args;
/// c-inline:             oct_status cb_st = cb(fa->ctx, fa->agent, fa->this_val, fa->args, fa->argc, fa->out);
/// c-inline:             oct_status rst = oct_run_reply(run, cb_st);
/// c-inline:             if (rst != OCT_OK) { return rst; }
/// c-inline:             continue;
/// c-inline:         }
/// c-inline:         return st;
/// c-inline:     }
/// c-inline: }
/// c-inline: static inline oct_status oct_agent_run(oct_agent *agent, oct_run_fn fn, void *ctx, uint64_t timeout_ns, oct_run *out_run) {
/// c-inline:     if (timeout_ns != OCT_NO_TIMEOUT && out_run == NULL) { return OCT_INVALID_ARGUMENT; }
/// c-inline:     oct_run ticket = 0;
/// c-inline:     oct_status st = oct_run_begin(agent, fn, ctx, &ticket);
/// c-inline:     if (st != OCT_OK) { return st; }
/// c-inline:     st = oct_run_wait(ticket, timeout_ns);
/// c-inline:     if (st == OCT_TIMEOUT && out_run != NULL) { *out_run = ticket; }
/// c-inline:     return st;
/// c-inline: }

/// Returns the Octavian C ABI major version.
export extern OctAbiVersion(): u32 { return AbiVersion }

/// Receives a panic report before the hosted runtime exits.
export extern MkPanicHook(info: &runtime.PanicInfo) {
    InvokeCrashHook(info)
    octavian.WriteCrashReport(info)
}

/// Internal hosted engine root entry invoked on its dedicated OS thread.
export extern oct_engine_main(ctx: *u8): i32 {
    _ = ctx
    return BridgeEngineMain()
}

/// Registers or clears the process-wide C crash hook invoked before panic exit.
/// c-sig: oct_status (oct_crash_fn fn, void *ctx)
export extern oct_set_crash_hook(fn_ptr: *u8, ctx: *u8): i32 { return BridgeSetCrashHook(fn_ptr, ctx) }

/// Starts a process-wide Octavian engine instance.
/// c-sig: oct_status (const oct_engine_options *options, oct_engine **out)
export extern oct_engine_new(options: *u8, out: *u8): i32 { return BridgeEngineNew(options, out, oct_engine_main) }

/// Stops all clusters and agents and frees the engine instance.
/// c-sig: oct_status (oct_engine *engine)
export extern oct_engine_free(engine: *u8): i32 { return BridgeEngineFree(engine) }

/// Creates a new agent cluster inside `engine`.
/// c-sig: oct_status (oct_engine *engine, const oct_cluster_options *options, oct_cluster **out)
export extern oct_cluster_new(engine: *u8, options: *u8, out: *u8): i32 { return BridgeClusterNew(engine, options, out) }

/// Terminates remaining agents and frees `cluster`.
/// c-sig: oct_status (oct_cluster *cluster)
export extern oct_cluster_free(cluster: *u8): i32 { return BridgeClusterFree(cluster) }

/// Creates and enters a new JS agent in `cluster`.
/// Supply a trusted OCTI image in snapshot and snapshot_len or leave both zero. The buffer is borrowed until return.
/// c-sig: oct_status (oct_cluster *cluster, const oct_agent_options *options, oct_agent **out)
export extern oct_agent_new(cluster: *u8, options: *u8, out: *u8): i32 { return BridgeAgentNew(cluster, options, out) }

/// Releases the host's handle to `agent`.
/// c-sig: oct_status (oct_agent *agent)
export extern oct_agent_release(agent: *u8): i32 { return BridgeAgentRelease(agent) }

/// Arms or updates `agent`'s hard and soft deadlines in nanoseconds.
/// c-sig: oct_status (oct_agent *agent, uint64_t hard_ns, uint64_t soft_ns)
export extern oct_agent_set_deadline(agent: *u8, hard_ns: u64, soft_ns: u64): i32 { return BridgeAgentSetDeadline(agent, hard_ns, soft_ns) }

/// Requests immediate non-catchable termination of `agent` from any thread.
/// c-sig: oct_status (oct_agent *agent)
export extern oct_agent_terminate(agent: *u8): i32 { return BridgeAgentTerminate(agent) }

/// Requests a host interrupt callback `fn(ctx, agent)` on `agent` from any thread.
/// c-sig: oct_status (oct_agent *agent, oct_run_fn fn, void *ctx)
export extern oct_agent_request_interrupt(agent: *u8, fn_ptr: *u8, ctx: *u8): i32 { return BridgeAgentRequestInterrupt(agent, fn_ptr, ctx) }

/// Posts a task callback `fn(ctx, agent)` to execute on `agent`'s task from any thread.
/// c-sig: oct_status (oct_agent *agent, oct_post_fn fn, void *ctx)
export extern oct_agent_post(agent: *u8, fn_ptr: *u8, ctx: *u8): i32 { return BridgeAgentPost(agent, fn_ptr, ctx) }

/// Reports `agent`'s exit record once closed or terminated, or `OCT_BUSY` while still live.
/// c-sig: oct_status (oct_agent *agent, oct_exit_info *out)
export extern oct_agent_closed(agent: *u8, out_info: *u8): i32 { return BridgeAgentClosed(agent, out_info) }

/// Triggers an explicit garbage collection (`OCT_GC_MINOR`/`MAJOR`/`FULL`) and polls finalizers.
/// c-sig: oct_status (oct_agent *agent, uint32_t kind)
export extern oct_agent_gc(agent: *u8, kind: u32): i32 { return BridgeAgentGc(agent, kind) }

/// Reads live runtime statistics of `agent` into `out`.
/// c-sig: oct_status (oct_agent *agent, oct_stats *out)
export extern oct_agent_stats(agent: *u8, out_stats: *u8): i32 { return BridgeAgentStats(agent, out_stats) }

/// Begins executing `fn(ctx, agent)` on the agent's task and returns an `oct_run` ticket.
/// c-sig: oct_status (oct_agent *agent, oct_run_fn fn, void *ctx, oct_run *out_run)
export extern oct_run_begin(agent: *u8, fn_ptr: *u8, ctx: *u8, out_run: *u8): i32 { return BridgeRunBegin(agent, fn_ptr, ctx, out_run) }

/// Waits up to `timeout_ns` for the next event or final status of `run`.
/// c-sig: oct_status (oct_run run, uint64_t timeout_ns, oct_request *req)
export extern oct_run_next(run: u64, timeout_ns: u64, req: *u8): i32 { return BridgeRunNext(run, timeout_ns, req) }

/// Replies to a forwarded caller-thread callback request on `run`.
/// c-sig: oct_status (oct_run run, oct_status status)
export extern oct_run_reply(run: u64, status: i32): i32 { return BridgeRunReply(run, status) }

/// Detaches `run` so `on_done(ctx, status)` executes on the agent's task at completion.
/// c-sig: oct_status (oct_run run, oct_done_fn on_done)
export extern oct_run_detach(run: u64, on_done: *u8): i32 { return BridgeRunDetach(run, on_done) }

/// Opens a handle scope on the entered agent.
/// c-sig: oct_status (oct_agent *agent, oct_scope *out_scope)
export extern oct_scope_open(agent: *u8, out_scope: *u8): i32 { return BridgeScopeOpen(agent, out_scope) }

/// Closes `scope` in LIFO order, closing inner scopes and returning OCT_INVALID_ARGUMENT if out-of-order.
/// c-sig: oct_status (oct_agent *agent, oct_scope *scope)
export extern oct_scope_close(agent: *u8, scope_ptr: *u8): i32 { return BridgeScopeClose(agent, scope_ptr) }

/// Escapes one `oct_value` from `scope` into the enclosing scope.
/// c-sig: oct_status (oct_agent *agent, oct_scope *scope, oct_value val, oct_value *out)
export extern oct_scope_escape(agent: *u8, scope_ptr: *u8, val: u64, out_val: *u8): i32 { return BridgeScopeEscape(agent, scope_ptr, val, out_val) }

/// Classifies `val` into `oct_kind`.
/// c-sig: oct_status (oct_agent *agent, oct_value val, oct_kind *out)
export extern oct_value_kind(agent: *u8, val: u64, out_kind: *u8): i32 { return BridgeValueKind(agent, val, out_kind) }

/// Computes ECMA-262 `SameValue(a, b)`.
/// c-sig: oct_status (oct_agent *agent, oct_value a, oct_value b, bool *out)
export extern oct_same_value(agent: *u8, a: u64, b: u64, out_bool: *u8): i32 { return BridgeSameValue(agent, a, b, out_bool) }

/// Computes ECMA-262 `IsStrictlyEqual(a, b)` (`===`).
/// c-sig: oct_status (oct_agent *agent, oct_value a, oct_value b, bool *out)
export extern oct_strict_equals(agent: *u8, a: u64, b: u64, out_bool: *u8): i32 { return BridgeStrictEquals(agent, a, b, out_bool) }

/// Computes ECMA-262 `IsLooselyEqual(a, b)` (`==`).
/// c-sig: oct_status (oct_agent *agent, oct_value a, oct_value b, bool *out)
export extern oct_loose_equals(agent: *u8, a: u64, b: u64, out_bool: *u8): i32 { return BridgeLooseEquals(agent, a, b, out_bool) }

/// Performs ECMA-262 `ToBoolean(val)`.
/// c-sig: oct_status (oct_agent *agent, oct_value val, bool *out)
export extern oct_to_boolean(agent: *u8, val: u64, out_bool: *u8): i32 { return BridgeToBoolean(agent, val, out_bool) }

/// Performs ECMA-262 `ToNumber(val)` returning a Number `oct_value`.
/// c-sig: oct_status (oct_agent *agent, oct_value val, oct_value *out)
export extern oct_to_number(agent: *u8, val: u64, out_val: *u8): i32 { return BridgeToNumber(agent, val, out_val) }

/// Performs ECMA-262 `ToInt32(val)` returning an `int32_t`.
/// c-sig: oct_status (oct_agent *agent, oct_value val, int32_t *out)
export extern oct_to_int32(agent: *u8, val: u64, out_i32: *u8): i32 { return BridgeToInt32(agent, val, out_i32) }

/// Performs ECMA-262 `ToBigInt(val)` returning a BigInt `oct_value`.
/// c-sig: oct_status (oct_agent *agent, oct_value val, oct_value *out)
export extern oct_to_bigint(agent: *u8, val: u64, out_val: *u8): i32 { return BridgeToBigInt(agent, val, out_val) }

/// Performs ECMA-262 `ToString(val)` returning a String `oct_value`.
/// c-sig: oct_status (oct_agent *agent, oct_value val, oct_value *out)
export extern oct_to_string(agent: *u8, val: u64, out_val: *u8): i32 { return BridgeToString(agent, val, out_val) }

/// Performs ECMA-262 `ToObject(val)` returning an Object `oct_value`.
/// c-sig: oct_status (oct_agent *agent, oct_value val, oct_value *out)
export extern oct_to_object(agent: *u8, val: u64, out_val: *u8): i32 { return BridgeToObject(agent, val, out_val) }

/// Performs ECMA-262 `ToPropertyKey(val)` returning a String or Symbol `oct_value`.
/// c-sig: oct_status (oct_agent *agent, oct_value val, oct_value *out)
export extern oct_to_property_key(agent: *u8, val: u64, out_val: *u8): i32 { return BridgeToPropertyKey(agent, val, out_val) }

/// Pins `val` into a persistent strong `oct_global` handle.
/// c-sig: oct_status (oct_agent *agent, oct_value val, oct_global *out)
export extern oct_global_new(agent: *u8, val: u64, out_global: *u8): i32 { return BridgeGlobalNew(agent, val, out_global) }

/// Creates a weak `oct_global` referencing object `val` with optional `on_collect` callback.
/// c-sig: oct_status (oct_agent *agent, oct_value val, oct_weak_fn on_collect, void *ctx, oct_global *out)
export extern oct_global_new_weak(agent: *u8, val: u64, on_collect: *u8, ctx: *u8, out_global: *u8): i32 { return BridgeGlobalNewWeak(agent, val, on_collect, ctx, out_global) }

/// Reads `global_val` into a handle in the current scope.
/// c-sig: oct_status (oct_agent *agent, oct_global global_val, oct_value *out)
export extern oct_global_get(agent: *u8, global_val: u64, out_val: *u8): i32 { return BridgeGlobalGet(agent, global_val, out_val) }

/// Releases an explicit `oct_global` from inside or outside the agent.
/// c-sig: oct_status (oct_agent *agent, oct_global global_val)
export extern oct_global_free(agent: *u8, global_val: u64): i32 { return BridgeGlobalFree(agent, global_val) }

/// Creates a JS string from UTF-8 bytes, replacing invalid sequences with U+FFFD.
/// c-sig: oct_status (oct_agent *agent, const void *bytes, size_t len, oct_value *out)
export extern oct_string_new_utf8(agent: *u8, bytes: *u8, len: uint, out_val: *u8): i32 { return BridgeStringNewUtf8(agent, bytes, len, out_val) }

/// Creates a JS string from WTF-8 bytes preserving lone surrogates.
/// c-sig: oct_status (oct_agent *agent, const void *bytes, size_t len, oct_value *out)
export extern oct_string_new_wtf8(agent: *u8, bytes: *u8, len: uint, out_val: *u8): i32 { return BridgeStringNewWtf8(agent, bytes, len, out_val) }

/// Creates a JS string from UTF-16 code units.
/// c-sig: oct_status (oct_agent *agent, const void *units, size_t len, oct_value *out)
export extern oct_string_new_utf16(agent: *u8, units: *u8, len: uint, out_val: *u8): i32 { return BridgeStringNewUtf16(agent, units, len, out_val) }

/// Returns the UTF-16 code-unit length of string `val`.
/// c-sig: oct_status (oct_agent *agent, oct_value val, size_t *out_len)
export extern oct_string_length(agent: *u8, val: u64, out_len: *u8): i32 { return BridgeStringLength(agent, val, out_len) }

/// Returns a UTF-8 view into `val` (zero-copy when flat valid UTF-8, copied until scope close otherwise).
/// c-sig: oct_status (oct_agent *agent, oct_value val, const char **out_bytes, size_t *out_len)
export extern oct_string_view(agent: *u8, val: u64, out_bytes: *u8, out_len: *u8): i32 { return BridgeStringView(agent, val, out_bytes, out_len) }

/// Copies up to `cap` UTF-16 code units into `buf` and writes total length to `out_len`.
/// c-sig: oct_status (oct_agent *agent, oct_value val, uint16_t *buf, size_t cap, size_t *out_len)
export extern oct_string_copy_utf16(agent: *u8, val: u64, buf: *u8, cap: uint, out_len: *u8): i32 { return BridgeStringCopyUtf16(agent, val, buf, cap, out_len) }

/// Creates a new unique JS Symbol with optional `description` (`OCT_DEFAULT` / `undefined` for none).
/// c-sig: oct_status (oct_agent *agent, oct_value description, oct_value *out)
export extern oct_symbol_new(agent: *u8, description: u64, out_val: *u8): i32 { return BridgeSymbolNew(agent, description, out_val) }

/// Creates a JS BigInt from `sign` (`< 0` negative) and `limb_count` little-endian `uint64_t` limbs.
/// c-sig: oct_status (oct_agent *agent, int32_t sign, const uint64_t *limbs, size_t limb_count, oct_value *out)
export extern oct_bigint_new(agent: *u8, sign: i32, limbs: *u8, limb_count: uint, out_val: *u8): i32 { return BridgeBigIntNew(agent, sign, limbs, limb_count, out_val) }

/// Reads sign and up to `cap` little-endian limbs of BigInt `val`, writing total limb count to `out_count`.
/// c-sig: oct_status (oct_agent *agent, oct_value val, int32_t *out_sign, uint64_t *limbs, size_t cap, size_t *out_count)
export extern oct_bigint_read(agent: *u8, val: u64, out_sign: *u8, limbs: *u8, cap: uint, out_count: *u8): i32 { return BridgeBigIntRead(agent, val, out_sign, limbs, cap, out_count) }

/// Sets `val` as the pending JS exception on `agent`.
/// c-sig: oct_status (oct_agent *agent, oct_value val)
export extern oct_throw(agent: *u8, val: u64): i32 { return BridgeThrow(agent, val) }

/// Takes and clears the pending exception on `agent`, returning `undefined` when empty.
/// c-sig: oct_status (oct_agent *agent, oct_value *out)
export extern oct_take_exception(agent: *u8, out_val: *u8): i32 { return BridgeTakeException(agent, out_val) }

/// Reports whether an unhandled exception is pending on `agent`.
/// c-sig: oct_status (oct_agent *agent, bool *out)
export extern oct_exception_pending(agent: *u8, out_bool: *u8): i32 { return BridgeExceptionPending(agent, out_bool) }

/// Creates a native JS Error of `kind` (`OCT_ERROR_*`) with UTF-8 message `msg[0..len]`.
/// c-sig: oct_status (oct_agent *agent, oct_error_kind kind, const char *msg, size_t len, oct_value *out)
export extern oct_error_new(agent: *u8, kind: u32, msg: *u8, len: uint, out_val: *u8): i32 { return BridgeErrorNew(agent, kind, msg, len, out_val) }

/// Formats a human-readable UTF-8 description of JS error/value `val` into `buf[0..cap]`, writing full byte length to `out_len`.
/// c-sig: oct_status (oct_agent *agent, oct_value val, char *buf, size_t cap, size_t *out_len)
export extern oct_error_message(agent: *u8, val: u64, buf: *u8, cap: uint, out_len: *u8): i32 { return BridgeErrorMessage(agent, val, buf, cap, out_len) }

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + octavian.Layer() + inspector.Layer()
}
