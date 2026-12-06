# Embedding in C

Octavian ships a complete, versioned C11 ABI in [`engine/capi/octavian.h`](../engine/capi/octavian.h) with **159 exported functions** (`OctAbiVersion` plus 158 `oct_*` entry points) and inline helpers. It is designed for C, C++, Rust, and Zig hosts, covering both Node/Bun-style runtimes and multi-realm browser engines.

## Building and linking

Build both the shared and static libraries from the workspace root:

```sh
mk build -j 4 --release ./engine/capi
```

This produces:

- **Shared library:** `octavianjs.dll` + `octavianjs.lib` on Windows (`liboctavianjs.so` on Linux, `liboctavianjs.dylib` on macOS).
- **Static library:** `octavianjs_static.lib` on Windows (`liboctavianjs_static.a` on POSIX).
- **Public header:** `engine/capi/octavian.h` (generated from `engine/capi/capi/api*.mk` and checked against Clang C11 by `oct_header check`).

When linking statically, define `OCT_STATIC` before including `octavian.h`:

```sh
# Dynamic link
clang -std=c11 app.c -Iengine/capi -L. -loctavianjs -o app

# Static link
clang -std=c11 -DOCT_STATIC app.c -Iengine/capi -L. -loctavianjs_static -o app
```

## ABI conventions

### Process runtime initialization

Before calling any `oct_*` API, initialize the hosted Mk runtime once with `oct_mk_start`, and shut it down before process exit with `oct_mk_stop`:

```c
oct_mk_options mk_opts = { .carriers = 0, .stack_reserve = 0 };
if (oct_mk_start(&mk_opts) != 0) { /* handle startup failure */ }
/* ... use Octavian ... */
oct_mk_stop();
```

`carriers = 0` and `stack_reserve = 0` select the runtime defaults.

### Status codes

Every API function returns an `oct_status` (`int32_t`):

| Constant | Value | Meaning |
|---|---:|---|
| `OCT_OK` | 0 | Succeeded. |
| `OCT_THROWN` | 1 | JavaScript exception is pending on the agent (inspect with `oct_take_exception`). |
| `OCT_TERMINATED` | 2 | Agent was terminated by watchdog deadline or `oct_agent_terminate`. |
| `OCT_CLOSED` | 3 | Handle has already been closed or released. |
| `OCT_OUT_OF_MEMORY` | 4 | Memory allocation failed. |
| `OCT_INVALID_ARGUMENT` | 5 | Null pointer, bad option value, or invalid handle. |
| `OCT_WRONG_AGENT` | 6 | Value or handle belongs to a different agent. |
| `OCT_BUSY` | 7 | Agent is already running another turn. |
| `OCT_NOT_INSIDE` | 8 | Inside-only API called outside an active `oct_agent_run` / `oct_run_begin` turn. |
| `OCT_UNSUPPORTED` | 9 | Unsupported operation (such as creating a second concurrent `oct_engine`). |
| `OCT_VERSION` | 10 | Struct `.size` or `.abi_version` mismatch. |
| `OCT_WOULD_BLOCK` | 11 | Non-blocking wait would block. |
| `OCT_TIMEOUT` | 12 | `oct_run_next` / `oct_agent_run` timeout expired. |

### Struct-size versioning

Every options and descriptor struct (`oct_engine_options`, `oct_cluster_options`, `oct_agent_options`, `oct_stats`, `oct_property_descriptor`, `oct_fn_descriptor`, `oct_class_descriptor`, `oct_hooks`, etc.) starts with `uint32_t size`. Zero-initialize structs and set `.size = sizeof(s)`. `oct_engine_options` also carries `.abi_version = OCT_ABI_VERSION` (`1`), checkable at runtime via `OctAbiVersion()`. Passing `NULL` for optional structs uses defaults.

## Lifecycle & execution model

1. **Engine:** `oct_engine_new(&eo, &engine)` / `oct_engine_free(engine)`. Optional process crash hook via `oct_set_crash_hook`.
2. **Cluster:** `oct_cluster_new(engine, &co, &cluster)` / `oct_cluster_free(cluster)`. Select `OCT_CLUSTER_COMPACT` (default) or `OCT_CLUSTER_BROWSER_SITE`, `lockdown`, and `shared_memory`.
3. **Agent:** `oct_agent_new(cluster, &ao, &agent)` / `oct_agent_release(agent)`. Control execution from any thread with `oct_agent_set_deadline`, `oct_agent_terminate`, `oct_agent_request_interrupt`, `oct_agent_post`, `oct_agent_closed`, `oct_agent_gc` (`OCT_GC_MINOR`, `OCT_GC_MAJOR`, `OCT_GC_FULL`), and `oct_agent_stats`.
4. **Entering an agent:** Run C code inside the agent using the inline convenience wrapper `oct_agent_run(agent, fn, ctx, timeout_ns, &out_run)` (built on `oct_run_begin`, `oct_run_next`, `oct_run_reply`, and `oct_run_detach`). Host callbacks requested with `OCT_FN_CALLER_THREAD` are forwarded cleanly back onto the caller's C thread through `oct_run_next` / `oct_run_reply`.
5. **Handle scopes:** Inside an agent turn, open a handle scope with `oct_scope_open(agent, &scope)` and close it with `oct_scope_close(agent, &scope)` (moving a return value to the enclosing scope with `oct_scope_escape`). For values that outlive a turn, create persistent handles with `oct_global_new` / `oct_global_new_weak` / `oct_global_get` / `oct_global_free`.

## API surface overview

| Group | Key functions |
|---|---|
| **Inline values** | `oct_value_undefined`, `oct_value_null`, `oct_value_bool`, `oct_value_int32`, `oct_value_double`, `oct_value_get_double`, `oct_value_get_bool`, `oct_value_kind` |
| **Equality & conversions** | `oct_same_value`, `oct_strict_equals`, `oct_loose_equals`, `oct_to_boolean`, `oct_to_number`, `oct_to_int32`, `oct_to_bigint`, `oct_to_string`, `oct_to_object`, `oct_to_property_key` |
| **Strings, symbols, BigInts** | `oct_string_new_utf8`, `oct_string_new_wtf8`, `oct_string_new_utf16`, `oct_string_length`, `oct_string_view`, `oct_string_copy_utf16`, `oct_symbol_new`, `oct_bigint_new`, `oct_bigint_read` |
| **Exceptions** | `oct_throw`, `oct_take_exception`, `oct_exception_pending`, `oct_error_new`, `oct_error_message` |
| **Objects & arrays** | `oct_object_new`, `oct_array_new`, `oct_array_length`, `oct_get`, `oct_set`, `oct_get_index`, `oct_set_index`, `oct_has`, `oct_has_own`, `oct_delete`, `oct_define_property`, `oct_get_own_property`, `oct_own_keys`, `oct_get_prototype`, `oct_set_prototype`, `oct_prevent_extensions`, `oct_is_extensible`, `oct_freeze`, `oct_seal`, `oct_instance_of` |
| **Scripts & functions** | `oct_eval`, `oct_call`, `oct_construct`, `oct_function_new`, `oct_script_compile`, `oct_script_run`, `oct_script_free` |
| **Buffers & shared memory** | `oct_arraybuffer_new`, `oct_arraybuffer_new_external`, `oct_arraybuffer_data`, `oct_arraybuffer_detach`, `oct_poll_buffer_finalizers`, `oct_sharedarraybuffer_new`, `oct_shared_load`, `oct_shared_store`, `oct_shared_cas`, `oct_typedarray_new`, `oct_typedarray_info`, `oct_dataview_new` |
| **Promises & event loop** | `oct_promise_new`, `oct_promise_resolve`, `oct_promise_reject`, `oct_promise_state`, `oct_microtask_checkpoint`, `oct_context_stack_empty`, `oct_set_event_loop_hooks`, `oct_set_promise_rejection_hook`, `oct_async_context_snapshot`, `oct_async_context_enter`, `oct_async_context_leave` |
| **ES modules & CSP** | `oct_module_compile`, `oct_module_link`, `oct_module_evaluate`, `oct_module_namespace`, `oct_module_free`, `oct_module_load_finish`, `oct_eval_module`, `oct_import_module`, `oct_set_module_hooks`, `oct_set_ensure_can_compile_strings_hook` |
| **Native classes** | `oct_cluster_register_class`, `oct_class_register_batch`, `oct_native_new`, `oct_alloc_old`, `oct_native_external`, `oct_native_get_slot`, `oct_native_set_slot`, `oct_member_get`, `oct_member_set`, `oct_visit` |
| **Browser realms & security** | `oct_realm_new`, `oct_realm_global`, `oct_current_realm`, `oct_realm_set_host_data`, `oct_realm_get_host_data`, `oct_realm_set_origin_key`, `oct_window_proxy_new`, `oct_window_proxy_swap`, `oct_agent_set_hooks`, `oct_realm_set_hooks`, `oct_prepare_to_run_script`, `oct_clean_up_after_running_script`, `oct_entry_realm`, `oct_incumbent_realm`, `oct_skip_incumbent_add`, `oct_active_script`, `oct_push_script_context`, `oct_pop_script_context` |
| **Serialization & snapshots** | `oct_serialize`, `oct_deserialize`, `oct_image_capture`, `oct_image_load`, `oct_image_map`, `oct_image_free` |
| **Inspector, debugger, profiler** | `oct_inspector_connect`, `oct_inspector_dispatch`, `oct_inspector_close`, `oct_debugger_attach`, `oct_debugger_detach`, `oct_debugger_set_breakpoint`, `oct_debugger_remove_breakpoint`, `oct_debugger_step`, `oct_debugger_resume`, `oct_profiler_start`, `oct_profiler_stop`, `oct_heap_snapshot`, `oct_alloc_tracking`, `oct_trace_events` |

## Complete C11 example

This example registers a C host function on `globalThis`, calls it from JavaScript, and prints the returned value:

```c
#include <stdio.h>
#include <string.h>
#include "engine/capi/octavian.h"

static oct_status host_mul(
    void *ctx,
    oct_agent *agent,
    oct_value this_val,
    const oct_value *args,
    size_t argc,
    oct_value *out
) {
    (void)ctx;
    (void)this_val;
    double a = 0.0, b = 0.0;
    if (argc < 2 ||
        oct_value_get_double(args[0], &a) != OCT_OK ||
        oct_value_get_double(args[1], &b) != OCT_OK) {
        oct_value err = oct_value_undefined();
        const char msg[] = "hostMul expects two numbers";
        if (oct_error_new(agent, OCT_ERROR_TYPE, msg, sizeof(msg) - 1, &err) == OCT_OK) {
            oct_throw(agent, err);
        }
        return OCT_THROWN;
    }
    *out = oct_value_double(a * b);
    return OCT_OK;
}

static oct_status run_script(void *ctx, oct_agent *agent) {
    double *result = (double *)ctx;
    oct_scope scope;
    oct_status st = oct_scope_open(agent, &scope);
    if (st != OCT_OK) return st;

    oct_realm *realm = NULL;
    oct_value global = oct_value_undefined();
    oct_value key = oct_value_undefined();
    oct_value fn = oct_value_undefined();
    oct_value out = oct_value_undefined();
    bool ok = false;

    const char fn_name[] = "hostMul";
    oct_fn_descriptor desc = {
        .size = sizeof(desc),
        .arity = 2,
        .name = fn_name,
        .name_len = sizeof(fn_name) - 1,
        .flags = OCT_FN_CALLER_THREAD,
    };

    st = oct_current_realm(agent, &realm);
    if (st == OCT_OK) st = oct_realm_global(agent, realm, &global);
    if (st == OCT_OK) st = oct_string_new_utf8(agent, fn_name, sizeof(fn_name) - 1, &key);
    if (st == OCT_OK) st = oct_function_new(agent, realm, &desc, host_mul, NULL, &fn);
    if (st == OCT_OK) st = oct_set(agent, global, key, fn, &ok);

    const char src[] = "hostMul(6, 7)";
    if (st == OCT_OK) st = oct_eval(agent, "main.js", 7, src, sizeof(src) - 1, &out);
    if (st == OCT_OK) st = oct_value_get_double(out, result);

    oct_scope_close(agent, &scope);
    return st;
}

int main(void) {
    oct_mk_options mk_opts = { .carriers = 0, .stack_reserve = 0 };
    if (oct_mk_start(&mk_opts) != 0) return 1;

    oct_engine *engine = NULL;
    oct_cluster *cluster = NULL;
    oct_agent *agent = NULL;
    oct_engine_options eo = { .size = sizeof(eo), .abi_version = OCT_ABI_VERSION };

    double value = 0.0;
    oct_status st = oct_engine_new(&eo, &engine);
    if (st == OCT_OK) st = oct_cluster_new(engine, NULL, &cluster);
    if (st == OCT_OK) st = oct_agent_new(cluster, NULL, &agent);
    if (st == OCT_OK) st = oct_agent_run(agent, run_script, &value, OCT_NO_TIMEOUT, NULL);
    if (st == OCT_OK) {
        printf("hostMul(6, 7) = %.0f\n", value);
    }

    if (agent) oct_agent_release(agent);
    if (cluster) oct_cluster_free(cluster);
    if (engine) oct_engine_free(engine);
    oct_mk_stop();
    return st == OCT_OK ? 0 : 1;
}
```
