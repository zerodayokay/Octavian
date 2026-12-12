# Embedding in Mk

The `octavian` package (`engine/api`) is Octavian's native Mk embedding API. It uses Mk's linear types, borrow checking, and compile-time code generation (`gen`) to eliminate handle leaks, use-after-GC bugs, and manual marshaling boilerplate with zero `unsafe` blocks in user code.

Add `octavian` as a dependency in your `pkg.mk`:

```go
const Package = pkg.Package(
    name: "my_runtime",
    deps: [
        pkg.Dep(name: "octavian", path: "../Octavian/engine/api"),
    ],
    mk: "0.11",
)
```

## Engine, Cluster, and Inside lifecycle

Octavian enforces structured lifecycles using linear types (`Engine`, `Cluster`) and scoped entry (`Inside`):

1. **`octavian.Run[S](a, io, options, state, body)`** (or `octavian.RunWithHeap` for multi-agent clusters) starts the process-wide `Engine`, launches the watchdog and GC helper carriers, runs `body(mut eng, &root_scope, state)`, and waits for all tasks to finish before releasing OS resources. Only one `Engine` may be live in a process at a time.
2. **`e.NewCluster(a, opts)`** creates a linear `Cluster` configured by `octavian.ClusterOptions` (`preset`, `lockdown`, `shared_memory`, `agents_module`, `experimental_structs`, `proposals`, `regex_step_limit`, `spectre_index_mask`, `mutex_policy`, `tier_mode`). Always consume it with `cl.Close(e)`.
3. **`cl.Enter(&*e, a, seed, mut ctx, body)`** enters an agent and passes a mutable `octavian.Inside` handle to `body(w: mut Inside, ctx: mut C)`. Variants include:
   - `cl.EnterWithHooks(&*e, a, seed, hooks, mut ctx, body)` — pre-installs `EnterHooks` (`event_loop`, `module_hooks`, `promise_rejection`, `buffer_host`) whose `dyn.SharedRef` host state strictly outlives `Inside`.
   - `cl.EnterWithHooksAndTimeout(&*e, a, seed, hooks, timeout_ms, mut ctx, body)` — installs the same hooks and enforces a watchdog deadline in milliseconds. Pass `octavian.NoEnterHooks` for an empty bundle. A zero timeout disables the watchdog. If the engine cannot reserve a watchdog slot for a nonzero timeout, entry fails.
   - `cl.EnterFromSnapshot` / `cl.EnterFromPreparedSnapshot` — boots the realm from a verified `"OCTI"` snapshot.

### Evaluating scripts and inspecting results

Inside an agent callback (`w: mut octavian.Inside`):

- `w.Eval(name, src): EvalError!Value` — compiles and runs a classic JavaScript or TypeScript script.
- `w.EvalModule(name, src, mod_id)` / `w.ImportModule(specifier)` / `w.DynamicImport(specifier, options)` — evaluates or imports ES/TS/JSON modules.
- `w.MicrotaskCheckpoint()` / `w.DrainMicrotasks()` — drains pending Promise reaction jobs and polls external buffer finalizers.
- `w.TakeException()` and `w.Describe(a, val)` — retrieves and formats a pending JavaScript exception as `ExceptionInfo(error_type, message)`.
- `w.GlobalObject()`, `w.GetGlobal(name)`, `w.SetGlobal(name, val)`, `w.GetPropertyNamed(obj, name)`, `w.SetPropertyNamed(obj, name, val)` — inspects and defines JS properties safely across moving GC.
- `w.NewJsString(text)` and `w.ReadJsString(a, val)` — creates and reads UTF-8 strings.

JavaScript `import()` waits for top-level `await` across the dependency graph. Repeated imports of a failed module reject with the original exception, including when the module threw before suspending. The same rule applies to `w.ImportModule`. The resolver must return a distinct canonical module ID to load a replacement after evaluation fails. Use dynamic import and drain jobs when you need to observe asynchronous completion.

## Binding host functions (`gen octavian.Bind`)

`gen octavian.Bind(Fn)` inspects a free Mk function at compile time and emits:

- `<Fn>Desc: octavian.HostFnDesc` — metadata (`arity`, `may_throw`, `may_collect`, `may_run_script`, `fast_ok`).
- `<Fn>Slow(env: mut octavian.NativeEnv, fp: u64): u64` — full JS-callable marshaling wrapper.
- `<Fn>Binding(): octavian.HostFnBinding` and `<Fn>SyncBinding(): octavian.SyncHostFnBinding`.
- `<Fn>Fast(...)` — direct unboxed fast-call entry when the signature uses only scalar types (and optional `&octavian.Heap`) and cannot throw or collect.

Supported parameter types: `bool`, `i32`, `u32`, `i64`, `u64`, `f64`, `octavian.JsValue`, `str`, `[]u8`, `octavian.SharedBytes`, `&octavian.Heap`, and `mut octavian.NativeEnv`.

Supported return types: `void`, `bool`, `i32`, `u32`, `i64`, `u64`, `f64`, `octavian.JsValue`, `str`, `[]u8`, or fallible `octavian.HostThrow!T` / `octavian.Throw!T`.

```go
import octavian

Checksum(bytes: []u8): u32 {
    var acc: u32 = 0
    for b in bytes {
        acc = acc *% 31 +% u32(b)
    }
    return acc
}

gen octavian.Bind(Checksum)

Divide(a: f64, b: f64): octavian.HostThrow!f64 {
    if b == 0.0 {
        fail octavian.HostThrow(kind: octavian.ErrorKind.RangeError, msg: "division by zero")
    }
    return a / b
}

gen octavian.Bind(Divide)
```

Register bindings before entering agents with `cl.RegisterHostFunction(ChecksumBinding())`, or dynamically inside an entered agent with `w.DefineSyncHostFunction(ChecksumSyncBinding())` / `w.DefineHostFunction(name, binding)`.

### Compile-time safety rules

- A `[]u8` parameter borrows live cage bytes zero-copy from an unshared, attached `ArrayBuffer`, `TypedArray`, or `DataView`. `gen octavian.Bind` rejects `[]u8` at compile time if the function also takes `mut octavian.NativeEnv` (because running script or triggering GC could move or detach the backing store).
- For `SharedArrayBuffer` arguments, accept `octavian.SharedBytes` instead of `[]u8`.
- For blocking OS work that should not stall Mk's scheduler carriers, use `gen octavian.BindBlocking(Fn)`. Blocking functions accept only copied value types (`bool`, `i32`, `u32`, `i64`, `u64`, `f64`, `str`, `[]u8`) and refuse `Heap`, `Roots`, `Local`, `Ref`, and `SharedBytes` at compile time.

## Native host classes (`gen octavian.Class`)

`gen octavian.Class(MyStruct)` builds high-speed, GC-safe native host objects backed directly by `InstanceNativeClass` cells inside the cage — ideal for DOM nodes, streams, sockets, and handles.

### Allowed fields and safety checks

`gen octavian.Class` inspects your struct (and any embedded `base: ParentStruct` first field) and rejects raw pointers, borrowed references, slices, and `str` at compile time. Use:

- `octavian.Member[T]` — strong JS-heap reference stored in an inline slot, traced and updated automatically by Halo moving GC.
- `octavian.WeakMember[T]` — weak JS-heap reference backed by a Halo `WeakRef` cell, automatically cleared to `undefined` when its referent is collected and skipped by strong tracing.
- `octavian.External[T]` — 64-bit non-JS host handle word stored in an untraced internal header slot.
- Plain scalar fields (`bool`, `i32`, `u32`, `f64`, etc.).

### Inline `BrandSlot` accessors

Annotate fields with `/// get: <prop>` and/or `/// set: <prop>` doc directives to emit `BrandSlot` descriptors. `octavian` assigns contiguous DFS brand ranges (`BrandRange(min, max)`) across the registered class hierarchy so receiver brand checks execute in O(1) and throw `TypeError` on invalid receivers.

```go
import octavian

struct Node {
    /// get: parent
    /// set: parent
    parent: octavian.WeakMember[octavian.ObjTag]
    /// get: firstChild
    /// set: firstChild
    first_child: octavian.Member[octavian.ObjTag]
    handle: octavian.External[u64]
}

gen octavian.Class(Node)
```

`gen octavian.Class(Node)` emits `NodeBrandSlots`, `NodeTrace` (an iterative, stack-overflow-free `EmbedderVisitor` trace function), and `NodeClassDesc()`.

### Registration and allocation

Inside an agent (`w: mut octavian.Inside`):

- `w.RegisterNativeClasses(a, descs)` — registers a hierarchy batch atomically (computing DFS brand ranges once), or `w.RegisterNativeClass(desc)` for a single class.
- `w.SealNativeClassHierarchy()` — seals existing parents against late subclassing.
- `w.AllocNativeInstance(class_id, ext_handle)` — allocates in the nursery.
- `w.AllocOldNativeInstance(class_id, ext_handle)` — pre-tenures directly into old space (`AllocOld`), skipping nursery promotion for long-lived objects such as DOM nodes or sockets.
- `w.NativeClassId(val)`, `w.NativeIsInstance(val, class_id)`, `w.NativeGetSlot(obj, slot)`, `w.NativeSetSlot(obj, slot, val)`, `w.NativeExternalHandle(obj)`, and `w.TraceNativeGraph(root)`.

## JSON at the host boundary

Use `Inside.ParseJsonUtf8` when the host already has a byte slice. Invalid UTF-8 raises a JavaScript `SyntaxError`. For a response, pass the value and a mutable `List[u8]` to `Inside.StringifyJsonUtf8To`. This appends to the list, so record its length before the call if the buffer also contains a protocol header.

| Result | What the host should do |
|---|---|
| `true` | Send the bytes added since the saved length. |
| `false` | The top-level value has no JSON representation, as with `undefined`. The buffer is unchanged. Decide how your protocol represents an absent body. |
| Error | The call leaves the buffer unchanged. Handle termination or take the pending exception with `TakeException`. |

Serialization can call JavaScript through getters, proxies and `toJSON`. Follow the same rooting rules as for script execution.

## Zero-copy binary I/O buffers

Octavian provides zero-`unsafe` buffer views and lifecycle-managed external buffers on `Inside`:

| Method | Behavior |
|---|---|
| `w.BytesView(val): ?[]u8 from self` | Returns a borrow-checked, zero-copy `[]u8` slice directly over an attached, unshared `ArrayBuffer`, `TypedArray`, or `DataView`. Returns `none` for detached buffers or `SharedArrayBuffer`. |
| `w.WriteBufferBytes(val, offset, src): bool` | Bulk-copies `src` directly into an unshared buffer or view at `offset`. |
| `w.SharedBytesView(val): ?SharedBytes from self` | Returns a tear-free `SharedBytes` view over a `SharedArrayBuffer` (or view over one), exposing aligned `LoadU8/16/32/64`, `StoreU8/16/32/64`, `LoadSeqCstU*`, and `StoreSeqCstU*`. |
| `w.NewArrayBuffer(len)` / `w.NewArrayBufferFromBytes(data)` / `w.NewUint8Array(len)` / `w.NewSharedArrayBuffer(len)` | Allocates JS buffers and typed arrays directly. |
| `w.NewExternalArrayBuffer(data, host, ctx, on_finalize)` | Creates an `ArrayBuffer` backed by `data` and guarantees `on_finalize(host, ctx, byte_len)` runs **exactly once** on host detach, JS `ArrayBuffer.prototype.transfer()`, Halo GC collection, or agent teardown. |
| `w.AdoptBuffer(buf, alloc, host, ctx, on_finalize)` | Adopts an owned `HeapList[u8]`, freeing it on success and leaving ownership with the caller on failure. |
| `w.DetachArrayBuffer(ab)` / `w.PollBufferFinalizers()` | Detaches an unshared buffer and runs due finalizers immediately. |

## Promises, event loop, and AsyncContext

### Linear `PromiseHandle`

Host-created Promises use a linear, moving-GC-safe `octavian.PromiseHandle` backed by generation-tagged root pins:

```go
h := try w.NewPromise()
js_promise := w.PromiseValue(&h)
// ... hand js_promise to script ...
try w.ResolvePromise(&h, result_val)   // or w.RejectPromise(&h, err_val)
w.ReleasePromise(h)                    // consumes linear handle
```

Inspect any JS Promise with `w.PromiseState(val)` (`Pending`, `Fulfilled`, `Rejected`) and `w.PromiseResult(val)`.

### `EnterHooks`, `HostEventLoopHooks`, and `AsyncContext`

Pass `octavian.EnterHooks` to `Cluster.EnterWithHooks` so host state (`std.dyn.SharedRef`) outlives `Inside` cleanly:

- **`HostEventLoopHooks`:**
  - `wake` — wakes an external OS event loop (`IOCP`, `io_uring`, `kqueue`, `epoll`) when microtasks or async work arrive.
  - `on_enqueue_microtask` — invoked whenever a microtask is enqueued.
  - `drain_microtasks` — optional host-driven microtask checkpoint override.
  - `async_context_snapshot`, `async_context_enter`, `async_context_leave` — captures and restores opaque 64-bit host `AsyncContext` tokens across Promise reactions and `w.EnqueueJob(job)`.
- **`PromiseRejectionHooks`:** Receives `RejectionOpReject` (unhandled rejection) and `RejectionOpHandle` (late handler attached) notifications.

Inside an agent, `w.DrainMicrotasks()`, `w.HasPendingMicrotasks()`, `w.PendingMicrotaskCount()`, `w.WakeEventLoop()`, `w.SnapshotAsyncContext()`, `w.EnterAsyncContext(tok)`, and `w.LeaveAsyncContext(prior)` drive the loop explicitly.

## ES module loader and CSP hooks

Install `octavian.HostModuleHooks` via `EnterHooks.module_hooks` or `w.SetHostModuleHooks`:

- `resolve_module(host, ctx, env, referrer_id, spec, attrs, mut out_id)` — maps a module specifier and import attributes to a canonical `u32` module ID.
- `load_module(host, ctx, env, mod_id, mut payload)` fills a fresh `octavian.HostModuleSource`. Append source bytes to `payload.bytes` and optionally a UTF-8 display path to `payload.name` for stack traces, diagnostics and profiles. Set `payload.kind` to `octavian.HostModuleKind.Js` (the default), `.Ts`, `.Tsx`, `.Json` or `.Luma`. The numeric module ID controls identity. The buffers live only for the load.
- `init_import_meta(host, ctx, env, mod_id, meta_obj)` — populates `import.meta` properties (for example `import.meta.url`).
- `import_dynamic(host, ctx, env, referrer_id, spec, options)` — handles dynamic `import()`, returning a JS Promise.
- `ensure_can_compile_strings(host, ctx, env, src, is_direct_eval)` — enforces Content Security Policy (`eval()` and `new Function()`); return `HostModuleStatus.Throw` to reject dynamic code compilation.

## Stepping debugger and profiler

### Stepping debugger

`octavian.DebuggerSession` drives source-level debugging with automatic per-function JIT invalidation:

- `w.CompileScriptDebug(mut dbg, url, src)` compiles a script and tracks its source map and function range.
- `w.SetBreakpointByUrl(mut dbg, url, line, col)` invalidates any live `Glint`/`Helios` code for the target function back to `Ray` before patching a debug bytecode copy. `RemoveBreakpointInEnv` restores JIT eligibility once breakpoints are retired.
- Implement `octavian.DebugEnvHandler` (`OnPauseEnv`) returning `DebugAction.Continue`, `StepInto`, `StepOver`, `StepOut`, or `Abort`, and run with `w.RunScriptDebugEnv` / `w.EvalDebugEnv`.

For remote Chrome DevTools Protocol sessions, `oct_inspector.inspector.CdpSession` (`engine/inspector`) implements the CDP `Runtime`, `Debugger`, `Profiler`, and `HeapProfiler` domains over any transport sink.

### CPU and heap profiling

The `octavian.profiler` submodule (`engine/api/profiler`) provides:

- `SamplerSession` with `SamplerMode.Auto`, `SamplerMode.Preemptive` (OS carrier sampling on Windows), and `SamplerMode.Cooperative` (safepoint sampling), producing Chrome `.cpuprofile` and folded-stack outputs.
- Chunked `.heapsnapshot` streaming via the `SnapshotWriter` interface (`WriteChunk(chunk: []u8): bool`) so large heaps stream directly to disk or a socket without buffering the full JSON graph in memory.

## Choosing what to cache

| If the host needs to reuse… | Use |
|---|---|
| Compiled code before initialization | `CompileToLuma` and `VerifyLuma`. Evaluate scripts with `Inside.EvalLuma` and load modules with `Inside.LoadLumaModule(bytes, mod_id)`. Use `0` for anonymous modules or the same ID returned by the resolver for circular imports. |
| An application after initialization | `CaptureAppSnapshot` with an initialization script, then prepare the snapshot once and enter it with `Cluster.EnterFromPreparedSnapshotWithHooks`. |
| A live agent between requests | Inspect `Inside.IdleCommittedBytes`. Call `Inside.TrimIdle` at a quiet point if returning memory is worth the collection and subsequent page commitments. |

Keep the source available. A cache entry that fails verification needs to be rebuilt. Recreate host resources and callbacks when restoring an application.

## `"OCTI"` snapshots

Regenerate app snapshots and bytecode caches when upgrading from 0.5.1-prealpha.3. The new module entry points and evaluation state require Lumen format 4 and app code bundle version 2.

Capture a verified boot snapshot once and reuse it across agent entries:

```go
opts := octavian.ClusterOptions.Default()
snap_bytes := try octavian.CaptureBootSnapshot(mut *e, a, opts)
prep := try octavian.PrepareBootSnapshot(a, snap_bytes, opts)

var cl := try e.NewCluster(a, opts)
_ = try cl.EnterFromPreparedSnapshot(&*e, a, &prep, none, mut ctx, EvalInside)
cl.Close(e)
```

`octavian.VerifyBootSnapshot(bytes, opts)` validates header magic, version, ABI/feature fingerprint, and BLAKE3 checksum without allocating heap state.
