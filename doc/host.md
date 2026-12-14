# Modules, jobs and deadlines

Suppose an order module imports a tax rate and waits for it before exporting the total. Three things can happen after the first call into the engine. The total may be ready, the import may have failed, or a promise may still be waiting on the host. Keep those outcomes separate.

## Give a module an identity

In Mk, `Inside.Eval` runs a classic script. `Inside.EvalModule` takes a display name, UTF-8 source and a module ID. Its result is the live namespace. An ID of `0` means anonymous source. If another module could import the entry through a cycle, use the same nonzero ID that your resolver returns for that entry.

A loader has two jobs.

1. `resolve_module` receives the importing module's ID, the specifier and the import attributes. It writes a canonical ID. Resolve equivalent paths to one ID so the module runs once.
2. `load_module` receives that ID. Fill `HostModuleSource.bytes` and choose `Js`, `Ts`, `Tsx`, `Json` or `Luma`. Set `name` to a UTF-8 label for diagnostics. The label doesn't affect identity.

Return `Ok` after filling the output. Return `Unsupported` to decline a request, `Throw` with a pending exception, or `Terminate` to stop execution. Check your import policy in the resolver, before handing content to the engine. The [hook definitions](../engine/exec/runtime/host_hooks.mk) specify the callback signatures.

For the shell's file rules, use `FsModuleHost`. Register the entry with `ResetRoot`, put `some(loader.Hooks())` in `EnterHooks.module_hooks` and evaluate the entry as `octavian.FsEntryId`. Keep the loader alive through entry and close it afterward. The [shell runner](../cmd/octavian/shell/run.mk) shows this sequence with and without a timeout.

## Finish a turn

After a script or host callback, call `Inside.MicrotaskCheckpoint`. It runs queued jobs, including promise reactions. A checkpoint can throw. An empty queue tells you that there are no more jobs to run right now. An outstanding network request can still settle a promise later.

For a named entry, call `Inside.ModulePending(id)` after the checkpoint. A true result includes waits in dependencies. A failed module can report its original exception here. An event loop can wait for I/O, deliver the result on the owning agent and checkpoint again. The shell has no external event loop to do that. It exits with status `1` if the entry is still waiting.

For an anonymous module, `Inside.EvalModuleAsync` returns a promise for its namespace. `Inside.DynamicImport` returns the same kind of result for a specifier resolved by the host.

### When a continuation hits the stack limit

A call to `next()` can reach the engine with enough stack for the method but too little for the generator body. If the body hasn't resumed, the caller can try again after unwinding. For an async generator the refused request rejects with `RangeError`.

A job that has already taken a suspended `await` off the queue cannot retry it. If the frame won't fit, the engine rejects the pending promise, closes the generator and settles the remaining requests in order. The [host regression test](../engine/api/tests_await_depth.mk) exercises both an async function and a generator with a second request waiting.

## Load from C

In ABI 2, `oct_eval_module` takes source and `oct_import_module` takes a specifier. Both return a promise through their output parameter on success. Check the call's status first. A syntax error in source can return `OCT_THROWN` before there is a promise to inspect.

Run `oct_microtask_checkpoint`, then read `oct_promise_state`. A fulfilled import normally yields its namespace. A rejected import yields its reason. A pending import needs more work from the host. Keep the promise in a global handle if you leave the scope.

`oct_set_module_hooks` installs two synchronous callbacks with a shared context. The resolver writes a UTF-8 key of up to 512 bytes. The loader writes JavaScript source. If the source exceeds the supplied capacity, set `*out_len` to the required byte count and return `OCT_OK` without writing past the buffer. The engine retries once with that capacity. These C hooks reject import attributes. The Mk loader also supports typed payloads and attribute policies.

The [C module tests](../tools/abitest/c/abitest_buffers_async.h) load a 32 KiB dependency, await its export, collect while a module is suspended and check a rejected evaluation.

## Run independent jobs in parallel

Start the engine once with `octavian.Run`. Each Mk task can borrow `&Engine` and call `EnterIsolated`. Give each task its own arena, module loader and callback state. The call opens a fresh cluster, installs the supplied hooks, invokes your callback and closes the cluster, including on errors. Pass a timeout in milliseconds to arm the engine watchdog.

Two jobs can import the same file without sharing a JavaScript global or a module instance. A second call also pays for a fresh cluster. Keep a cluster open for repeated calls when you want to reuse a realm or compiled code. A host function that waits for I/O still needs its own cancellation policy.

## Stop a run

Choose a deadline for the work and a wait limit for the caller separately.

| Operation | Unit | Effect |
|---|---|---|
| `Cluster.EnterWithHooksAndTimeout` | milliseconds | Arms the watchdog during entry. Zero leaves it disarmed. |
| `oct_agent_set_deadline` | nanoseconds from now | Takes the hard interval first, then the soft interval. Zero clears that deadline. |
| `oct_agent_run` | nanoseconds per wait | Limits how long the caller waits. `OCT_NO_TIMEOUT` waits for completion. |
| `oct_agent_terminate` | — | Requests termination on the agent. |

A soft deadline can raise a catchable `RangeError`. Use a hard deadline if the script must stop even after catching an exception. Engine checks run at safe points. A native callback doing blocking work needs its own cancellation mechanism.

For a finite C wait, pass an `oct_run *` as the last argument to `oct_agent_run`. On `OCT_TIMEOUT` the ticket still represents a live run. Keep the context alive. Call `oct_run_wait` again, or transfer completion to `oct_run_detach` with a callback. Check the result of detaching before giving up ownership. If you request termination, still account for completion before freeing the context.
