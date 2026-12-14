# Caches and snapshots

A server that always runs the same pricing module has two opportunities to reuse work. It can cache the compiled module, or it can initialize the price list once and start each agent with its own copy of that state.

| | LUMA | OCTI |
|---|---|---|
| Saves | Bytecode, constants and module metadata | A graph of reachable realm objects, its code and relocation records |
| Useful when | Each run needs fresh initialization | Initialization is expensive and the result can be copied |
| Entry point | `Inside.EvalLuma` | `Cluster.EnterFromSnapshot` |
| When the format changes | Recompile from source | Rerun the initializer and capture again |

Keep the input source and build settings alongside either artifact. Use bytes produced by your own build. A checksum detects corruption. Anyone who can replace the bytes can replace a checksum too.

## Cache compiled code

`octavian.CompileToLuma` takes an arena, a source name, source text, a module flag and JSX settings. You can compile without starting an engine. Use the same parse goal and transform settings as a source run.

When a compile fails on its source, the error's kind is `ParseFailed` or `CompileFailed`, and `err.diag` says where and why. Print it as `{err.diag.ModuleName()}:{err.diag.line}:{err.diag.column}: {err.diag.message}`. For `ParseFailed`, these are the name, position and message a source run's SyntaxError gives. For `CompileFailed`, the message is the code generator's. As in a source run, a source name that is empty or holds a control character or line break shows as `<script>`. The column counts UTF-16 code units, and `line` is 0 when there is no position. The name keeps at most the first `LumaDiagNameBytes` bytes.

`VerifyLuma` checks the envelope, including its version, build ID, lengths and checksum. The loader also verifies the instructions before executing them. `EvalLuma` returns a script's completion value or a module's namespace. `LoadLumaModule` requires module bytecode and takes the host's module ID.

`CompileToLumaWithTypeIndex` also lowers `schema<T>()` calls whose types live in other files. It reads their summaries from a `TypeSummaryIndex`. The envelope's cache key covers only what that lowering read: the module IDs it resolved and the summaries it loaded. You can give every compile one index for the whole project. Adding or editing a file that a module never consulted leaves the module's bytes unchanged. That key is known only after the source is parsed, and the envelope stores only its digest, so a host cannot tell whether a cached compile against an index is still current without parsing the source again.

To share that index between threads, build it once and call `Freeze`. The `FrozenTypeSummaryIndex` it returns can't change and is `Share`, so tasks on any thread can compile against it at once with `CompileToLumaWithFrozenIndex`. Its bytes live in the arena you passed to `Freeze`. `TypeSummaryIndex.Over` layers a per-compile builder over a frozen index, and the builder's own registrations take precedence.

Keep the bytes in a host arena while loading. On a cache miss or incompatible envelope, compile the original source. On a JavaScript exception, report the failure. Retrying the source after the program started could run its side effects twice.

See [the public cache API](../engine/api/luma.mk) and [the repeated-evaluation benchmark](../tests/bench/embed/main/main.mk).

## Capture an initialized realm

Make the values you need reachable from the global object. For example, this initializer leaves a function that closes over the tax amount.

```js
globalThis.taxed = (tax => price => price + tax)(2)
```

In Mk, use `Cluster.CaptureAppSnapshotWith` to initialize a fresh realm in a callback, or `Inside.CaptureSnapshot` for an idle single-agent realm. Finish the script and drain microtasks first. Keep open sockets, native pointers and secrets out of the initializer. A capture doesn't preserve a running call stack, agent handles or outstanding I/O.

Use `Cluster.PrepareSnapshot` to verify and decode once. Keep the original bytes and the preparation arena alive while calling `EnterFromPreparedSnapshot`. Each entry gets its own objects. Mutating a price in one agent can't change a later agent's starting price. For a single entry, `EnterFromSnapshot` handles preparation for you.

The fingerprint includes the engine layout, selected features and the cluster's registered host functions. Register the same bindings in the same order before restoring an app image. If the host uses native classes, review [class rebinding](../engine/api/snapshot_app.mk) before exposing them to script.

## Round-trip an image in C

1. Inside `oct_agent_run`, evaluate the initializer, run `oct_microtask_checkpoint` and call `oct_image_capture(agent, 0, writer, ctx)`. Copy the bytes in the writer before returning. Check its status.
2. Release the agent. Create a zeroed `oct_agent_options`, set `size`, `snapshot` and `snapshot_len` and pass it to `oct_agent_new`. Keep the byte buffer valid until that call returns.
3. The host can now free its buffer. In a new callback, evaluate `taxed(40)`. A successful restore produces `42`.

A busy stack or pending jobs cause `OCT_BUSY`. The bridge declines capture of additional realms, C bindings, native classes and live external buffers. A missing pointer or mismatched length is an invalid argument. Bad image bytes, including a checksum mismatch, produce `OCT_VERSION` on entry.

The [round-trip test](../tools/abitest/c/abitest_host.h) clears the source buffer and forces a full collection before calling the restored function. It also tries a truncated header and a changed payload byte.
