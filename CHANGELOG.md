# Changelog

All notable user-facing changes to Octavian are documented here.

## 0.5.1-prealpha.7

Source builds now use Mk `0.13.3` (`71112e7724eab13f06d63f8b284c9c8c380a7460`). This pre-alpha adds native macOS Apple Silicon (`aarch64-macos`) platform support and release packaging.

### macOS Apple Silicon (`aarch64-macos`)

- **Darwin virtual memory, clock, and thread backend (`engine/platform/macos`).** Adds a full macOS platform module (`mmap`/`mprotect`/`munmap`, 16 KiB Apple Silicon page-aligned `StdRegionOp`, `CLOCK_UPTIME_RAW`, `pthread_create`/`pthread_join`, crash-map file handles, and fault-safe stderr/exit) registered under `oct_perimeter` (`7` `unsafe` blocks), while gating x86 CPUID/XCR0 probes on `Target.arch == Arch.X64`.
- **Three-platform toolchain stamping and macOS CI/CD.** `MK_VERSION` and `oct_ci stamp` now carry `build_macos:`, CI builds and tests on `macos-15`, and releases ship ad-hoc signed `octavian-<version>-aarch64-macos.tar.gz` archives installed automatically by `install.sh`.

## 0.5.1-prealpha.6

Source builds now use Mk `0.13.2` (`dd366dddfaf1ce684e610a93e37f6ff106c6b503`). This pre-alpha fixes snapshot-restored string and prototype GC bookkeeping under concurrent load, refuses unsupported `@decorator` syntax explicitly, lets user-defined TypeScript types shadow built-in schema refinements, and adds host embedding helpers for caller module attribution and dedicated watchdog supervision.

### Snapshot restoration and garbage collection

- **Pretenure snapshot-restored strings and pin restored prototypes.** Non-atom flat strings restored from app snapshots are allocated directly in old/large space instead of the nursery, preventing dangling references during concurrent minor/public GC cycles. Restored custom prototype objects and `GlobalObject.SetPrototype` now maintain `pinned_count` on their owning blocks so old-space evacuation never relocates pinned prototypes.

### TypeScript and schema lowering

- **Reject `@decorator` syntax with `UnsupportedDecorator`.** Prism now reports an explicit parse diagnostic for TypeScript/ECMAScript decorators instead of silently erasing them.
- **User-defined types shadow built-in schema refinements.** Local type aliases and interfaces resolve before built-in refinement names in schema lowering, while explicit `velox/types` imports continue to resolve to refinements.

### Mk API and embedding

- **`NativeCallerModuleIdInEnv(env, fp)`** walks the active JS call stack (skipping classic script/bootstrap frames) and returns the nearest ES module's host module ID, allowing host natives to attribute calls across module boundaries.
- **`Engine.WatchdogIo(&self)`** exposes the engine's dedicated watchdog OS-thread `Io` handle so hosts can run request deadlines and OS signal watchers even when every shared scheduler carrier is saturated by stuck JS loops.

## 0.5.1-prealpha.5

Source builds now use Mk `0.13.0` (`c20b527dbdcfff534ad53ce8b3353ee9a53fb949`). This pre-alpha adds concurrent isolated cluster execution, opt-in TypeScript annotation metadata, shape-sweep cache invalidation for long-running hosts, richer LUMA compile diagnostics, and hot-path runtime optimizations.

### Before upgrading a host

- **Name `diag` when you build or match a `LumaError`.** A `LumaError` now has a `diag` field as well as `kind`. Code that constructs one with `kind` alone, or destructures one by its fields, no longer compiles. Use `LumaError.Of(kind)` to construct one without a diagnostic. A `LumaError` is now 304 bytes.
- **Pass the type dependencies to `cache.KeyOf`.** It takes a `type_deps: &prism.VxTypeDeps` argument. Pass `&prism.VxNoTypeDeps` for a compile without a type index.

### Mk API and embedding

- **`Engine.EnterIsolated` runs independent host jobs in parallel.** Any task borrowing `&Engine` can open, enter, and close a task-local cluster with its own arena, module loader, host hooks, and watchdog deadline while sharing the engine's cluster registry, atomic cluster ID allocator, watchdog, and JIT policy. See [jobs and deadlines](https://zerodayokay.github.io/Octavian/host#run-independent-jobs-in-parallel).
- **Opt-in TypeScript metadata collection.** Set `ParseOptions.collect_ts_meta = true` to record type annotations, type declarations, and type-only imports on `ParseUnit.ts_meta` without affecting runtime bytecode or LUMA cache keys.
- **Shape-sweep invalidation for persistent worker loops.** `Inside.ShapeSweepEpoch` and `SpawnAgentSession.SetActive` / `SetIdle` coordinate quiescent cluster shape sweeps with agent-local caches, invalidating Ray ICs, slack sites, prototype caches, and compiled JIT guards when shapes are reclaimed.
- **Per-agent embedder byte buffers and fast native allocation.** Hosts can append directly into an agent's embedder buffer and initialize two-slot native instances in one allocation. `Inside.NewArrayBufferFromBytes` skips redundant zero-filling before copying caller bytes.

### Compiling to LUMA

- A failed compile tells you where the source is wrong. For `ParseFailed`, `err.diag` holds the message, line and column a source run's SyntaxError gives. For `CompileFailed`, it holds the code generator's message and position. `err.diag.ModuleName()` gives the source name. As in a source run, a name that is empty or holds a control character or line break shows as `<script>`. See [caches and snapshots](https://zerodayokay.github.io/Octavian/snapshots).
- A compile against a `TypeSummaryIndex` is keyed only on the summaries its schema lowering read and the module IDs it resolved. You can give every compile one index for the whole project: adding or editing a file that a module never consulted leaves the module's bytes, and its cache entry, unchanged.
- `TypeSummaryIndex.Freeze` makes a `FrozenTypeSummaryIndex` that compiles on many threads can share. Compile against it with `CompileToLumaWithFrozenIndex`, or build a per-compile index on top of it with `TypeSummaryIndex.Over`. Mk refuses to share the unfrozen builder between tasks.
- A failed `schema<T>()` or route lowering points at the right place in the module being compiled. Errors inside a type argument were off by one or more characters. An error in a type loaded from another module's summary is now reported at the reference in the module being compiled that led to it.

### Runtime and JIT

- Helios packed-array `push` guards validate prototype setters installed inside hot loops and avoid redundant prototype walks on settled shapes.
- JSON stringification and UTF-8 wire serialization use faster quoting, uniform-shape paths, and reduced scratch overhead.
- Active GC caches, `BlockTable` live-start scans, and Promise/async queues reduce allocation and per-call overhead on long-running workers.

## 0.5.1-prealpha.4

You can now run the standalone builds of Babel and Prettier in the shell. Pre-alpha 3 stopped when Babel looked for `console` and refused to compile the Prettier example. This release also runs the same TypeScript, Acorn and Esprima programs used in the [V8 comparison](https://zerodayokay.github.io/Octavian/benchmarks).

Start with the [manual](https://zerodayokay.github.io/Octavian/). It includes a TypeScript shopping cart, a Wasm import, working Mk and C hosts and diagrams of [execution](https://zerodayokay.github.io/Octavian/architecture), [collection](https://zerodayokay.github.io/Octavian/memory) and [shared memory](https://zerodayokay.github.io/Octavian/concurrency).

### Before upgrading a host

- **Recompile C hosts with the new header and library.** The C ABI is now version 2. The Linux shared library has SONAME `liboctavianjs.so.2`. Initialize option structures to zero and set their `size`. See the [C example](https://zerodayokay.github.io/Octavian/embedding-c).
- **Use the module's promise.** `oct_eval_module` starts evaluation and returns its promise. Drain jobs and inspect settlement, including for top-level `await`. The separate compile, link and evaluate handles are gone.
- **Rebuild cached code and images.** LUMA now carries Lumen format version 4. The old LUMN format is gone. `oct_image_capture` writes snapshot bytes that a new agent can restore through its options. See [caches and snapshots](https://zerodayokay.github.io/Octavian/snapshots).
- **Check Mk bindings.** Use `PinValue`, `PinnedValue`, `ReplacePinnedValue` and `ReleasePin` for strong roots. `Cluster.EnterWithHooksAndTimeout` keeps module and host callbacks installed while enforcing a time limit. See the [Mk host](https://zerodayokay.github.io/Octavian/embedding-mk) and [deadline guide](https://zerodayokay.github.io/Octavian/host).

### Changes you can see from JavaScript

- Typed array and DataView operations recheck bounds when user code can resize or detach a buffer. Float16 conversion tests cover all 65,536 bit patterns.
- Bound functions, proxies and large argument lists keep their inputs alive across collections. Private fields and accessors survive object moves. Direct `eval` sees the correct parameter and loop bindings.
- Static and dynamic imports agree on relative paths. A rejection in a cycle of asynchronous modules reaches the importer. The shell reports an entry module that never settles.
- The shell exposes `console.log`, `info`, `debug`, `warn`, `error` and `assert`. A failed string conversion no longer leaves a partial output line. The debugger uses the same module loader, deadlines and output path as an ordinary run.
- When a generator hits the stack limit, the caller can retry. An interrupted `await` rejects its promise and queued async generator requests settle in order. A failed global read or write in a catch handler now preserves the original `RangeError`.
- A plain HTTP request to the inspector can no longer take the debugger's only connection slot. DevTools can connect immediately after the HTTP 400 response.

### Time and memory

We built both versions with Mk 0.11.1 and ran ten alternating pairs on a Ryzen 7 9800X3D with 64 GiB on Windows 11. Each row shows the previous release first. Acorn measures a batch in a running shell. The other rows include process startup.

| Workload | Time in ms | Speedup | Peak working set in MiB |
| --- | ---: | ---: | ---: |
| Acorn, 4,096 parses | 1,163.80 → 186.30 | 6.25× | 72.20 → 50.40 |
| Async generator, 30,000 records | 345.50 → 40.25 | 8.58× | 57.85 → 17.87 |
| Promise jobs | 324.22 → 45.01 | 7.20× | 68.44 → 21.30 |
| Load TypeScript and transpile one function | 46,447.07 → 433.66 | 107.10× | 694.07 → 241.92 |
| Array batches | 933.75 → 25.16 | 37.12× | 49.48 → 29.66 |
| Mk host, 1,024 source requests | 27.29 → 23.89 | 1.14× | 43.39 → 21.06 |

[All release measurements](https://zerodayokay.github.io/Octavian/changes) include peak memory, sample ranges and links to the programs.

In a separate [comparison with V8 16.1.149](https://zerodayokay.github.io/Octavian/benchmarks), Octavian led by more than 5% on **40 of 62 programs**. Another 4 were within 5% and V8 led on 18. Octavian's peak working set was lower on 59.

- Acorn still took 194.50 ms in Octavian and 10.00 ms in V8 for 4,096 parses. V8 also loaded each of the five libraries faster.
- Keeping eight reads pending took 41.09 ms in Octavian and 29.66 ms in V8. In a [separate queue-depth test](https://zerodayokay.github.io/Octavian/benchmarks#pending-reads), asking for all 30,000 records up front took 55.03 ms in Octavian and 472.19 ms in V8. Those extra rows don't count toward the main score.

The [measurement guide](https://zerodayokay.github.io/Octavian/measurement-guide) includes the build flags, input hashes, CPU checks and raw samples.

### Language coverage and limits

The default [Test262 run](https://zerodayokay.github.io/Octavian/conformance) passed 92,422 cases, failed 2,685 and skipped 4,316. None crashed or timed out. Of the failures, 2,662 are in `intl402`. The other 23 exercise the optional `Function.caller` extension. On the same non-Intl scope as pre-alpha 3, **2,855 formerly failing cases now pass**.

This is a prerelease for x86-64 Windows and Linux. Source builds use [Mk 0.11.1](https://github.com/zerodayokay/Mk-Lang/releases/tag/v0.11.1). Keep untrusted code in a [separate restricted process](https://zerodayokay.github.io/Octavian/security).

## 0.5.1-prealpha.3

Source builds now require [Mk 0.11.1](https://github.com/zerodayokay/Mk-Lang/releases/tag/v0.11.1). The workspace and both release builds use the same pinned compiler revision.

- Standalone blocks limit the lifetime of guards around shared state. The blocks end before notifications, waits and follow-up work that may need the lock.
- Blocking host bindings release their argument arena before handling the response. URI decoding and JIT resume paths use the same block form to end temporary borrows.
- Tests use explicit block cleanup to release resources between phases, including heap, executable memory and agent lifecycle checks.

The change preserves explicit cleanup. No destructor runs implicitly. This is a pre-alpha build for testing.

## 0.5.1-prealpha.2

This pre-alpha targets applications that reuse buffers, process JSON records and keep collections between requests. It uses the same Mk 0.10.0 toolchain as 0.5.0.

### JavaScript behavior

- Helios preserves a constant when the next instruction moves it into a fixed argument register. On Linux x86-64, a loop such as `arr.push(1)` could start pushing the loop counter after switching to optimized code.
- `TypedArray.prototype.slice` now reads and writes in order when a species constructor returns a view that overlaps the source. Matching element types preserve the original bytes, including NaN payloads.
- `TypedArray.prototype.set` continues reading and converting array-like input if a getter detaches the target. An initially detached target still throws.
- JSON serialization and reviver walks propagate errors from revoked proxies before enumerating keys. A revoked proxy passed as a replacer also throws.
- The RegExp interpreters return control on the first step past a configured budget. The regular interrupt polling cadence stays unchanged.

### Memory and throughput

- Unshared heap-backed buffers move bytes in checked chunks. Overlapping integer views with equivalent bit representations can use the same storage without a full temporary copy.
- Repeated `Map` and `Set` batches retain useful capacity while one-off spikes can be reclaimed. Missing object lookups avoid allocating identity metadata on the key, including in weak collections.
- Literal `replaceAll` avoids per-match substrings and checks the result length before allocating it. Bounded `lastIndexOf` searches from the right on eligible strings.
- JSON parsing handles short decimal tokens directly. Stringification uses inline space for small outputs and indexes wide replacer lists while preserving key order.

See the [workloads and paired measurements](doc/prealpha-measurements.md) for the tested cases, tradeoffs and reproduction commands. A [targeted Test262 run](doc/conformance.md) across 13 built-in directories gained 12 passing variants with no regressions. There are still 48 known failures in those directories.

## 0.5.1-prealpha.1

This candidate was superseded before publication after Linux testing exposed the Helios constant argument bug. Use 0.5.1-prealpha.2.

## 0.5.0

Octavian 0.5 brings the optimizing JIT to Linux x86-64 and gives embedders a shorter path from incoming bytes to running JavaScript. Compile a module once, restore an initialized application for each worker, and write a response directly into the host’s buffer.

### Start from a running application

- Capture an initialized application with `CaptureAppSnapshot`. Restore it with host hooks, or start agents from the same snapshot. Restored agents get their own live state.
- Cache compiled modules as `LUMA` bytecode. `VerifyLuma` checks the envelope before use. `LoadLumaModuleWithId` lets a host assign IDs ahead of time for circular imports.
- Use `Cluster.EnterWithHooksAndTimeout` to install host callbacks and set an execution deadline in the same call.

### Run hot code on Linux and Windows

Glint and Helios now support the Linux x86-64 System V calling convention, including on-stack replacement, regular expression code and unwind metadata. Runtimes can share the engine’s code installer. New fast paths cover eligible host calls, integer-to-string conversion, native object access and small WebAssembly calls.

### Move less data across the host boundary

- `Inside.ParseJsonUtf8` accepts a byte slice. `Inside.StringifyJsonUtf8To` appends to a caller-owned buffer and preserves getters, `toJSON` and JavaScript exceptions.
- Host-backed ArrayBuffers support read and write callbacks. Cleanup detaches surviving buffers before reusing external slots. Fresh buffers are zeroed in chunks.
- `Inside.IdleCommittedBytes` reports reclaimable memory. `Inside.TrimIdle` gives free pages back to the operating system between requests.

### Stop workers reliably

A worker can receive a termination request while it is running JavaScript. Both `Poll` and `PollShared` now see that request even if the JavaScript engine handled the interrupt first. This fixes a race that could leave `Agent.Wait` blocked.

### Debug and build

Inspect paused frames, evaluate expressions against captured locals and step into optimized calls. TypeScript tooling gains cross-module type summaries and support for lowering eligible static JSX into shared templates.

**Upgrading** — Use [Mk 0.10.0](https://github.com/zerodayokay/Mk-Lang/releases/tag/v0.10.0) for source builds. If you construct `Options` explicitly, set `cluster_inbox_slots: 0` to keep the default, or start from `Options.Default()`. Rebuild bytecode and snapshots with the new engine. Earlier benchmark tables still identify the versions they measured.

[Embedding guide](https://github.com/zerodayokay/Octavian/blob/v0.5.0/doc/embedding-mk.md) · [All changes since 0.4.0](https://github.com/zerodayokay/Octavian/compare/v0.4.0...v0.5.0)

## 0.4.0

### High-performance WebAssembly Core 2.0 + SIMD128 runtime (100% Mk, 0 C, +0 `unsafe`)

Octavian now ships a full **three-tier WebAssembly Core 2.0 + all 236 SIMD128** compiler and runtime written exclusively in safe Mk — **zero C**, **zero external dependencies**, and **zero new `unsafe` blocks** (preserving the strict `90`-block perimeter ceiling across all 14 audited modules):

- **Beats standalone V8 `d8 16.1.74` across the 11-kernel pure WebAssembly benchmark suite (`--release`, no PGO):** **`0.983x` V8 `d8` geometric mean (`1.02x` faster median; `0.956x` / `1.05x` faster min)** on an idle Ryzen 7 9800X3D with **0 parity errors** — winning `wasm-sieve` (**`1.21x` faster**, `16.0` vs `19.29 ms`), `wasm-simd-i32x4` (**`1.08x`**, `23.0` vs `24.80 ms`), `wasm-fib-rec` (**`1.06x`**, `20.0` vs `21.29 ms`), and `wasm-quicksort` (**`1.01x`**, `35.0` vs `35.31 ms`), and tying all 7 other pure-Wasm kernels within `1.01x`–`1.04x` (`wasm-primes-div`, `wasm-mandelbrot`, `wasm-matmul-f64`, `wasm-nbody-f64`, `wasm-fib-iter`, `wasm-simd-dot`, `wasm-sha256-mix`).
- **3-tier bit-exact conformance:** **136 / 136 MATCH (0 diffs)** against standalone V8 `d8 16.1.74` across all three execution tiers (`--lockdown` Tier 0 `WasmInterp`, `--tiers=ray,glint` Tier 1 `Glint-Wasm` Liftoff, and default Native JIT Liftoff -> `Helios-Wasm O2` + Helios JS O2 direct calls).

### WebAssembly frontend, JS API & 10 GiB hardware guard-page memory

- **Decoder & validator (`oct_front.wasm`):** Panic-free WebAssembly Core 2.0 + all 236 SIMD128 binary decoder and Appendix A.3 single-pass polymorphic validator (`300/300` front tests + 320+ fuzz inputs with 0 panics and 0 leaks).
- **Full `WebAssembly.*` JS API (`oct_exec.wasm`, `oct_exec.builtins/wasm`):** `WebAssembly.validate`, `Module`, `Instance`, `Memory`, `Table`, `Global` (including `i64` BigInt and `funcref`/`externref`), `compile`, `instantiate`, `compileStreaming`, `instantiateStreaming`, and spec `CompileError`, `LinkError`, and `RuntimeError` classes, backed by non-moving `ArrayBuffer`/`TypedArray`/`DataView` stores with spec-compliant detachment on `memory.grow`.
- **Zero-instruction bounds checks (`oct_platform.fault`, `oct_heap.cage`, `oct_heap.stack`):** 10 GiB guarded `WasmLinearRegion` backing for unshared JS `WebAssembly.Memory` (automatic explicit-bounds fallback for `SharedArrayBuffer` or >16 memories), lock-free double-buffered Dekker `SeqCst` hardware PC trap-site table converting VEH/`SIGSEGV` OOB faults directly into `WebAssembly.RuntimeError`, and `FrameKindWasm = 6` moving-GC stack walking.

### Three-tier Wasm execution & Helios JS O2 fast interop

- **Tier 0 `WasmInterp` (`oct_exec.wasm`):** Complete Core 2.0 + all 236 SIMD128 interpreter with `O(1)`-stack tail calls (`return_call*`) and interrupt polling; runs under `--lockdown` with zero executable memory.
- **Tier 1 `Glint-Wasm` Liftoff (`oct_jit.wasm`, `masm_x64/forms_wasm_simd.mk`):** Single-pass x86-64 baseline JIT over the frozen 128-byte `WasmVmCtx` ABI (Windows x64 and Linux SysV) covering Core 2.0 + all 236 SIMD128 instructions across `Baseline`/`V2`/`V3` (`277,445` x86-64 forms verified byte-for-byte against `llvm-mc`), loop back-edge tier-up countdown (`budget = 100`), and Win64/SysV JS<->Wasm trampolines.
- **Tier 2 `Helios-Wasm O2` (`oct_jit.wasm_ir`, `oct_jit.wasm`):** Arena-backed SSA-with-block-parameters IR + independent dominator verifier, Granlund-Montgomery constant division/remainder strength reduction, BMI1 `andn` & BMI2 `rorx`, scoped GVN, LICM, trap-precise bounds-check elimination, bounded 3-level self-recursion inlining with wrapping reassociation, pure triangle/diamond If-Conversion into branchless `cmov`, exact 2x/4x loop unrolling with single-predecessor LCSSA exit promotion, 12-GPR backtracking linear-scan register allocation with 16-byte aligned `V128` spill-slot recycling, `MovMI` immediate store folding, direct `call rel32` self/intra-module calls, and zero-copy `val_is_zext32` scaled addressing.
- **Helios JS O2 direct exported-Wasm fast calls (`engine/jit/helios*`, `engine/jit/rt`):** Zero-GC-allocation pure JS->Wasm dispatch (`0` nursery bytes across 100,000 steady-state calls) and straight-line inline Win64 `CodeKindFnWasm` calls from Helios JS O2 (`3.7 ns/call` across 10M calls — **64x faster** than generic native dispatch), with automatic Liftoff -> Tier-2 O2 pickup, moving-GC-safe callee guards, WebIDL coercion fallback, and exact `WebAssembly.RuntimeError` trap propagation.

## 0.3.0

### Beating standalone non-Node V8 `d8` (`16.1.74`) on warmed, cold, and Peak RSS

Measured on an idle Ryzen 7 9800X3D against Google's official standalone Win64 release of **V8 `d8 16.1.74`** (zero Node.js overhead, **0 parity errors**, **0 new `unsafe` blocks** — 90 total across 14 perimeter modules):

- **Warmed steady-state (15 in-process kernels):** **`0.807x` V8 `d8` geometric mean (`1.24x` faster overall)** — winning **7 of 15** kernels outright (`alloc-object` **`4.50x` faster**, `closure` **`2.18x`**, `prop-get-mono` **`1.80x`**, `arith-int` **`1.64x`**, `json-keys` **`1.51x`**, `prop-get-mega` **`1.39x`**, `try-catch` **`1.16x`**), tying **3** (`arith-double`, `prop-get-miss`, `prop-set`), staying within `1.15x`–`1.27x` on the remaining 5 (`rx-exec`, `array-index`, `call`, `prop-get-poly`, `string-concat`), and using **lower Peak RSS on all 15 of 15 kernels** (`18.5–54.5 MiB` vs `32.2–73.2 MiB`).
- **Cold CLI wall-clock (16 workloads):** **`0.547x` V8 `d8` geometric mean (`1.83x` faster overall)** — a **16 / 16 clean sweep** (`1.18x`–`3.23x` faster on every single workload), with lower Peak RSS on 15 of 16 workloads (`11.0–32.1 MiB` on core + RegExp + startup).
- **Variable-input & real-world harnesses (`oct_bench run warm`):** Changing-input `call` drops to **`0.078 ms`** vs V8 `d8` `0.076 ms` (`1.03x`), and held-out Acorn `8.19.0` parsing improves to **`0.258 ms`** (from `0.383 ms`).

### Helios O2 optimizing JIT & x86-64 backend

- **Live Partial Escape Analysis (`LiveEnablePea = true`):** Promotes loop-carried virtual object phis (including duplicate sibling phis and `FrameState`-only `Poll`/`Guard` uses with exact CFG reachability), clears dead multi-predecessor `before_term_test` sentinel merges cleanly, and rematerializes escaped objects on deoptimization with exact `===` identity preservation (`alloc-object`: **`0.167 ms`**, `4.50x` faster than V8 `d8`).
- **Zero-spill property, array & loop optimizations:**
  - Single-block inline compare-and-load `Op.LoadPropPoly` and 2-way set-associative `Op.LoadPropMega` (`Rep.Index32` receiver, 4096-entry cache-line-aligned `mega_props` table, prologue `const_realm_id` + `CxMegaPropTable` guard, Way 1 realm-mismatch fallback, zero `r11` clobber on hit).
  - Block-local GPR and slot-backed `r11` `ElemBase` caching preserved across `ExitIf`, `Exit`, `LoadPropPoly`, `LoadPropMega`, `TagGuard3Op`, and in-place `CheckedTarget` arithmetic (`PipeTryEmitCheckedInPlace` with cold two's-complement inverse overflow restoration).
  - Lazy exit rematerialization of single-block FrameState-only `BoxIndex`/`BoxInt32` in cold per-exit trampolines (`PipeAnalyzeLazyBoxes`/`PipeEmitLazyExitStub`).
  - Max-1-deopt `CheckKind.Unreached` exits for unpopulated cold `Prop`/`KeyedProp` ICs; `NewArrayFromRun` specialization to `KindPackedRef32` / `KindPackedInt32`; `LoptUnroll` 4x unrolling with single latch `Poll`; `LoptLicm` `IndexClamp` hoisting + wrapping 32-bit recurrence reassociation; `LoptOverflow` multiply bounds & `-0` proofs; `imul 3/5/9 -> lea` lowering; scoped pure-op GVN, `CaptureCellValue` scalar promotion, and `Select` / `UnboxIndex(BoxIndex)` / `StringLength(StringConcat)` folds.

### Halo GC pacing & SIMD JSON turbo

- **Adaptive nursery & large-object GC pacing:** Survival-guarded `Nursery.AdaptForPause` (`> 50‰` or `>= 256 KiB` live keeps a `16x` working-set floor), `LargeTriggerMinBytes = 8 MiB` wired into `OldCycle.DueWithLarge`, single-safepoint large-triggered old-space mark+sweep drain, and a bounded `10 MiB` committed free-run cache in `LargeAllocator` (with pre- and post-coalesce AL6 decommit checks and automatic `ReleaseUnused` on span miss) — eliminating steady-state OS page faults and cutting `json-keys` warmed Peak RSS from `277.5 MiB` down to **`54.5 MiB`** (`18.7 MiB` smaller than V8 `d8`).
- **Persistent JSON caches & bulk barriers:** Agent-persistent `JsonParseCache` / `JsonStringifyCache` guarded by tear-free `OldCycle.PublicShapeEpoch()`, LIFO scratch-frame input reuse (`<= 524 KiB`), direct open-nursery cell writers (`AllocFastObj16/64`, `NewFlatTrustedAscii`), 64-bit SWAR `QuoteStringFast`, and bulk write-barrier `MaterializeChunkedArray` (`json-keys`: **`56.0 ms`** warmed / **`89.55 ms`** cold, beating V8 `d8` on both).

### RegExp JIT, strings & real-world OO JS

- **Direct `InstCallShim` RegExp pipeline:** Lifts 3-arg `%RegExp.prototype%.{exec,test}` calls as `InstCallShim` (`HeliosClusterRegExpDirect`) with cycle-safe direct register args, `Realm`-cached native `fn_index` checks, unified `LiveRxStackMicroCap = 16`, `{0,1}` quantifier `OpSplit` lowering (plus `/v` `Tree.Nullable` fix for `\q{}`), validated `simd.IndexByte` hit-offset forwarding (`ExecFlagHasReqHit` / `StateFlagHasHit`), CS38-clean non-collecting `NurseryRefillCap` eliminating 32 KiB block-boundary double regex executions, VEX-128 `< 32B` SIMD byte scanning, single `vzeroupper`, and inline ASCII `KindGive` backtracking.
- **Straight-line `StringConcat`:** Out-of-line cold/slow paths (`ctx.str_slows`), 1-branch ASCII `FormRope + FormFlat` header check, `Rep.Index32`-guarded zero-ext elision, 0 `Const64` pool loads, and inline 32B (`<= 8B`) / 40B (`9..12B`) short `FormFlat + FormFlat` nursery bump allocation.
- **Real-world OO JS & PGO training:** 512-property fast prototype shapes (`DictMaxProtoChainProperties = 512`) with matching 512-key O(1) own-key hash tables, inline ASCII `String.prototype.charCodeAt` via `Op.StringCodeUnit` (with non-ASCII WTF-8 fallback fix), 2-hop intrinsic & `LowHostProtoBit` user-prototype loads, JIT-tiered `[[Construct]]` for compiled Helios constructors, 64-entry shape-keyed `ForInEnumCache`, live Glint restoration on non-OSR `LiveMaxHeliosExits`, and JSON/RegExp/OO-lexer training in `tools/pgo-build.ps1`.

## 0.2.0

### Warmed steady-state throughput leap (`5.46x` -> `1.505x` V8)

Across all 15 warmed in-process kernels on an idle Ryzen 7 9800X3D against Node.js `v26.13.1` / V8 `14.6.202.34`, Octavian `v0.2.0` cuts the geometric-mean time ratio from **`5.46x`** (`v0.1.0`) and **`4.60x`** (`v0.1.1`) down to **`1.505x` V8 (`3.63x` faster overall)** — with **0 new `unsafe` blocks** (90 total across 14 perimeter modules):

- **3 outright wins + 1 tie vs V8 14.6:** `try-catch` (`15.5 ms` vs `45.0 ms`, **`2.90x` faster**), `arith-int` (`0.792 ms` vs `1.833 ms`, **`2.32x` faster**, `8.05x` faster than `v0.1.0`), `json-keys` (`64.0 ms` vs `71.5 ms`, **`1.12x` faster**), and `prop-set` (`0.208 ms` vs `0.208 ms`, **`1.00x` tie**, `5.41x` faster than `v0.1.0`).
- **Major per-kernel speedups vs `v0.1.0`:** `call` **`17.33x` faster** (`6.500 -> 0.375 ms`), `prop-get-miss` **`9.00x` faster** (`2.250 -> 0.250 ms`), `rx-exec` **`7.58x` faster** (`223.5 -> 29.5 ms`), `closure` **`5.33x` faster** (`5.333 -> 1.000 ms`), `string-concat` **`5.05x` faster** (`4.000 -> 0.792 ms`), `prop-get-poly` **`4.30x` faster** (`10.042 -> 2.333 ms`), `prop-get-mono` **`4.23x` faster** (`2.292 -> 0.542 ms`), changing-input `call` **`3.89x` faster** (`2.281 -> 0.586 ms`), `arith-double` **`2.65x` faster** (`5.750 -> 2.167 ms`), and `array-index` **`2.62x` faster** (`4.917 -> 1.875 ms`).
- **Cold CLI latency:** Beats Node.js / V8 `14.6` on **13 of 16** cold CLI workloads (`1.13x`–`3.84x`), completing 9 core workloads in `<= 10.4 ms` (`112 / 112` verified stdout parity).

### Helios O2 optimizing JIT

- **Numeric & arithmetic lowering:** Bounded `<= 2^53` 32-bit truncation propagation (`ReprBoundedTruncPropagate`), non-`-0.0` proofs (`ReprCannotBeMinusZero`), exact int32 `BoxFloat64` tag-test folding, fused checked arithmetic (`add`/`sub`/`imul` + `jo`), frame-state & boolean phi unboxing, and loop-used `ConstFloat64` XMM hoisting via RIP-relative loads.
- **Loop optimization, LICM & BCE:** Pre-egraph DCE, CFG block merging, `Poll`-only checked-loop strip-mining with inner-chunk re-LICM and bounds-check elimination, hoisted elements-pointer checks, masked-index (`x & mask`) bounds-check elimination, pure-allocation loop-carried global promotion, and `StoreInit` lowering.
- **Objects, properties & barriers:** Inline `arr.length` lowering, 1-hop prototype inline/overflow property loads, identical polymorphic arm collapsing, top-4 settled-shape megamorphic recovery, unrolled inline `AllocObject` slot fill (`<= 4` fields), and SATB marking-check elision on provably non-reference slots.

### Tiering, inline caches, inlining & deoptimization

- **Settled shapes & tier promotion:** `SlackTracker` settled-shape replacement inside `RayIcCache` with non-poisoning `CheckShape` exits, Glint-to-Helios O2 function-entry promotion eliminating permanent OSR traps, and `NewArrayFromRun` `KindPackedAny` save/restore hints.
- **Per-slot feedback & wider inlining:** Per-register double/string dataflow feedback replacing function-wide `has_double_const` poisoning; widened live inlining supporting capturing closures (`LdCell`/`StCell`), 2-way polymorphic call targets, and depth-2 nested hydration; lock-free atomic `LOCK CMPXCHG` Glint call-target sampling.
- **Prototype cells & deopt materialization:** `PropKindAddInline` prototype validity cells with realm and shape guards, monotonic `GlobalCellTable.Generalize` initialization, and out-of-lock `RematObject` / `Arguments` deoptimization materialization infrastructure.

### Spectrum wide loops, RegExp JIT, strings & GC

- **`Spectrum` metaprogrammed wide-loop OSR:** Emits `E4WideLoop` and `E4SlowWideLoop` threaded dispatch and live OSR/safepoint promotion directly from the single-source `Spectrum` generator.
- **RegExp turbo paths:** Lock-free compiled-regex `CodeTable` hints packed on `InstanceRegExp` (cleanly scrubbed on `"OCTI"` snapshot capture and restore), zero-allocation `RegExp.prototype.test` fast path with realm and prototype-`exec` guards, inline 3-slot match-array allocation, anchor-literal and reverse-scan lead-class prefilters, stack-restore elision, and tight ASCII raw-byte `OpStar`.
- **Strings & Halo nursery:** Lazy deep ropes (`MaxRopeDepth = 65534`, `RopeMinBytes = 13`) with non-overflowing iterative flattening and `CellReader` ASCII-flag propagation, plus adaptive low-survival nursery growth up to 256 blocks (8 MiB) within pause headroom.

## 0.1.1

### Performance & JIT

- **Guarded hot-call leaf inlining (`Helios O2`) & multi-frame Ray deopt resume:** Samples monomorphic scalar callee targets at runtime (`engine/jit/rt/tier_live_inline.mk`), inlines pure numeric leaf helpers during live `Helios O2` compilation (both function entry and loop OSR), reconstructs pending multi-frame call chains cleanly on deoptimization under moving GC, and invalidates dependent callers when debugger breakpoints are installed.
  - Cuts warmed in-process `call` kernel latency by **`11.14x`** (`6.500 ms -> 0.583 ms`), changing-input `call` by **`2.65x`** (`2.281 ms -> 0.859 ms`), and 15-kernel warmed geometric mean from **`5.46x`** to **`4.60x`** V8 `14.6` (with `try-catch` `3.20x` faster and `json-keys` `1.12x` faster than V8 in warmed steady state).
- **RegExp short-miss prefiltering:** Rejects short non-matching inputs in `RegExp.prototype.exec` before native pattern lookup, cutting native matcher entries on `rx-exec` from `2,400,000` to `960,012` and reducing warmed `rx-exec` time from `223.5 ms` to `207.5 ms`.
- **Paired warm-throughput benchmark harness (`oct_bench run warm`):** Adds alternating-order paired in-process warm-up and steady-state measurement (`tools/bench/main/warm.mk`, `tests/bench/warm/`) covering variable-input `call` and held-out Acorn `8.19.0` parsing.

### Installation, tooling & reliability

- **Standalone one-line installers (zero Mk / zero LLVM required):** Added `tools/install/install.ps1` (Windows PowerShell) and `tools/install/install.sh` (Linux x86-64), attached directly to GitHub Releases with HTTPS-only redirect checks and `SHA256SUMS.txt` verification.
- **Clean-clone developer tooling:** `tools/mk.ps1` and `oct_header check` now fall back cleanly to installed `mk` on `PATH` (auto-discovering bundled LLVM and kits) when `.toolchain/` is absent, and `tools/pgo-build.ps1` uses the system temp directory.
- **Cross-platform CI & test reliability:** Synchronized worker startup in `fault` `CloseCrashRecord` concurrency tests, increased shared-runner headroom in `O08` soft-deadline watchdog tests, and fixed `oct_cagetest --planted-fail` step exit handling on Windows CI.

## 0.1.0

Initial public release of Octavian, a JavaScript and TypeScript engine written exclusively in Mk.

### Execution, compilers & performance

- **Three-tier execution pipeline:**
  - `Ray`: tail-call threaded bytecode interpreter with inline caches (global, monomorphic/polymorphic/megamorphic/absent/define property, dense keyed/array, and settled object-allocation caches) and single-source `Spectrum` opcode semantics.
  - `Glint`: baseline x86-64 JIT compiler with lock-free tier transitions and loop on-stack replacement (OSR).
  - `Helios`: `O1` fast and `O2` peak SSA/e-graph optimizing JIT compiler with 47 Z3-proved algebraic rewrite rules, loop-carried global promotion and strip-mining, inline nursery object and 32-byte rope string allocation, `KindPackedRef32`/`KindPackedInt32`/`KindPackedDouble` dense array lowering, deoptimization, and AVX2 vectorization.
  - Dedicated RegExp JIT compiling hot patterns to native x86-64 machine code with zero-parse cached metadata, unlocked stack-buffered dispatch, fast 3-inline-slot match arrays, auto-possessive ASCII codegen, and configurable `regex_step_limit`.
- **SIMD JSON & lazy error stacks:** `std.simd`-accelerated `JSON.parse` / `JSON.stringify` with shape-cached object parsing and flat-ASCII serialization, plus lazy `Error.prototype.stack` capture.
- **ThinLTO + PGO release builds:** End-to-end profile-guided optimization pipeline (`tools/pgo-build.ps1`), outperforming V8 `14.6` (Node.js `v26.13.1`) on 14 of 16 idle-machine workloads (`1.31x`–`3.72x`) at `11.0–19.4 MiB` Peak RSS (`1.9x`–`3.0x` lower than V8).

### Language, TypeScript, and conformance

- **ECMAScript conformance:** `89,554 / 92,399` (`96.92%`) passing on non-`intl402` Test262 across both default multi-tier JIT and `--lockdown` interpreter mode, with zero crashes, zero timeouts, and zero interpreter-vs-JIT divergences.
- **Native TypeScript and JSX:** Built-in `Prism` parser and zero-allocation line-preserving type stripper supporting `.ts`, `.tsx`, `.mts`, `.jsx`, and `.mjs` inputs directly.
- **ES modules:** Full static and dynamic `import()`, `import.meta`, cyclic live bindings, JSON modules, and customizable host module loaders with Content Security Policy (`HostEnsureCanCompileStrings`) enforcement.
- **Flagged proposals:** Opt-in support via `--proposals=...` for `ShadowRealm`, `decorators`, `source-phase-imports`, `source-phase-imports-module-source`, `import-defer`, `import-text`, `nonextensible-applies-to-private`, and `await-dictionary`, plus `--experimental-structs` for Stage 2 `shared struct`.

### Memory, snapshots, and security

- **Pointer-compressed virtual cage:** `Compact` (65 GiB object cage + 64 GiB data cage) and `BrowserSite` (65 GiB object cage + 1 TiB data cage + up to 16 Wasm guard reservations) address-space presets with unmapped null and guard regions and out-of-cage trusted metadata.
- **`Halo` garbage collector:** Moving bump-allocated nursery, Immix old-space collector, generational and SATB write barriers, concurrent public-heap GC, `WeakRef`, and `FinalizationRegistry`.
- **`"OCTI"` cold-start snapshots:** Deterministic, relocatable, BLAKE3-checksummed binary realm snapshots with `oct_mkimage` CLI tooling, booting a full built-in realm in `1.594 ms` median (`1.366 ms` min).
- **Minimal audited `unsafe` perimeter:** 90 `unsafe` blocks strictly isolated to 14 perimeter modules; zero `unsafe` in engine core.
- **Lockdown and hardening:** Immutable `--lockdown` mode (zero executable JIT code memory), `--spectre-index-mask` bounds-check index masking, `oct_cagetest` in-child corruption suite, and 25 active panic-freedom fuzz targets with persistent REPRL support.

### Concurrency

- **Multi-agent clusters:** Agents scheduled on Mk's M:N runtime with per-agent private heaps, shared public heap, structured cloning, and transferable buffers.
- **Shared memory and synchronization:** `SharedArrayBuffer`, tear-free `Atomics` operations, `Atomics.wait` and `Atomics.waitAsync`, `octavian:agents` (`Agent.spawn`, `share`, `isolated`, `scope`, `self`), and experimental `shared struct`, `Atomics.Mutex` (`--mutex-policy=barging|fifo`), and `Atomics.Condition`.

### Embedding & tooling

- **Native Mk API (`octavian`):** `Engine`, `Cluster`, `Inside`, compile-time `gen octavian.Bind` / `gen octavian.BindBlocking` / `gen octavian.Class` with `BrandSlot` inline accessors, `WeakMember`, `AllocOld` pre-tenuring, zero-copy `BytesView` and tear-free `SharedBytesView`, external `ArrayBuffer` finalizers, `EnterHooks`, `PromiseHandle`, `DrainMicrotasks`, `AsyncContext` hooks, stepping debugger, and CPU/heap profiler.
- **Complete C11 ABI (`engine/capi/octavian.h`):** 159 exports delivered as both `octavianjs` (shared) and `octavianjs_static` (static), verified in-process, dynamically, and statically via `oct_abitest` and `oct_header check`, including multi-realm and `WindowProxy` hooks for browser embedding.
- **CLI & DevTools:** `octavian` shell with `-e`/`--eval`, `--module`, `--timeout`/`--deadline`, `--tiers`, `--dump=bytecode|tier-stats`, and `--inspect` / `--inspect-brk` Chrome DevTools Protocol server.
