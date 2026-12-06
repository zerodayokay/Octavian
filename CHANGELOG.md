# Changelog

All notable user-facing changes to Octavian are documented here.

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
