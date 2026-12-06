# Changelog

All notable user-facing changes to Octavian are documented here.

## 1.0.0

Initial public release of Octavian, a JavaScript and TypeScript engine written exclusively in Mk.

### Execution & compilers

- **Three-tier execution pipeline:**
  - `Ray`: tail-call threaded bytecode interpreter with inline caches (global, property, keyed/array) and single-source `Spectrum` opcode semantics.
  - `Glint`: baseline x86-64 JIT compiler with lock-free tier transitions and loop on-stack replacement (OSR).
  - `Helios`: `O1` fast and `O2` peak SSA/e-graph optimizing JIT compiler with 47 Z3-proved algebraic rewrite rules, inline nursery allocation, deoptimization, and AVX2 vectorization.
  - Dedicated RegExp JIT compiling hot patterns to native x86-64 machine code with configurable `regex_step_limit`.
- **ThinLTO + PGO release builds:** End-to-end profile-guided optimization pipeline (`tools/pgo-build.ps1`).

### Language, TypeScript, and conformance

- **ECMAScript conformance:** `89,554 / 92,399` (`96.92%`) passing on non-`intl402` Test262 across both default multi-tier JIT and `--lockdown` interpreter mode, with zero crashes, zero timeouts, and zero interpreter-vs-JIT divergences.
- **Native TypeScript and JSX:** Built-in `Prism` parser and zero-allocation line-preserving type stripper supporting `.ts`, `.tsx`, `.mts`, `.jsx`, and `.mjs` inputs directly.
- **ES modules:** Full static and dynamic `import()`, `import.meta`, cyclic live bindings, JSON modules, and customizable host module loaders with Content Security Policy (`HostEnsureCanCompileStrings`) enforcement.
- **Flagged proposals:** Opt-in support via `--proposals=...` for `ShadowRealm`, `decorators`, `source-phase-imports`, `source-phase-imports-module-source`, `import-defer`, `import-text`, `nonextensible-applies-to-private`, and `await-dictionary`, plus `--experimental-structs` for Stage 2 `shared struct`.

### Memory, snapshots, and security

- **Pointer-compressed virtual cage:** `Compact` (65 GiB object cage + 64 GiB data cage) and `BrowserSite` (65 GiB object cage + 1 TiB data cage + up to 16 Wasm guard reservations) address-space presets with unmapped null and guard regions and out-of-cage trusted metadata.
- **`Halo` garbage collector:** Moving bump-allocated nursery, Immix old-space collector, generational and SATB write barriers, concurrent public-heap GC, `WeakRef`, and `FinalizationRegistry`.
- **`"OCTI"` cold-start snapshots:** Deterministic, relocatable, BLAKE3-checksummed binary realm snapshots with `oct_mkimage` CLI tooling, booting a full built-in realm in `1.661 ms` median (`1.285 ms` min).
- **Minimal audited `unsafe` perimeter:** 90 `unsafe` blocks strictly isolated to 14 perimeter modules; zero `unsafe` in engine core.
- **Lockdown and hardening:** Immutable `--lockdown` mode (zero executable JIT code memory), `--spectre-index-mask` bounds-check index masking, `oct_cagetest` in-child corruption suite, and 25 active panic-freedom fuzz targets with persistent REPRL support.

### Concurrency

- **Multi-agent clusters:** Agents scheduled on Mk's M:N runtime with per-agent private heaps, shared public heap, structured cloning, and transferable buffers.
- **Shared memory and synchronization:** `SharedArrayBuffer`, tear-free `Atomics` operations, `Atomics.wait` and `Atomics.waitAsync`, `octavian:agents` (`Agent.spawn`, `share`, `isolated`, `scope`, `self`), and experimental `shared struct`, `Atomics.Mutex` (`--mutex-policy=barging|fifo`), and `Atomics.Condition`.

### Embedding & tooling

- **Native Mk API (`octavian`):** `Engine`, `Cluster`, `Inside`, compile-time `gen octavian.Bind` / `gen octavian.BindBlocking` / `gen octavian.Class` with `BrandSlot` inline accessors, `WeakMember`, `AllocOld` pre-tenuring, zero-copy `BytesView` and tear-free `SharedBytesView`, external `ArrayBuffer` finalizers, `EnterHooks`, `PromiseHandle`, `DrainMicrotasks`, `AsyncContext` hooks, stepping debugger, and CPU/heap profiler.
- **Complete C11 ABI (`engine/capi/octavian.h`):** 159 exports delivered as both `octavianjs` (shared) and `octavianjs_static` (static), verified in-process, dynamically, and statically via `oct_abitest` and `oct_header check`, including multi-realm and `WindowProxy` hooks for browser embedding.
- **CLI & DevTools:** `octavian` shell with `-e`/`--eval`, `--module`, `--timeout`/`--deadline`, `--tiers`, `--dump=bytecode|tier-stats`, and `--inspect` / `--inspect-brk` Chrome DevTools Protocol server.
