# Architecture

Octavian is a layered, multi-tier JavaScript and TypeScript engine written exclusively in Mk. Every runtime component is organized along a strict downward dependency graph with zero C in the engine and zero external runtime dependencies.

## Workspace layering

The engine consists of ten core workspace members plus a test-only checking member (`engine/checking`, never linked into shipping binaries). A member may only import layers strictly below it:

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/layers-dark.svg">
  <source media="(prefers-color-scheme: light)" srcset="assets/layers-light.svg">
  <img alt="Octavian Layered Workspace DAG and Dual Embedding Surfaces" src="assets/layers-dark.svg" width="100%">
</picture>

Direct operating-system calls exist only inside `engine/platform`. Compilers in `engine/jit` are invoked from `engine/exec` strictly through installed hook tables, never upward imports. `Io` capabilities stay at `engine/api` and above.

## Front end: Prism, Lumen, and Spectrum

### Prism parser and TypeScript stripper

`Prism` (`engine/front/prism`) parses ECMAScript scripts, ES modules, TypeScript (`.ts`, `.mts`), and JSX/TSX (`.jsx`, `.tsx`) directly into a compact AST. TypeScript type annotations, interfaces, type aliases, `declare` statements, and `enum` / parameter-property constructs are lowered during parsing while preserving exact source line mappings (`LineTable`) so stack traces and debugger breakpoints match the original source lines without a separate build step.

### Single-source Spectrum semantics

Every bytecode opcode and its execution semantics are described once in `Spectrum` (`engine/front/spectrum` and `tools/spectrum`). Code generation derives the `Ray` interpreter dispatch tables and shared opcode metadata from that single definition so the interpreter, baseline compiler, and optimizing compiler agree on opcode encodings and edge-case semantics.

### Lumen bytecode compiler and verifier

`Lumen` (`engine/front/lumen`) lowers parsed functions into register-based bytecode images stored in trusted out-of-cage memory. Before any function becomes executable, `lumen/verify` validates register bounds, control-flow targets, exception-handler ranges, constant-pool indexes, and capture descriptors. Only verified images are published to the cluster's `CodeTable` through a linear capability (`VerifyCap`).

## Three-tier execution pipeline

Functions begin in `Ray` and automatically promote through `Glint` and `Helios` as invocation counters and loop back-edge budgets fire. Under `--lockdown` (or `ClusterOptions.lockdown = true`), all JIT compilation is permanently disabled and zero executable code memory is allocated.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/pipeline-dark.svg">
  <source media="(prefers-color-scheme: light)" srcset="assets/pipeline-light.svg">
  <img alt="Octavian Three-Tier Execution and Compilation Pipeline" src="assets/pipeline-dark.svg" width="100%">
</picture>

### Tier 0: Ray

`Ray` (`engine/exec/ray`, `engine/exec/ray_gen`) is a register-based bytecode interpreter compiled with Mk's `$pnone` tail-call dispatch (`become`), keeping interpreter state hot in hardware registers without C-style switch-loop overhead. `Ray` maintains live inline caches (global cells, monomorphic and polymorphic property lookups, and keyed/dense-array sites) and supports inline interpreter-to-interpreter calls.

### Tier 1: Glint

`Glint` (`engine/jit/glint`) is a fast single-pass x86-64 baseline JIT compiler. It compiles verified `Lumen` bytecode directly to native machine code using the same VM stack frame layout as `Ray`, enabling low-overhead function calls and loop on-stack replacement (OSR) from hot interpreter loops into native code. `Glint` publishes compiled code lock-free into the cluster's `CodeTable` and emits native IC stubs for property and array sites.

### Tier 2: Helios (O1 and O2)

`Helios` (`engine/jit/helios`, `engine/jit/helios_x64`) is an SSA and e-graph optimizing compiler targeting x86-64 with two optimization tiers:

- **`Helios O1` (Fast):** Quick speculative optimization consuming `Ray`/`Glint` type and shape feedback, performing inline caching, bounds-check elimination, inline nursery bump allocation, and register allocation with fast compile times.
- **`Helios O2` (Peak):** Full e-graph algebraic simplification, loop-invariant code motion, scalar replacement, and AVX2 SIMD vectorization for tight numeric and typed-array loops.

#### Z3-proved rewrite rules

Algebraic rewrite rules for `Helios` are defined declaratively in `engine/jit/data/helios/ir.rules`. The offline tool `oct_helios_rules` emits SMT-LIB2 equivalence queries from the operations' formal semantics and verifies them with Z3 (Z3 is strictly an offline verification tool, never linked into the engine). Every rule in the rule table must either have a verified Z3 proof hash recorded in `tests/proofs/cache.txt` (47 proved rules) or be explicitly listed on the fuzz-only list (`engine/jit/data/helios/fuzz-only.txt`) for memory/effect rules. `oct_helios_rules --check` verifies both the proof cache and the generated matchers (`matcher.mk`, `matcher_tables.mk`).

#### Deoptimization and debugger invalidation

Speculative guards in `Helios` carry compact exit descriptors mapping machine registers and spill slots back to exact `Ray` bytecode registers and program counters. On a guard failure, realm assumption invalidation, or debugger breakpoint attachment, the runtime reconstructs the exact interpreter frame and seamlessly resumes execution in `Ray`.

### RegExp JIT

`engine/jit/rx` compiles hot ECMAScript regular expressions to native x86-64 machine code alongside the backtracking interpreter in `engine/exec/regex`. Both paths honor `ClusterOptions.regex_step_limit` when configured by the host. The backtracking and Pike interpreters compute their next stop before each batch. A positive step budget can end a batch before the regular 4,096-step interrupt poll. A match finishing exactly at the limit is valid.

### WebAssembly Core 2.0 + SIMD128 runtime

Octavian embeds a complete three-tier WebAssembly Core 2.0 + SIMD128 engine with zero C and zero additional `unsafe` blocks:

- **Decoder & validator (`engine/front/wasm`):** Panic-free binary decoder and Appendix A.3 single-pass polymorphic validator covering Core 2.0 and all 236 SIMD128 opcodes.
- **Tier 0 `WasmInterp` (`engine/exec/wasm`, `engine/exec/builtins/wasm`):** Generic interpreter sharing full Core 2.0 + SIMD128 semantics between `--lockdown` (zero executable memory) and the `WebAssembly.*` JS API.
- **Tier 1 `Glint-Wasm` Liftoff (`engine/jit/wasm`):** Single-pass x86-64 baseline JIT over the frozen 128-byte `WasmVmCtx` ABI (Windows x64 and Linux SysV) with 10 GiB hardware guard-page linear memories (`engine/heap/cage/wasm_mem.mk` + lock-free Dekker trap table in `engine/platform/fault/trap_table.mk`) and loop back-edge tier-up countdowns.
- **Tier 2 `Helios-Wasm O2` (`engine/jit/wasm_ir`, `engine/jit/wasm`):** Dedicated arena-backed SSA-with-block-parameters optimizer (constant folding, Granlund-Montgomery constant div/rem, BMI1 `andn`/BMI2 `rorx`, GVN, LICM, trap-precise BCE, bounded self-recursion inlining, pure triangle/diamond If-Conversion into branchless `cmov`, exact 2x/4x loop unrolling with LCSSA) and 12-GPR / 14-XMM backtracking linear-scan register allocator with 16-byte aligned `V128` spill recycling, paired with Helios JS O2 direct inline exported-Wasm fast calls (`engine/jit/helios_x64`, `engine/jit/rt`).

## Values, objects, and virtual cages

### 64-bit NaN-boxed values

JavaScript values are represented as 64-bit NaN-boxed words (`oct_heap.word.Value`):

- IEEE-754 `f64` doubles occupy the canonical floating-point space.
- Quiet-NaN tag spaces encode `undefined`, `null`, booleans, 32-bit signed integers (`int32`), and compressed 32-bit cage indexes for heap objects, strings, symbols, and BigInts.

### Pointer-compressed virtual cage

Every cluster owns an isolated virtual address space (`engine/heap/cage`, `engine/platform/vm`) split into two cages plus out-of-cage trusted metadata:

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/memory-dark.svg">
  <source media="(prefers-color-scheme: light)" srcset="assets/memory-light.svg">
  <img alt="Octavian Virtual Cages, Halo GC, and Memory Isolation" src="assets/memory-dark.svg" width="100%">
</picture>

- **Object cage (65 GiB reserved):**
  - `0..4 MiB`: unmapped null guard chunk (catches zero/null index dereferences).
  - `4 MiB..32 GiB`: usable 32 GiB object heap divided into 4 MiB chunks and 32 KiB Immix blocks, indexed by 32-bit compressed offsets.
  - `32 GiB..65 GiB`: 33 GiB unmapped high guard region.
- **Data cage (ArrayBuffer / TypedArray / SharedArrayBuffer backing stores):**
  - `ClusterPreset.Compact` (default): `64 GiB` usable + `64 KiB` tail guard (`129 GiB` total cage reservation).
  - `ClusterPreset.BrowserSite` (opt-in): `1 TiB` usable + `64 KiB` tail guard (`1.065 TiB` total cage reservation), plus up to 16 optional 10 GiB Wasm guard reservations.
- **Trusted space (out-of-cage, 256 MiB default):** Holds security-critical metadata outside the JS object heap: shape tables, `BlockTable` descriptors, `CodeTable`, `HooksBlock`, atom/symbol registries, and GC mark bitmaps.

### Shapes and object layout

Objects use hidden classes (`Shape` in `engine/object/shape`) organized in a transition tree. Each object cell stores its shape ID, inline property slots, out-of-line property store reference, and elements store (`PackedInt32`, `PackedDouble`, `PackedValues`, holey, or dictionary). Objects that undergo heavy dynamic mutation transition to dictionary mode.

## Halo garbage collector

`Halo` (`engine/heap/halo`, `engine/heap/barrier`) is a generational, moving, and concurrent garbage collector built over 32 KiB Immix blocks:

- **Per-agent nursery:** Bump-allocated young generation sized adaptively between 8 and 512 blocks (`256 KiB`–`16 MiB`, configurable via `--nursery=<blocks>`). Minor collections evacuate surviving young objects and update roots via the VM stack and handle tables.
- **Immix old space:** Line-marked 32 KiB blocks with opportunistic evacuation of fragmented blocks, incremental marking, and pre-tenured direct old-space allocation (`AllocOld`) for long-lived host/DOM objects.
- **Write barriers:** Generational remembered-set barriers for old-to-young edges and snapshot-at-the-beginning (SATB) barriers for concurrent marking.
- **Concurrent public heap:** Immutable values shared across agents in a cluster (`share(...)`) live in cluster-wide public blocks collected concurrently with dedicated marking helpers, without stalling private agent nurseries.
- **Weak semantics:** Full support for `WeakRef`, `WeakMap`, `WeakSet`, `FinalizationRegistry`, host `WeakMember` slots, and external `ArrayBuffer` weak finalizers.

## `"OCTI"` cold-start snapshots

Octavian can serialize a fully bootstrapped realm (atoms, well-known symbols, shape transition graph, built-in intrinsic objects, prototypes, native function indices, and global bindings) into a deterministic, relocatable binary `"OCTI"` snapshot (`engine/heap/image`, `engine/api/snapshot.mk`).

- **Integrity verification:** Every snapshot carries a header magic (`"OCTI"`), format version, ABI and cluster-feature fingerprint (matching intrinsic count, native tables, `shared_memory`, `experimental_structs`, and `proposals`), and a full BLAKE3 checksum verified before any heap allocation.
- **Fast startup:** `PrepareBootSnapshot` verifies and decodes a snapshot once in memory so repeated `Cluster.EnterFromPreparedSnapshot` calls restore a complete realm in **1.661 ms median** (`1.285 ms` min) on ThinLTO builds. See [doc/benchmarks.md](benchmarks.md) and [doc/cli.md](cli.md#oct_mkimage-snapshots).
