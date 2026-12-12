# Contributing to Octavian

This page explains how the repository is laid out, how to build and verify changes, and the rules every contribution follows. To learn how the engine works, start with [doc/architecture.md](doc/architecture.md) and the [documentation index](doc/README.md).

Octavian is released under the Apache License 2.0 (see [LICENSE](LICENSE)). By contributing, you agree that your contributions are released under the same license.

## Repository layout

Octavian is a 28-member Mk workspace rooted at `pkg.mk`. Dependencies flow strictly downward through the engine layers.

| Path | What |
|---|---|
| `engine/base` | Shared low-level primitives (`oct_base`): bit math, hashing, numeric formatting/parsing, collections, Unicode helpers, and synchronization primitives. |
| `engine/platform` | OS abstraction layer (`oct_platform`): virtual memory reservations, W^X executable `CodeSpace`, CPU feature detection, fault handling, and OS-specific backends. |
| `engine/heap` | Virtual cage (`Compact` and `BrowserSite`), trusted tables, NaN-boxed `Value` representation, VM stack, tear-free shared memory, `"OCTI"` image codec, and the `Halo` garbage collector. |
| `engine/object` | Shapes and transition trees, inline/dictionary properties, dense and sparse elements, strings and atoms, symbols, BigInts, closures, exotic objects, and realms. |
| `engine/front` | `Prism` lexer/parser (JS, TS, JSX), TypeScript type stripper, `Lumen` bytecode compiler, bytecode verifier, and `Spectrum` opcode definitions. |
| `engine/exec` | `Ray` threaded interpreter, inline caches, runtime dispatch, ECMAScript built-ins, RegExp engine, structured serialization, and multi-agent services. |
| `engine/jit` | `Glint` baseline JIT, `Helios` `O1`/`O2` optimizing JIT (SSA/e-graph, Z3-proved rewrite matcher, x86-64 codegen, AVX2 vectorization), RegExp JIT, and JIT runtime. |
| `engine/api` | Public Mk embedding API (`octavian`): `Engine`, `Cluster`, `Inside`, `gen Bind`, `gen Class`, buffers, promises, modules, snapshots, debugger, and profiler. |
| `engine/inspector` | Chrome DevTools Protocol (`Runtime`, `Debugger`, `Profiler`, `HeapProfiler`) session engine (`oct_inspector`). |
| `engine/capi` | Stable 159-export C11 ABI (`oct_capi`), building `octavianjs` (shared), `octavianjs_static` (static), and `engine/capi/octavian.h`. |
| `engine/checking` | Test- and checking-only heap verification, stress modes, differential/fuzzing targets (`oct_checking`; never linked into the shipping binary). |
| `cmd/octavian` | Command-line binaries: `octavian` (shipping shell), `octavian_check` (checking and stress shell), and `octavian_fuzz` (persistent REPRL fuzz worker). |
| `tools/` | First-party verification and developer tools: `lint` (`oct_lint`), `perimeter` (`oct_perimeter`), `test262` (`oct_test262`), `diff` (`oct_diff`), `fuzz` (`oct_fuzzdrive`), `bench` (`oct_bench`), `mkimage` (`oct_mkimage`), `spectrum` (`oct_spectrum`), `reduce` (`oct_reduce`), `ci` (`oct_ci`), `cagetest` (`oct_cagetest`), `abitest` (`oct_abitest`), `capi` (`oct_header`), `helios_rules` (`oct_helios_rules`), `protosim` (`oct_protosim`), and `tsconf` (`oct_tsconf`). |
| `tests/` | Smoke suite (`tests/smoke/`), Test262 scope and expectations (`tests/test262/`), benchmarks (`tests/bench/`), negative compile-fail tests (`tests/neg/`), lint baseline, and Z3 proof cache (`tests/proofs/`). |
| `doc/` | User and contributor documentation. |

## Building and testing

Install **[Mk 0.11.1](https://github.com/zerodayokay/Mk-Lang/releases/tag/v0.11.1)** (official release bundles ship the matching LLVM 21 `clang` and `lld` toolchain).

### Fast inner loop

While iterating on a single workspace member, type-check and test only that member:

```sh
mk check -j 4 ./engine/exec
mk test -j 4 --backend=native ./engine/exec
```

On Windows PowerShell, `.\tools\mk.ps1` wraps `mk` with automatic toolchain and LLVM detection:

```powershell
.\tools\mk.ps1 check -j 4 ./engine/exec
.\tools\mk.ps1 test -j 4 --backend=native ./engine/exec
```

### Full workspace build and formatting

```sh
mk fmt --check engine
mk fmt --check cmd
mk fmt --check tools
mk check -j 4 --all-targets ./...
mk build -j 4 --bin octavian ./cmd/octavian
mk test -j 4 ./engine/exec
```

### Automated gate script

On Windows PowerShell, `tools/quick-gate.ps1` chains type-checking, member tests, perimeter enforcement, linting, and smoke tests:

```powershell
# Fast verification (skips slow whole-workspace query lint)
.\tools\quick-gate.ps1 -Jobs 4 -Members ./engine/exec -Fast

# Full merge gate (enforces full oct_lint including GC root-safety checks)
.\tools\quick-gate.ps1 -Jobs 4 -Members ./engine/exec -All
```

### CLI smoke tests

The gate, CI, profile training and release packaging all use [the same runner](tests/smoke/run.py).
The runner uses the Python 3 standard library. Build all three shell binaries first.

```sh
mk build -j 4 ./cmd/octavian
python3 -I -X utf8 tests/smoke/run.py ./octavian
python3 -I -X utf8 tests/smoke/run.py ./octavian_check --config=ray --timeout=90
python3 -I -X utf8 tests/smoke/run.py ./octavian --config=helios-o2-forced --timeout=90
```

On Windows use `python` and the `.exe` paths. Add each new script to [the manifest](tests/smoke/manifest.txt).
Place imported dependencies under `tests/smoke/fixtures/`. In the leading comment block,
declare `expect-exit` and one `expect-stdout` per line of output. Use `expect-args` for
space-separated flags and `expect-stderr-contains` for an expected diagnostic. The runner
requires empty output on any stream without an expectation.

### Verification tools

Run the specialized verification tools whenever you touch their corresponding subsystem:

| Tool | Command | What it verifies |
|---|---|---|
| `oct_perimeter` | `./oct_perimeter` | Confirms `unsafe`, `extern`, and `asm` appear only in `tools/perimeter/modules.txt` and no module exceeds its committed count in `tools/perimeter/counts.txt`. |
| `oct_lint` | `./oct_lint` | Enforces architectural rules: layering, no raw GC pointers live across collection points, lock declarations matching [doc/concurrency.md](doc/concurrency.md#lock-hierarchy), `Io` isolation, and shared-memory boundaries. |
| `oct_header` | `./oct_header check` | Verifies `engine/capi/octavian.h` matches `engine/capi/capi/api*.mk` and compiles cleanly under Clang C11. Regenerate with `./oct_header generate`. |
| `oct_abitest` | `./oct_abitest` | Exercises all 159 C11 exports in-process, dynamically linked against `octavianjs`, and statically linked against `octavianjs_static`. |
| `oct_helios_rules` | `./oct_helios_rules --check` | Verifies every `Helios` IR rewrite rule in `engine/jit/data/helios/ir.rules` has a matching Z3 proof in `tests/proofs/cache.txt` (or is on the fuzz-only list) and that generated matchers are up to date. |
| `oct_cagetest` | `./oct_cagetest --self-test` | Runs in-child virtual cage corruption tests across all 7 corruption classes and verifies fault-containment and `--planted-fail` detection. |
| `oct_fuzzdrive` | `./oct_fuzzdrive check` / `replay` | Validates the 25 active fuzz targets, stack audits, and seed corpora, and replays every seed through `octavian_fuzz`. |
| `oct_test262` | `./oct_test262 --suite <path> --config default` | Runs targeted or full ECMAScript Test262 conformance suites against `octavian` or `octavian_check`. |
| `oct_tsconf` | `./oct_tsconf` | Runs TypeScript, JSX, and bytecode verifier conformance cases. |

## Rules

### Zero C in the engine and zero external runtime dependencies

- The engine, shell, and tools are written in Mk and use only Mk's standard library.
- C appears only in ABI/header verification harnesses (`tools/abitest/c/`), never inside `engine/` or `cmd/`.

### Strict layering

- Workspace members import only lower layers as declared in `pkg.mk`.
- Direct OS calls live only in `engine/platform`.
- `Io` does not enter engine layers below `engine/api` outside the allowlist enforced by `oct_lint`.
- Compilers in `engine/jit` are reached from lower layers strictly through hook tables, never upward imports.

### Unsafe perimeter policy

- `unsafe`, `extern`, and `asm` are permitted only inside the modules listed in `tools/perimeter/modules.txt`.
- Every `unsafe` block must be as small as possible and carry a reason string naming the invariant it relies on and where that invariant is established.
- `tools/perimeter/counts.txt` records the maximum `unsafe` block count per perimeter module (currently 90 total across 14 modules). Counts may ratchet down freely; increasing a count or adding a perimeter module requires explicit review and justification.
- Never add an `unsafe` block to work around a missing safe API when a safe refactor or standard-library primitive can solve the problem cleanly.

### Panic-free input handling

- No JavaScript, TypeScript, JSX, RegExp, JSON, bytecode, snapshot, CDP message, or C ABI input may trigger a process panic.
- Language errors are JavaScript exception values or explicit Mk error returns, never panics.
- Unavoidable internal invariant assertions are allowed only on paths unreachable from untrusted input and must state why the invariant holds.

### Generated files

Do not hand-edit generated files. Regenerate them with their owning tools:

- `engine/capi/octavian.h` — `./oct_header generate`
- `engine/jit/helios/matcher.mk` and `matcher_tables.mk` — `./oct_helios_rules --root .`
- `engine/exec/ray_gen/` — `./oct_spectrum`
- `cmd/octavian/version/version.mk` — `./oct_ci stamp`

### Comments

- Every source file starts with a header of three labelled parts: `Why:` (the problem the file solves), `What:` (what it provides, by name), and `How:` (the approach, and anything surprising).
- Comments explain the code as it is. They never cite tickets, plans, reviews, or internal tracking numbers, and never tell the history of a change; the commit message holds that.
- Spec algorithms cite the ECMA-262 section or abstract operation name and step numbers. Any intentional divergence is marked with `// OCT: <reason>`.

### File modularity and style

- Keep source files focused on one concept and at most **1,000 lines**. Split a file when it grows to hold two distinct responsibilities.
- Format all Mk code with `mk fmt` and follow [doc/style.md](doc/style.md).
- Any user-visible change updates the relevant document in `doc/` and adds an entry to [CHANGELOG.md](CHANGELOG.md).

### Benchmarks and measurements

- Never publish performance figures without the exact command, build flags (`--release`, `--lto`, `--pgo`), hardware specification, and measurement date.
- Peer comparisons must be recorded on an idle machine with verified output parity. See [doc/benchmarks.md](doc/benchmarks.md).
