<p align="center">
  <img src="doc/assets/octavian-logo.jpg" alt="Octavian" width="220">
</p>

<h1 align="center">Octavian</h1>

<p align="center">
  A fast, memory-safe JavaScript, TypeScript, and WebAssembly engine written exclusively in <a href="https://github.com/zerodayokay/Mk-Lang">Mk</a>, with zero C in the engine and zero external runtime dependencies.
</p>

<p align="center">
  <a href="https://github.com/zerodayokay/Octavian/actions/workflows/ci.yml"><img src="https://github.com/zerodayokay/Octavian/actions/workflows/ci.yml/badge.svg" alt="CI"></a>
  <a href="https://github.com/zerodayokay/Octavian/releases/latest"><img src="https://img.shields.io/github/v/release/zerodayokay/Octavian" alt="Release"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/license-Apache--2.0-blue" alt="License"></a>
  <a href="doc/conformance.md"><img src="https://img.shields.io/badge/Test262-96.92%25-brightgreen" alt="Test262"></a>
  <a href="doc/security.md"><img src="https://img.shields.io/badge/unsafe%20blocks-90%20(0%20in%20core)-10b981" alt="Unsafe Perimeter"></a>
</p>

**Testing the pre-alpha** — [0.5.1-prealpha.2](CHANGELOG.md#051-prealpha2) fixes a Helios JIT error on Linux x86-64 and improves typed-array operations, JSON, strings and collection reuse. [See measured results and limitations](doc/prealpha-measurements.md).

**New in [Octavian 0.5.0](CHANGELOG.md#050)** — Run the optimizing JIT on Linux x86-64, start agents from prepared application snapshots, and exchange UTF-8 JSON directly with the host. Source builds and CI use [Mk 0.10.0](MK_VERSION).

## Documentation

| | |
|---|---|
| [Architecture](doc/architecture.md) | Three-tier execution (`Ray`, `Glint`, `Helios`), `Halo` GC, pointer-compressed virtual cages, and `"OCTI"` snapshots. |
| [CLI](doc/cli.md) | Running JavaScript, TypeScript, JSX, and ES modules from the command line, `--inspect` debugging, and `oct_mkimage`. |
| [Embedding in Mk](doc/embedding-mk.md) | Native Mk API (`octavian`): clusters, `gen octavian.Bind`, `gen octavian.Class`, zero-copy buffers, promises, modules, and debugging. |
| [Embedding in C](doc/embedding-c.md) | Stable 159-export C11 ABI (`engine/capi/octavian.h`), dynamic and static libraries, host callbacks, and browser hooks. |
| [Concurrency](doc/concurrency.md) | Clusters, multi-agent scheduling, `SharedArrayBuffer`, `Atomics`, `octavian:agents`, and the engine lock hierarchy. |
| [Security](doc/security.md) | Minimal audited `unsafe` perimeter, W^X code space, virtual cage isolation, cage corruption testing, and fuzzing. |
| [Conformance](doc/conformance.md) | ECMAScript, TypeScript, and JSX coverage, Test262 results, and 1.0 scope boundaries. |
| [Benchmarks](doc/benchmarks.md) | Methodology, ThinLTO + PGO builds, `"OCTI"` cold-start latency, and peer comparisons against V8 and QuickJS-ng. |
| [Code style](doc/style.md) | Source layout, comment conventions, panic-free input handling, and engine coding rules. |
| [All documents](doc/README.md) | Complete index of Octavian documentation. |

## Why Octavian

Octavian is designed for two embedding targets at once: high-throughput JavaScript/TypeScript server and CLI runtimes, and multi-realm browser engines.

- **Three execution tiers for JS/TS and WebAssembly.** A single `Spectrum` specification drives `Ray` (threaded interpreter with ICs), `Glint` (baseline JIT with loop OSR), and `Helios` (`O1`/`O2` SSA/e-graph JIT with AVX2 vectorization and Z3-proved rewrites), alongside a RegExp JIT and a full **WebAssembly Core 2.0 + SIMD128** three-tier runtime (`WasmInterp` -> `Glint-Wasm` Liftoff -> `Helios-Wasm O2`) with 10 GiB hardware guard-page linear memories.
- **Zero `unsafe` in engine core.** Parser, bytecode compiler and verifier, interpreter, object model, builtins, garbage collector algorithms, compilers, and trusted tables are written in safe Mk. Hardware, OS virtual-memory, W^X JIT entry, and C ABI boundaries are isolated inside 14 perimeter modules totaling 90 `unsafe` blocks.
- **Virtual cage and moving generational GC.** Each cluster runs inside a pointer-compressed virtual cage (`Compact` 129 GiB or `BrowserSite` 1.065 TiB) with unmapped guard regions and out-of-cage trusted metadata. `Halo` combines bump-allocated nurseries, Immix old-space collection, concurrent public-heap GC, and deterministic `"OCTI"` realm snapshots that boot in under 2 ms.
- **First-class Mk and C11 embedding.** Mk hosts get compile-time binding generators (`gen octavian.Bind`, `gen octavian.Class`), borrow-checked zero-copy binary I/O views, event-loop and `AsyncContext` hooks, ES module loaders, and an integrated Chrome DevTools Protocol server. C, C++, and Rust hosts get a 159-export C11 ABI shipped as both shared and static libraries.

## Architecture

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="doc/assets/pipeline-dark.svg">
  <source media="(prefers-color-scheme: light)" srcset="doc/assets/pipeline-light.svg">
  <img alt="Octavian Three-Tier Execution and Compilation Pipeline" src="doc/assets/pipeline-dark.svg" width="100%">
</picture>

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="doc/assets/memory-dark.svg">
  <source media="(prefers-color-scheme: light)" srcset="doc/assets/memory-light.svg">
  <img alt="Octavian Virtual Cages, Halo GC, and Memory Isolation" src="doc/assets/memory-dark.svg" width="100%">
</picture>

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="doc/assets/layers-dark.svg">
  <source media="(prefers-color-scheme: light)" srcset="doc/assets/layers-light.svg">
  <img alt="Octavian Layered Workspace DAG and Dual Embedding Surfaces" src="doc/assets/layers-dark.svg" width="100%">
</picture>

See [doc/architecture.md](doc/architecture.md) for full details on each compiler tier, virtual cage layout, and GC protocol.

## A taste of Octavian

### Command line

Run JavaScript, TypeScript, JSX, or ES modules directly:

```sh
octavian -e 'print("hello from Octavian")'
octavian app.ts --arg1 value
octavian --module entry.mts
octavian --inspect-brk app.js
```

### Embedding in Mk

Bind a safe Mk function, create a cluster, and run JavaScript inside an agent:

```go
import octavian

Add(a: i32, b: i32): i32 {
    return a + b
}

gen octavian.Bind(Add)

view struct RunCtx {
    sys: &System
}

EvalInside(w: mut octavian.Inside, ctx: mut RunCtx) {
    _ = w.Eval("hello.js", "print('2 + 40 =', Add(2, 40))") else { return }
    out := w.Output()
    if out.Len() > 0 {
        ctx.sys.Print("{s}", (s: str.From(out) else { "" })) else {}
    }
}

EngineBody(e: mut octavian.Engine, sc: &Scope, sys: &System into sc) {
    var cl := e.NewCluster(sys.arena, octavian.ClusterOptions.Default()) else { return }
    _ = cl.RegisterHostFunction(AddBinding())
    var ctx := RunCtx(sys: sys)
    _ = cl.Enter(&*e, sys.arena, none, mut ctx, EvalInside) else {}
    cl.Close(e)
}

export Main(sys: &System) {
    _ = octavian.Run[&System](sys.arena, sys.io, octavian.Options.Default(), sys, EngineBody) else {}
}
```

### Embedding in C11

Link against `octavianjs` (shared) or `octavianjs_static` (static, with `-DOCT_STATIC`) and include `engine/capi/octavian.h`:

```c
#include <stdio.h>
#include "engine/capi/octavian.h"

static oct_status eval_cb(void *ctx, oct_agent *agent) {
    double *out_num = (double *)ctx;
    oct_scope scope;
    oct_status st = oct_scope_open(agent, &scope);
    if (st != OCT_OK) return st;

    const char src[] = "21 * 2";
    oct_value res = oct_value_undefined();
    st = oct_eval(agent, "calc.js", 7, src, sizeof(src) - 1, &res);
    if (st == OCT_OK) {
        st = oct_value_get_double(res, out_num);
    }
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

    if (oct_engine_new(&eo, &engine) == OCT_OK &&
        oct_cluster_new(engine, NULL, &cluster) == OCT_OK &&
        oct_agent_new(cluster, NULL, &agent) == OCT_OK) {
        double result = 0.0;
        if (oct_agent_run(agent, eval_cb, &result, OCT_NO_TIMEOUT, NULL) == OCT_OK) {
            printf("result = %.0f\n", result);
        }
    }

    if (agent) oct_agent_release(agent);
    if (cluster) oct_cluster_free(cluster);
    if (engine) oct_engine_free(engine);
    oct_mk_stop();
    return 0;
}
```

## Getting started

### Install

A release bundle ships the standalone `octavian` binary plus the C11 shared/static libraries and `octavian.h`, with **no Mk, LLVM, Go, or external runtime dependencies**.

On Windows (x86-64), in PowerShell:

```powershell
irm https://github.com/zerodayokay/Octavian/releases/latest/download/install.ps1 | iex
```

On Linux (x86-64), in a terminal:

```sh
curl -fsSL https://github.com/zerodayokay/Octavian/releases/latest/download/install.sh | sh
```

The installer verifies the release archive's SHA-256 against `SHA256SUMS.txt`, unpacks it under `%LOCALAPPDATA%\octavian` (Windows) or `~/.local/share/octavian` (Linux), and adds it to your user `PATH`. Open a new terminal and run:

```sh
octavian --version
octavian -e 'print("hello from Octavian")'
```

To install a specific version, set `$env:OCTAVIAN_VERSION = '0.5.0'` before the Windows command, or pass `| sh -s -- --version 0.5.0` on Linux. You can also download archives directly from the [Releases page](https://github.com/zerodayokay/Octavian/releases/latest) or inspect `tools/install/install.ps1` and `tools/install/install.sh` before running them.

### Building from source

Install **[Mk 0.10.0](https://github.com/zerodayokay/Mk-Lang/releases/tag/v0.10.0)** (official release bundles include the matching LLVM 21 `clang` and `lld` toolchain — no separate LLVM or Go install is required):

```powershell
# Windows (PowerShell)
& ([scriptblock]::Create((irm https://github.com/zerodayokay/Mk-Lang/releases/download/v0.10.0/install.ps1))) -Version 0.10.0
```

```sh
# Linux (x86-64 / AArch64) and Apple Silicon macOS
curl -fsSL https://github.com/zerodayokay/Mk-Lang/releases/download/v0.10.0/install.sh | sh -s -- --version 0.10.0
```

Open a new terminal so `mk` is on `PATH`, then clone and build Octavian:

```sh
git clone https://github.com/zerodayokay/Octavian
cd Octavian

# Type-check the full workspace
mk check -j 4 ./...

# Build the shipping CLI binary (outputs ./octavian or .\octavian.exe)
mk build -j 4 --release --bin octavian ./cmd/octavian
./octavian --version
./octavian -e 'print("hello from Octavian")'

# Build the shared and static C11 libraries
mk build -j 4 --release ./engine/capi
```

On Windows PowerShell, `.\tools\mk.ps1` wraps `mk` with automatic toolchain detection (using your installed `mk` on `PATH` or a workspace-pinned compiler if present), and `.\tools\pgo-build.ps1` runs the full ThinLTO + PGO release build pipeline:

```powershell
.\tools\mk.ps1 build -j 4 --release --bin octavian ./cmd/octavian
.\octavian.exe -e 'print("hello from Octavian")'

# Full ThinLTO + PGO optimized release build
.\tools\pgo-build.ps1 -Jobs 4 -Lto on
```

### Running tests

Test individual engine or shell packages directly (some `tools/*` packages such as `tools/test262`, `tools/diff`, and `tools/bench` expect external conformance/peer checkouts; see [CONTRIBUTING.md](CONTRIBUTING.md)):

```sh
# Run unit tests for any engine member or the CLI shell
mk test -j 4 ./engine/base
mk test -j 4 ./engine/platform
mk test -j 4 ./engine/heap
mk test -j 4 ./engine/object
mk test -j 4 ./engine/front
mk test -j 4 ./engine/exec
mk test -j 4 ./engine/jit
mk test -j 4 ./engine/api
mk test -j 4 ./cmd/octavian

# Verify the unsafe perimeter and Z3-proved Helios rewrite rules
mk build -j 4 ./tools/perimeter
mk build -j 4 ./tools/helios_rules
./oct_perimeter
./oct_helios_rules --check
```

To verify the C11 ABI (`./oct_header check` and `./oct_abitest` on Windows, which additionally require `lld-link` and `llvm-readobj` from a full LLVM install), build `./engine/capi`, `./tools/capi`, and `./tools/abitest` first — see [CONTRIBUTING.md](CONTRIBUTING.md#verification-tools).

## Performance snapshot

All benchmarks were measured on an idle Windows 11 Pro machine (AMD Ryzen 7 9800X3D, 64 GiB RAM) comparing **Octavian `v0.3.0` (ThinLTO + PGO)** directly against **standalone non-Node V8 `d8` (`16.1.74`, official Win64 release)** with **0 parity errors**. We report **warmed in-process steady-state throughput** and **cold CLI wall-clock time** separately so peak JIT throughput and startup speed are both transparent. Full tables, Peak RSS, and methodology are in [doc/benchmarks.md](doc/benchmarks.md).

### Warmed steady-state throughput (in-process, excluding startup)

Across all 15 warmed in-process kernels (3 alternating fresh processes per engine, checksummed batches, idle machine), Octavian beats standalone V8 `d8 16.1.74` at **`0.807x` V8 geometric mean (`1.24x` faster overall)** — winning **7 of 15** kernels outright, tying **3**, staying within `1.15x`–`1.27x` on the remaining 5, and using lower Peak RSS on **all 15 of 15** kernels:

| Warmed workload | Octavian (ThinLTO+PGO) | Standalone V8 `d8` (`16.1.74`) | Octavian vs V8 `d8` | Peak RSS (Oct / `d8`) |
|---|---:|---:|---:|---:|
| `alloc-object` | **0.167 ms** | 0.750 ms | **`4.50x` faster** (`0.22x`) | 23.8 / 35.1 MiB |
| `closure` | **0.458 ms** | 1.000 ms | **`2.18x` faster** (`0.46x`) | 19.1 / 33.2 MiB |
| `prop-get-mono` | **0.208 ms** | 0.375 ms | **`1.80x` faster** (`0.56x`) | 18.8 / 32.4 MiB |
| `arith-int` | **0.458 ms** | 0.750 ms | **`1.64x` faster** (`0.61x`) | 18.5 / 32.9 MiB |
| `json-keys` | **56.000 ms** | 84.500 ms | **`1.51x` faster** (`0.66x`) | 54.5 / 73.2 MiB |
| `prop-get-mega` | **1.292 ms** | 1.792 ms | **`1.39x` faster** (`0.72x`) | 26.3 / 33.4 MiB |
| `try-catch` | **40.500 ms** | 47.000 ms | **`1.16x` faster** (`0.86x`) | 29.6 / 37.1 MiB |
| `arith-double` | **1.125 ms** | 1.125 ms | **`1.00x` (tied)** | 18.6 / 32.6 MiB |
| `prop-get-miss` | **0.208 ms** | 0.208 ms | **`1.00x` (tied)** | 23.0 / 32.2 MiB |
| `prop-set` | **0.208 ms** | 0.208 ms | **`1.00x` (tied)** | 19.2 / 35.0 MiB |
| `rx-exec` (RegExp) | **11.500 ms** | 10.000 ms | `1.15x` `d8` | 34.4 / 35.7 MiB |
| `array-index` | **0.458 ms** | 0.375 ms | `1.22x` `d8` | 23.1 / 38.1 MiB |
| `call` | **0.208 ms** | 0.167 ms | `1.25x` `d8` | 18.7 / 35.3 MiB |
| `prop-get-poly` | **0.625 ms** | 0.500 ms | `1.25x` `d8` | 19.7 / 32.8 MiB |
| `string-concat` | **0.583 ms** | 0.458 ms | `1.27x` `d8` | 31.4 / 36.5 MiB |
| **15-kernel geometric mean** | **`0.807x` `d8`** | `1.00x` | **`1.24x` faster than V8 `d8`** | **Lower on 15/15** |

On the paired variable-input harnesses (`oct_bench run warm`), changing-input `call` runs in **`0.078 ms`** vs V8 `d8` `0.076 ms` (`1.03x`), and held-out Acorn `8.19.0` parsing runs in **`0.258 ms`** (vs V8 `d8` `0.003 ms`).

### Cold CLI wall-clock time (startup + execution, idle machine)

Including cold CLI process startup (`0` parity errors), Octavian ThinLTO + PGO sweeps **16 of 16 workloads** against standalone V8 `d8 16.1.74` at **`0.547x` V8 geometric mean (`1.83x` faster overall)**:

| Cold CLI workload | Octavian (ThinLTO+PGO) | Standalone V8 `d8` (`16.1.74`) | Octavian vs V8 `d8` | Peak RSS (Oct / `d8`) |
|---|---:|---:|---:|---:|
| `arith-int` | **10.16 ms** | 32.82 ms | **`3.23x` faster** | 13.7 / 34.2 MiB |
| `try-catch` | **26.84 ms** | 64.73 ms | **`2.41x` faster** | 18.4 / 34.2 MiB |
| `startup-empty` | **7.59 ms** | 18.29 ms | **`2.41x` faster** | 11.0 / 26.5 MiB |
| `arith-double` | **11.54 ms** | 27.70 ms | **`2.40x` faster** | 17.9 / 34.2 MiB |
| `prop-get-mono` | **10.08 ms** | 22.58 ms | **`2.24x` faster** | 18.4 / 31.9 MiB |
| `prop-get-miss` | **11.32 ms** | 22.93 ms | **`2.03x` faster** | 22.5 / 31.8 MiB |
| `prop-get-mega` | **11.60 ms** | 23.34 ms | **`2.01x` faster** | 18.6 / 32.2 MiB |
| `closure` | **11.71 ms** | 21.63 ms | **`1.85x` faster** | 18.1 / 32.1 MiB |
| `prop-get-poly` | **11.87 ms** | 21.88 ms | **`1.84x` faster** | 22.8 / 32.2 MiB |
| `call` | **12.21 ms** | 22.31 ms | **`1.83x` faster** | 17.9 / 32.1 MiB |
| `prop-set` | **12.14 ms** | 20.53 ms | **`1.69x` faster** | 22.2 / 31.7 MiB |
| `string-concat` | **14.55 ms** | 22.05 ms | **`1.52x` faster** | 24.5 / 34.3 MiB |
| `array-index` | **17.20 ms** | 23.93 ms | **`1.39x` faster** | 23.5 / 32.3 MiB |
| `alloc-object` | **22.82 ms** | 27.53 ms | **`1.21x` faster** | 26.3 / 34.4 MiB |
| `rx-exec` | **30.59 ms** | 36.51 ms | **`1.19x` faster** | 32.1 / 35.2 MiB |
| `json-keys` | **89.55 ms** | 105.92 ms | **`1.18x` faster** | 53.4 / 40.6 MiB |
| **16-workload geometric mean** | **`0.547x` `d8`** | `1.00x` | **`1.83x` faster (16/16 wins)** | **Lower on 15/16** |

- **Prepared `"OCTI"` snapshot cold start:** **1.594 ms median** (`1.366 ms` min) for a pre-bootstrapped realm with full built-in intrinsics.
- **Peak RSS:** **11.0–32.1 MiB** across the core microbenchmarks, RegExp, and startup (**lower than standalone V8 `d8` on 15/15 warmed and 15/16 cold workloads**).

### WebAssembly Core 2.0 + SIMD128 (`v0.4.0`)

Across an 11-kernel pure WebAssembly Core 2.0 + SIMD128 benchmark suite on the same idle Ryzen 7 9800X3D (5-trial interleaved median, `--release`, no PGO, **0 parity errors**, **+0 new `unsafe`**), **Octavian `v0.4.0` beats standalone V8 `d8 16.1.74` (Liftoff + TurboFan) at `0.983x` geometric mean (`1.02x` faster median; `0.956x` / `1.05x` faster min)**:

| WebAssembly kernel | Octavian `v0.4.0` (`--release`) | Standalone V8 `d8` (`16.1.74`) | Octavian vs V8 `d8` |
|---|---:|---:|---:|
| `wasm-sieve` | **16.00 ms** (`15.00 ms` min) | 19.29 ms | **`1.21x` faster** (`0.83x`) |
| `wasm-simd-i32x4` | **23.00 ms** (`22.00 ms` min) | 24.80 ms | **`1.08x` faster** (`0.93x`) |
| `wasm-fib-rec` | **20.00 ms** (`19.00 ms` min) | 21.29 ms | **`1.06x` faster** (`0.94x`) |
| `wasm-quicksort` | **35.00 ms** (`34.00 ms` min) | 35.31 ms | **`1.01x` faster** (`0.99x`) |
| `wasm-primes-div` | **22.00 ms** | 21.72 ms | `1.01x` (tie) |
| `wasm-mandelbrot` | **40.00 ms** | 39.39 ms | `1.02x` (tie) |
| `wasm-matmul-f64` | **18.00 ms** (`17.00 ms` min) | 17.70 ms | `1.02x` (tie) |
| `wasm-nbody-f64` | **21.00 ms** (`20.00 ms` min) | 20.64 ms | `1.02x` (tie) |
| `wasm-fib-iter` | **19.00 ms** (`18.00 ms` min) | 18.62 ms | `1.02x` (tie) |
| `wasm-simd-dot` | **31.00 ms** (`30.00 ms` min) | 30.32 ms | `1.02x` (tie) |
| `wasm-sha256-mix` | **16.00 ms** (`15.00 ms` min) | 15.32 ms | `1.04x` (tie) |
| **11 pure-Wasm geometric mean** | **`0.983x` `d8`** (`0.956x` min) | `1.00x` | **`1.02x` faster (`1.05x` min)** |

## Conformance & safety

- **Test262:** **89,554 / 92,399 (`96.92%`)** passing across non-`intl402` Test262 on both the default multi-tier JIT and pure-interpreter lockdown mode, with **0 crashes**, **0 timeouts**, and **0 interpreter-vs-JIT divergences** ([doc/conformance.md](doc/conformance.md)).
- **WebAssembly Core 2.0 + SIMD128:** Full Core 2.0 + all 236 SIMD128 opcodes and `WebAssembly.*` JS API with **136 / 136 bit-exact matches (0 diffs)** against standalone V8 `d8 16.1.74` across Tier 0 (`--lockdown`), Tier 1 (`Glint-Wasm` Liftoff), and Tier 2 (`Helios-Wasm O2`) ([doc/conformance.md](doc/conformance.md)).
- **Audited `unsafe` perimeter:** **90 `unsafe` blocks** confined to 14 explicitly listed perimeter modules across the entire workspace; **0 `unsafe` blocks** in the parser, bytecode compiler/verifier, interpreter, object model, builtins, GC algorithms, compilers, or public Mk API ([doc/security.md](doc/security.md)).
- **Formal & adversarial verification:** 47 Z3-proved Helios algebraic rewrite rules, 25 active panic-freedom fuzz targets with persistent REPRL support, and 7 classes of automated in-process virtual-cage corruption testing (`oct_cagetest`).

## Contributing

[CONTRIBUTING.md](CONTRIBUTING.md) covers the workspace layout, build and test gates, coding standards, and how to submit changes.

## Security

Report a vulnerability privately as described in [SECURITY.md](SECURITY.md).

## License

Apache-2.0. See [LICENSE](LICENSE).
