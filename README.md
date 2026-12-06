<p align="center">
  <img src="doc/assets/octavian-logo.jpg" alt="Octavian" width="220">
</p>

<h1 align="center">Octavian</h1>

<p align="center">
  A fast, memory-safe JavaScript and TypeScript engine written exclusively in <a href="https://github.com/zerodayokay/Mk-Lang">Mk</a>, with zero C in the engine and zero external runtime dependencies.
</p>

<p align="center">
  <a href="https://github.com/zerodayokay/Octavian/actions/workflows/ci.yml"><img src="https://github.com/zerodayokay/Octavian/actions/workflows/ci.yml/badge.svg" alt="CI"></a>
  <a href="https://github.com/zerodayokay/Octavian/releases/latest"><img src="https://img.shields.io/github/v/release/zerodayokay/Octavian" alt="Release"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/license-Apache--2.0-blue" alt="License"></a>
  <a href="doc/conformance.md"><img src="https://img.shields.io/badge/Test262-96.92%25-brightgreen" alt="Test262"></a>
  <a href="doc/security.md"><img src="https://img.shields.io/badge/unsafe%20blocks-90%20(0%20in%20core)-10b981" alt="Unsafe Perimeter"></a>
</p>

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

- **Three execution tiers from one semantics.** A single `Spectrum` specification drives the `Ray` threaded interpreter with inline caches, the `Glint` baseline JIT with loop OSR, and the `Helios` optimizing JIT (`O1` fast and `O2` peak SSA/e-graph compiler with AVX2 vectorization and Z3-proved algebraic rewrite rules), plus a dedicated RegExp JIT.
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

To install a specific version, set `$env:OCTAVIAN_VERSION = '0.2.0'` before the Windows command, or pass `| sh -s -- --version 0.2.0` on Linux. You can also download archives directly from the [Releases page](https://github.com/zerodayokay/Octavian/releases/latest) or inspect `tools/install/install.ps1` and `tools/install/install.sh` before running them.

### Building from source

Install **Mk 0.9.1 or newer** (official release bundles include the matching LLVM 21 `clang` and `lld` toolchain — no separate LLVM or Go install is required):

```powershell
# Windows (PowerShell)
irm https://github.com/zerodayokay/Mk-Lang/releases/latest/download/install.ps1 | iex
```

```sh
# Linux (x86-64 / AArch64) and Apple Silicon macOS
curl -fsSL https://github.com/zerodayokay/Mk-Lang/releases/latest/download/install.sh | sh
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

All benchmarks were measured on Windows 11 Pro (AMD Ryzen 7 9800X3D, 64 GiB RAM) comparing Octavian ThinLTO + PGO against Node.js `v26.13.1` (V8 `14.6.202.34`) and QuickJS-ng `0.18.0`. We report **cold process wall-clock time** and **warmed in-process steady-state throughput** separately so startup savings and JIT peak throughput are both transparent. Full tables, Peak RSS, and methodology are in [doc/benchmarks.md](doc/benchmarks.md).

### Warmed steady-state throughput (`v0.2.0`, in-process, excluding startup)

Across all 15 warmed in-process kernels (3 alternating fresh processes per engine, checksummed batches, idle machine), Octavian `v0.2.0`'s geometric-mean time relative to Node.js / V8 `14.6` dropped from **`5.46x`** (`v0.1.0`) and **`4.60x`** (`v0.1.1`) down to **`1.505x` V8 (`3.63x` faster overall)**. Octavian now wins **3 of 15** warmed kernels outright (`try-catch` **`2.90x` faster**, `arith-int` **`2.32x` faster**, `json-keys` **`1.12x` faster**), ties V8 on `prop-set` (`1.00x`), and sits within `1.20x`–`2.25x` of V8 on 8 more kernels:

| Warmed workload | Octavian `v0.1.0` | Octavian `v0.1.1` | **Octavian `v0.2.0`** | Node.js / V8 14.6 | `v0.2.0` vs V8 | vs `v0.1.0` |
|---|---:|---:|---:|---:|---:|---:|
| `try-catch` | 15.500 ms | 15.000 ms | **15.500 ms** | 45.000 ms | **`0.34x` (`2.90x` faster)** | `1.00x` |
| `arith-int` | 6.375 ms | 6.333 ms | **0.792 ms** | 1.833 ms | **`0.43x` (`2.32x` faster)** | **`8.05x` faster** |
| `json-keys` | 64.500 ms | 65.000 ms | **64.000 ms** | 71.500 ms | **`0.90x` (`1.12x` faster)** | `1.01x` |
| `prop-set` | 1.125 ms | 1.167 ms | **0.208 ms** | 0.208 ms | **`1.00x` (tied)** | **`5.41x` faster** |
| `prop-get-miss` | 2.250 ms | 2.250 ms | **0.250 ms** | 0.208 ms | `1.20x` | **`9.00x` faster** |
| `closure` | 5.333 ms | 5.292 ms | **1.000 ms** | 0.708 ms | `1.41x` | **`5.33x` faster** |
| `prop-get-mono` | 2.292 ms | 2.250 ms | **0.542 ms** | 0.375 ms | `1.44x` | **`4.23x` faster** |
| `rx-exec` (RegExp) | 223.500 ms | 207.500 ms | **29.500 ms** | 19.000 ms | `1.55x` | **`7.58x` faster** |
| `string-concat` | 4.000 ms | 3.958 ms | **0.792 ms** | 0.417 ms | `1.90x` | **`5.05x` faster** |
| `arith-double` | 5.750 ms | 5.750 ms | **2.167 ms** | 1.125 ms | `1.93x` | **`2.65x` faster** |
| `alloc-object` | 3.375 ms | 3.250 ms | **2.500 ms** | 1.208 ms | `2.07x` | `1.35x` faster |
| `call` | 6.500 ms | 0.583 ms | **0.375 ms** | 0.167 ms | `2.25x` | **`17.33x` faster** |
| `prop-get-poly` | 10.042 ms | 10.042 ms | **2.333 ms** | 0.833 ms | `2.80x` | **`4.30x` faster** |
| `prop-get-mega` | 10.083 ms | 10.083 ms | **9.583 ms** | 2.250 ms | `4.26x` | `1.05x` faster |
| `array-index` | 4.917 ms | 4.875 ms | **1.875 ms** | 0.417 ms | `4.50x` | **`2.62x` faster** |
| **15-kernel geometric mean vs V8** | `5.46x` V8 | `4.60x` V8 | **`1.505x` V8** | `1.00x` | **`1.505x` V8** | **`3.63x` faster** |

On the paired variable-input harnesses (`oct_bench run warm`, 6 alternating fresh process pairs), changing-input `call` dropped **`3.89x`** (`2.281 ms` -> `0.859 ms` -> **`0.586 ms`**, vs V8 `0.073 ms`) and held-out Acorn `8.19.0` parsing improved from `0.418 ms` to **`0.383 ms`** (vs V8 `0.0051 ms`).

### Cold process wall-clock time (startup + execution, idle machine)

Including cold CLI process startup (`112 / 112` verified stdout parity cells, `v0.2.0`), Octavian ThinLTO + PGO beats Node.js / V8 `14.6` on **13 of 16 CLI workloads** (`1.13x`–`3.84x`), completing 9 core workloads in **`<= 10.4 ms`**:

| Workload | Octavian `v0.2.0` (ThinLTO+PGO) | Node.js / V8 14.6 | QuickJS-ng 0.18.0 | Octavian vs V8 |
|---|---:|---:|---:|---:|
| `startup-empty` | **5.9 ms** | 22.5 ms | 5.1 ms | **3.84x faster** |
| `arith-int` | **9.6 ms** | 27.8 ms | 64.6 ms | **2.90x faster** |
| `try-catch` | **24.6 ms** | 69.6 ms | 19.2 ms | **2.82x faster** |
| `prop-set` | **9.1 ms** | 25.5 ms | 30.0 ms | **2.80x faster** |
| `prop-get-miss` | **9.6 ms** | 26.6 ms | 39.8 ms | **2.77x faster** |
| `call` | **9.4 ms** | 25.9 ms | 42.9 ms | **2.74x faster** |
| `arith-double` | **9.9 ms** | 26.9 ms | 27.6 ms | **2.70x faster** |
| `prop-get-poly` | **10.4 ms** | 27.2 ms | 39.4 ms | **2.63x faster** |
| `closure` | **10.4 ms** | 26.8 ms | 43.2 ms | **2.59x faster** |
| `prop-get-mono` | **10.2 ms** | 26.1 ms | 41.0 ms | **2.56x faster** |
| `prop-get-mega` | **19.2 ms** | 26.8 ms | 39.0 ms | **1.39x faster** |
| `alloc-object` | **20.4 ms** | 27.1 ms | 89.6 ms | **1.33x faster** |
| `array-index` | **23.3 ms** | 26.4 ms | 57.4 ms | **1.13x faster** |
| `json-keys` | **150.5 ms** | 101.7 ms | 394.4 ms | 0.68x (`2.62x` vs QJS-ng) |
| `string-concat` (top-level script) | **75.9 ms** | 25.3 ms | 19.5 ms | 0.33x (`0.792 ms` warmed) |
| `rx-exec` (top-level script) | **238.1 ms** | 46.9 ms | 170.0 ms | 0.20x (`29.5 ms` warmed) |

- **Prepared `"OCTI"` snapshot cold start:** **1.594 ms median** (`1.366 ms` min) for a pre-bootstrapped realm with full built-in intrinsics.
- **Peak RSS:** **11.0–22.3 MiB** across the core microbenchmarks, RegExp, and startup (**`1.7x`–`2.9x` lower** than V8's `32.3–38.1 MiB`).

## Conformance & safety

- **Test262:** **89,554 / 92,399 (`96.92%`)** passing across non-`intl402` Test262 on both the default multi-tier JIT and pure-interpreter lockdown mode, with **0 crashes**, **0 timeouts**, and **0 interpreter-vs-JIT divergences** ([doc/conformance.md](doc/conformance.md)).
- **Audited `unsafe` perimeter:** **90 `unsafe` blocks** confined to 14 explicitly listed perimeter modules across the entire workspace; **0 `unsafe` blocks** in the parser, bytecode compiler/verifier, interpreter, object model, builtins, GC algorithms, compilers, or public Mk API ([doc/security.md](doc/security.md)).
- **Formal & adversarial verification:** 47 Z3-proved Helios algebraic rewrite rules, 25 active panic-freedom fuzz targets with persistent REPRL support, and 7 classes of automated in-process virtual-cage corruption testing (`oct_cagetest`).

## Contributing

[CONTRIBUTING.md](CONTRIBUTING.md) covers the workspace layout, build and test gates, coding standards, and how to submit changes.

## Security

Report a vulnerability privately as described in [SECURITY.md](SECURITY.md).

## License

Apache-2.0. See [LICENSE](LICENSE).
