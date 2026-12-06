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

To install a specific version, set `$env:OCTAVIAN_VERSION = '0.1.1'` before the Windows command, or pass `| sh -s -- --version 0.1.1` on Linux. You can also download archives directly from the [Releases page](https://github.com/zerodayokay/Octavian/releases/latest) or inspect `tools/install/install.ps1` and `tools/install/install.sh` before running them.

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

### Warmed steady-state throughput (`v0.1.1`, in-process, excluding startup)

Across 15 warmed in-process kernels (independent paired processes, alternating engine order), Octavian `v0.1.1`'s geometric-mean time relative to V8 `14.6` improved from **`5.46x`** (`v0.1.0`) to **`4.60x`** via guarded hot-call leaf inlining and RegExp short-miss prefiltering. Octavian beats V8 on **2 of 15** warmed kernels (`try-catch` `15.0 ms` vs `48.0 ms` — **`3.20x` faster**; `json-keys` `65.0 ms` vs `73.0 ms` — **`1.12x` faster**):

| Warmed workload | Octavian `v0.1.0` | Octavian `v0.1.1` | Node.js / V8 14.6 | `v0.1.1` improvement |
|---|---:|---:|---:|---:|
| Original `call` kernel | 6.500 ms | **0.583 ms** | 0.167 ms | **`11.14x` faster** |
| `call` (changing inputs) | 2.281 ms | **0.859 ms** | 0.074 ms | **`2.65x` faster** |
| `rx-exec` (RegExp) | 223.5 ms | **207.5 ms** | 18.0 ms | **`1.08x` faster** |
| Held-out Acorn 8.19.0 parse | 0.418 ms | **0.387 ms** | 0.0037 ms | **`1.08x` faster** |
| **15-kernel geometric mean vs V8** | `5.46x` V8 | **`4.60x` V8** | `1.00x` | **`1.19x` faster** |

### Cold process wall-clock time (startup + execution, idle machine)

Including cold process startup (`112 / 112` verified stdout parity cells), Octavian ThinLTO + PGO beats Node.js / V8 `14.6` on **14 of 16 CLI workloads** (`1.31x`–`3.72x`):

| Workload | Octavian (ThinLTO+PGO) | Node.js / V8 14.6 | QuickJS-ng 0.18.0 | Octavian vs V8 |
|---|---:|---:|---:|---:|
| `startup-empty` | **6.0 ms** | 22.4 ms | 5.1 ms | **3.72x faster** |
| `try-catch` | **24.8 ms** | 68.8 ms | 19.5 ms | **2.77x faster** |
| `prop-set` | **9.2 ms** | 25.4 ms | 30.3 ms | **2.75x faster** |
| `prop-get-poly` | **12.8 ms** | 25.6 ms | 39.1 ms | **2.00x faster** |
| `prop-get-miss` | **13.3 ms** | 25.1 ms | 39.7 ms | **1.88x faster** |
| `prop-get-mono` | **13.4 ms** | 25.0 ms | 40.8 ms | **1.87x faster** |
| `string-concat` | **14.0 ms** | 26.0 ms | 19.3 ms | **1.86x faster** |
| `arith-double` | **14.9 ms** | 25.8 ms | 27.4 ms | **1.73x faster** |
| `closure` | **14.7 ms** | 25.3 ms | 43.3 ms | **1.73x faster** |
| `call` | **16.4 ms** | 26.4 ms | 43.9 ms | **1.61x faster** |
| `array-index` | **17.3 ms** | 25.8 ms | 57.0 ms | **1.49x faster** |
| `arith-int` | **19.1 ms** | 26.6 ms | 63.5 ms | **1.39x faster** |
| `alloc-object` | **19.8 ms** | 27.0 ms | 88.9 ms | **1.37x faster** |
| `prop-get-mega` | **21.0 ms** | 27.5 ms | 39.5 ms | **1.31x faster** |
| `json-keys` | **149.9 ms** | 101.1 ms | 395.6 ms | 0.67x (`2.64x` vs QJS-ng) |
| `rx-exec` | **277.9 ms** | 45.3 ms | 172.6 ms | 0.16x |

- **Prepared `"OCTI"` snapshot cold start:** **1.594 ms median** (`1.366 ms` min) for a pre-bootstrapped realm with full built-in intrinsics.
- **Peak RSS:** **11.0–19.4 MiB** across the core microbenchmarks, RegExp, and startup (**`1.9x`–`3.0x` lower** than V8's `32.3–38.0 MiB`).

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
