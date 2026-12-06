<p align="center">
  <img src="doc/assets/octavian-logo.jpg" alt="Octavian" width="220">
</p>

<h1 align="center">Octavian</h1>

<p align="center">
  A fast, memory-safe JavaScript and TypeScript engine written exclusively in <a href="https://github.com/zerodayokay/Mk-Lang">Mk</a>, with zero C in the engine and zero external runtime dependencies.
</p>

<p align="center">
  <a href="https://github.com/zerodayokay/Octavian/actions/workflows/ci.yml"><img src="https://github.com/zerodayokay/Octavian/actions/workflows/ci.yml/badge.svg" alt="CI"></a>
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

### Prerequisites

- **Mk 0.9.1 or newer** (see the [Mk installation guide](https://github.com/zerodayokay/Mk-Lang#getting-started)).
- **LLVM 21 or newer** (`clang` and `lld`, discovered via `MK_LLVM` or `PATH`; bundled in Mk release installs).

### Building from source

```sh
git clone https://github.com/zerodayokay/Octavian
cd Octavian

# Type-check the full workspace
mk check -j 4 ./...

# Build the CLI shell (optimized release binary)
mk build -j 4 --release ./cmd/octavian
./octavian --version

# Build the shared and static C11 libraries
mk build -j 4 --release ./engine/capi
```

On Windows PowerShell with a workspace-pinned compiler, `.\tools\mk.ps1` wraps `mk` with automatic LLVM discovery, and `.\tools\pgo-build.ps1` runs the full ThinLTO + PGO release build pipeline:

```powershell
.\tools\mk.ps1 build -j 4 --release ./cmd/octavian
.\tools\pgo-build.ps1 -Jobs 4 -Lto on
```

### Running tests

```sh
# Unit and integration tests across the workspace
mk test -j 4 ./...

# Verify the unsafe perimeter, C11 ABI header, and Helios rewrite rules
mk build -j 4 ./tools/perimeter
mk build -j 4 ./tools/capi
mk build -j 4 ./tools/abitest
mk build -j 4 ./tools/helios_rules
./oct_perimeter
./oct_header check
./oct_abitest
./oct_helios_rules --check
```

## Performance snapshot

Measured on an idle AMD Ryzen 7 9800X3D (64 GiB RAM, Windows 11 Pro) comparing Octavian ThinLTO + PGO against Node.js `v26.13.1` (V8 `14.6.202.34`) and QuickJS-ng `0.18.0`, with verified stdout parity across all 112 engine/workload cells. Octavian beats V8 `14.6` on **14 of 16 workloads** (all 13 core microbenchmarks plus cold startup) by **`1.31x`–`3.72x`**. Full methodology, all 16 workloads, Peak RSS, and remaining optimization areas are documented in [doc/benchmarks.md](doc/benchmarks.md).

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
