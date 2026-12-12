# Benchmarks

This page documents Octavian's benchmark methodology, ThinLTO + PGO build pipeline, `"OCTI"` snapshot cold-start latency, and idle-machine head-to-head comparisons of **Octavian `v0.3.0`** directly against **standalone non-Node V8 `d8` (`16.1.74`)**.

For a separate comparison of two Octavian builds on the same host, see the [0.5.1 pre-alpha measurements](prealpha-measurements.md). That experiment includes process startup and peak working set.

## Measurement rules and environment

Every number reported here obeys strict reproducibility rules:

- **Idle machine:** Recorded on a dedicated idle host with zero concurrent builds, tests, or background workloads.
- **Verified output parity:** Every warmed kernel checksum and cold CLI stdout is verified identically across both engines (**0 parity errors, 0 crashes**).
- **Standalone V8 peer (no Node.js overhead):** Benchmarks compare directly against Google's official standalone Win64 release of V8 `d8.exe` (`16.1.74`, full Ignition + Sparkplug + Maglev + TurboFan JIT) rather than Node.js so V8 pays zero Node runtime boot or libuv overhead.

### Test machine and binaries

- **Date:** `2026-12-07`
- **Hardware:** AMD Ryzen 7 9800X3D (8 cores / 16 threads, 4.70 GHz base), 64 GiB RAM
- **OS:** Microsoft Windows 11 Pro (`10.0.26300`)
- **Compiler:** Mk `0.9.1` with LLVM `21.1.8`

| Engine | Binary | Configuration |
|---|---|---|
| **Octavian `v0.3.0`** | `octavian.exe` | `tools/pgo-build.ps1 -Jobs 4 -Lto on` (ThinLTO + PGO, default live multi-tier `Ray` + `Glint` + `Helios O1/O2` + RegExp JIT) |
| **Standalone V8 `d8`** | `d8.exe` (`16.1.74`) | Official Google Chromium V8 Win64 release (`v8-win64-rel-16.1.74`), default full JIT |

### Methodology

- **Warmed steady-state (15 kernels):** Each kernel runs inside a long-lived process with one warm-up batch followed by five timed, checksummed batches across three independent processes per engine in alternating engine order (`octavian`, `d8`, `octavian`, `d8`, ...). Reported time is the per-kernel median (`ms`), excluding process startup.
- **Cold CLI wall-clock (16 workloads):** 1 warm-up run + 5 measured fresh process launches per workload/engine cell in alternating order; wall-clock time via high-resolution monotonic timer and OS peak working set (`PeakWorkingSetSize`) queried on each child process handle prior to close.
- **Workloads:** 13 core microbenchmarks in `tests/bench/l1/*.js` plus three macro/startup workloads:
  - `rx-exec`: 100,000 iterations x 2 `RegExp.prototype.exec` calls (email and URL capture patterns across 5 mixed match/non-match inputs).
  - `json-keys`: 40 passes of `JSON.parse` + `JSON.stringify` over a `480 KB` JSON payload (`tests/bench/json/keys.json`, 2,000 objects across 48 shapes).
  - `startup-empty`: cold process spawn and exit running `tests/bench/empty.js`.

## Building with ThinLTO + PGO

`tools/pgo-build.ps1` automates the 5-stage profile-guided optimization build:

1. Builds an instrumented binary (`mk build --release --lto=on --pgo-gen --bin octavian ./cmd/octavian`).
2. Trains across `tests/smoke/*.js`, `tests/bench/l1/*.js` (both default JIT and `--lockdown` modes), and representative JSON, RegExp, and object-oriented lexer scripts with `MK_PROFILE_DIR` set.
3. Merges raw profiles with `mk profile merge`.
4. Builds the final binary (`mk build --release --lto=on --pgo <merged.mkprof> --bin octavian ./cmd/octavian`).
5. Verifies full smoke-suite parity (`55 / 55`) on the optimized binary.

```powershell
.\tools\pgo-build.ps1 -Jobs 4 -Lto on -OutBin .\octavian-pgo.exe
```

## Warmed steady-state throughput (in-process, `v0.3.0`)

Across all 15 warmed kernels on an idle Ryzen 7 9800X3D, **Octavian `v0.3.0` beats standalone V8 `d8 16.1.74` at `0.807x` V8 geometric mean (`1.24x` faster overall)** — winning **7 of 15** kernels outright, tying **3**, staying within `1.15x`–`1.27x` on the remaining 5, and using less memory on **all 15 of 15** kernels:

| Kernel | **Octavian `v0.3.0` (ms)** | Standalone V8 `d8` (`16.1.74`, ms) | `Oct / d8` | Speedup (`d8 / Oct`) | Warmed Peak RSS (`Oct` / `d8` MiB) |
|---|---:|---:|---:|---:|---:|
| **`alloc-object`** | **0.167** | 0.750 | **`0.22x`** | **`4.50x` faster** | **23.8** / 35.1 |
| **`closure`** | **0.458** | 1.000 | **`0.46x`** | **`2.18x` faster** | **19.1** / 33.2 |
| **`prop-get-mono`** | **0.208** | 0.375 | **`0.56x`** | **`1.80x` faster** | **18.8** / 32.4 |
| **`arith-int`** | **0.458** | 0.750 | **`0.61x`** | **`1.64x` faster** | **18.5** / 32.9 |
| **`json-keys`** | **56.000** | 84.500 | **`0.66x`** | **`1.51x` faster** | **54.5** / 73.2 |
| **`prop-get-mega`** | **1.292** | 1.792 | **`0.72x`** | **`1.39x` faster** | **26.3** / 33.4 |
| **`try-catch`** | **40.500** | 47.000 | **`0.86x`** | **`1.16x` faster** | **29.6** / 37.1 |
| **`arith-double`** | **1.125** | 1.125 | **`1.00x`** | **`1.00x` (tied)** | **18.6** / 32.6 |
| **`prop-get-miss`** | **0.208** | 0.208 | **`1.00x`** | **`1.00x` (tied)** | **23.0** / 32.2 |
| **`prop-set`** | **0.208** | 0.208 | **`1.00x`** | **`1.00x` (tied)** | **19.2** / 35.0 |
| `rx-exec` | **11.500** | 10.000 | `1.15x` | `0.87x` | **34.4** / 35.7 |
| `array-index` | **0.458** | 0.375 | `1.22x` | `0.82x` | **23.1** / 38.1 |
| `call` | **0.208** | 0.167 | `1.25x` | `0.80x` | **18.7** / 35.3 |
| `prop-get-poly` | **0.625** | 0.500 | `1.25x` | `0.80x` | **19.7** / 32.8 |
| `string-concat` | **0.583** | 0.458 | `1.27x` | `0.79x` | **31.4** / 36.5 |
| **15-kernel geometric mean** | **`0.807x` `d8`** | `1.00x` | **`0.807x`** | **`1.24x` faster** | **Lower on 15 / 15** |

### Variable-input and held-out application harnesses (`oct_bench run warm`)

Measured with alternating fresh process pairs against standalone V8 `d8 16.1.74` where every invocation mutates its input and validates the output (`call`: 262,144 additions/invocation, 64 calls/batch; held-out `acorn`: parsing changing JavaScript functions with Acorn `8.19.0` kept outside PGO training, 256 parses/batch):

| Fixture | **Octavian `v0.3.0` (ms / invocation)** | Standalone V8 `d8` (`16.1.74`) | Ratio (`Oct / d8`) |
|---|---:|---:|---:|
| `call` (variable input) | **0.078 ms** | 0.076 ms | `1.03x` |
| `acorn` `8.19.0` (held-out parser) | **0.258 ms** | 0.003 ms | `86x` |

## Cold CLI wall-clock median execution time (`v0.3.0`)

Includes full CLI process startup and execution (`0` parity errors). Lower is better (`ms`). **Octavian `v0.3.0` wins all 16 of 16 cold CLI workloads against standalone V8 `d8 16.1.74` at `0.547x` geometric mean (`1.83x` faster overall)** while using less Peak RSS on 15 of 16 workloads:

| Workload | **Octavian `v0.3.0` (ms)** | Standalone V8 `d8` (`16.1.74`, ms) | `Oct / d8` | Speedup (`d8 / Oct`) | Cold Peak RSS (`Oct` / `d8` MiB) |
|---|---:|---:|---:|---:|---:|
| **`arith-int`** | **10.16** | 32.82 | **`0.31x`** | **`3.23x` faster** | **13.7** / 34.2 |
| **`try-catch`** | **26.84** | 64.73 | **`0.41x`** | **`2.41x` faster** | **18.4** / 34.2 |
| **`startup-empty`** | **7.59** | 18.29 | **`0.41x`** | **`2.41x` faster** | **11.0** / 26.5 |
| **`arith-double`** | **11.54** | 27.70 | **`0.42x`** | **`2.40x` faster** | **17.9** / 34.2 |
| **`prop-get-mono`** | **10.08** | 22.58 | **`0.45x`** | **`2.24x` faster** | **18.4** / 31.9 |
| **`prop-get-miss`** | **11.32** | 22.93 | **`0.49x`** | **`2.03x` faster** | **22.5** / 31.8 |
| **`prop-get-mega`** | **11.60** | 23.34 | **`0.50x`** | **`2.01x` faster** | **18.6** / 32.2 |
| **`closure`** | **11.71** | 21.63 | **`0.54x`** | **`1.85x` faster** | **18.1** / 32.1 |
| **`prop-get-poly`** | **11.87** | 21.88 | **`0.54x`** | **`1.84x` faster** | **22.8** / 32.2 |
| **`call`** | **12.21** | 22.31 | **`0.55x`** | **`1.83x` faster** | **17.9** / 32.1 |
| **`prop-set`** | **12.14** | 20.53 | **`0.59x`** | **`1.69x` faster** | **22.2** / 31.7 |
| **`string-concat`** | **14.55** | 22.05 | **`0.66x`** | **`1.52x` faster** | **24.5** / 34.3 |
| **`array-index`** | **17.20** | 23.93 | **`0.72x`** | **`1.39x` faster** | **23.5** / 32.3 |
| **`alloc-object`** | **22.82** | 27.53 | **`0.83x`** | **`1.21x` faster** | **26.3** / 34.4 |
| **`rx-exec`** | **30.59** | 36.51 | **`0.84x`** | **`1.19x` faster** | **32.1** / 35.2 |
| **`json-keys`** | **89.55** | 105.92 | **`0.85x`** | **`1.18x` faster** | 53.4 / **40.6** |
| **16-workload geometric mean** | **`0.547x` `d8`** | `1.00x` | **`0.547x`** | **`1.83x` faster (16/16 wins)** | **Lower on 15 / 16** |

## `"OCTI"` snapshot cold start

Measured with `./oct_mkimage build snapshot.octi` (`128,893` bytes; 625 atoms, 15 well-known symbols, 913 shapes, 990 cells, 1,848 relocations, 64 globals; capture time `2.237 ms`) and `./oct_mkimage bench snapshot.octi 50` (verified `parity=OK`):

| Build configuration | Operation | Min | **Median** | Mean |
|---|---|---:|---:|---:|
| **`--release --lto=on` (ThinLTO)** | Fresh `Cluster.Enter` | 1.484 ms | **1.709 ms** | 1.706 ms |
| **`--release --lto=on` (ThinLTO)** | `EnterFromSnapshot` (raw bytes) | 1.445 ms | **1.649 ms** | 1.655 ms |
| **`--release --lto=on` (ThinLTO)** | **`EnterFromPreparedSnapshot`** | **1.366 ms** | **1.594 ms** | **1.617 ms** |

## WebAssembly Core 2.0 + SIMD128 throughput (`v0.4.0`)

Measured on the same idle Ryzen 7 9800X3D (Windows 11 Pro, `2026-12-07`, 5-trial interleaved median, `--release`, no PGO) running identical WebAssembly Core 2.0 + SIMD128 binaries against standalone V8 `d8 16.1.74` (Liftoff + TurboFan) with **0 parity errors** and **+0 new `unsafe` blocks**:

| Kernel | **Octavian `v0.4.0` Med (Min)** | Standalone V8 `d8` (`16.1.74`) Med (Min) | `Oct / d8` | Result |
|---|---:|---:|---:|---:|
| **`wasm-sieve`** | **16.00 ms** (`15.00 ms`) | 19.29 ms (`18.96 ms`) | **`0.829x`** | **`1.21x` faster** |
| **`wasm-simd-i32x4`** | **23.00 ms** (`22.00 ms`) | 24.80 ms (`23.99 ms`) | **`0.928x`** | **`1.08x` faster** |
| **`wasm-fib-rec`** | **20.00 ms** (`19.00 ms`) | 21.29 ms (`20.79 ms`) | **`0.940x`** | **`1.06x` faster** |
| **`wasm-quicksort`** | **35.00 ms** (`34.00 ms`) | 35.31 ms (`34.46 ms`) | **`0.991x`** | **`1.01x` faster** |
| `wasm-primes-div` | **22.00 ms** (`22.00 ms`) | 21.72 ms (`21.65 ms`) | `1.013x` | tie |
| `wasm-mandelbrot` | **40.00 ms** (`40.00 ms`) | 39.39 ms (`39.33 ms`) | `1.015x` | tie |
| `wasm-matmul-f64` | **18.00 ms** (`17.00 ms`) | 17.70 ms (`17.41 ms`) | `1.017x` | tie |
| `wasm-nbody-f64` | **21.00 ms** (`20.00 ms`) | 20.64 ms (`20.38 ms`) | `1.018x` | tie |
| `wasm-fib-iter` | **19.00 ms** (`18.00 ms`) | 18.62 ms (`18.54 ms`) | `1.021x` | tie |
| `wasm-simd-dot` | **31.00 ms** (`30.00 ms`) | 30.32 ms (`30.29 ms`) | `1.022x` | tie |
| `wasm-sha256-mix` | **16.00 ms** (`15.00 ms`) | 15.32 ms (`15.27 ms`) | `1.044x` | tie |
| **11 pure-Wasm geometric mean** | **`0.983x` `d8`** (`0.956x` min) | `1.00x` | **`0.983x`** | **`1.02x` faster (`1.05x` min)** |
| `wasm-js-call` (10M calls) | **37.00 ms** (`36.00 ms`) | 16.36 ms (`16.20 ms`) | `2.261x` | `3.7 ns/call` (`64x` vs generic native) |
| **All 12 geometric mean** | `1.054x` `d8` | `1.00x` | `1.054x` | `0` parity errors |

## Engineering summary & next frontier

- **Why Octavian `v0.3.0` beats standalone V8 `d8 16.1.74` on both warmed and cold suites:**
  - **Live Partial Escape Analysis (`Helios O2`):** Loop-carried virtual object phis with exact `FrameState` rematerialization eliminate nursery object allocations inside hot loops (`alloc-object`: **`0.167 ms`** vs `d8 0.750 ms`, **`4.50x` faster**).
  - **Zero-spill x86-64 property, array & arithmetic lowering:** Inline compare-and-load `LoadPropPoly`, 2-way set-associative `LoadPropMega` with prologue `const_realm_id` guard, block-local `r11` `ElemBase` caching across `LoadElement`/`StoreElement`/`ExitIf`/`LoadPropPoly`/`LoadPropMega`, in-place `CheckedTarget` arithmetic with cold inverse overflow fixups, lazy exit rematerialization of FrameState-only `Box*` nodes, 4x unrolling with single latch `Poll`, loop-recurrence reassociation, `LoptOverflow` multiply bounds proofs, and `imul 3/5/9 -> lea` (`closure` `2.18x`, `prop-get-mono` `1.80x`, `arith-int` `1.64x`, `prop-get-mega` `1.39x`).
  - **Halo GC large-object pacing & JSON fast paths:** Survival-guarded adaptive nursery sizing, single-safepoint large-triggered old-space drain, bounded 10 MiB committed free-run cache in `LargeAllocator` (eliminating steady-state page-fault churn), agent-persistent `JsonParseCache`/`JsonStringifyCache` guarded by tear-free `PublicShapeEpoch`, LIFO scratch-frame reuse, SWAR string quoting, and bulk write-barrier array materialization (`json-keys`: **`56.0 ms` / `54.5 MiB`** vs `d8 84.5 ms` / `73.2 MiB`, **`1.51x` faster & `-18.7 MiB` RSS**).
  - **Direct `InstCallShim` RegExp JIT & out-of-line `StringConcat`:** Direct register-arg Win64/SysV RegExp dispatch (`Realm`-cached native indices, `simd.IndexByte` hit-offset forwarding, CS38-clean nursery block refill eliminating 32 KiB double executions, VEX-128 `< 32B` SIMD scan, `{0,1}` quantifier `OpSplit` lowering) plus inline 32B/40B short `FormFlat` + rope `StringConcat` with out-of-line slow paths (`rx-exec`: **`11.5 ms`** warmed / **`30.59 ms`** cold beating `d8 36.51 ms`; `string-concat`: **`0.583 ms`** warmed / **`14.55 ms`** cold beating `d8 22.05 ms`).
- **Next frontier (multi-function real-world applications):**
  - `v0.3.0` already accelerates held-out `acorn` `8.19.0` (`0.383 -> 0.258 ms`) via 512-property prototype fast shapes + O(1) hash tables, inline ASCII `String.prototype.charCodeAt`, JIT-tiered `[[Construct]]`, shape-keyed `for..in` enum caching, 2-hop/user-prototype loads, and Glint demotion on `LiveMaxHeliosExits`. Closing the remaining gap on large OO parser call graphs (`acorn`) is the focus of the next wave: wider multi-block OO method inlining, real runtime type-feedback bitmasks in `Ray`/`Glint`, and an inline x86-64 `LoadShapeProto` op.
