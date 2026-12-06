# Benchmarks

This page documents Octavian's benchmark methodology, ThinLTO + PGO build pipeline, `"OCTI"` snapshot cold-start latency, and measured peer comparisons against V8 (Node.js) and QuickJS-ng.

## Measurement rules and environment

Every number reported here obeys strict reproducibility rules:

- **Idle machine:** Recorded on a dedicated idle host with zero concurrent builds, tests, or background workloads.
- **Verified output parity:** Every engine/workload cell is checked against expected stdout (**112 / 112 cells, 0 mismatches, 0 crashes**).
- **No unmeasured peers:** Only engines installed and directly executed on the test machine are listed.

### Test machine and binaries

- **Date:** `2026-12-06`
- **Hardware:** AMD Ryzen 7 9800X3D (8 cores / 16 threads, 4.70 GHz base), 64 GiB RAM
- **OS:** Microsoft Windows 11 Pro (`10.0.26300`)
- **Compiler:** Mk `0.9.1` with LLVM `21.1.8`

| Column | Binary / Peer | Configuration |
|---|---|---|
| `oct-ray` | `octavian-pgo.exe --lockdown` | ThinLTO + PGO, pure `Ray` threaded interpreter (zero JIT code regions) |
| `oct-nopgo` | `octavian-nopgo.exe` | `mk build -j 4 --release --lto=off ./cmd/octavian` (default live multi-tier JIT) |
| **`oct-pgo`** | **`octavian-pgo.exe`** | **`tools/pgo-build.ps1 -Jobs 4 -Lto on` (ThinLTO + PGO, default live multi-tier JIT)** |
| `oct-o2` | `octavian-pgo.exe --config=helios-o2-forced` | ThinLTO + PGO with eager `Helios O2` function-entry and loop OSR compilation |
| `node-v8` | Node.js `v26.13.1` / V8 `14.6.202.34` | Full V8 JIT (Ignition + Sparkplug + Maglev + TurboFan) |
| `node-jitless` | Node.js `v26.13.1` `--jitless` | V8 `14.6.202.34` Ignition interpreter only |
| `qjs-ng` | QuickJS-ng `0.18.0` `--script` | QuickJS-ng bytecode interpreter |

### Methodology

- **Repetitions:** 1 warmup + 5 measured runs per workload/engine cell (1 warmup + 9 measured runs for `startup-empty`); 50 measured iterations for `oct_mkimage bench`; 3 warmup + 15 measured runs for `oct_bench run startup`.
- **Timing & Peak RSS:** Process wall-clock time via high-resolution monotonic timer; OS peak working set (`PeakWorkingSetSize`) queried on each child process handle prior to close.
- **Workloads:** 13 core microbenchmarks in `tests/bench/l1/*.js` plus three macro/startup kernels:
  - `rx-exec`: 100,000 iterations x 2 `RegExp.prototype.exec` calls (email and URL capture patterns).
  - `json-keys`: 40 passes of `JSON.parse` + `JSON.stringify` over a `480 KB` JSON payload (`tests/bench/json/keys.json`).
  - `startup-empty`: cold process spawn and exit running `tests/bench/empty.js`.

## Building with ThinLTO + PGO

`tools/pgo-build.ps1` automates the 5-stage profile-guided optimization build:

1. Builds an instrumented binary (`mk build --release --lto=on --pgo-gen --bin octavian ./cmd/octavian`).
2. Trains across `tests/smoke/*.js` and `tests/bench/l1/*.js` (both default JIT and `--lockdown` modes) with `MK_PROFILE_DIR` set.
3. Merges raw profiles with `mk profile merge`.
4. Builds the final binary (`mk build --release --lto=on --pgo <merged.mkprof> --bin octavian ./cmd/octavian`).
5. Verifies full smoke-suite parity on the optimized binary.

```powershell
.\tools\pgo-build.ps1 -Jobs 4 -Lto on -OutBin .\octavian-pgo.exe
```

## Warmed steady-state throughput (in-process, `v0.2.0`)

To measure steady-state execution separately from CLI process startup, each kernel runs inside a long-lived process (one warm-up batch followed by five timed, checksummed batches across three independent processes per engine in alternating engine order on the idle Ryzen 7 9800X3D / Windows 11 Pro machine comparing Octavian `v0.2.0` ThinLTO + PGO default tiering against Node.js `v26.13.1` / V8 `14.6.202.34`).

In `v0.2.0`, the geometric-mean time ratio (`Octavian / V8`, lower is better) across all 15 warmed kernels dropped from **`5.46x`** (`v0.1.0`) and **`4.60x`** (`v0.1.1`) to **`1.505x`** (**`3.63x` faster** than `v0.1.0`, **`3.06x` faster** than `v0.1.1`). Octavian wins **3 of 15** warmed kernels outright (`try-catch` at `0.34x`, `arith-int` at `0.43x`, `json-keys` at `0.90x`), ties V8 on `prop-set` (`1.00x`), and improves `call` by `17.33x`, `prop-get-miss` by `9.00x`, `arith-int` by `8.05x`, `rx-exec` by `7.58x`, `prop-set` by `5.41x`, `closure` by `5.33x`, `string-concat` by `5.05x`, `prop-get-poly` by `4.30x`, and `prop-get-mono` by `4.23x` relative to `v0.1.0`:

| Kernel | `v0.1.0` (ms) | `v0.1.1` (ms) | **`v0.2.0` (ms)** | Node.js / V8 14.6 (ms) | `v0.2.0` / V8 | `v0.1.0` / `v0.2.0` | Warmed RSS (`v0.2.0` / V8 MiB) |
|---|---:|---:|---:|---:|---:|---:|---:|
| `try-catch` | 15.500 | 15.000 | **15.500** | 45.000 | **`0.34x` (`2.90x` faster)** | `1.00x` | 25.7 / 38.1 |
| `arith-int` | 6.375 | 6.333 | **0.792** | 1.833 | **`0.43x` (`2.32x` faster)** | **`8.05x`** | 14.6 / 36.4 |
| `json-keys` | 64.500 | 65.000 | **64.000** | 71.500 | **`0.90x` (`1.12x` faster)** | `1.01x` | 277.5 / 78.4 |
| `prop-set` | 1.125 | 1.167 | **0.208** | 0.208 | **`1.00x` (tied)** | **`5.41x`** | 19.1 / 36.2 |
| `prop-get-miss` | 2.250 | 2.250 | **0.250** | 0.208 | `1.20x` | **`9.00x`** | 14.9 / 36.2 |
| `closure` | 5.333 | 5.292 | **1.000** | 0.708 | `1.41x` | **`5.33x`** | 19.3 / 36.4 |
| `prop-get-mono` | 2.292 | 2.250 | **0.542** | 0.375 | `1.44x` | **`4.23x`** | 19.3 / 36.2 |
| `rx-exec` | 223.500 | 207.500 | **29.500** | 19.000 | `1.55x` | **`7.58x`** | 30.3 / 38.3 |
| `string-concat` | 4.000 | 3.958 | **0.792** | 0.417 | `1.90x` | **`5.05x`** | 27.6 / 44.1 |
| `arith-double` | 5.750 | 5.750 | **2.167** | 1.125 | `1.93x` | **`2.65x`** | 19.2 / 37.2 |
| `alloc-object` | 3.375 | 3.250 | **2.500** | 1.208 | `2.07x` | `1.35x` | 23.5 / 38.6 |
| `call` | 6.500 | 0.583 | **0.375** | 0.167 | `2.25x` | **`17.33x`** | 19.0 / 36.4 |
| `prop-get-poly` | 10.042 | 10.042 | **2.333** | 0.833 | `2.80x` | **`4.30x`** | 20.1 / 36.3 |
| `prop-get-mega` | 10.083 | 10.083 | **9.583** | 2.250 | `4.26x` | `1.05x` | 23.4 / 37.4 |
| `array-index` | 4.917 | 4.875 | **1.875** | 0.417 | `4.50x` | **`2.62x`** | 21.7 / 38.6 |
| **Geometric mean (`Octavian / V8`)** | **`5.46x`** | **`4.60x`** | **`1.505x`** | `1.00x` | **`1.505x`** | **`3.63x`** | — |

### Warm-up and held-out application workload (`oct_bench run warm`)

Using six alternating fresh process pairs against V8 (`oct_bench run warm --octavian <bin> --peer node --kernel <call|acorn> --runs 6`), every invocation mutates its input and checks the result (`call`: 262,144 additions per invocation, 64 calls/batch; held-out `acorn`: parsing changing JavaScript functions with Acorn `8.19.0` kept outside PGO training, 256 parses/batch):

| Fixture and build | Engine | Calls / batch | First call (ms) | Final window (ms / invocation) |
|---|---|---:|---:|---:|
| `call` (`v0.1.0`) | Octavian | 64 | 3.000 | 2.281 |
| `call` (`v0.1.1`) | Octavian | 64 | 2.000 | 0.859 (`2.65x` faster) |
| `call` (`v0.2.0`) | Octavian | 64 | 3.000 | **0.586** (`[0.578, 0.609]`, **`3.89x` faster**) |
| `call` | Node.js / V8 14.6 | 64 | 0.704 | 0.073 (`[0.073, 0.081]`) |
| `acorn` (`v0.1.0`) | Octavian | 256 | 2.000 | 0.418 |
| `acorn` (`v0.1.1`) | Octavian | 256 | 2.000 | 0.387 |
| `acorn` (`v0.2.0`) | Octavian | 256 | 2.000 | **0.383** (`[0.363, 0.402]`, `1.09x` faster) |
| `acorn` | Node.js / V8 14.6 | 256 | 2.275 | 0.0051 (`[0.0041, 0.0061]`) |

## Cold-process wall-clock median execution time (ms, `v0.2.0`)

Includes full CLI process startup and execution (`v0.2.0` idle-machine sweep; verified **`112 / 112`** stdout parity cells, 0 errors). Lower is better (`ms`). Speedup ratios are `peer / oct-pgo` (`> 1.00x` means Octavian ThinLTO + PGO is faster).

| Workload | `oct-ray` (PGO) | `oct-nopgo` (LTO off) | **`oct-pgo` (ThinLTO+PGO)** | `oct-o2` (PGO) | `node-v8` (V8 14.6) | `node-jitless` (Ignition) | `qjs-ng` (0.18.0) | PGO vs no-PGO | **PGO vs V8** | PGO vs Ignition | PGO vs QJS-ng |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`startup-empty`** | 5.9 | 8.2 | **5.9** | 7.4 | 22.5 | 22.2 | 5.1 | `1.40x` | **`3.84x`** | `3.79x` | `0.87x` |
| **`arith-int`** | 93.6 | 12.6 | **9.6** | 10.2 | 27.8 | 44.4 | 64.6 | `1.32x` | **`2.90x`** | `4.64x` | `6.75x` |
| **`try-catch`** | 53.0 | 68.0 | **24.6** | **24.2** | 69.6 | 77.4 | 19.2 | `2.76x` | **`2.82x`** | `3.14x` | `0.78x` |
| **`prop-set`** | 44.6 | 10.7 | **9.1** | 9.3 | 25.5 | 34.8 | 30.0 | `1.18x` | **`2.80x`** | `3.82x` | `3.29x` |
| **`prop-get-miss`** | 75.8 | 12.5 | **9.6** | 9.6 | 26.6 | 37.1 | 39.8 | `1.30x` | **`2.77x`** | `3.86x` | `4.14x` |
| **`call`** | 96.2 | 13.1 | **9.4** | 10.6 | 25.9 | 41.0 | 42.9 | `1.39x` | **`2.74x`** | `4.35x` | `4.55x` |
| **`arith-double`** | 65.9 | 13.0 | **9.9** | 12.0 | 26.9 | 37.2 | 27.6 | `1.31x` | **`2.70x`** | `3.75x` | `2.77x` |
| **`prop-get-poly`** | 68.2 | 14.7 | **10.4** | 11.5 | 27.2 | 39.8 | 39.4 | `1.42x` | **`2.63x`** | `3.84x` | `3.80x` |
| **`closure`** | 114.9 | 12.2 | **10.4** | **10.2** | 26.8 | 41.6 | 43.2 | `1.18x` | **`2.59x`** | `4.01x` | `4.17x` |
| **`prop-get-mono`** | 62.5 | 12.6 | **10.2** | **10.1** | 26.1 | 35.4 | 41.0 | `1.24x` | **`2.56x`** | `3.48x` | `4.03x` |
| **`prop-get-mega`** | 67.8 | 43.9 | **19.2** | 79.7 | 26.8 | 39.2 | 39.0 | `2.28x` | **`1.39x`** | `2.04x` | `2.03x` |
| **`alloc-object`** | 165.8 | 47.6 | **20.4** | 20.4 | 27.1 | 39.8 | 89.6 | `2.34x` | **`1.33x`** | `1.96x` | `4.40x` |
| **`array-index`** | 374.7 | 53.3 | **23.3** | **23.2** | 26.4 | 43.2 | 57.4 | `2.28x` | **`1.13x`** | `1.85x` | `2.46x` |
| `json-keys` | 156.8 | 336.8 | **150.5** | **145.7** | 101.7 | 104.6 | 394.4 | `2.24x` | `0.68x` | `0.70x` | **`2.62x`** |
| `string-concat` | 74.2 | 315.9 | **75.9** | 76.0 | 25.3 | 32.2 | 19.5 | `4.16x` | `0.33x` | `0.42x` | `0.26x` |
| `rx-exec` | 486.4 | 978.6 | **238.1** | 241.9 | 46.9 | 154.9 | 170.0 | `4.11x` | `0.20x` | `0.65x` | `0.71x` |

## `"OCTI"` snapshot cold start and process startup

### Realm boot from `"OCTI"` snapshot

Measured with `./oct_mkimage build snapshot.octi` (`128,893` bytes; 625 atoms, 15 well-known symbols, 913 shapes, 990 cells, 1,848 relocations, 64 globals; capture time `2.237 ms`) and `./oct_mkimage bench snapshot.octi 50` (verified `parity=OK`):

| Build configuration | Operation | Min | **Median** | Mean |
|---|---|---:|---:|---:|
| **`--release --lto=on` (ThinLTO)** | Fresh `Cluster.Enter` | 1.484 ms | **1.709 ms** | 1.706 ms |
| **`--release --lto=on` (ThinLTO)** | `EnterFromSnapshot` (raw bytes) | 1.445 ms | **1.649 ms** | 1.655 ms |
| **`--release --lto=on` (ThinLTO)** | **`EnterFromPreparedSnapshot`** | **1.366 ms** | **1.594 ms** | **1.617 ms** |

### Full process cold startup

Measured with `oct_bench run startup --script tests/bench/empty.js --warmup 3 --runs 15`:

- **Octavian ThinLTO + PGO:** **6.656 ms median** (95% CI `[6.372, 8.176] ms`); `5.9 ms` median in the 9-run `startup-empty` peer sweep.
- **Octavian `--release --lto=off`:** 10.179 ms median (95% CI `[8.582, 10.796] ms`).
- **Node.js / V8 `v26.13.1`:** 22.5 ms median (`3.84x` slower cold process startup).

## Peak working set RSS (MiB, cold CLI sweep)

Lower is better (`MiB`, median across measured runs, `v0.2.0`).

| Workload | `oct-ray` | `oct-nopgo` | **`oct-pgo`** | `oct-o2` | `node-v8` | `node-jitless` | `qjs-ng` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `alloc-object` | 20.38 | 27.88 | **22.32** | 22.84 | 37.84 | 31.83 | 6.32 |
| `arith-double` | 11.23 | 14.79 | **13.42** | 18.20 | 36.70 | 31.79 | 6.34 |
| `arith-int` | 15.54 | 18.96 | **17.62** | 18.15 | 36.19 | 29.85 | 6.35 |
| `array-index` | 12.12 | 21.58 | **20.27** | 21.71 | 36.13 | 29.91 | 6.41 |
| `call` | 11.31 | 18.71 | **13.06** | 13.67 | 35.77 | 29.86 | 6.34 |
| `closure` | 11.34 | 14.56 | **17.43** | 13.84 | 35.85 | 29.83 | 6.34 |
| `prop-get-mega` | 12.21 | 15.55 | **14.19** | 19.92 | 35.84 | 29.93 | 6.37 |
| `prop-get-miss` | 11.96 | 19.68 | **18.35** | 18.85 | 35.66 | 29.82 | 6.34 |
| `prop-get-mono` | 12.01 | 19.82 | **18.47** | 19.06 | 35.85 | 29.84 | 6.34 |
| `prop-get-poly` | 16.35 | 19.98 | **14.38** | 19.83 | 35.94 | 29.88 | 6.33 |
| `prop-set` | 11.96 | 15.20 | **18.14** | 18.55 | 35.61 | 29.85 | 6.34 |
| `string-concat` | 18.61 | 22.05 | **16.43** | 21.48 | 37.72 | 31.82 | 6.36 |
| `try-catch` | 12.46 | 14.67 | **17.53** | 17.55 | 37.93 | 31.86 | 6.35 |
| `rx-exec` | 20.83 | 27.21 | **21.80** | 24.43 | 38.11 | 31.89 | 6.44 |
| `json-keys` | 57.16 | 52.12 | **50.71** | 73.12 | 47.57 | 43.66 | 19.18 |
| `startup-empty` | 10.91 | 12.42 | **10.98** | 16.34 | 32.31 | 28.16 | 6.18 |

## Analysis and active optimization areas

- **Where Octavian leads today:**
  - **Warmed steady-state wins & parity:** Across 15 warmed kernels, Octavian `v0.2.0` reaches **`1.505x` V8** geometric mean (`3.63x` faster than `v0.1.0`), winning `try-catch` (`2.90x` faster), `arith-int` (`2.32x` faster), and `json-keys` (`1.12x` faster), tying `prop-set` (`1.00x`), and reaching `1.20x`–`1.93x` V8 on `prop-get-miss`, `closure`, `prop-get-mono`, `rx-exec`, `string-concat`, and `arith-double`.
  - **Cold CLI wall-clock latency & startup:** Octavian ThinLTO + PGO outperforms Node.js / V8 `14.6` on **13 of 16 CLI workloads** (`1.13x`–`3.84x`), finishes 9 core workloads in `<= 10.4 ms`, boots prepared `"OCTI"` realm snapshots in **`1.594 ms` median**, and runs at `11.0–22.3 MiB` Peak RSS (`1.7x`–`2.9x` lower than V8).
- **What `v0.2.0` improved:**
  - **Helios O2 loop, numeric & lowering optimizations:** Bounded `<= 2^53` 32-bit truncation propagation, fused checked arithmetic (`add`/`sub`/`imul` + `jo`), frame-state & boolean phi unboxing, loop-invariant `ConstFloat64` hoisting, checked-loop strip-mining with inner-chunk LICM/BCE, masked-index BCE, array-length and 1-hop prototype lowering, unrolled inline `AllocObject` slot fill, and SATB skip on provably non-ref slots.
  - **Tiering, IC settling & inlining:** `SlackTracker` settled-shape replacement in `RayIcCache`, Glint-to-Helios O2 entry promotion eliminating OSR traps, per-slot double/string feedback replacing function-wide poisoning, capturing-closure + 2-way polymorphic + depth-2 inlining, lock-free atomic Glint call sampling, and `PropKindAddInline` prototype validity cells.
  - **Wide-loop OSR, RegExp & strings:** `Spectrum`-generated `E4WideLoop` / `E4SlowWideLoop` OSR, lock-free compiled RegExp `CodeTable` hints packed on `InstanceRegExp` (scrubbed across `"OCTI"` snapshots), zero-alloc `RegExp.prototype.test`, anchor-literal/lead-class reverse-scan prefilters + tight ASCII `OpStar`, lazy deep ropes with iterative flattening, and adaptive low-survival nursery growth up to 8 MiB.
- **Remaining optimization targets (next wave):**
  - **Dense array & polymorphic/megamorphic property loops (`array-index` `4.50x`, `prop-get-mega` `4.26x`, `prop-get-poly` `2.80x`):** Eliminating remaining per-iteration bounds/element checks, megamorphic shape lookup overhead, and wider `Call`/`Closure` inlining.
  - **Held-out multi-function workloads (`acorn` `0.383 ms` vs V8 `0.0051 ms`) & live partial escape analysis (`alloc-object` `2.07x`):** Enabling live `Helios O2` partial escape analysis (`RematObject` deopt materialization is landed and tested; live O2 bailout on escaping allocs is being lifted next) and multi-block inlining across parser-style call graphs.
  - **Top-level script OSR edge cases & warmed `json-keys` RSS:** Fixing top-level script OSR re-entry on cold `string-concat` (`75.9 ms` cold vs `0.792 ms` warmed) and top-level `rx-exec` loop budget reset (`238.1 ms` cold vs `29.5 ms` warmed), plus tuning nursery/old-space collection pacing for sustained high-churn JSON workloads (`json-keys` warmed RSS `277.5 MiB`).
