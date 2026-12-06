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

## Wall-clock median execution time (ms)

Lower is better (`ms`). Speedup ratios are `peer / oct-pgo` (`> 1.00x` means Octavian ThinLTO + PGO is faster).

| Workload | `oct-ray` (PGO) | `oct-nopgo` (LTO off) | **`oct-pgo` (ThinLTO+PGO)** | `oct-o2` (PGO) | `node-v8` (V8 14.6) | `node-jitless` (Ignition) | `qjs-ng` (0.18.0) | PGO vs no-PGO | **PGO vs V8** | PGO vs Ignition | PGO vs QJS-ng |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`startup-empty`** | 7.6 | 9.3 | **6.0** | 6.4 | 22.4 | 21.7 | 5.1 | `1.54x` | **`3.72x`** | `3.61x` | `0.85x` |
| **`try-catch`** | 53.6 | 68.8 | **24.8** | **23.6** | 68.8 | 76.4 | 19.5 | `2.77x` | **`2.77x`** | `3.08x` | `0.78x` |
| **`prop-set`** | 41.4 | 12.7 | **9.2** | 10.7 | 25.4 | 32.8 | 30.3 | `1.38x` | **`2.75x`** | `3.57x` | `3.29x` |
| **`prop-get-poly`** | 65.0 | 17.6 | **12.8** | 13.8 | 25.6 | 38.2 | 39.1 | `1.38x` | **`2.00x`** | `2.99x` | `3.06x` |
| **`prop-get-miss`** | 72.6 | 16.4 | **13.3** | **13.2** | 25.1 | 34.5 | 39.7 | `1.23x` | **`1.88x`** | `2.58x` | `2.98x` |
| **`prop-get-mono`** | 61.0 | 14.4 | **13.4** | 13.6 | 25.0 | 36.0 | 40.8 | `1.08x` | **`1.87x`** | `2.69x` | `3.05x` |
| **`string-concat`** | 78.8 | 41.4 | **14.0** | 15.2 | 26.0 | 30.2 | 19.3 | `2.97x` | **`1.86x`** | `2.16x` | `1.38x` |
| **`arith-double`** | 62.0 | 18.6 | **14.9** | 15.5 | 25.8 | 37.2 | 27.4 | `1.25x` | **`1.73x`** | `2.50x` | `1.84x` |
| **`closure`** | 109.2 | 18.5 | **14.7** | 16.8 | 25.3 | 39.4 | 43.3 | `1.26x` | **`1.73x`** | `2.69x` | `2.95x` |
| **`call`** | 89.8 | 19.4 | **16.4** | 17.1 | 26.4 | 39.1 | 43.9 | `1.18x` | **`1.61x`** | `2.38x` | `2.67x` |
| **`array-index`** | 379.7 | 23.6 | **17.3** | 18.9 | 25.8 | 42.7 | 57.0 | `1.37x` | **`1.49x`** | `2.47x` | `3.30x` |
| **`arith-int`** | 87.6 | 23.6 | **19.1** | 19.4 | 26.6 | 44.4 | 63.5 | `1.23x` | **`1.39x`** | `2.33x` | `3.33x` |
| **`alloc-object`** | 159.9 | 47.8 | **19.8** | 20.1 | 27.0 | 40.5 | 88.9 | `2.42x` | **`1.37x`** | `2.05x` | `4.50x` |
| **`prop-get-mega`** | 66.2 | 51.7 | **21.0** | 23.1 | 27.5 | 38.9 | 39.5 | `2.46x` | **`1.31x`** | `1.85x` | `1.88x` |
| `json-keys` | 150.9 | 334.2 | **149.9** | **136.9** | 101.1 | 104.2 | 395.6 | `2.23x` | `0.67x` | `0.70x` | **`2.64x`** |
| `rx-exec` | 511.4 | 1137.7 | **277.9** | 279.9 | 45.3 | 154.2 | 172.6 | `4.09x` | `0.16x` | `0.55x` | `0.62x` |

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

- **Octavian ThinLTO + PGO:** **6.656 ms median** (95% CI `[6.372, 8.176] ms`).
- **Octavian `--release --lto=off`:** 10.179 ms median (95% CI `[8.582, 10.796] ms`).
- **Node.js / V8 `v26.13.1`:** 22.4 ms median (`3.37x`–`3.72x` slower cold process startup).

## Peak working set RSS (MiB)

Lower is better (`MiB`, median across measured runs).

| Workload | `oct-ray` | `oct-nopgo` | **`oct-pgo`** | `oct-o2` | `node-v8` | `node-jitless` | `qjs-ng` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `alloc-object` | 13.05 | 20.58 | **14.91** | 15.46 | 37.79 | 31.76 | 6.31 |
| `arith-double` | 11.19 | 19.02 | **13.36** | 14.25 | 36.72 | 31.84 | 6.32 |
| `arith-int` | 11.27 | 19.39 | **13.80** | 14.35 | 36.14 | 29.84 | 6.33 |
| `array-index` | 12.11 | 21.05 | **15.46** | 16.95 | 36.04 | 29.89 | 6.39 |
| `call` | 11.30 | 18.80 | **17.38** | 17.82 | 35.74 | 29.86 | 6.32 |
| `closure` | 11.32 | 14.49 | **13.09** | 17.96 | 35.80 | 29.87 | 6.32 |
| `prop-get-mega` | 16.45 | 19.65 | **14.02** | 20.22 | 35.82 | 29.80 | 6.35 |
| `prop-get-miss` | 11.93 | 19.39 | **18.02** | 18.54 | 35.69 | 29.86 | 6.31 |
| `prop-get-mono` | 11.98 | 15.24 | **18.05** | 18.66 | 35.78 | 29.84 | 6.32 |
| `prop-get-poly` | 12.06 | 19.70 | **14.03** | 15.20 | 35.88 | 29.84 | 6.31 |
| `prop-set` | 11.93 | 19.19 | **13.54** | 18.26 | 35.68 | 29.84 | 6.31 |
| `string-concat` | 13.02 | 20.76 | **19.35** | 20.10 | 37.59 | 31.78 | 6.34 |
| `try-catch` | 12.43 | 14.61 | **17.48** | 13.25 | 37.96 | 31.85 | 6.34 |
| `rx-exec` | 13.46 | 19.65 | **14.12** | 16.85 | 38.04 | 31.87 | 6.41 |
| `json-keys` | 57.80 | 49.25 | **53.08** | 77.37 | 47.60 | 43.68 | 19.16 |
| `startup-empty` | 15.12 | 16.67 | **10.95** | 12.00 | 32.30 | 28.12 | 6.16 |

## Analysis and active optimization areas

- **Where Octavian leads:** Octavian ThinLTO + PGO outperforms V8 `14.6` on **14 of 16 workloads** — all 13 core microbenchmarks (`prop-set`, `try-catch`, `prop-get-poly`, `prop-get-miss`, `prop-get-mono`, `string-concat`, `arith-double`, `closure`, `call`, `array-index`, `arith-int`, `alloc-object`, `prop-get-mega`) plus `startup-empty` — by **`1.31x`–`3.72x`**. It beats V8 `--jitless` Ignition on those same 14 workloads by **`1.85x`–`3.61x`**, beats QuickJS-ng `0.18.0` on **13 of 16 workloads** (`1.38x`–`4.50x`, including `2.64x` on `json-keys`), and uses **`1.9x`–`3.0x` less Peak RSS** (`11.0–19.4 MiB` vs V8's `32.3–38.0 MiB`).
- **Remaining optimization opportunities:**
  - **JSON throughput (`json-keys` `149.9 ms` / `136.9 ms` O2 vs V8 `101.1 ms`):** SIMD scanning, shape-cached object parsing, and direct flat-ASCII serialization already outperform QuickJS-ng by `2.64x`; speculative schema-key caching across repeated JSON objects can close the remaining gap to V8.
  - **RegExp execution (`rx-exec` `277.9 ms` vs V8 `45.3 ms`):** Zero-parse pattern metadata, unlocked stack-buffered JIT dispatch, fast 3-inline-slot match arrays, and auto-possessive ASCII codegen leave the JIT-to-runtime call boundary and capture-array boxing per match as the remaining bottleneck.
