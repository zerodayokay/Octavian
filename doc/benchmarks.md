# Benchmarks

This page documents Octavian's benchmark methodology, ThinLTO + PGO build pipeline, `"OCTI"` snapshot cold-start latency, and measured peer comparisons against V8 (Node.js) and QuickJS-ng.

## Measurement rules and environment

Every number reported here obeys strict reproducibility rules:

- **Idle machine:** Recorded on a dedicated idle host with zero concurrent builds, tests, or background workloads.
- **Verified output parity:** Every engine/workload cell is checked against expected stdout (**112 / 112 cells, 0 mismatches, 0 crashes**).
- **No unmeasured peers:** Only engines installed and directly executed on the test machine are listed.

### Test machine and binaries

- **Date:** `2026-12-05`
- **Hardware:** AMD Ryzen 7 9800X3D (8 cores / 16 threads, 4.70 GHz base), 64 GiB RAM
- **OS:** Microsoft Windows 11 Pro (`10.0.26300`)
- **Compiler:** Mk `0.9.0` with LLVM `21.1.8`

| Column | Binary / Peer | Configuration |
|---|---|---|
| `oct-ray` | `octavian-pgo.exe --lockdown` | ThinLTO + PGO, pure `Ray` threaded interpreter (zero JIT code regions) |
| `oct-nopgo` | `octavian-nopgo.exe` | `mk build -j 4 --release --lto=off ./cmd/octavian` (default live multi-tier JIT) |
| **`oct-pgo`** | **`octavian-pgo.exe`** | **`tools/pgo-build.ps1 -Jobs 4 -Lto on` (ThinLTO + PGO, default live multi-tier JIT)** |
| `oct-o2` | `octavian-pgo.exe --config=helios-o2-forced` | ThinLTO + PGO with eager `Helios O2` function-entry compilation |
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
| **`prop-set`** | 49.6 | 16.4 | **13.4** | 49.2 | 29.4 | 36.9 | 33.4 | `1.22x` | **`2.19x`** | `2.75x` | `2.49x` |
| **`arith-double`** | 74.5 | 21.9 | **17.6** | 72.5 | 31.1 | 42.6 | 31.0 | `1.24x` | **`1.76x`** | `2.42x` | `1.76x` |
| **`prop-get-mono`** | 70.3 | 19.0 | **17.0** | 73.7 | 29.8 | 41.9 | 44.9 | `1.12x` | **`1.76x`** | `2.47x` | `2.65x` |
| **`try-catch`** | 83.3 | 165.4 | **48.5** | **47.4** | 82.7 | 86.9 | 27.3 | `3.41x` | **`1.71x`** | `1.79x` | `0.56x` |
| **`closure`** | 135.8 | 23.0 | **18.3** | 151.2 | 28.6 | 44.9 | 56.3 | `1.26x` | **`1.56x`** | `2.45x` | `3.07x` |
| **`call`** | 106.4 | 27.8 | **24.0** | 156.2 | 29.1 | 45.2 | 50.8 | `1.16x` | **`1.21x`** | `1.89x` | `2.12x` |
| **`arith-int`** | 104.4 | 37.1 | **29.9** | 111.8 | 32.2 | 52.4 | 72.5 | `1.24x` | **`1.08x`** | `1.75x` | `2.43x` |
| **`startup-empty`** | **6.9** | 9.7 | **8.0** | 8.3 | 26.3 | 25.2 | 5.9 | `1.22x` | **`3.29x`** | `3.15x` | `0.73x` |
| `string-concat` | 111.3 | 281.3 | **63.6** | 114.6 | 30.5 | 33.6 | 21.4 | `4.42x` | `0.48x` | `0.53x` | `0.34x` |
| `prop-get-miss` | 139.9 | 762.2 | **130.0** | 150.3 | 28.7 | 39.6 | 44.4 | `5.86x` | `0.22x` | `0.30x` | `0.34x` |
| `json-keys` | 846.7 | 3458.0 | **823.8** | 858.6 | 118.1 | 121.0 | 454.6 | `4.20x` | `0.14x` | `0.15x` | `0.55x` |
| `alloc-object` | 326.7 | 1908.9 | **365.3** | 347.0 | 34.1 | 48.3 | 105.9 | `5.23x` | `0.09x` | `0.13x` | `0.29x` |
| `array-index` | 450.9 | 2011.7 | **468.3** | 475.1 | 31.4 | 49.1 | 67.7 | `4.30x` | `0.07x` | `0.10x` | `0.14x` |
| `rx-exec` | 901.1 | 2259.0 | **796.4** | 807.9 | 51.0 | 175.5 | 199.1 | `2.84x` | `0.06x` | `0.22x` | `0.25x` |
| `prop-get-poly` | **76.3** | 1300.3 | 612.7 | 77.8 | 30.5 | 44.4 | 43.6 | `2.12x` | `0.05x` | `0.07x` | `0.07x` |
| `prop-get-mega` | **124.1** | 2595.3 | 1285.7 | 129.4 | 32.3 | 43.5 | 44.7 | `2.02x` | `0.03x` | `0.03x` | `0.03x` |

## `"OCTI"` snapshot cold start and process startup

### Realm boot from `"OCTI"` snapshot

Measured with `./oct_mkimage build snapshot.octi` (`128,893` bytes; 625 atoms, 15 well-known symbols, 913 shapes, 990 cells, 1,848 relocations, 64 globals; capture time `2.310 ms`) and `./oct_mkimage bench snapshot.octi 50` (verified `parity=OK`):

| Build configuration | Operation | Min | **Median** | Mean |
|---|---|---:|---:|---:|
| `--release --lto=off` | Fresh `Cluster.Enter` | 3.032 ms | 3.629 ms | 3.642 ms |
| `--release --lto=off` | `EnterFromSnapshot` (raw bytes) | 2.722 ms | 3.280 ms | 3.323 ms |
| `--release --lto=off` | `EnterFromPreparedSnapshot` | 2.656 ms | 3.116 ms | 3.189 ms |
| **`--release --lto=on` (ThinLTO)** | Fresh `Cluster.Enter` | 1.392 ms | **1.776 ms** | 1.802 ms |
| **`--release --lto=on` (ThinLTO)** | `EnterFromSnapshot` (raw bytes) | 1.337 ms | **1.729 ms** | 1.744 ms |
| **`--release --lto=on` (ThinLTO)** | **`EnterFromPreparedSnapshot`** | **1.285 ms** | **1.661 ms** | **1.694 ms** |

### Full process cold startup

Measured with `oct_bench run startup --script tests/bench/empty.js --warmup 3 --runs 15`:

- **Octavian ThinLTO + PGO:** **6.687 ms median** (95% CI `[6.444, 8.646] ms`).
- **Octavian `--release --lto=off`:** 9.195 ms median (95% CI `[9.108, 11.185] ms`).
- **Node.js / V8 `v26.13.1`:** 26.3 ms median (`3.3x`–`3.9x` slower cold process startup).

## Peak working set RSS (MiB)

Lower is better (`MiB`, median across measured runs).

| Workload | `oct-ray` | `oct-nopgo` | **`oct-pgo`** | `oct-o2` | `node-v8` | `node-jitless` | `qjs-ng` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `alloc-object` | 12.99 | 16.27 | **14.86** | 15.16 | 37.96 | 31.88 | 6.34 |
| `arith-double` | 11.22 | 14.65 | **17.50** | 13.39 | 36.45 | 31.86 | 6.35 |
| `arith-int` | 11.29 | 19.09 | **13.45** | 13.19 | 36.21 | 29.97 | 6.36 |
| `array-index` | 12.11 | 20.26 | **18.91** | 19.20 | 36.14 | 29.96 | 6.42 |
| `call` | 11.31 | 18.73 | **13.07** | 13.25 | 35.82 | 29.93 | 6.34 |
| `closure` | 11.35 | 18.67 | **17.30** | 17.65 | 35.96 | 29.91 | 6.36 |
| `prop-get-mega` | 12.11 | 19.86 | **14.25** | 19.18 | 36.05 | 29.95 | 6.38 |
| `prop-get-miss` | 16.17 | 19.94 | **14.34** | 14.13 | 35.84 | 29.91 | 6.34 |
| `prop-get-mono` | 11.94 | 19.30 | **17.91** | 18.20 | 36.02 | 29.92 | 6.34 |
| `prop-get-poly` | 12.02 | 15.21 | **18.09** | 18.82 | 36.06 | 29.88 | 6.35 |
| `prop-set` | 11.86 | 19.10 | **17.72** | 17.82 | 35.76 | 29.92 | 6.34 |
| `string-concat` | 16.71 | 20.64 | **19.21** | 18.77 | 37.87 | 31.86 | 6.37 |
| `try-catch` | 12.47 | 14.55 | **17.46** | 13.30 | 37.94 | 31.96 | 6.38 |
| `rx-exec` | 13.45 | 19.67 | **18.43** | 21.08 | 38.18 | 31.90 | 6.44 |
| `json-keys` | 98.61 | 71.18 | **59.68** | 106.19 | 47.62 | 43.73 | 19.18 |
| `startup-empty` | **10.89** | 12.41 | **15.21** | 16.25 | 32.36 | 28.19 | 6.20 |

## Analysis and active optimization areas

- **Where Octavian 1.0 leads:** Octavian ThinLTO + PGO outperforms V8 14.6 on 8 of 16 workloads (`prop-set`, `arith-double`, `prop-get-mono`, `try-catch`, `closure`, `call`, `arith-int`, and `startup-empty`), beats V8 `--jitless` Ignition on those same 8 workloads by `1.75x`–`3.15x`, and uses `2.0x`–`2.8x` less Peak RSS across the core microbenchmarks. ThinLTO + PGO delivers `1.12x`–`5.86x` speedups over `--release --lto=off` across all 16 workloads.
- **Known optimization opportunities:**
  - **Polymorphic and megamorphic JIT property ICs (`prop-get-poly`, `prop-get-mega`, `prop-get-miss`):** JIT inline-cache misses currently fall back through a generic runtime helper rather than dispatching inline 4-entry polymorphic chains, negative miss caches, or a fast native megamorphic hash probe.
  - **Dense array indexing, object literals, and string concatenation (`array-index`, `alloc-object`, `string-concat`):** Tight allocation and dense element access loops in JIT tiers have further headroom from wider inline bump-allocation and OSR site specialization.
  - **RegExp and JSON throughput (`rx-exec`, `json-keys`):** Reducing match-result object allocation overhead and adding SIMD JSON scanning are primary targets for post-1.0 performance releases.
