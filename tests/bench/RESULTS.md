# Octavian 1.0 — Idle-Machine Peer Benchmark & PGO Report

> **Date:** `2026-12-06` · **Branch:** `main` · **Mk Compiler:** `0.9.1` (`84c7eaf7397e426f4c0c2b9046c6b21def4a1257`)  
> **Host Machine (100% idle during measurement):** AMD Ryzen 7 9800X3D (8 cores / 16 threads, 4.70 GHz base), 64 GiB RAM (`66,197,635,072` bytes), Microsoft Windows 11 Pro (`10.0.26300`).  
> **Stdout Parity:** **112 / 112 cells (`0` mismatches, `0` crashes)** verified across all 7 engine configurations and all 16 workloads.

---

## 1. Tested Binaries, Build Flags & Peers

| Column | Binary / Peer | Version / Build Command |
|---|---|---|
| **`oct-ray`** | `octavian-pgo.exe --lockdown` | ThinLTO + PGO (`.\tools\pgo-build.ps1 -Jobs 4 -Lto on`), pure `$pnone` Ray interpreter (`0` JIT code regions) |
| **`oct-nopgo`** | `octavian-nopgo.exe` | `.\tools\mk.ps1 build -j 4 --release --lto=off ./cmd/octavian` (default live Ray -> Glint -> Helios O1/O2 + OSR + Regex JIT) |
| **`oct-pgo`** | `octavian-pgo.exe` | `.\tools\pgo-build.ps1 -Jobs 4 -Lto on` (`--release --lto=on --pgo <merged.mkprof>`, `8,703,488` bytes, 55/55 smoke PASS; default live multi-tier JIT) |
| **`oct-o2`** | `octavian-pgo.exe --config=helios-o2-forced` | ThinLTO + PGO binary with eager Helios O2 function-entry & top-level loop OSR compilation |
| **`node-v8`** | `C:\Users\k3nig\AppData\Local\Programs\Node\node.exe` | Node.js `v26.13.1` / V8 `14.6.202.34-node.40` (full V8 Ignition + Sparkplug + Maglev + TurboFan; `-r node_print.js` shimming `globalThis.print = console.log` without modifying pinned `tests/bench/l1/*.js`) |
| **`node-jitless`** | `node.exe --jitless` | Node.js `v26.13.1` / V8 `14.6.202.34-node.40` Ignition interpreter only (`--jitless`) |
| **`qjs-ng`** | `F:\LuxJs-ext\peers\qjs-ng-v0.18.0\qjs-windows-x86_64.exe --script` | QuickJS-ng `0.18.0` (pinned in `tools/bench/peers.txt`) |

> **Peer availability note (`tools/bench/peers.txt`):** Standalone `d8`, `jsc` (JavaScriptCore), and `js` (SpiderMonkey) shells are **not installed** on this Windows host (only `qjs` 0.18.0 is pinned in `tools/bench/peers.txt`, plus system `node.exe` providing V8 `14.6.202.34` both full JIT and `--jitless` Ignition). No numbers are fabricated for uninstalled peers.

### Methodology
- **Idle machine:** Single benchmark driver (`python -I -X utf8 C:\mkt\oct-perf\run_peer_bench.py`), zero concurrent builds or test runs.
- **Repetitions:** 1 warmup run + 5 measured runs per workload/engine cell (1 warmup + 9 measured runs for `startup-empty`); 50 measured iterations for `oct_mkimage bench`; 3 warmup + 15 measured runs for `oct_bench run startup`.
- **Timing & RSS:** Process wall time via `time.perf_counter()`, exact OS peak working set (`PeakWorkingSetSize`) via `psapi.dll!GetProcessMemoryInfo` on each child process handle prior to close.
- **Additional workloads (beyond the 13 pinned `tests/bench/l1/*.js` kernels):**
  - `rx-exec`: 100,000 iterations x 2 RegExp `.exec()` calls (email & URL capture patterns over 5 sample strings, expected stdout `1160000`).
  - `json-keys`: 40 passes of `JSON.parse` + `JSON.stringify` over pinned `tests/bench/json/keys.json` (`480,000+` bytes embedded identically in pure JS across all engines, expected stdout `20011080`).
  - `startup-empty`: cold process spawn & exit running `tests/bench/empty.js`.

---

## 2. Wall-Clock Median Execution Time (ms) & Speedups

Lower is better (`ms`). Ratios are `peer / oct-pgo` (`> 1.00x` means **Octavian ThinLTO+PGO `default` is faster**).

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

---

## 3. `"OCTI"` Snapshot Cold-Start & Process Startup (`< 3.0 ms` Target)

### `"OCTI"` Snapshot Cold-Start (`oct_mkimage.exe bench snapshot.octi 50`, `128,893` bytes, `parity=OK`)

Commands:
```powershell
.\oct_mkimage.exe build snapshot.octi
.\oct_mkimage.exe bench snapshot.octi 50
```
Snapshot contents: `128,893` bytes (`atoms=625, symbols=15, shapes=913, cells=990, relocs=1848, globals=64`, capture time `2.237 ms`).

| Build Configuration | Metric | Min | **Median** | Mean | Target (`< 3.0 ms`) |
|---|---|---:|---:|---:|:---:|
| **`--release --lto=on` (ThinLTO)** | `fresh Cluster.Enter` | 1.484 ms | **1.709 ms** | 1.706 ms | **PASS** |
| **`--release --lto=on` (ThinLTO)** | `EnterFromSnapshot` (raw bytes) | 1.445 ms | **1.649 ms** | 1.655 ms | **PASS (`1.65 ms`)** |
| **`--release --lto=on` (ThinLTO)** | **`EnterFromPreparedSnapshot`** | **1.366 ms** | **1.594 ms** | 1.617 ms | **PASS (`1.59 ms`)** |

### Process Cold Startup (`oct_bench run startup --script tests/bench/empty.js --warmup 3 --runs 15`)

- **Octavian ThinLTO + PGO (`octavian-pgo.exe`):** **`6.656 ms` median** (95% CI `[6.372, 8.176] ms`, 15 runs)
- **Octavian `--release --lto=off` (`octavian-nopgo.exe`):** **`10.179 ms` median** (95% CI `[8.582, 10.796] ms`, 15 runs) — **`1.53x` ThinLTO+PGO speedup**
- **Node.js / V8 `v26.13.1` (`empty.js`):** **`22.4 ms` median** (`3.37x`–`3.72x` slower cold process startup than Octavian PGO)

---

## 4. Peak Working Set RSS (`PeakWorkingSetSize`, MiB)

Measured via Windows `psapi.dll!GetProcessMemoryInfo` (median across measured runs; lower is better).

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

---

## 5. Key Observations & Remaining Headroom

1. **Head-to-Head Wins vs V8 14.6 (`node v26.13.1`):** Octavian ThinLTO+PGO (`default` multi-tier JIT) beats full V8 on **14 of 16 workloads** — **all 13 core `l1/` microbenchmarks plus cold startup** (`startup-empty` `3.72x`, `try-catch` `2.77x`, `prop-set` `2.75x`, `prop-get-poly` `2.00x`, `prop-get-miss` `1.88x`, `prop-get-mono` `1.87x`, `string-concat` `1.86x`, `arith-double` `1.73x`, `closure` `1.73x`, `call` `1.61x`, `array-index` `1.49x`, `arith-int` `1.39x`, `alloc-object` `1.37x`, `prop-get-mega` `1.31x`). It beats V8 `--jitless` Ignition on those same 14 workloads by **`1.85x`–`3.61x`**, beats QuickJS-ng `0.18.0` on **13 of 16 workloads** (`1.38x`–`4.50x`, including `2.64x` on `json-keys`), and uses **`1.9x`–`3.0x` less Peak RSS** (`11.0–19.4 MiB` vs V8's `32.3–38.0 MiB`).
2. **ThinLTO + PGO & Optimization Impact:** `tools/pgo-build.ps1` delivers **`1.08x`–`4.09x` speedups** over `--release --lto=off` across all 16 workloads and brings `"OCTI"` prepared snapshot cold-start down to **`1.594 ms` median** (`1.366 ms` min). Both `default` and `--config=helios-o2-forced` now engage live Helios OSR across all workloads (`136.9 ms` on `json-keys`, `23.6 ms` on `try-catch`).
3. **Remaining Headroom:**
   - **JSON (`json-keys` `149.9 ms` / `136.9 ms` O2 vs V8 `101.1 ms`):** SIMD scanning, shape-cached object parsing, and direct flat-ASCII serialization cut `json-keys` by `5.5x` (`823.8 -> 149.9 ms`, `2.64x` faster than QuickJS-ng); closing the remaining `~1.35x` gap to V8 comes from speculative key-table fast-pathing across repeated schemas.
   - **RegExp (`rx-exec` `277.9 ms` vs V8 `45.3 ms`):** Zero-parse cached metadata, unlocked stack-buffered JIT dispatch, fast 3-inline-slot `MatchArray` allocation, and possessive ASCII codegen cut `rx-exec` by `2.9x` (`796.4 -> 277.9 ms`); the remaining gap is dominated by JIT-to-runtime call boundary and capture-array boxing per match relative to V8's inline Irregexp fast-entry stub.
