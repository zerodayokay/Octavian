# Octavian 1.0 — Idle-Machine Peer Benchmark & PGO Report (`CS33`)

> **Date:** `2026-12-05` · **Branch:** `oct/O16` · **Mk Compiler:** `0.9.0` (`84c7eaf7397e426f4c0c2b9046c6b21def4a1257`) · **Octavian Build Stamp:** `2eb32da2595a6cce`  
> **Host Machine (100% idle during measurement):** AMD Ryzen 7 9800X3D (8 cores / 16 threads, 4.70 GHz base), 64 GiB RAM (`66,197,635,072` bytes), Microsoft Windows 11 Pro (`10.0.26300`).  
> **Stdout Parity:** **112 / 112 cells (`0` mismatches, `0` crashes)** verified across all 7 engine configurations and all 16 workloads.

---

## 1. Tested Binaries, Build Flags & Peers (`CS33`)

| Column | Binary / Peer | Version / Build Command |
|---|---|---|
| **`oct-ray`** | `octavian-pgo.exe --lockdown` | ThinLTO + PGO (`.\tools\pgo-build.ps1 -Jobs 4 -Lto on`), pure `$pnone` Ray interpreter (`0` JIT code regions) |
| **`oct-nopgo`** | `octavian-nopgo.exe` | `.\tools\mk.ps1 build -j 4 --release --lto=off ./cmd/octavian` (default live Ray -> Glint -> Helios O1/O2 + OSR + Regex JIT) |
| **`oct-pgo`** | `octavian-pgo.exe` | `.\tools\pgo-build.ps1 -Jobs 4 -Lto on` (`--release --lto=on --pgo <merged.mkprof>`, `8,431,616` bytes, 55/55 smoke PASS; default live multi-tier JIT) |
| **`oct-o2`** | `octavian-pgo.exe --config=helios-o2-forced` | ThinLTO + PGO binary with eager Helios O2 function-entry compilation (note: skips Glint OSR on top-level script loops; see §5) |
| **`node-v8`** | `C:\Users\k3nig\AppData\Local\Programs\Node\node.exe` | Node.js `v26.13.1` / V8 `14.6.202.34-node.40` (full V8 Ignition + Sparkplug + Maglev + TurboFan; `-r node_print.js` shimming `globalThis.print = console.log` without modifying pinned `tests/bench/l1/*.js`) |
| **`node-jitless`** | `node.exe --jitless` | Node.js `v26.13.1` / V8 `14.6.202.34-node.40` Ignition interpreter only (`--jitless`) |
| **`qjs-ng`** | `F:\LuxJs-ext\peers\qjs-ng-v0.18.0\qjs-windows-x86_64.exe --script` | QuickJS-ng `0.18.0` (pinned in `tools/bench/peers.txt`) |

> **Peer availability note (`tools/bench/peers.txt`, `CS33`):** Standalone `d8`, `jsc` (JavaScriptCore), and `js` (SpiderMonkey) shells are **not installed** on this Windows host (only `qjs` 0.18.0 is pinned in `tools/bench/peers.txt`, plus system `node.exe` providing V8 `14.6.202.34` both full JIT and `--jitless` Ignition). No numbers are fabricated for uninstalled peers.

### Methodology
- **Idle machine:** Single benchmark driver (`python -I -X utf8 C:\mkt\oct-O16\run_peer_bench.py`), zero concurrent builds or test runs.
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

---

## 3. `"OCTI"` Snapshot Cold-Start & Process Startup (`< 3.0 ms` Target)

### `"OCTI"` Snapshot Cold-Start (`oct_mkimage.exe bench snapshot.octi 50`, `128,893` bytes, `parity=OK`)

Commands:
```powershell
.\oct_mkimage.exe build snapshot.octi
.\oct_mkimage.exe bench snapshot.octi 50
```
Snapshot contents: `128,893` bytes (`atoms=625, symbols=15, shapes=913, cells=990, relocs=1848, globals=64`, capture time `2.310 ms`).

| Build Configuration | Metric | Min | **Median** | Mean | Target (`< 3.0 ms`) |
|---|---|---:|---:|---:|:---:|
| `--release --lto=off` | `fresh Cluster.Enter` | 3.032 ms | 3.629 ms | 3.642 ms | — |
| `--release --lto=off` | `EnterFromSnapshot` (raw bytes) | 2.722 ms | 3.280 ms | 3.323 ms | — |
| `--release --lto=off` | `EnterFromPreparedSnapshot` | 2.656 ms | 3.116 ms | 3.189 ms | — |
| **`--release --lto=on` (ThinLTO)** | `fresh Cluster.Enter` | 1.392 ms | **1.776 ms** | 1.802 ms | **PASS** |
| **`--release --lto=on` (ThinLTO)** | `EnterFromSnapshot` (raw bytes) | 1.337 ms | **1.729 ms** | 1.744 ms | **PASS (`1.73 ms`)** |
| **`--release --lto=on` (ThinLTO)** | **`EnterFromPreparedSnapshot`** | **1.285 ms** | **1.661 ms** | 1.694 ms | **PASS (`1.66 ms`)** |

### Process Cold Startup (`oct_bench run startup --script tests/bench/empty.js --warmup 3 --runs 15`)

- **Octavian ThinLTO + PGO (`octavian-pgo.exe`):** **`6.687 ms` median** (95% CI `[6.444, 8.646] ms`, 15 runs)
- **Octavian `--release --lto=off` (`octavian-nopgo.exe`):** **`9.195 ms` median** (95% CI `[9.108, 11.185] ms`, 15 runs) — **`1.37x` ThinLTO+PGO speedup**
- **Node.js / V8 `v26.13.1` (`empty.js`):** **`26.3 ms` median** (`3.29x`–`3.93x` slower cold process startup than Octavian PGO)

---

## 4. Peak Working Set RSS (`PeakWorkingSetSize`, MiB)

Measured via Windows `psapi.dll!GetProcessMemoryInfo` (median across measured runs; lower is better).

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

---

## 5. Key Observations & Honest Post-1.0 Optimization Opportunities

1. **Head-to-Head Wins vs V8 14.6 (`node v26.13.1`):** Octavian ThinLTO+PGO (`default` multi-tier JIT) beats full V8 on **8 of 16 workloads** (`prop-set` `2.19x`, `arith-double` `1.76x`, `prop-get-mono` `1.76x`, `try-catch` `1.71x`, `closure` `1.56x`, `call` `1.21x`, `arith-int` `1.08x`, `startup-empty` `3.29x`), beats V8 `--jitless` Ignition on those same 8 workloads by `1.75x`–`3.15x`, and uses **`2.0x`–`2.8x` less Peak RSS** (`13.1–19.2 MiB` vs V8's `32.4–38.2 MiB`) across all 13 L1 kernels, RegExp, and startup.
2. **ThinLTO + PGO Impact:** `tools/pgo-build.ps1` delivers **`1.12x`–`5.86x` speedups** across every single workload over `--release --lto=off` (`prop-get-miss` `5.86x`, `alloc-object` `5.23x`, `string-concat` `4.42x`, `array-index` `4.30x`, `json-keys` `4.20x`, `try-catch` `3.41x`, `rx-exec` `2.84x`), and brings `"OCTI"` snapshot cold-start down to **`1.661 ms` median** (`1.285 ms` min).
3. **Identified Post-1.0 Performance Cliffs (tracked in `TECH_DEBT.md`):**
   - **Polymorphic / megamorphic property ICs in JIT (`prop-get-poly` `612.7 ms`, `prop-get-mega` `1285.7 ms` vs `oct-ray` `76.3 / 124.1 ms`):** Glint/Helios IC misses currently cross into `HeliosLeafGenericOp` (`args_only` frame promotion + bytecode decode) rather than staying in inline polymorphic shape dispatch / native `icc` megamorphic hash probes.
   - **Dense array & object-allocation fast paths (`array-index` `468.3 ms`, `alloc-object` `365.3 ms`):** Top-level dense keyed element loads/stores and `NewObject` literals in Glint/Helios still fall through slow paths too frequently when `RayKeyedSite` or shape caches warm after OSR.
   - **`--config=helios-o2-forced` on top-level scripts:** `helios-o2-forced` forces eager function-entry O2 compilation rather than OSR, so top-level `for` loops (where `Script` is entered once) stay in Ray unless triggered through `default`'s Glint->Helios OSR pipeline.
   - **RegExp (`rx-exec` `796.4 ms`) & JSON (`json-keys` `823.8 ms`, `59.68 MiB` RSS):** `JSON.parse`/`JSON.stringify` and `RegExp.prototype.exec` wrapper allocations remain dominant compared to V8's specialized SIMD JSON parser and inline Irregexp fast-entry path.
