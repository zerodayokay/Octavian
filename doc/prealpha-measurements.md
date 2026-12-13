# Archive · Pre-alpha 2 measurements

This page records the earlier pre-alpha 2 experiment. For the current comparison, see [what changed since pre-alpha 3](./changes.md).

These are **provisional Windows measurements** of two Octavian builds on the same development machine. The unit is a fresh process completing one whole script, including startup, compilation and shutdown. Each script has its own iteration count. Ratios compare medians within a row. No cross-engine timings were collected.

## Experiment

- On 2026-12-12, Windows 11 Pro 10.0.26300, AMD Ryzen 7 9800X3D (8 cores, 16 threads), 64 GiB installed memory, Mk 0.10.0 `004c3ed92597` build `e6ad1087b532b595` and LLVM 21.1.8.
- Baseline [ed23d7b9](https://github.com/zerodayokay/Octavian/commit/ed23d7b9b3cfac79f2ffe4397cc121d5f94f8d72) and candidate [4460bbf1](https://github.com/zerodayokay/Octavian/commit/4460bbf194d188b66c4342d2b69d680331d2d167) both used the shipping `--release` profile with default LTO settings, no explicit PGO profile, and the default runtime configuration.
- The machine was shared with ongoing development. Use the results to identify which operations improved, and remeasure small changes on your own target hardware.
- One unmeasured pair per case warmed filesystem caches. Each of the ten measured pairs alternated baseline-first and candidate-first. The [harness](https://github.com/zerodayokay/Octavian/blob/v0.5.1-prealpha.2/tests/bench/paired.py) checks exit status and exact stdout on every run and rejects stderr. It reads the Windows process high-water mark after exit. Peak working set includes the runtime and operating-system pages, so it cannot identify retained JS heap bytes.
- The [raw samples](./results/prealpha-samples.jsonl) list baseline then candidate. Each sample contains elapsed milliseconds and peak working set in bytes. Fixture names refer to the corresponding files in [tests/bench](../tests/bench).

## Results

| Fixture | Before ms | After ms | Before / after | Before MiB | After MiB | Stdout |
|---|---:|---:|---:|---:|---:|---|
| `buffer-move` | 539.15 | 198.88 | 2.71× | 23.43 | 19.18 | `3728` |
| `buffer-reuse` | 529.29 | 35.18 | 15.04× | 25.33 | 21.04 | `8192` |
| `collection-clear` | 275.86 | 67.72 | 4.07× | 22.21 | 22.23 | `149247` |
| `collection-miss` | 330.27 | 190.72 | 1.73× | 57.95 | 57.96 | `2 200000` |
| `collection-refill` | 99.24 | 93.59 | 1.06× | 23.39 | 19.35 | `262144 262144` |
| `json/export-fields` | 513.29 | 34.67 | 14.80× | 20.71 | 24.98 | `-1431392644` |
| `json/order-prices` | 454.23 | 299.04 | 1.52× | 33.78 | 33.79 | `7233000` |
| `json/order-response` | 387.57 | 385.94 | 1.00× | 31.08 | 26.82 | `72888885` |
| `replace-csv` | 514.43 | 75.67 | 6.80× | 37.72 | 26.46 | `12232896` |
| `replace-unicode` | 202.03 | 14.03 | 14.40× | 15.60 | 14.93 | `74192` |
| `last-index-path` | 153.45 | 48.60 | 3.16× | 21.76 | 21.75 | `134164546` |
| `order-batches` | 463.20 | 433.98 | 1.07× | 31.85 | 32.56 | `1770185216` |

The mixed order workload improved in eight of ten pairs. It combines 128 batches of 512 input lines, de-duplication, Unicode replacement and JSON output. Each batch returns a checksum. This is an in-memory workload with no HTTP stack, disk or database.

The biggest gains come from removing repeated work. `buffer-reuse` avoids a full temporary copy for equivalent signed and unsigned views. `replace-unicode` replaces a one-byte delimiter inside multilingual text. The CSV fixture reduced median peak working set by 11.26 MiB. A larger replacer list takes a different tradeoff. Indexing keys removed repeated linear searches while the measured process peak rose by 4.27 MiB on `json/export-fields`.

Compact JSON output was effectively flat. The candidate won four of ten pairs for `json/order-response`. Collection clearing after a spike and repeated dense refills are separate cases because dropping capacity on every clear would penalize the second case. The native tests check table capacity, object metadata and iterator behavior directly.

## Reproduction

Run each build from the corresponding checkout using the compiler in [MK_VERSION](https://github.com/zerodayokay/Octavian/blob/v0.5.1-prealpha.2/MK_VERSION). These are the commands used in the same working directory before and after applying the changes. For separate checkouts, pass the absolute path of each executable to the harness and run it from the candidate checkout.

```powershell
# Baseline
New-Item -ItemType Directory -Force .tmp | Out-Null
./tools/mk.ps1 build -j 5 --release --bin octavian ./cmd/octavian
Copy-Item octavian.exe .tmp/base.exe

# Candidate
./tools/mk.ps1 build -j 5 --release --bin octavian ./cmd/octavian -o .tmp/tuned.exe
python tests/bench/paired.py .tmp/base.exe .tmp/tuned.exe --pairs 10
```

The measured executable SHA-256 digests are `6d680d072d9b890c32d0d28d38c7ebae836ff055c05969a597f65fd71aec5ef6` (baseline) and `1496baa467c06a6fec0353f8ec7d59ac998ee7f267be60562cbbde1852aeb8bc` (candidate). Release archives are built separately by CI.
