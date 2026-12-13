# Differential tests

Each file here is a small, deterministic program. Run the same file in several configurations and check the exit code, output and final state. A mismatch between Ray and optimized code can reveal bugs even if both programs finish without throwing.

From the repository root on Windows, build the checked shell and [runner](../../../tools/diff/main/main.mk).

```powershell
.\tools\mk.ps1 build -j 4 --release --bin octavian_check ./cmd/octavian
.\tools\mk.ps1 build -j 4 ./tools/diff
.\oct_diff.exe corpus --budget-ms 90000 --configs ray-fallback,ray,default tests/corpus/diff-tests
```

The first entry is the reference. Inspect the final line for inconclusive runs as well as mismatches. The budget includes hashing all objects reachable from the global object, including 42,000 records in `gc-card-reuse.js`. The [configuration file](../../../tools/diff/configs.txt) lists the other commands. When a generated program fails, reduce it to the smallest example that still produces the difference and add the example here.
