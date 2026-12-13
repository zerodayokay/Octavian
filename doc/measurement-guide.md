# Run the benchmarks

If you care about the cost of running a script once, start with a fresh process. If you plan to keep an agent alive for thousands of calls, look at the batches inside one process. Both tests run on the same PC. They answer different questions.

The instructions use PowerShell 7, Python 3.11 or newer and the [pinned Mk compiler](./building.md). Run them from a checkout of [pre-alpha 4](https://github.com/zerodayokay/Octavian/tree/v0.5.1-prealpha.4). You can run an individual JavaScript file on either supported platform. The quiet checks and peak working set counters use Windows APIs.

## What we ran

On 13 December 2026 (UTC+4) the test PC had a Ryzen 7 9800X3D (8 cores, 16 logical processors), 64 GiB of installed memory and Windows 11 Pro build 26300. It used the High performance plan with no affinity changes. We used Python 3.13.17 and PowerShell 7.7.0. The builds and test runs finished before timing. We recorded [40 quiet windows of 750 ms each](./results/idle.json) before launching the first program.

| Program | Source or archive |
| --- | --- |
| Octavian pre-alpha 4 | [Engine source at 47ce502](https://github.com/zerodayokay/Octavian/tree/47ce502cd669ee66fd302df76d34d99a75c53caa) |
| Octavian pre-alpha 3 | [b6ba189](https://github.com/zerodayokay/Octavian/tree/b6ba1897786c30b20ca0b2d3bc80345fe38e516f) |
| Mk on Windows | [0.11.1, build 6502a3260fb70b60](../MK_VERSION) |
| V8 | [16.1.149, win64-rel](https://storage.googleapis.com/chromium-v8/official/canary/v8-win64-rel-16.1.149.zip) |

Both Octavian shells used `--release`, the default ThinLTO setting and no PGO profile. The release runner passes `--config=default` unless a row names a policy. The peer runner passes just a script path to each shell, including when it compares the two versions of Octavian on a warm parser. The d8 package identifies itself as a release-mode Canary build. The supplied `v8_build_config.json` has `full_debug` off and Maglev, TurboFan and WebAssembly enabled.

## Build the shells

Build the candidate and pre-alpha 3 with the same Mk installation. Both releases use Mk 0.11.1. The commands assume `mk` is on your path. The [repository wrapper](../tools/mk.ps1) checks the compiler pin if you use it instead.

```powershell
New-Item -ItemType Directory -Force .tmp | Out-Null
git worktree add --detach .tmp/previous v0.5.1-prealpha.3
mk build -j 4 --release --bin octavian ./cmd/octavian -o .tmp/current.exe
Push-Location .tmp/previous
mk build -j 5 --release --bin octavian ./cmd/octavian -o ../previous.exe
Pop-Location
.\.tmp\previous.exe --version
.\.tmp\current.exe --version
```

Mk enables ThinLTO for `--release` by default. The release measurements use the default tier policy, no profile and no `default.mkprof`. Both shells run all the same input files from the newer checkout. This matters when the test itself is new.

## Get V8 and the libraries

The [V8 comparison](./benchmarks.md) used the standalone [d8 shell](https://v8.dev/docs/d8) from Google's Windows x64 Canary archive. Keep the rest of the extracted files beside `d8.exe`. A different Canary build is a different experiment.

```powershell
$bucket = 'https://storage.googleapis.com/chromium-v8/official/canary'
$name = 'v8-win64-rel-16.1.149'
Invoke-WebRequest "$bucket/$name.zip" -OutFile ".tmp/$name.zip"
$sha = (Get-FileHash ".tmp/$name.zip" -Algorithm SHA256).Hash
if ($sha -ne '74713A022611BEE313433FEB3CB8F82136520489A332DBFDD3AF29A6E5B03106') {
    throw 'Unexpected d8 archive'
}
Expand-Archive ".tmp/$name.zip" ".tmp/$name"
$d8 = ".tmp/$name/d8.exe"
& $d8 -e 'print(version())'

python -I -X utf8 tests/bench/corpus.py .tmp/programs
```

The [download script](../tests/bench/corpus.py) reads the [version and hash of each file](../tools/bench/suites.txt), fetches the five npm archives and extracts seven JavaScript files. It checks the byte count and SHA-256 before saving a file and again before running it. You don't need an npm installation.

The [five programs](../tests/bench/programs) use Acorn and Esprima to parse a module and a script, Prettier to format a function, and Babel and TypeScript to compile and run the same typed function. The runner appends each program to the library files, then gives both shells the same script. A separate Acorn test loads the library once and times repeated calls to `parse`.

## Check one program

```powershell
.\.tmp\current.exe tests/bench/pack-samples.js
& $d8 tests/bench/pack-samples.js
```

Both print `827174123`. The program converts readings three ways, checks the values and prints a checksum. To see whether a compiler tier is involved, rerun Octavian with [`--dump=tier-stats`](./cli.md#diagnostics). Leave diagnostic flags off for timings.

### Run a library yourself

The download command also accepts `--emit`. It writes ordinary JavaScript files. Each one includes the verified library, any required plugins and the code that exercises the library.

```powershell
python -I -X utf8 tests/bench/corpus.py .tmp/programs --emit .tmp/standalone
$program = '.tmp/standalone/library-prettier.js'
.\.tmp\current.exe $program
& $d8 $program
.\.tmp\previous.exe $program
```

The first two commands that run the formatter print `3.10.1` and the same quoted function. Pre-alpha 3 exits with an internal error. Try `library-babel.js` as well. Pre-alpha 3 throws a reference error when Babel looks up `console`. Both failures are useful regression tests. Neither yields a time ratio.

### Check the output across tiers

The [four longer probes](../tests/xeng/v8) put pressure on different parts of the engine. They try 589,824 pairs of input words for numeric conversions, 131,072 rounds of collection updates, 8,640 partial or complete byte decodes and 288,000 calls through 240 generated Wasm modules. For the byte decodes the checksum covers the entire destination, including the bytes outside the requested view.

Run them separately from the timed programs. The [differential runner](../tools/diff/main/main.mk) compares the ordinary Octavian shell with d8, then with four other execution policies. It repeats a mismatch before reporting it.

```powershell
mk build -j 2 ./tools/diff
@(
    'baseline | octavian | - | ./.tmp/current.exe'
    "v8 | peer | - | ./$d8"
    'ray | octavian | - | ./.tmp/current.exe --config=ray'
    'glint-first | octavian | - | ./.tmp/current.exe --config=glint-first'
    'helios-o1-forced | octavian | - | ./.tmp/current.exe --config=helios-o1-forced'
    'helios-o2-forced | octavian | - | ./.tmp/current.exe --config=helios-o2-forced'
) | Set-Content -Encoding utf8 .tmp/tiers.txt
.\oct_diff.exe corpus --table .tmp/tiers.txt --budget-ms 90000 tests/xeng/v8
```

We got four agreements and no inconclusive runs. If you see a different result, use `run` in place of `corpus` and pass the path of the failing file.

## Compare the engines

Finish builds, stop test runners and let the machine settle. Run one command at a time. The scripts write one JSON record per line, so you can inspect completed rows while a longer run continues.

```powershell
python -I -X utf8 tests/bench/peer.py .tmp/current.exe $d8 --corpus .tmp/programs --pairs 10 > .tmp/v8.jsonl
python -I -X utf8 tests/bench/peer.py .tmp/current.exe $d8 --windows --pairs 10 > .tmp/windows.jsonl
python -I -X utf8 tests/bench/peer.py .tmp/current.exe .tmp/previous.exe --previous --corpus .tmp/programs --cases acorn --pairs 10 > .tmp/acorn.jsonl
python -I -X utf8 tests/bench/paired.py .tmp/previous.exe .tmp/current.exe --quiet --pairs 10 > .tmp/releases.jsonl
```

To run a subset, append `--cases pack-samples order-batches`. The [peer runner](../tests/bench/peer.py) also accepts the names of the [warm programs](../tests/bench/warm). The [release runner](../tests/bench/paired.py) accepts `--config ray` and `--config helios-o2-forced` for two builds of Octavian. It also runs without `--quiet` for local debugging.

The first command runs the main comparison. The next two runs answer narrower questions.

- [Queue depth](./results/windows.jsonl) varies the number of outstanding `next()` calls from 1 to 30,000. Each [program](../tests/bench/stream-window.js) reads the same 30,000 records, checks their order, clears each slot as it drains and asks once more to check completion. The original eight-slot [stream program](../tests/bench/async-stream.js) checks completion for every slot.
- [Acorn across releases](./results/acorn.jsonl) uses exactly the same script, batch counts and checksums as the V8 comparison. Here the second shell is pre-alpha 3. The verifier checks both executable hashes against the release run.

### What counts as a sample

A pair consists of one new process per binary. An extra pair first checks the output and primes the filesystem cache. The ten measured pairs alternate the launch order. There are five starts in each order. A nonzero exit, diagnostic output, timeout or difference in results aborts the comparison.

- **Process time** starts before creating the child and stops after reading both pipes and waiting for exit. It includes initialization, compilation, execution and shutdown. The files may be in the OS cache. For d8 we normalize CRLF to LF before comparing output. The two Octavian builds must match byte for byte.
- **In-process time** comes from `Date.now()` in the same [timing loop](../tests/bench/warm/window.js) in both shells. Each process runs nine batches. It discards the first four timings, averages the next five and contributes one number to the median. Checksums from **all nine** batches must match. The clock has millisecond resolution. A few percent on a short batch can be timer noise.
- **Peak working set** is the process high-water mark in bytes, including startup, JIT code, the heap, stacks, loaded libraries and shared pages. Divide by 1,048,576 for MiB. A lower peak alone doesn't establish that a leak went away.

Each timing is the median of ten process samples. Ratios divide the two medians. A ratio close to one is a reason to examine the spread or rerun the case. There is no average across programs.

### How quiet is quiet?

Before each pair, the [CPU check](../tests/bench/idle.py) samples all logical processors for 750 ms. It waits for usage at or below 5%. After both children exit, it subtracts their CPU time from the busy time over the entire window, including the 750 ms. If the remaining load exceeds 5%, it records the discarded pair and retries in the same order.

The 620 accepted pairs in the V8 comparison had a median background load of 1.10%. The runner discarded 12 pairs. The release comparison discarded 52, including 13 for the TypeScript load alone. Both logs keep the discarded samples. The timestamps in the logs use UTC.

The check never changes process priority, affinity or the power plan. It measures aggregate CPU usage. It cannot rule out a short interruption on one core, disk contention or a change in clock speed.

## Exercise the host

Build the same [Mk client](../tests/bench/embed/main/main.mk) against each checkout. One process sends 1,024 requests to a single agent, keeps a closure alive throughout, calls it after a full collection and verifies the heap. The three workloads evaluate source, run cached LUMA bytecode and reject malformed TypeScript.

```powershell
mk build -j 5 --release ./tests/bench/embed -o .tmp/host4.exe
New-Item -ItemType Directory -Force .tmp/previous/.tmp/bench | Out-Null
Copy-Item -Recurse tests/bench/embed .tmp/previous/.tmp/bench/
Push-Location .tmp/previous
mk build -j 5 --release ./.tmp/bench/embed -o ../host3.exe
Pop-Location
python -I -X utf8 tests/bench/paired.py .tmp/host3.exe .tmp/host4.exe --embed --quiet --pairs 10 >> .tmp/releases.jsonl
```

The module generator creates the files before starting the clock. One program reads every export of a wide namespace. The other imports 2,048 modules that reach a shared file through different relative paths. The latter checks both the sum and how many times the modules ran.

```powershell
$pair = @('tests/bench/paired.py', '.tmp/previous.exe', '.tmp/current.exe', '--quiet', '--pairs', '10')
python -I -X utf8 @pair --module-exports 768 >> .tmp/releases.jsonl
python -I -X utf8 @pair --module-graph 2048 >> .tmp/releases.jsonl
```

### Check the effect of the execution tier

The two dynamic evaluation tests exercise the parser as well as the execution engine. Compare the same policy on each side. The RegExp case calls `$262.gc()` to test the lifetime of an object, so it only runs in the release comparison.

```powershell
python -I -X utf8 @pair --config ray --cases dynamic-literals eval-comments >> .tmp/releases.jsonl
python -I -X utf8 @pair --config helios-o2-forced --cases dynamic-literals eval-comments >> .tmp/releases.jsonl
```

### Load the libraries and run a worker

Run the three library programs that completed on both Octavian versions. For the worker, use the [same Test262 checkout](./conformance.md#reproduce-the-run) as the language tests.

```powershell
python -I -X utf8 @pair --corpus .tmp/programs --cases library-acorn library-esprima library-typescript >> .tmp/releases.jsonl
python -I -X utf8 @pair --worker-suite .tmp/test262 --worker-count 32 >> .tmp/releases.jsonl
```

The worker gets the first 32 `Script_-_*.js` tests in filename order under `built-ins/RegExp/property-escapes/generated`. One process runs all 32. Each response must have the expected ID and a passing status. The runner removes the elapsed time from the responses and compares a digest of everything else.

## Read a record

The V8 file starts with the versions, executable hashes, sampling limits and batch counts. Its rows put **Octavian first, d8 second**. The release records put **pre-alpha 3 first, pre-alpha 4 second**. In each pair, `first` tells you which binary actually launched first. `prime` and `rejected` never contribute to a median.

```powershell
$case = Get-Content .tmp/v8.jsonl | ConvertFrom-Json | Where-Object case -eq 'pack'
$case.pairs | ForEach-Object {
    [pscustomobject]@{
        Octavian = $_.runs[0].ms
        V8 = $_.runs[1].ms
        Background = $_.other_pct
    }
}
```

The [release comparison](./changes.md) explains the changes that motivated each group of tests.

## Verify the published rows

Run the [checker](../tests/bench/verify.py) without arguments for an offline check of the repository data. It recomputes the medians and ratios, checks pair order and CPU limits, regenerates the module graphs and compares the outputs of programs common to both runs. Add `--corpus` and `--suite` to include external inputs. Point `--results` to another directory to check a complete rerun with ten pairs.

```powershell
python -I -X utf8 tests/bench/verify.py --corpus .tmp/programs --suite .tmp/test262
python -I -X utf8 tests/bench/verify.py --corpus .tmp/programs --suite .tmp/test262 --results .tmp
```

For one input file, `sha256` covers the bytes of the script. For several files it covers the sorted relative paths, each followed by a zero byte and the file's binary SHA-256 digest. Absolute paths stay local. The [V8 log](./results/v8.jsonl) and the [release log](./results/releases.jsonl) include hashes of the executables, the measured and discarded pairs, the prime and any waits for a quieter machine.

## Local Mk measurements

The native [`oct_bench` tool](../tools/bench/main/cli.mk) can measure startup, parser throughput and shared memory operations separately. It has its own record format. Its `publish` command checks `MK_TIMING=1`, a quiet-machine declaration in [machine.txt](../tools/bench/machine.txt) and, for peer rows, a matching entry in [peers.txt](../tools/bench/peers.txt). It writes a local Markdown report. The tables on this site read the paired Python runs above.
