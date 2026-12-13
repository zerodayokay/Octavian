# Changes since pre-alpha 3

The comparison uses [pre-alpha 3](https://github.com/zerodayokay/Octavian/tree/v0.5.1-prealpha.3) and [pre-alpha 4](https://github.com/zerodayokay/Octavian/tree/v0.5.1-prealpha.4), both compiled with Mk 0.11.1 in release mode. The repeated Acorn test times calls inside the process. Every other time includes startup and shutdown. The tables put **pre-alpha 4 first**. The [raw records](./results/releases.jsonl) store the earlier release first.

Each row compares ten matched pairs. **Close** means the two medians are within 5% of the smaller one. Open any row to check the full range or view each pair in launch order.

All 36 standalone scripts finished sooner by median time. The difference was over 5% on 32 of them. Peak working set fell by more than 5% on 24, stayed within 5% on ten and rose by more than 5% on two.

## Keep the parser loaded

If you parse a module each time someone saves a file, the time to load Acorn matters once. What happens to the next few thousand calls?

Our [Acorn loop](../tests/bench/warm/acorn.js) builds a new function on each pass. It changes the function name and a number in the return expression, parses the result, and checks the operator tree and source length. Each timed batch includes 4,096 calls. The same checksums appear in the [Octavian comparison](./results/acorn.jsonl) and the [V8 run](./results/v8.jsonl).

<Timings group="prior" />

The median fell from 1,163.80 to 186.30 ms per batch, a **6.25× speedup**. The median peak working set fell from 72.20 to 50.40 MiB.

In the [separate V8 run](./benchmarks.md#inside-the-engine), the same pre-alpha 4 executable took 194.50 ms per batch. V8 took 10.00 ms. The 19.45× gap uses those two medians from the same run.

Two things show up repeatedly when parsing JavaScript. A constructor writes fields into each new syntax node. It can refer to the same object as `this` or through a local variable. Octavian now [recognizes both forms](../engine/exec/runtime/record_ctor.mk) when reserving field space. Some parser functions also grow too large for Glint. A hot function that hits that limit can [go directly to Helios](../engine/jit/rt/tier_live_glint.mk). The comparison measures all the changes in this release together.

## Loading a compiler

The TypeScript test loads the compiler, transpiles one typed function to ES5 and runs it. The amount of TypeScript we give the compiler fits on a single line.

```ts
const subtotal = (cents: number, qty: number): number => cents * qty
```

The expensive part was loading the compiler itself. After a native call, Ray had to reconstruct the surrounding function's instructions and constants. A large library can make thousands of those calls from one enormous function. [Ray now keeps the verified sections](../engine/exec/runtime/ray_frame_cache.mk) in a four-entry cache for one call or a single drain of the job queue. Octavian's compiler can also reuse temporary storage when it moves from one function body to the next.

<Timings group="packages" />

We also tried [Prettier](../tests/bench/programs/library-prettier.js) and [Babel](../tests/bench/programs/library-babel.js). Pre-alpha 3 refused the Prettier script and raised `ReferenceError` when Babel looked for `console`. Pre-alpha 4 formats the function with Prettier and compiles it with Babel. Both results [match V8](./benchmarks.md#a-library-and-one-job). There is no useful speed ratio for a program that failed.

The TypeScript example took 433.66 ms, down from 46.45 seconds. All ten accepted pairs finished in under 536 ms on pre-alpha 4. The fastest pre-alpha 3 run took over 44 seconds. Median peak working set fell from 694.07 to 241.92 MiB.

## Reading a stream

The reader in [`async-stream`](../tests/bench/async-stream.js) keeps eight `next()` calls in flight for 30,000 records. The median fell from 345.50 to 40.25 ms, an **8.58× speedup**. Peak working set dropped from 57.85 to 17.87 MiB. The [synchronous generator](../tests/bench/generator-stream.js) took 52.12 ms, down from 146.76 ms. The [promise workload](../tests/bench/promise-pump.js) improved from 324.22 to 45.01 ms.

An async generator has two kinds of work. It saves enough registers to resume at the next `yield` and keeps track of callers waiting for values. Pre-alpha 4 [saves live registers](../engine/exec/runtime/generator_frame.mk) in the generator's own state. Pending requests go into a [circular queue](../engine/exec/runtime/async_queue.mk). Taking a request out clears its argument, so an old input can't stay alive just because the queue still has space for it. See [what survives a yield](./memory.md#what-survives-a-yield).

[Queue depth](./benchmarks.md#pending-reads) changes how much time both engines spend on this work. The script table below keeps the original eight requests.

## Keeping an agent alive

An embedding host can send another request while a closure from the first one is still reachable. This makes a useful test of what the compiler can free. Retaining every temporary buffer costs memory. Freeing the code that the closure needs breaks a later call.

The [Mk host](../tests/bench/embed/main/main.mk) keeps a closure through 1,024 requests. Each run evaluates source, loads cached LUMA bytecode or rejects malformed TypeScript. After the last request the host forces a full collection, calls the original closure and verifies the heap. The closure must still return `42`.

<Timings group="host" />

Three rows in this table exercise the shell.

- **768 exports** enumerates a namespace whose names were declared in reverse order and reads every binding 16 times.
- **2,048 imports** loads 2,048 files that refer to a common dependency through two different paths. The test checks that the shared file ran once and that each import supplied the right value.
- **Test262 worker** runs 32 Unicode property-escape tests through one worker process. The runner checks all 32 replies, including their order. A worker can release private heap storage when an agent exits even if the cluster keeps shared state.

The host spent 23.89 ms evaluating source, down from 27.29 ms. Its median peak working set fell from 43.39 to 21.06 MiB. Rejecting malformed input was slightly slower at 16.21 ms, up from 15.57 ms.

The graph with 2,048 imports loaded in 157.50 ms, down from 362.69 ms. Its peak working set rose from 29.38 to 34.57 MiB.

## What gets kept after `eval`

Two programs send 16,384 different strings to `eval`. One creates a new RegExp on each pass and checks that the first one keeps its `lastIndex` through collection. The other alternates line and block comments. It must return `undefined` every time.

Pre-alpha 3 could retain a separate code record for every input. Now the engine checks the source in the caller's context and [returns simple completions directly](../engine/exec/runtime/eval_literal.mk). It still creates a fresh RegExp for each literal. Functions, declarations and expressions with side effects take the ordinary compilation path.

The default runs appear in the script table below. These additional runs use the interpreter and a policy that requests Helios O2 for eligible functions.

<Timings group="policy" />

With Helios O2 forced on the comment test, peak working set fell from 833.98 to 17.29 MiB. Under the default policy the same program went from 21.63 to 17.31 MiB. Use the default numbers when estimating the cost of a typical shell run.

## Running a file

Each script runs in a new process. Open a row for the exact source and sample range. Choose **Peak memory** to see the median peak working set in MiB, including the shell and libraries. A peak records the largest footprint at any time. It can't tell you how many bytes stayed live after the last request. The two releases must agree on every byte of output, including during warm-up.

<Timings group="history" />

Two scripts got faster while using more memory. Median peak working set rose from 19.18 to 21.40 MiB for [buffer moves](../tests/bench/buffer-move.js) and from 17.50 to 21.98 MiB for [path searches](../tests/bench/last-index-path.js).

## Reproduce the comparison

We used Windows 11 Pro build 26300, an AMD Ryzen 7 9800X3D and 64 GiB of installed memory on 13 December 2026. Both builds used the default ThinLTO setting and no profile. The [measurement guide](./measurement-guide.md) includes the build commands, ten-pair sampling rule and CPU checks. The [earlier pre-alpha 2 experiment](./prealpha-measurements.md) used a different compiler and a shared machine.
