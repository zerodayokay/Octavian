# Octavian and V8

Running a file from the command line includes the cost of starting the shell. A host that keeps an engine alive can spread that cost across thousands of calls. We measured both.

We ran **Octavian 0.5.1-prealpha.4** and **V8 16.1.149** on 13 December 2026. V8 is the [standalone d8 shell](https://v8.dev/docs/d8) from the [Windows x64 Canary archive](https://storage.googleapis.com/chromium-v8/official/canary/v8-win64-rel-16.1.149.zip). Both shells ran with their default settings. The machine ran Windows 11 Pro, build 26300, on a Ryzen 7 9800X3D with 64 GiB of installed memory.

Using a 5% margin, **Octavian led on 40 programs, 4 were close and V8 led on 18**. Counting even the smallest differences, Octavian had the lower median time on 42 of 62 programs and the lower peak working set on 59. V8 finished every library load sooner.

| Workload | Octavian leads | Within 5% | V8 leads |
| --- | ---: | ---: | ---: |
| Fresh process, scripts | 36 | 2 | 10 |
| Fresh process, libraries | 0 | 0 | 5 |
| Warmed batches | 4 | 2 | 3 |
| **All programs** | 40 | 4 | 18 |

The tables use **medians of ten paired runs**. A row marked **Close** means the larger median is at most 5% above the smaller one. This flags small differences. It doesn't establish statistical significance. Each row has its own scale. Shorter bars mean less time or memory.

**Open a row** to see the source, sample ranges and how often each shell led. Select **View all 10 pairs** to inspect individual measurements, launch order and background CPU. **Peak memory** shows the process working set, including startup, the engine and any libraries it loaded.

## Inside the engine

Both shells run the [same loop](../tests/bench/warm/window.js). Each process starts with four warm-up batches, then records the mean time for the next five. The input changes on every iteration. The shells must return matching checksums for all nine batches. Time is in milliseconds **per batch**.

<Timings group="warm" />

The [Wasm call loop](../tests/bench/warm/wasm-call.js) took 36.00 ms in Octavian and 104.90 ms in V8. The loop over [object properties](../tests/bench/warm/property.js) took 22.80 ms in Octavian and 53.60 ms in V8. Function calls and Map updates landed within 5%. On the [Map loop](../tests/bench/warm/map.js), just 0.40 ms separates the medians.

Three warmed batches finish substantially sooner in V8. A [JSON round trip](../tests/bench/warm/json.js) took 143.50 ms in Octavian and 67.70 ms in V8. Matching [routes with regular expressions](../tests/bench/warm/regexp.js) took 194.90 ms in Octavian and 38.80 ms in V8. The largest gap was [Acorn](../tests/bench/warm/acorn.js). Parsing 4,096 short functions with the library already loaded took **194.50 ms in Octavian and 10.00 ms in V8**, a 19.45× difference. [Compare the two Octavian releases](./changes.md#keep-the-parser-loaded) on the same functions.

## A library and one job

A fresh process loads the library, does one piece of work and prints the result. That includes parsing the library itself. Compare Acorn here with the warmed Acorn row above. The first loads a parser and parses a module containing 128 exports. The second calls a loaded parser 4,096 times on short, changing functions.

<Timings group="libraries" />

- **Acorn 8.19.0** and **Esprima 4.0.1** parse generated source. The examples inspect the resulting syntax trees.
- **Babel 8.1.3** and **TypeScript 5.9.3** each compile a typed `subtotal` function. The program runs the emitted JavaScript and checks that three items at 425 cents cost 1,275 cents. The runner compares the emitted text as well as the total.
- **Prettier 3.10.1** loads the Babel and ESTree plugins, awaits the formatter and checks the complete formatted function.

These examples exercise the browser distributions of the libraries in a shell. For TypeScript this means transpiling one file. Loading a project and checking its types would be a different workload.

Running the [TypeScript example](../tests/bench/programs/library-typescript.js) took 426.13 ms in Octavian and 113.71 ms in V8. Its median peak was 240.65 MiB in Octavian and 60.25 MiB in V8. If your application starts by loading a compiler, the short arithmetic tests are a poor guide to its memory needs.

## Running a file

Each time spans process creation through exit. The filesystem cache is warm. The 48 programs include [short JavaScript loops](../tests/bench/l1) and [longer tasks](../tests/bench) such as sorting samples, decoding a payload and applying a batch of price changes.

<Timings group="process" />

### Read a few rows in context

- **Object allocation.** [One million objects](../tests/bench/l1/alloc-object.js) took 19.95 ms in Octavian and 33.24 ms in V8. The loop overwrites a global each time. The result depends on how the engine records changes to that global as well as on allocation itself.
- **JSON.** The [price update](../tests/bench/json/order-prices.js) parses 1,000 batches of 1,024 records. It took 133.79 ms in Octavian and 139.48 ms in V8. The [response writer](../tests/bench/json/order-response.js) serialized a changing object 500,000 times. It took 108.83 ms in Octavian and 68.79 ms in V8.
- **Errors.** [Catching 50,000 exceptions](../tests/bench/error-paths.js) and reading their messages took 33.09 ms in Octavian and 85.21 ms in V8. A logger that reads `error.stack` on every error also has to format the frames.

## Pending reads

A reader can wait for each record before asking for the next, or it can have several reads in flight. Does the choice change which engine finishes first?

The [original stream](../tests/bench/async-stream.js) keeps eight requests pending. It took 41.09 ms in Octavian and 29.66 ms in V8. Its last loop checks eight completion results, one for each slot in the queue.

For this experiment the [reader](../tests/bench/stream-window.js) asks for exactly 30,000 records and **one** completion at every queue depth. It checks the index of every record and the final sum, `449985000`. At the largest setting the reader calls `next()` 30,000 times before awaiting the first result.

<Timings group="windows" />

V8 finished sooner at 1, 8 and 64 pending reads. At 512, the first measured depth where Octavian led, the run took 43.19 ms in Octavian and 47.81 ms in V8. With all requests queued up front, it took **55.03 ms in Octavian and 472.19 ms in V8**. Octavian led all ten pairs at each of the four larger depths.

A deeper queue still costs Octavian time and memory. Increasing the window from eight to 30,000 raised the peak from 17.82 to 27.96 MiB. The [queue](./memory.md#what-survives-a-yield) holds each promise and argument until its turn. If your reader only needs a few outstanding requests, the eight-slot result is the one to use.

These seven rows use the [same ten-pair method](./measurement-guide.md#what-counts-as-a-sample) and have a [separate log](./results/windows.jsonl). The 62-program total counts the original stream once.

## Reproduce the measurements

[Download the raw samples](./results/v8.jsonl) or [follow the build and measurement commands](./measurement-guide.md). The first line records the executable hashes, versions, timing plan and CPU thresholds. Each following line contains one program's input hash, output and every observation.

To see which changes came from this release, [compare the two Octavian builds](./changes.md).
