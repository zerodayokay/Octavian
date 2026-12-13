# Language support

If a program uses `Intl.NumberFormat`, a Node.js built-in or a DOM object, it needs something the shell doesn't supply. A script using ES modules, typed arrays, promises or an ISO date can run without a host library. The [module guide](./modules.md) explains which files the shell can load.

## Test262 results

These are Windows x86-64 results for pre-alpha 4 on 13 December 2026. The runner used [Test262 revision 2e58f87d](https://github.com/tc39/test262/tree/2e58f87d8350ad51224617a041c6e041d52f8444) and [Octavian's L8 scope](../tests/test262/scope.txt). One file can produce several test cases, for instance in strict and non-strict mode. **Every failure counts**, including expected failures.

| Suite, default configuration | Passed | Failed | Skipped | Timeout | Crash |
| --- | ---: | ---: | ---: | ---: | ---: |
| Language | 43,766 | 2 | 566 | 0 | 0 |
| Built-ins | 46,999 | 21 | 223 | 0 | 0 |
| Annex B | 1,377 | 0 | 0 | 0 | 0 |
| Harness | 234 | 0 | 0 | 0 | 0 |
| Internationalization | 46 | 2,662 | 2,040 | 0 | 0 |
| Staging | 0 | 0 | 1,487 | 0 | 0 |
| **Total** | **92,422** | **2,685** | **4,316** | **0** | **0** |

**92,422 of 95,107 executed cases passed** (97.18%). The full run exits with a failure status. The runner skips staging, `intl402/Temporal`, proper tail calls, immutable buffers and tests that require disabled proposals. It counts a file skipped by path once, before generating strict and non-strict variants. This changes the skip count when you change scope.

### What fails

- Octavian has no `Intl` implementation. Calls such as `(12345).toLocaleString("en-US")` can produce `"12345"` where the test expects `"12,345"`. Temporal covers the ISO calendar. Don't depend on locale-specific dates, collation, currencies or other calendars.
- All [23 remaining failures](../tests/test262/expectations.txt) use the historical `Function.caller` extension. Ordinary functions inherit a throwing accessor. To inspect a call chain use an error stack or the [debugger](./debugging.md).

### Compare execution modes

We also ran the suite with `intl402/` excluded to compare with the previous release. Each row below includes **92,399 executed variants**. The runner records another 5,670 skips per row. It uses the same harness, scope and five workers for both releases.

| Build and policy | Passed | Failed | Timed out | Crashed |
| --- | ---: | ---: | ---: | ---: |
| Pre-alpha 3, default | 89,521 | 2,878 | 0 | 0 |
| Pre-alpha 3, Ray | 89,517 | 2,878 | 4 | 0 |
| Pre-alpha 4, default | 92,376 | 23 | 0 | 0 |
| Pre-alpha 4, Ray | 92,376 | 23 | 0 | 0 |
| Pre-alpha 4, forced Helios O2 | 92,376 | 23 | 0 | 0 |

The three pre-alpha 4 runs agreed on each of the 98,069 recorded outcomes. A forced policy asks the compiler to optimize eligible functions. A small test may still finish in the interpreter. See [execution tiers](./architecture.md).

Comparing the default runs case by case shows **2,855 failures that now pass**. No passing case moved to a failure or a skip. The Ray comparison also recovers four timeouts.

The 2,855 newly passing cases come from **1,623 files**. A single fix can affect many variants. For example, 500 cases live under `built-ins/Iterator`, including 84 for [`Iterator.zipKeyed`](https://github.com/tc39/test262/blob/2e58f87d8350ad51224617a041c6e041d52f8444/test/built-ins/Iterator/zipKeyed/basic-longest.js). Another 169 exercise direct `eval`, 172 cover Temporal and 41 [exercise modules](https://github.com/tc39/test262/blob/2e58f87d8350ad51224617a041c6e041d52f8444/test/language/module-code/ambiguous-export-bindings/error-import-named-as.js).

The [Test262 results archive](./results/test262.zip) contains the four distinct snapshots. The full run is `prealpha4-default.tsv`. The files ending in `-no-intl.tsv` use the reduced scope. The three policies produced byte-for-byte identical `prealpha4-no-intl.tsv` files, so the archive stores one copy. Each line records the path, mode and result separated by ` | `.

## Reproduce the run

[Build from source](./building.md), then run these commands at the repository root. On Windows, use the `.exe` paths. Keep the Test262 `harness/` directory beside `test/`.

```sh
git clone https://github.com/tc39/test262.git .tmp/test262
git -C .tmp/test262 checkout 2e58f87d8350ad51224617a041c6e041d52f8444
mk build -j 4 --release --bin octavian ./cmd/octavian
mk build -j 4 --release ./tools/test262
./oct_test262 --suite .tmp/test262/test --milestone L8 --config default \
  --scope tests/test262/scope.txt --worker ./octavian --jobs 5 \
  --snapshot-out .tmp/full.tsv --status-out .tmp/full.md
```

The Markdown report counts results by directory and gives each skip reason. Each row in the snapshot records a path, mode and result. The runner compares these results with the checked-in expectations. Keep the full report even if the command exits nonzero.

For the separate comparison, make a copy of the scope with only the `intl402/` path row changed. Use the same runner with each shell, including the [previous build](./measurement-guide.md).

```sh
sed 's@^path | intl402/ | L8 |@path | intl402/ | - |@' \
  tests/test262/scope.txt > .tmp/non-intl.txt
for mode in default ray helios-o2-forced
do
  ./oct_test262 --suite .tmp/test262/test --milestone L8 --config "$mode" \
    --scope .tmp/non-intl.txt --worker ./octavian --jobs 5 \
    --snapshot-out ".tmp/$mode.tsv" --status-out ".tmp/$mode.md"
done
cmp .tmp/default.tsv .tmp/ray.tsv
cmp .tmp/default.tsv .tmp/helios-o2-forced.tsv
```

To compare your run with the published results, extract the archive into a separate directory and compare the files directly.

```sh
unzip doc/results/test262.zip -d .tmp/published
cmp .tmp/published/prealpha4-default.tsv .tmp/full.tsv
cmp .tmp/published/prealpha4-no-intl.tsv .tmp/default.tsv
```

## TypeScript and JSX

Prism erases type annotations and lowers constructs that need runtime code, including enums and parameter properties. It accepts JSX and TSX. It doesn't check types or read `tsconfig.json`. Use a separate type checker if you want diagnostics. The [TypeScript examples](./modules.md) include a JSX factory.

```sh
mk build -j 4 ./tools/tsconf
./oct_tsconf
```

The pre-alpha 4 run passed 45 tests and verified 85 bytecode records. This is Octavian's own test collection.

## WebAssembly

The engine accepts Wasm binaries through the [WebAssembly JavaScript API](./wasm.md). It supports numeric types, reference types, bulk memory, multi-value returns and fixed-width SIMD. Keep to a single memory and table. Code that needs Wasm GC, exceptions or threads falls outside this release's coverage. The Test262 table above measures JavaScript and internationalization. It doesn't measure Wasm specification coverage.

## Proposals

Use the [list of experimental flags](./cli.md#experimental-syntax) to try proposals, including deferred imports and decorators. Run the same programs again when upgrading. Syntax and semantics can change.
