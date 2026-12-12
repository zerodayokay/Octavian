# Conformance

Octavian targets modern ECMAScript (ES2025/ES2026) along with built-in TypeScript and JSX syntax support. Conformance is measured continuously against the official TC39 Test262 suite and Octavian's TypeScript/JSX conformance runner (`oct_tsconf`).

## 0.5.1 pre-alpha spot check

On Windows x86-64, the default configuration passed 6,814 variants, failed 48 and skipped 33 across 13 built-in directories at Test262 revision `2e58f87d8350ad51224617a041c6e041d52f8444`. The comparison build from [ed23d7b9](https://github.com/zerodayokay/Octavian/commit/ed23d7b9b3cfac79f2ffe4397cc121d5f94f8d72) passed 6,802 and failed 60 with the same skips. Twelve variants improved, none regressed, and neither run crashed or timed out.

The sample covers JSON, RegExp, ArrayBuffer, Map, Set, WeakMap, WeakSet, String `replaceAll` and `lastIndexOf`, and TypedArray `fill`, `set`, `copyWithin` and `slice`. Remaining failures include cross-realm behavior and BigInt serialization. Eighteen old failure expectations were removed after the corresponding cases passed in both default and interpreter-only runs. Six already passed on the comparison build.

## Previous full Test262 results

Measured on the full non-`intl402` Test262 suite (pinned commit `2e58f87d8350ad51224617a041c6e041d52f8444`):

| Metric | `default` (live Ray -> Glint -> Helios JIT) | `ray` (`--lockdown` interpreter only) |
|---|---:|---:|
| **Passed / Executed** | **89,554 / 92,399 (`96.92%`)** | **89,554 / 92,399 (`96.92%`)** |
| **Crashes** | **0** | **0** |
| **Timeouts** | **0** | **0** |
| **Interpreter vs JIT divergences** | **0 across all 98,069 entries** | **0 across all 98,069 entries** |

Both configurations produced the same verdicts in this run. Individual tests may finish before reaching a higher compilation tier. The shell regression suite also exercises forced optimization.

## Supported ECMAScript features

- **Core language & syntax:** Full strict and sloppy modes, `let`/`const`/TDZ, destructuring, rest/spread, default parameters, classes (static blocks, private fields/methods/accessors, `super`, `new.target`), modules (static/dynamic `import()`, `import.meta`, cyclic live bindings, JSON modules), generators, async functions, async generators, `for await...of`, `using` / `await using` (explicit resource management), and Annex B web-compatibility semantics.
- **Built-in objects:** `Object`, `Function`, `Array` (including `at`, `flat`, `flatMap`, `findLast`, `fromAsync`, change-by-copy methods), `String`, `Number`, `BigInt`, `Boolean`, `Symbol`, `Math`, `Date`, `RegExp` (Unicode properties, `v` flag, lookbehind, named capture groups, `d` indices), `JSON`, `Error` / `AggregateError` / `SuppressedError`, `Map`, `Set` (including set methods), `WeakMap`, `WeakSet`, `WeakRef`, `FinalizationRegistry`, `Promise`, `Proxy`, `Reflect`, `Iterator` and iterator helpers, `DisposableStack`, `AsyncDisposableStack`, `ArrayBuffer` (resizable), `SharedArrayBuffer` (growable), `DataView`, all `TypedArray` kinds (including `Float16Array`, `BigInt64Array`, `BigUint64Array`, Base64/Hex `Uint8Array` helpers), `Atomics` (including `wait`, `waitAsync`, `pause`), and `Temporal` (ISO-8601 calendar).

### Opt-in proposals

Enable individual TC39 proposals with `--proposals=<list>` (or all eight with `--config=flags-on`):

- `ShadowRealm`
- `decorators`
- `source-phase-imports`
- `source-phase-imports-module-source`
- `import-defer`
- `import-text`
- `nonextensible-applies-to-private`
- `await-dictionary`

Enable Stage 2 shared structs, `Atomics.Mutex`, and `Atomics.Condition` with `--experimental-structs`.

## TypeScript and JSX support

`Prism` (`engine/front/prism/ts`) parses and lowers TypeScript and JSX directly with zero external transpiler:

- Type annotations on variables, parameters, return values, class fields, and generic type arguments.
- `interface`, `type`, `declare`, `import type`, `export type`, `as`, `satisfies`, non-null assertions (`!`), parameter properties, `enum`, and namespaces.
- JSX and TSX elements, fragments, spread attributes, and configurable JSX factories.
- Exact line-table preservation so runtime stack traces and debugger breakpoints match the original `.ts` / `.tsx` lines without sourcemaps.

## WebAssembly Core 2.0 + SIMD128 support

Starting in `v0.4.0`, Octavian includes a built-in WebAssembly Core 2.0 + SIMD128 runtime written in pure safe Mk:

- **Core 2.0 + all 236 SIMD128 opcodes:** Complete binary decoder, Appendix A.3 polymorphic validator, tail calls (`return_call` / `return_call_indirect`), multi-value blocks/functions, reference types (`funcref`/`externref`), bulk memory/table operations, sign-extension, saturating float-to-int truncations, and all 236 fixed-width 128-bit SIMD instructions.
- **`WebAssembly.*` JavaScript API:** `validate`, `Module`, `Instance`, `Memory` (backed by 10 GiB guarded `WasmLinearRegion` with automatic `SharedArrayBuffer`/explicit-bounds fallback and detachment on `grow`), `Table`, `Global` (including `i64` BigInt), `compile`, `instantiate`, `compileStreaming`, `instantiateStreaming`, and `CompileError` / `LinkError` / `RuntimeError`.
- **3-tier equivalence:** **136 / 136 bit-exact matches (0 diffs)** against standalone V8 `d8 16.1.74` across Tier 0 (`--lockdown` `WasmInterp`), Tier 1 (`--tiers=ray,glint` `Glint-Wasm` Liftoff), and Tier 2 (default Liftoff -> `Helios-Wasm O2` + Helios JS O2 direct calls).
- **Post-2.0 proposals deferred beyond `v0.4.0`:** Multi-memory (`mem_idx > 0`), multi-table indirect dispatch (`table_idx > 0`), Wasm GC, Exception Handling, Wasm Threads/Atomics, and running the external official `WebAssembly/spec` `.wast` harness are tracked as future milestones.

## Scope boundaries

Octavian intentionally excludes two areas in the current release series:

1. **ECMA-402 (`intl402` / CLDR locale data):** Full CLDR-backed `Intl.*` locale formatting and non-ISO-8601 `Temporal` calendars are deferred until an external-data-free `Intl` module is available.
2. **Staging proposals:** Unfinished `staging/` Test262 suites outside the opt-in proposal list (and post-2.0 WebAssembly proposals listed above) are excluded from the release gate.

## Running conformance suites

```sh
# Build the shell and conformance runners
mk build -j 4 --release ./cmd/octavian
mk build -j 4 --release ./tools/test262
mk build -j 4 --release ./tools/tsconf

# Run TypeScript, JSX, and bytecode-verifier conformance
./oct_tsconf

# Run a targeted Test262 slice against a local tc39/test262 checkout
./oct_test262 --suite /path/to/test262/test --config default --worker-bin ./octavian --jobs 4

# Run a 10% deterministic sample
./oct_test262 --suite /path/to/test262/test --config default --sample --jobs 4
```
