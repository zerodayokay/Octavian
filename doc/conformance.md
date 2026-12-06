# Conformance

Octavian targets modern ECMAScript (ES2025/ES2026) along with built-in TypeScript and JSX syntax support. Conformance is measured continuously against the official TC39 Test262 suite and Octavian's TypeScript/JSX conformance runner (`oct_tsconf`).

## Test262 results

Measured on the full non-`intl402` Test262 suite (pinned commit `2e58f87d8350ad51224617a041c6e041d52f8444`):

| Metric | `default` (live Ray -> Glint -> Helios JIT) | `ray` (`--lockdown` interpreter only) |
|---|---:|---:|
| **Passed / Executed** | **89,554 / 92,399 (`96.92%`)** | **89,554 / 92,399 (`96.92%`)** |
| **Crashes** | **0** | **0** |
| **Timeouts** | **0** | **0** |
| **Interpreter vs JIT divergences** | **0 across all 98,069 entries** | **0 across all 98,069 entries** |

Both configurations produce bit-for-bit identical pass/fail verdicts across the entire suite, confirming semantic equivalence between `Ray`, `Glint`, and `Helios`.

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

## Scope boundaries in 1.0

Octavian 1.0 intentionally excludes three areas:

1. **ECMA-402 (`intl402` / CLDR locale data):** Full CLDR-backed `Intl.*` locale formatting and non-ISO-8601 `Temporal` calendars are deferred until an external-data-free `Intl` module is available.
2. **WebAssembly:** Octavian 1.0 does not bundle a WebAssembly compiler or runtime. (`ClusterPreset.BrowserSite` reserves optional Wasm guard ranges so browser hosts integrating an external Wasm engine can share the address-space layout.)
3. **Staging proposals:** Unfinished `staging/` Test262 suites outside the opt-in proposal list are excluded from the 1.0 gate.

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
