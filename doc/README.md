# Octavian documentation

[The README](../README.md) introduces Octavian and shows how to build it from source. Start with the architecture or CLI guide, then read the embedding guide for your host language.

## Using Octavian

- [CLI](cli.md): running JavaScript, TypeScript, JSX, and ES modules with `octavian`, DevTools debugging (`--inspect` / `--inspect-brk`), tier diagnostics, and `"OCTI"` snapshot images (`oct_mkimage`).
- [Embedding in Mk](embedding-mk.md): native Mk API (`octavian`), clusters, `gen octavian.Bind`, `gen octavian.Class`, zero-copy buffers, promises, modules, debugging, profiling, and snapshots.
- [Embedding in C](embedding-c.md): the 159-export C11 ABI (`engine/capi/octavian.h`), shared and static linking, host functions, native classes, browser hooks, and inspector sessions.

## Engine internals

- [Architecture](architecture.md): three-tier execution (`Ray`, `Glint`, `Helios`), single-source `Spectrum` semantics, Z3-proved rewrite rules, `Halo` GC, virtual cages, `"OCTI"` snapshots, and workspace layering.
- [Concurrency](concurrency.md): clusters, multi-agent scheduling, realms, `SharedArrayBuffer` and `Atomics`, `octavian:agents`, experimental `shared struct` / `Atomics.Mutex` / `Atomics.Condition`, and the [Lock Hierarchy](concurrency.md#lock-hierarchy).
- [Security](security.md): minimal audited `unsafe` perimeter, W^X code space, virtual cage guard pages and canaries, `oct_cagetest`, fuzzing, and panic-free input handling.

## Quality & measurement

- [Conformance](conformance.md): ECMAScript, TypeScript, and JSX coverage, Test262 results, and 1.0 scope boundaries.
- [Benchmarks](benchmarks.md): measurement methodology, ThinLTO + PGO builds, `"OCTI"` cold-start latency, and peer benchmarks against V8 and QuickJS-ng.

## Contributing

- [Code style](style.md): `Why:` / `What:` / `How:` file headers, comment rules, zero-`unsafe` core, panic-freedom, spec citations, and file modularity.
- [Contributing](../CONTRIBUTING.md): repository layout, building, verification gates, and submission rules.
- [Security policy](../SECURITY.md): reporting vulnerabilities and security scope.
- [Changelog](../CHANGELOG.md): user-facing release notes.
