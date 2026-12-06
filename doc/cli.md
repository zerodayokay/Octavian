# Command-line interface

The `octavian` binary (`cmd/octavian`) runs JavaScript, TypeScript, JSX, and ES modules from the command line, serves Chrome DevTools Protocol debugging sessions, and exposes diagnostic and hardening controls.

## Basic usage

```sh
octavian [options] [file [args...]]
octavian [options] -e <code> [-- [args...]]
```

Source kind is inferred automatically from the file extension:

| Extension | Mode |
|---|---|
| `.js` | Classic JavaScript script (or ES module with `--module`). |
| `.mjs` | ES module (JavaScript). |
| `.ts` | TypeScript script (or ES module with `--module`). |
| `.mts` | ES module (TypeScript). |
| `.jsx`, `.tsx` | JSX / TSX source. |

Scripts have access to `print(...args)` (writes space-separated strings followed by a newline to stdout) and `scriptArgs` (an array of arguments passed after the script path or after `--`).

```sh
octavian -e 'print(1 + 2)'
octavian app.ts input.json --verbose
octavian --module entry.mts
octavian -e 'print(scriptArgs.join(","))' -- alpha beta
```

## Options

### General

| Flag | Description |
|---|---|
| `--version` | Print the Octavian version and Mk compiler build stamp, then exit. |
| `-h`, `--help` | Print usage summary and exit. |
| `-e <code>`, `--eval <code>`, `--eval=<code>` | Evaluate inline source text instead of reading a file. |
| `--module` | Parse and evaluate the entry file or `-e` input as an ES module. |
| `--` | End flag parsing; treat the next argument as the script path (or forward remaining arguments to `scriptArgs` when used with `-e`). |

### Execution tiers and configurations

| Flag | Description |
|---|---|
| `--config=<name>` | Select a preset configuration: `default`, `ray`, `lockdown`, `flags-on`, `glint-first`, `helios-o1-forced`, or `helios-o2-forced`. |
| `--tiers=<list>` | Comma-separated list of active tiers from `ray`, `glint`, `helios-o1`, `helios-o2` (for example `--tiers=ray,glint`). |
| `--lockdown` | Run permanently in `Ray`-only interpreter mode with zero executable JIT code memory allocated. |
| `--spectre-index-mask` | Mask array element and typed-array indexes after JIT bounds checks against speculative bounds-check bypass. |

### Language proposals and concurrency

| Flag | Description |
|---|---|
| `--proposals=<list>` | Enable comma-separated opt-in TC39 proposals: `ShadowRealm`, `decorators`, `source-phase-imports`, `source-phase-imports-module-source`, `import-defer`, `import-text`, `nonextensible-applies-to-private`, `await-dictionary`. (`--config=flags-on` enables all eight.) |
| `--experimental-structs` | Enable Stage 2 `shared struct`, `Atomics.Mutex`, and `Atomics.Condition`. |
| `--mutex-policy=barging\|fifo` | Select `Atomics.Mutex` contended wakeup scheduling (`barging` default with 1 ms fairness handoff, or strict `fifo`). |

### Limits, determinism, and heap tuning

| Flag | Description |
|---|---|
| `--timeout=<ms>` | Enforce a watchdog-driven hard execution timeout in milliseconds (exits with status `4` on expiration). |
| `--deadline=<ms>` | Enforce a hard execution deadline in milliseconds (when both `--timeout` and `--deadline` are set, the tighter positive limit applies). |
| `--seed=<n>` | Fix the cluster hash secret and deterministic random seed (`u64`). |
| `--nursery=<blocks>` | Fix the agent nursery size in 32 KiB blocks (`8` to `512`, i.e., `256 KiB` to `16 MiB`). Defaults to adaptive sizing. |

### Diagnostics and crash recording

| Flag | Description |
|---|---|
| `--dump=bytecode` | Disassemble and print compiled `Lumen` bytecode for each function before running. |
| `--dump=tier-stats` | Print live tiering statistics to stderr on exit (`glint_fns`, `glint_entries`, `helios_fns`, `helios_entries`, `osr_entries`, `deopts`, `ic_stubs`, `rx_compiled`, `rx_jit_runs`, `budget_ticks`). |
| `--crash-record=<file>` | Map a binary crash-record file to capture diagnostic headers on abnormal termination. |
| `--test262` | Run the persistent Test262 worker protocol on stdin/stdout (used by `oct_test262`). |

## Chrome DevTools Protocol (`--inspect`)

Octavian includes a built-in HTTP discovery and WebSocket Chrome DevTools Protocol (CDP) server supporting the `Runtime`, `Debugger`, `Profiler`, and `HeapProfiler` domains:

```sh
# Listen on 127.0.0.1:9229 and wait for a DevTools client
octavian --inspect app.js

# Pause before executing the first statement
octavian --inspect-brk app.js

# Custom host/port (use port 0 for an ephemeral OS-assigned port)
octavian --inspect-brk=127.0.0.1:9330 app.js
```

On startup, `octavian` prints:

```text
Debugger listening on ws://127.0.0.1:9229/octavian-1
```

Standard Chrome DevTools discovery endpoints are served over HTTP on the same port:

- `GET /json/version` — protocol version metadata.
- `GET /json` and `GET /json/list` — active debug target JSON with `webSocketDebuggerUrl`.
- `ws://<host>:<port>/octavian-1` — CDP WebSocket session.

Attach Chrome (`chrome://inspect`) or any CDP-compatible editor debugger. Setting a breakpoint automatically invalidates any compiled `Glint` or `Helios` code for that function back to `Ray` so stepping and local inspection stay exact.

> **Security note:** `--inspect` binds to `127.0.0.1` by default. Never bind it to a public network interface, as a connected CDP client can evaluate arbitrary JavaScript in the target process.

## Exit status codes

| Code | Meaning |
|---:|---|
| `0` | Program completed normally (including microtask checkpoint). |
| `1` | Uncaught JavaScript exception, module resolution error, internal refusal, or out of memory. |
| `2` | Invalid CLI flag, unsupported configuration, or unreadable input file. |
| `3` | Parse or syntax error in the main script. |
| `4` | Execution terminated by `--timeout` or `--deadline`. |
| `70` | Heap or invariant check failure (reported by `octavian_check`). |

## `oct_mkimage` snapshots

`oct_mkimage` (`tools/mkimage`) builds, verifies, and benchmarks binary `"OCTI"` cold-start realm snapshots:

```sh
mk build -j 4 --release ./tools/mkimage

# Capture a deterministic boot snapshot of the default realm
./oct_mkimage build snapshot.octi

# Verify magic, format version, ABI/feature fingerprint, and BLAKE3 checksum
./oct_mkimage verify snapshot.octi

# Benchmark fresh Cluster.Enter vs EnterFromSnapshot vs EnterFromPreparedSnapshot
./oct_mkimage bench snapshot.octi 50
```

See [doc/embedding-mk.md](embedding-mk.md#octi-snapshots) and [doc/embedding-c.md](embedding-c.md#api-surface-overview) for loading snapshots in embedded hosts.
