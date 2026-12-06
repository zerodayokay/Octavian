# Security architecture

Octavian treats untrusted JavaScript, TypeScript, regular expressions, JSON, serialized payloads, binary snapshots, and DevTools messages as hostile input. Defense in depth rests on five mechanisms: a minimal audited `unsafe` perimeter, W^X JIT code space, pointer-compressed virtual cage isolation, automated cage corruption testing, and panic-free input handling verified by continuous fuzzing.

For vulnerability disclosure and scope, see [SECURITY.md](../SECURITY.md).

## Zero-`unsafe` core and audited perimeter

The entire engine core — `oct_base`, `oct_object`, `oct_front` (Prism parser, TypeScript stripper, Lumen bytecode compiler and verifier), `oct_exec` (Ray interpreter, inline caches, built-ins, RegExp, structured serialization, agents), `oct_jit` compilers (`Glint`, `Helios`, RegExp JIT), `octavian` (public Mk API), and `oct_inspector` (CDP server) — contains **zero `unsafe` blocks**.

All `unsafe`, `extern`, and `asm` code is strictly confined to 14 perimeter modules declared in `tools/perimeter/modules.txt`, with per-module block ceilings enforced by `oct_perimeter` against `tools/perimeter/counts.txt`:

| Perimeter module | `unsafe` blocks | Responsibility |
|---|---:|---|
| `oct_platform.windows` | 14 | Win32 virtual memory, fault filter, thread sampling, and OS primitives |
| `oct_platform.linux` | 8 | Linux `mmap`/`mprotect`, signal handling, and OS primitives |
| `oct_platform.cpu` | 2 | CPU feature identification (`CPUID`) |
| `oct_platform.vm` | 13 | Virtual memory reservations, W^X `CodeSpace`, and code-map snapshots |
| `oct_platform.fault` | 5 | Process-wide crash-record mapping and cage fault claim table |
| `oct_platform.mpsc` | 3 | Lock-free MPSC ring backing allocation |
| `oct_heap.cage` | 6 | Pointer-compressed object-cage and data-cage raw memory windows |
| `oct_heap.trusted` | 14 | Out-of-cage trusted tables, `BlockTable` accessors, and `AgentBlock` |
| `oct_heap.stack` | 6 | Guarded `VmStack` reservation and register-window access |
| `oct_heap.shared_mem` | 1 | Tear-free `SharedArrayBuffer` atomic and unordered memory accessors |
| `oct_jit.rt` | 5 | JIT code installation, W^X entry trampolines, and ETW registration |
| `oct_capi.capi` | 12 | C11 ABI pointer boundary (`engine/capi/octavian.h`) |
| `oct_shell.hook` | 0 | Panic-hook registration slot |
| `oct_tool_abitest.cdrive` | 1 | C11 ABI test driver harness |
| **Total** | **90** | **14 perimeter modules** |

Every `unsafe` block states the exact invariant it relies on and where that invariant is established. `oct_perimeter` fails CI if `unsafe` appears outside `tools/perimeter/modules.txt` or if any module exceeds its ceiling.

## W^X JIT code space and lockdown mode

- **Strict W^X:** Executable JIT memory in `oct_platform.vm.CodeSpace` is never simultaneously writable and executable. Code chunks transition through controlled write windows protected by the process code-space lock before becoming `RX` for execution.
- **No executable heap memory:** Object-cage, data-cage, VM-stack, and trusted-space pages only ever use `None`, `Read`, or `ReadWrite` protections — never executable.
- **Immutable `--lockdown` mode:** Passing `--lockdown` (or `ClusterOptions.lockdown = true`, or OS policy enforcement) permanently disables `Glint`, `Helios`, and the RegExp JIT for that cluster. Zero executable code regions are reserved, and the public-to-private heap visibility backstop is forced on.
- **Spectre-v1 index masking:** `--spectre-index-mask` (`ClusterOptions.spectre_index_mask = true`) masks array and typed-array indexes after JIT bounds checks to mitigate speculative bounds-check bypass.
- **Per-cluster JIT entropy:** Prepared code tables bind cryptographic random entropy (`std.crypto.RandomNative`) per cluster when JIT execution is active.

## Virtual cage isolation

Each cluster runs inside an isolated virtual address space (`engine/heap/cage`):

- **Unmapped guard regions:**
  - Object cage (65 GiB): `4 MiB` unmapped null guard at offset `0`, `32 GiB` usable object heap, and a `33 GiB` unmapped high guard region.
  - Data cage: `64 GiB` usable + `64 KiB` tail guard (`Compact`), or `1 TiB` usable + `64 KiB` tail guard (`BrowserSite`).
- **Out-of-cage trusted metadata (`TrustedSpace`):** Shape tables, `BlockTable` descriptors, `CodeTable`, `HooksBlock`, atom/symbol tables, and GC mark bitmaps live outside the object and data cages so a corrupted heap word cannot directly overwrite engine metadata or function pointers.
- **Private cage capabilities:** Cage base addresses and bounds are private fields on the linear `Cage` struct; safe code outside `oct_heap.cage` cannot forge raw pointers or out-of-cage addresses.
- **Fault claim filter (`oct_platform.fault`):** Every cage and VM-stack virtual range is registered in the process fault filter. An invalid access hitting a null region, guard region, or unmapped cage range is caught cleanly and terminates with a structured diagnostic rather than silent corruption.

## Automated cage corruption testing (`oct_cagetest`)

`oct_cagetest` (`tools/cagetest`) injects controlled in-cage corruptions inside isolated child processes across engine configurations (`default`, `ray`, `lockdown`, `glint-first`, `helios-o1-forced`, `helios-o2-forced`) and verifies that no corruption can escape the cage or cause arbitrary out-of-cage reads or writes:

| Corruption class | Target corrupted inside the cage | Defense verified |
|---|---|---|
| **Reference words** | Compressed references in object slots and elements | 32-bit object-cage index masking and guard containment |
| **Shape IDs** | Shape IDs in object headers | Out-of-cage trusted shape table masking and checksum verification |
| **Element bounds** | Element lengths, capacities, and start offsets | Wrapping 32-bit offset containment within the cage |
| **Data-cage offsets** | Typed-array byte offsets and backing-store indexes | Power-of-two data-cage mask (`2^36 - 1` or `2^40 - 1`) and guard pages |
| **External handles** | External-table indexes and host-pointer tags | Type-checked lookup with safe null fallback |
| **Cached array lengths** | Cached typed-array lengths in heap cells | Clamping against trusted backing-store lengths |
| **Code-table indexes** | Function and code-table indexes | Masked power-of-two `CodeTable` bounds and verified entry dispatch |

Running `./oct_cagetest --self-test --planted-fail` also runs a negative self-test with an intentionally planted escape to prove the harness detects real failures rather than passing vacuously.

## Panic-free input handling and fuzzing

No untrusted input — JavaScript, TypeScript, JSX, RegExp, JSON, bytecode, `"OCTI"` snapshot, structured-clone wire bytes, CDP JSON-RPC frame, or C ABI call — may trigger a panic. Language errors produce JavaScript exception values or explicit error statuses; resource exhaustion produces `OutOfMemory` or `RangeError`.

### 25 active fuzz targets and persistent REPRL

Octavian maintains **25 active fuzz targets** registered in `tools/fuzz/targets.txt`, each paired with a seed corpus and stack-usage audit (`tools/fuzz/stack-audit.txt`):

- **Values, strings, and core data:** `boxing`, `coll`, `charCodeAt`, `numconv`, `unicode_case`, `uri_base64`.
- **Front end and bytecode:** `prism_lex`, `ts_tokens`, `lumen_image`, `lumen_decode`, `ray_bytecode`.
- **Runtime, built-ins, and GC:** `sweeper`, `ic`, `json`, `dateparse`, `temporal`, `atomics`, `share`, `deserialize`.
- **JIT compilers:** `exitdesc`, `fold`, `rules`.
- **Snapshots, DevTools, and fuzzing wire:** `heap_image`, `cdp`, `reprl_wire`.

Run the fuzzing harness via `oct_fuzzdrive`:

```sh
mk build -j 4 ./cmd/octavian
mk build -j 4 ./tools/fuzz

# List all registered targets
./oct_fuzzdrive list

# Validate registry, stack audits, and seed corpora
./oct_fuzzdrive check

# Replay every committed seed across all 25 active targets in octavian_fuzz children
./oct_fuzzdrive replay

# Guided coverage-feedback fuzzing via persistent octavian_fuzz REPRL worker
./oct_fuzzdrive run --target json --exe ./octavian_fuzz --execs 100000
```

`octavian_fuzz` supports a persistent POSIX REPRL protocol (`cmd/octavian/reprl`) for integration with coverage-guided fuzzers such as Fuzzilli.
