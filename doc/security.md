# Security boundaries

Octavian is a pre-alpha engine. Use a separate, restricted process for code you don't trust. Give that process only the files, network access and credentials the application needs. Apply memory and CPU limits outside the engine and set a time limit in the host.

To report a problem privately, follow [the security policy](../SECURITY.md). Include the full `octavian --version` line, the platform, flags and a small reproducer. Remove customer data and credentials.

## Choose what a script can reach

A realm gives a program its own global object and built-ins. An agent owns a heap and a job queue. Two agents in the same process can still share native state or storage that the host makes available. [Realms, agents and clusters](./concurrency.md) shows what crosses the boundary.

- **Modules.** The command-line loader can read local files under the permissions of the shell process. For an embedded application, map approved module names to known sources. Make the same decision for `import()` and static imports.
- **Native calls.** Each function, object or buffer the host hands to a script can give it access to another system. Check arguments and lengths before using them. Keep backing storage alive through the final release callback.
- **Debugger.** A connected client can pause execution and evaluate code. Leave `--inspect` and `--inspect-brk` off outside a local debugging session. A loopback address still allows connections from other programs on the machine.
- **Stored code.** Load bytecode and snapshots from a source you control. A format check and a checksum can catch corruption. They cannot tell you who supplied the bytes. [Rebuild caches](./snapshots.md) after an upgrade.

## Limit a run

```sh
octavian --lockdown --timeout=100 -e 'for (;;) {}'
```

This requests interpreter execution without executable code allocation. The watchdog stops the loop and the shell exits with status `4`. The script still has access to everything the host exposed.

The watchdog checks progress at safe points. A blocked native callback needs its own limit. Allocation can also exhaust memory before the watchdog fires. A smaller `--nursery` changes how often young objects get collected. It doesn't cap total memory. In a host, distinguish [a deadline from a wait timeout](./host.md#stop-a-run).

## What the engine checks

Octavian represents heap references as offsets in reserved address ranges. Separate tables hold trusted data such as native addresses. The collector updates references when objects move. A C host keeps a value in a handle and reads it again inside the correct scope. See [handle lifetimes](./embedding-c.md) and [collection](./memory.md).

Generated code passes through a code allocator that separates writing from execution. The interpreter, compilers and collector algorithms use safe Mk. Low-level operations live in a [reviewed set of modules](../tools/perimeter/modules.txt). The [per-module ceilings](../tools/perimeter/counts.txt) cover virtual memory, executable code, stack and heap access, shared memory, fault handling, platform calls, the C boundary and test infrastructure.

## Check a source build

Run the following at the repository root after [setting up Mk](./building.md).

```sh
mk build -j 4 ./tools/perimeter
mk build -j 4 ./tools/lint
mk build -j 4 ./cmd/octavian
mk build -j 4 ./tools/fuzz
./oct_perimeter
./oct_lint
./oct_fuzzdrive check
./oct_fuzzdrive replay
```

The perimeter check counts `unsafe` blocks and checks where low-level code lives. The linter checks, among other things, that values survive a potential collection and that lock declarations have a [documented owner](./concurrency.md#lock-hierarchy). The replay command sends [saved inputs](../tools/fuzz/targets.txt) to the checking worker.

On Windows, `oct_cagetest --self-test` exercises the checking shell in child processes. Its separate negative control, `oct_cagetest --planted-fail`, must fail. A passing test suite covers those inputs and configurations only.
