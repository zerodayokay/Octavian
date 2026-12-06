# Security

## Reporting a vulnerability

Report a vulnerability privately through GitHub's private vulnerability reporting: open the repository's **Security** tab and choose **Report a vulnerability** ([direct link](https://github.com/zerodayokay/Octavian/security/advisories/new)). Do not open a public issue for it.

Include:

- The output of `octavian --version` (or the commit hash if built from source).
- The operating system and CPU architecture.
- The flags used (for example default multi-tier JIT, `--lockdown`, `--module`, or `--inspect`).
- A minimal JavaScript, TypeScript, snapshot, CDP, or C ABI reproducer, and what an attacker gains.

Coordination and patch verification happen inside the private advisory thread.

There is no bug bounty.

## Scope

In scope:

- **Virtual cage and memory isolation:** Any escape from the pointer-compressed object cage or data cage, out-of-bounds read or write, or corruption of trusted out-of-cage metadata (`engine/heap`, `engine/platform`).
- **JIT compilers and W^X code space:** Miscompilations in `Glint`, `Helios`, or the RegExp JIT leading to type confusion, bounds-check bypass, arbitrary memory access, or W^X violations (`engine/jit`, `engine/platform/vm`).
- **Garbage collector soundness:** Use-after-free, stale forwarding pointers, missing write barriers, or concurrent public-heap races in `Halo` (`engine/heap/halo`, `engine/heap/barrier`).
- **Untrusted input parsers and decoders:** Panics, crashes, unbounded recursion, or memory corruption triggered by JavaScript, TypeScript, JSX, RegExp, JSON, structured-clone wire payloads, or `"OCTI"` snapshot images (`engine/front`, `engine/exec`, `engine/heap/image`).
- **C11 ABI safety:** Undefined behavior, buffer overflows, handle use-after-free, or ABI mismatches reachable through `engine/capi/octavian.h` (`engine/capi`).
- **Chrome DevTools Protocol inspector:** Panics, memory safety bugs, or protocol parsing flaws in `engine/inspector` or `--inspect` / `--inspect-brk`.
- **Unsafe perimeter violations:** Unsound invariants or safety breaks inside any module listed in `tools/perimeter/modules.txt`.

Out of scope:

- Bugs in the Mk compiler, LLVM, `clang`, `lld`, or the host operating system. Report those to their respective upstream projects.
- Denials of service from unbounded script CPU or memory consumption when the host has not configured `--timeout` / `--deadline`, memory limits, or `regex_step_limit`.
- Host-provided native functions or C callbacks that violate their own preconditions (for example dereferencing invalid host pointers or passing corrupt pointers to `oct_arraybuffer_new_external`).
- Exposing `--inspect` on a non-loopback network interface (`0.0.0.0` or a public IP): the DevTools inspector grants full script evaluation and debugging access by design and binds to `127.0.0.1` by default.
- Benchmark harnesses and test-only checking shells (`octavian_check`, `octavian_fuzz`, `tests/bench/`).
