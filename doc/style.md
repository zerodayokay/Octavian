# Code style

An allocation can move an object. A getter can run JavaScript. A helper can finish a marking packet while the agent enters its final pause. Use comments and tests to tell the next reader which assumptions still hold at those points.

## Keep each file focused

Write the engine and shell in Mk. Keep each `.mk` file at or below 1,000 lines. Split by responsibility. A bytecode verifier and a bytecode printer can share definitions without sharing a source file.

Follow [Mk's style guide](https://github.com/zerodayokay/Mk-Lang/blob/main/doc/style.md). Format the files you touched and check the full trees before merging.

```sh
mk fmt ./engine/exec
mk fmt --check engine
mk fmt --check cmd
mk fmt --check tools
```

Use `mk fix --canonical` to apply Mk's canonical forms. Review the diff. Prefer `if` and `match` value arms, `for x in iter`, `e else { default }`, linear `FreeEach` and `Replace`, and `{e}` when formatting errors.

## Explain the invariant

Start each Mk file with a three-part header. This example describes the queue that holds jobs until a host checkpoint.

```mk
// Why: A job can outlive the stack frame that enqueued it.
// What: The pending job queue and its root visitor.
// How: The collector visits pending entries and the consumer clears each slot.
```

Document exported functions, types and constants with `///`. Say who owns a returned value, how long it remains valid, which paths allocate and what an error means. Put the history of a change in the commit message. Keep issue numbers, plans and review notes out of source comments.

When implementing a specification algorithm, name the abstract operation or section and the relevant steps. Mark an intentional divergence with `// OCT:` and a reason. Name each test after the behavior it checks. Put native tests in `tests_*.mk`.

## Root before calling out

A local `word.Value` can hold a reference to a moving heap cell. Treat every allocation, conversion, getter, proxy trap and call into JavaScript as a potential collection point.

1. Reserve VM stack slots with `runtime.ReserveTop` or `runtime.ReserveTopWith`. Use initialized slots for values that must stay alive during reservation.
2. Pair the reservation with `defer runtime.Release(env, t)`.
3. Reload from the live slot with `t.Load(&*env.vs, slot)` after any operation that might collect.
4. Obtain a fresh byte view after a call that can move a string or detach or resize a buffer. A slice borrowed from the old storage can be stale.

See [how collection works](./memory.md) for an example with two references to the same object. Hosts use [handles](./embedding-mk.md) for the same reason.

## Keep dependencies one-way

The [workspace manifest](../pkg.mk) declares the permitted dependencies. Import lower layers only. Lower layers reach compilers through hooks. Keep OS calls in `engine/platform` and pass state such as `&Arena`, `mut runtime.Env`, `&Cluster` and `Io` explicitly. Don't add mutable global state. The [Io allowlist](../tools/lint/io-allowed.txt) records the narrow exceptions below the API.

The core parser, interpreter, object model, collector algorithms, compilers and Mk API use safe Mk. Confine `unsafe`, `extern` and `asm` to the [perimeter](../tools/perimeter/modules.txt). Keep every unsafe expression small and give it a reason string naming the invariant and where the code establishes it. Use a safe library operation whenever possible. Raising a [ceiling](../tools/perimeter/counts.txt) or adding a module requires explicit review and justification.

## Make sharing explicit

Each lock declaration has a `// lock <name>` comment and a matching entry in the [lock hierarchy](./concurrency.md#lock-hierarchy). For an atomic access, explain the memory order and the operation it pairs with. For relaxed access, explain why no additional ordering is needed.

Use `oct_heap.shared_mem` for shared buffer bytes. Mixing ordinary reads with atomic writes, or combining overlapping atomics of different widths, can make a test pass on one architecture and fail on another.

## Handle bad input

Source text, Wasm, JSON, regular expressions, cache bytes, snapshots, inspector messages and C API arguments can all be malformed. Return a status, an explicit Mk error or a JavaScript exception. Check length arithmetic, recursion and allocation failures.

Reserve `Panic` and `.Must()` for internal invariants. State why untrusted input cannot violate the invariant. A test that only checks valid input leaves that claim untested.

## Regenerate derived files

| File | Owner |
| --- | --- |
| [C header](../engine/capi/octavian.h) | `oct_header generate`, followed by `oct_header check` |
| [Helios matchers](../engine/jit/helios/matcher.mk) | `oct_helios_rules --root .`, followed by `oct_helios_rules --check` |
| [Compiler stamp](../cmd/octavian/version/version.mk) | `oct_ci stamp` after a change to `MK_VERSION` |
| Package manifests | [Workspace layout](../tools/workspace/layout.py) |

Ray's dispatch code is generated at compile time. Change the Spectrum definitions or generator and rebuild. Run the [verification commands](./building.md#before-merging) before submitting.
