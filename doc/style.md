# Code style

This page defines how Mk code in Octavian is written and reviewed. It builds on [Mk's own style rules](https://github.com/zerodayokay/Mk-Lang/blob/main/doc/style.md) with rules specific to an embedded, garbage-collected JavaScript engine.

There are two kinds of rule: **mechanical** rules checked automatically by tools, and **judged** rules upheld by authors and reviewers.

```sh
mk fix --canonical       # rewrite to canonical Mk forms
mk fmt                   # format all files
mk fmt --check engine    # check formatting without modifying files
./oct_perimeter          # enforce unsafe perimeter and block ceilings
./oct_lint               # enforce layering, GC root safety, lock table, and Io rules
```

## 1. File headers and comments

Every source file starts with a header of three labelled parts:

```go
// Why: <the problem this file solves in one or two concise lines>
// What: <the types, functions, and tables this file provides, by name>
// How: <the implementation approach and any subtle invariants>
```

Comment rules:

- **Explain the code as it is.** Comments state invariants, algorithms, complexity bounds, or reasons the code itself cannot express.
- **No history or tracking chatter.** Never cite issue numbers, tickets, plans, code reviews, or change history in source comments. Version control holds history.
- **Cite specifications precisely.** ECMAScript algorithms cite the ECMA-262 section or abstract operation name and step numbers. Any intentional divergence from the specification is marked `// OCT: <reason>`.
- **Document exported APIs.** Exported types, constants, and functions carry `///` doc comments stating behavior, error conditions, and allocation/lifetime rules concisely.

## 2. Mechanical rules

| Rule | Enforced by | What it requires |
|---|---|---|
| Formatting | `mk fmt --check` | Four-space indentation, canonical spacing, braces on opening line. |
| Canonical forms | `mk fix --canonical` | Value arms (`if`/`match`), `for x in iter`, `e else { default }`, linear `FreeEach`/`Replace`, `{e}` error formatting. |
| Unsafe perimeter | `oct_perimeter` | `unsafe`, `extern`, and `asm` appear only in `tools/perimeter/modules.txt` and never exceed `tools/perimeter/counts.txt`. |
| Downward layering | `pkg.mk` + `oct_lint` | A workspace member imports only lower layers; modules within a member obey the layer DAG with zero upward imports. |
| GC root safety | `oct_lint` | Never hold an unrooted `word.Value` or heap cell index across a call that may allocate or collect; root values in `runtime.Temps` (`ReserveTop`/`ReserveTopWith`) and reload after any potentially collecting call. |
| Lock hierarchy | `oct_lint` | Every lock field or variable (`atomic.Spin`, `Mutex`, `RwLock`) carries `// lock <name>` matching a row of [doc/concurrency.md](concurrency.md#lock-hierarchy). |
| `Io` isolation | `oct_lint` | `Io` appears only in `engine/api` and above (outside `tools/lint/io-allowed.txt`). |
| Shared memory | `oct_lint` | All `SharedArrayBuffer` byte reads/writes route through `oct_heap.shared_mem`, never plain raw loads or mixed-width `Atomic[T]`. |

## 3. Judged rules

### Zero `unsafe` in engine core

Write parser, bytecode, interpreter, object model, built-in, GC algorithm, compiler, and public API code in safe Mk. Inside the 14 perimeter modules:

- Keep each `unsafe` block to the smallest possible expression or statement.
- Write a reason string naming the exact safety invariant and where it is established:

```go
unsafe "idx is bounds-checked against self.len and base is 8-byte aligned by Cage.Reserve" {
    ...
}
```

### Panic-free input handling

No JavaScript, TypeScript, JSX, RegExp, JSON, bytecode, snapshot, wire payload, CDP message, or C ABI call may trigger a panic.

- Return explicit Mk errors or throw JavaScript exception values (`runtime.ThrowIn` / `word.Exc`) on malformed input, overflow, recursion depth exhaustion, or out-of-memory conditions.
- Use `Panic(...)` or `.Must()` only on unreachable internal invariants off any untrusted input path, with a comment explaining why the invariant cannot fail.

### Explicit context and zero hidden globals

- Pass state (`&Arena`, `mut runtime.Env`, `&Cluster`, `Io`) explicitly as arguments. Do not introduce unapproved module-level mutable state.
- Direct OS calls belong exclusively in `engine/platform`.

### Moving-GC root discipline

`Halo` is a moving collector: any allocation or JavaScript call can evacuate nursery or old-space cells and invalidate raw cell indices.

- Reserve temporary VM-stack slots with `runtime.ReserveTop` / `runtime.ReserveTopWith` and `defer runtime.Release(env, t)`.
- Always reload rooted values with `t.Load(&*env.vs, slot)` after any call that may allocate, invoke a getter/proxy, or trigger GC.
- Never cache a raw `[]u8` slice over a JS string or `ArrayBuffer` across a call that may collect or run script.

### File size and modularity

- Keep each `.mk` source file focused on one concept and at most **1,000 lines**.
- When a file grows to hold two distinct concerns, split it along clean module boundaries instead of letting god-files accumulate.
- Keep tests (`tests_*.mk`) idiomatic and name every `test "..."` block after the exact behavior or invariant it checks.
