# Shared memory tests

Read [Realms, agents and clusters](../../doc/concurrency.md) for the execution model. The invariants here follow ECMA-262 §29.8.

Each file in this directory defines a multi-agent shared-memory litmus test expecting an `octavian:agents` namespace object bound as `la` (or imported from `"octavian:agents"`) and `SharedArrayBuffer` + `Atomics` enabled. Every test creates real concurrent agents via `la.spawn(...)`, shares a `SharedArrayBuffer` backed by Octavian's cluster `data.Stores`, and resolves a global `litmusDone` flag or throws on any memory-model / synchronization violation.

## Tests

| File | Pattern | Invariant Verified |
|---|---|---|
| `sb.js` | Store Buffering (`SB`) | Under `Atomics.store`/`Atomics.load` (`SeqCst`), `r0 === 0 && r1 === 0` is never observed across 64 rounds. |
| `mp.js` | Message Passing (`MP`) | Writing payload then `Atomics.store(flag, 1)` guarantees consumer spinning on `Atomics.load(flag) === 1` always reads the written payload. |
| `lb.js` | Load Buffering (`LB`) | No out-of-thin-air `r0 === 1 && r1 === 1` under `Atomics.load`/`Atomics.store`. |
| `coherence.js` | CoRR + RMW Linearizability | Concurrent `Atomics.add` + `Atomics.compareExchange` across two agents produces exact sum with zero lost updates. |
| `wait_notify.js` | `Atomics.wait`/`notify`/`pause` | `Int32Array` and `BigInt64Array` `"not-equal"`, `"timed-out"`, and cross-agent `"ok"` wakeups with zero lost wakes. |
| `wait_async.js` | `Atomics.waitAsync` | Sync `"not-equal"`/`"timed-out"`, async cross-agent `"ok"` notification, and async finite `"timed-out"`. |

## Running

```powershell
.\tools\mk.ps1 test -j 4 --backend=native --run "O08" ./engine/api
```
