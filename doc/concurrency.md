# Concurrency

Octavian supports multi-agent JavaScript execution on Mk's M:N work-stealing scheduler while preserving ECMA-262 agent isolation, sequential consistency for `SharedArrayBuffer` / `Atomics`, and deadlock-free internal synchronization.

## Execution hierarchy: Engine, Cluster, Agent, Realm

| Concept | Scope | Ownership |
|---|---|---|
| **Engine** | One live instance per OS process | Owns OS carrier pool (watchdog, GC marking helpers), VM reservation table, CPU feature set, and cluster registry. |
| **Cluster** | One agent cluster (analogous to an HTML agent cluster or worker group) | Owns one virtual cage (object cage + data cage), one trusted space, `CodeTable`, public-heap allocator, and cluster-wide `data.Stores` for `SharedArrayBuffer`. |
| **Agent** | One JS execution thread / event loop scheduled on Mk's M:N runtime | Owns a private nursery, private Immix old space, VM stack, microtask queue, inbox, and active execution stack. |
| **Realm** | One global environment (`globalThis` + built-in intrinsics) inside an agent | An agent has one primary realm and any number of secondary realms (same-agent iframes or `ShadowRealm`), each with its own intrinsics, shape subspace, and assumption table. |

All realms within one agent share its event loop, microtask queue, and private heap. Calling a function from another realm switches the active realm on frame entry and restores it on every return path. Breaking a speculative JIT assumption in one realm invalidates only that realm's dependent code without deoptimizing sibling realms or other agents.

## SharedArrayBuffer and Atomics

`SharedArrayBuffer` exposure is opt-in per cluster (`ClusterOptions.shared_memory = true`; enabled by default in the `octavian` CLI shell).

### Backing stores

A `SharedArrayBuffer`'s backing bytes live in a single data-cage block reserved to its maximum byte length (`maxByteLength` for growable buffers), committed up to its current length, and never moved or decommitted while referenced. Every holder increments the backing store's reference count:

- Each `SharedArrayBuffer` JS object in any agent.
- Each pending `Atomics.waitAsync` waiter entry.
- Each queued inbox message or serialized record referencing the block.
- Each in-flight transfer slot.

The data-cage range is released only when all holders drop their references.

### Tear-free memory model

ECMA-262 allows concurrent accesses of different element widths to overlap on the same `SharedArrayBuffer` bytes. In Octavian, all shared-memory accesses in the interpreter and builtins route through dedicated tear-free accessors in `oct_heap.shared_mem` (never plain raw reads or mixed-width `Atomic[T]` accesses), and `Glint` / `Helios` emit the matching x86-64 instructions:

| JavaScript operation | Ordering & tear guarantee | x86-64 codegen |
|---|---|---|
| `ta[i]` (integer typed arrays) | Unordered, tear-free | Aligned `mov` of element width |
| `ta[i]` (`Float16/32/64Array`, `BigInt64/BigUint64Array`) | Unordered, may tear (seq-cst BigInt is tear-free) | `mov` / `movss` / `movsd` |
| `Atomics.load` | Sequentially consistent | `mov` |
| `Atomics.store` | Sequentially consistent | `xchg` |
| `Atomics.add`, `sub`, `and`, `or`, `xor` | Sequentially consistent RMW | `lock xadd` / `lock` ALU / `lock cmpxchg` loop |
| `Atomics.exchange` / `compareExchange` | Sequentially consistent RMW | `xchg` / `lock cmpxchg` |

`Atomics.isLockFree(n)` returns `true` for 1, 2, 4, and 8 bytes on x86-64.

### `Atomics.wait` and `Atomics.waitAsync`

- `Atomics.wait` parks the calling agent in the cluster's waiter table when `[[CanBlock]]` is `true` (throwing `TypeError` on non-blocking agents), while remaining responsive to watchdog deadlines and termination interrupts.
- `Atomics.waitAsync` returns `{ async: false, value: "not-equal" | "timed-out" }` immediately when no wait is needed, or `{ async: true, value: Promise }` settled on the calling agent's microtask queue upon `Atomics.notify` or deadline expiration.

## Multi-agent concurrency (`octavian:agents`)

When `ClusterOptions.agents_module` is enabled, scripts can import the built-in synthetic `"octavian:agents"` module (intercepted by the engine before host module loaders):

```js
import { Agent, self, share, isShared, isolated, scope, hardwareConcurrency } from "octavian:agents";
```

| Export | Description |
|---|---|
| `Agent.spawn(sourceOrUrl, options)` | Spawns a child agent inside the same cluster on Mk's M:N scheduler. Returns an `Agent` handle with `.post(msg, transfer)`, `.call(fnOrName, ...args)`, `.terminate()`, and `.closed`. |
| `self` | Current agent handle inside a spawned agent, exposing `self.id`, `self.name`, `self.onmessage`, and `self.close()`. |
| `share(value)` | Publishes an immutable object graph or string into the cluster's public heap so sibling agents can reference it directly without copying bytes. |
| `isShared(value)` | Returns `true` if `value` resides in the cluster's public heap. |
| `isolated(fn)` | Validates and recompiles `fn` as a capture-free isolated function that can be passed to `agent.call` or `scope.run` across agents (cached by function body). |
| `scope(fn, options)` | Creates a structured concurrency worker pool (`s.run(isolatedFn, ...args)`), awaiting all spawned tasks before returning and terminating stragglers cleanly if the scope rejects. |
| `hardwareConcurrency()` | Returns the number of logical CPU cores available to the cluster. |

### Structured serialization

Messages sent via `agent.post` or `Inside.StructuredSerialize` use Octavian's structured-clone codec (`engine/exec/serialize`):

- Values already published via `share(...)` transfer across agents in the same cluster as lightweight `PublicRef` handles rather than copying strings or object graphs.
- `ArrayBuffer`s in a transfer list detach in the sender and move ownership to the receiver.
- `SharedArrayBuffer`s share the underlying data-cage block across agents within the same cluster when permitted by cross-origin isolation settings.

### Blocking host calls

Synchronous host functions that perform blocking OS work can be bound with `gen octavian.BindBlocking(Fn)`. Before invoking the worker on Mk's blocking thread pool (`std.runtime.Blocking`), Octavian transitions the calling agent into `Blocked` state so sibling agents continue running without stalling the carrier and concurrent public-heap GC proceeds without waiting on the blocked call.

## Experimental `shared struct`, `Atomics.Mutex`, and `Atomics.Condition`

Passing `--experimental-structs` (or setting `ClusterOptions.experimental_structs = true`) enables Stage 2 JavaScript shared structs and synchronization primitives:

- `shared struct` declarations create fixed-layout, non-extensible objects allocated in the cluster's public heap whose fields are readable and writable across agents in the same cluster.
- `Atomics.Mutex` provides mutual exclusion over shared state (`Atomics.Mutex.lock`, `lockIfAvailable`, `unlock`, and scoped unlock tokens). Contended wakeup fairness is selectable via `--mutex-policy=barging` (default barging with 1 ms fairness handoff bound) or `--mutex-policy=fifo` (strict FIFO handoff).
- `Atomics.Condition` provides condition variables paired with `Atomics.Mutex` (`Atomics.Condition.wait`, `waitFor`, `notify`).

## Lock Hierarchy

Every internal lock in Octavian has an explicit rank. A task may acquire a lock only after any lock of strictly lower rank that it currently holds, and must acquire no lock while holding a `leaf` lock. `oct_lint` enforces that every lock declaration in the engine and shell carries a `// lock <name>` annotation matching a row in this table.

Lock-free structures (agent inboxes, watchdog request queues, registry CAS words, lock-free readers of shape/atom/code tables and code maps, and inline-cache chains) are not locks and are not listed.

| Rank | Lock | Where | Taken under it |
|---|---|---|---|
| 0 | The claim on a parked agent (`claimed`, park lock) | The agent's registry slot | A helper's scan, or the pauses of the agent's cycle, which reach the trusted allocator and the cluster's tables: locks of rank 4 or 5, and leaves |
| 1 | A cluster's code lock | The cluster | The shared installer users lock, the code-map range lock, the process code-space lock, `on_index_block`'s committer and any lock it takes |
| 1.25 | The shared installer users lock (`LiveSharedCode.users`), an `atomic.Spin` taken under the cluster code lock during initialisation | `oct_jit.rt` | The process code-space lock when the first runtime creates the installer or the last releases it. The code-map range lock is never taken here. |
| 1.5 | The code-map range lock | `oct_jit.rt` (`CodeInstaller.map`) | The process code-space lock, while growing, merging, publishing or rolling back the canonical range table |
| 2 | The process code-space lock | `oct_platform.vm` (`CodeSpace.pool`, an `atomic.Spin`) | The code-map area lock (leaf); otherwise none: chunk handout, a batch's write window and the code map's publication are OS calls and stores |
| 3 | Any lock `on_index_block`'s committer takes | `octavian` | None |
| 4 | A shape's transition-table stripe, one of 256 `atomic.Spin` | `oct_object.shape` | A replaced table's copy, from the trusted allocator, and the cluster's retired list |
| 5 | A `ConcurrentTable`'s writer stripe, an `atomic.Spin` | `oct_heap.trusted` | A growing table's copy and the cluster's retired list |
| 6 | The ClusterBlockMeta growth lock, an `atomic.Spin` | `oct_heap.trusted` | The trusted allocator's cluster lock (`TrustedPool.AllocPages`), descriptor and chunk-side table commits (OS calls and stores) |
| 6 | The BlockSlab commit lock, an `atomic.Spin` | `oct_heap.trusted` | None: `vm.Reservation.Commit` OS page commit and initial write of a newly committed `RegistryBlock` only (`At` is lock-free via `Acquire`) |
| leaf | A waiter-table or parking-table bucket, an `atomic.Spin` | `oct_exec.agents` | None: nothing that may allocate in the object cage, collect, run script or park runs under it; `Wake` and promise resolution run after unlock, and `Condition.wait` releases its bucket before the mutex unlock takes one |
| leaf | The carrier table's `Mutex` | `oct_platform.vm` | Only Mk's `runtime.Dedicated`: the first engine makes the dedicated carriers and writes their `Io` values once, and later engines read them |
| leaf | The trusted allocator's cluster lock, striped by size class | `oct_heap.trusted` | A slab or a page run |
| leaf | The shape-id allocator lock, an `atomic.Spin`, taken under a transition stripe (rank 4) when a transition makes a child | `oct_heap.trusted` | None: an id from its owner's segments, and shape table growth and segment table commits (OS calls and stores) |
| leaf | The claim table's writer lock, an `atomic.Spin` | `oct_platform.fault` | A cage or VM-stack range's registration, a fault sink's opening and closing, and the table's publication |
| leaf | The code-map area lock, an `atomic.Spin` around the placement state of the process's snapshot ring (`SnapshotRing.area` of `CodeMap`), taken only under the process code-space lock (rank 2), or by `CodeSpace.Release` | `oct_platform.vm` | None: the ring's placement, the area's reservation and commits (OS calls), the snapshot's word stores and its release store |
| leaf | The field-feedback run allocator, an `atomic.Spin`, taken when a new shape makes a descriptor array (under a transition stripe, rank 4) | `oct_object.shape` | None: the feedback bytes' commits (OS calls and stores) |
| leaf | The AgentTraceSink ring lock, an `atomic.Spin` | `oct_exec.agents` | None: fixed-size trace ring copy/append only (copies to caller buffer after unlock) |
| leaf | The AgentExitTable buffer lock, an `atomic.Spin` | `octavian` | None: fixed-size 128-entry exit ring read/write only |
| leaf | The SupervisorMailbox buffer lock, an `atomic.Spin` | `octavian` | None: fixed-size 64-slot command ring and reply fields only |
| leaf | The ClusterAuxHost pending-start lock, an `atomic.Spin` | `octavian` | None: per-cluster `ClusterInitCfg` handoff flag only |
| leaf | The PublicSyncCatalog buffer lock, an `atomic.Spin` | `octavian` | None: fixed-size 64-entry snapshot array read/update only |
| leaf | The ChunkWindowAllocator state lock, an `atomic.Spin` | `octavian` | None: disjoint 4 MiB chunk window index and 64-slot recycle array only |
| leaf | The PublicWorklist queue lock, an `atomic.Spin` | `oct_heap.trusted` | None: bounded pre-committed `TrustedTable[u32]` `Get`/`Set` only |
| leaf | The ShapeMarkState growth lock, an `atomic.Spin` | `oct_heap.halo` | None: `TrustedTable[u32].GrowZeroed` on shape mark bitmap only |
| leaf | The PublicMixedMap bitmap lock, an `atomic.Spin` | `oct_heap.halo` | None: `TrustedTable` lookup/grow and 64-word per-block bitmap words only |
| leaf | The PublicGC coordinator state lock, an `atomic.Spin` | `oct_heap.halo` | None: `PublicStats`, trigger watermarks, shape-sweep hook struct, and dynamic orphan-large length only |
| leaf | The PublicBlockPool pool_table growth lock, an `atomic.Spin` | `oct_heap.halo` | None: `TrustedTable[u32].GrowZeroed` on `pool_table` only |
| leaf | The PublicBlockPool recycled stack + accept_pop gate lock, an `atomic.Spin` | `oct_heap.halo` | None: `recycled_table`/`recycled_bits` push/pop/drain and quiescent line-mark snapshot only |
| leaf | The PublicRequestQueue state lock, an `atomic.Spin` | `oct_heap.halo` | None: `TrustedTable[u64]` `req_id` FIFO enqueue and batch drain only |
| leaf | The AgentInbox room-waiter lock, an `atomic.Spin` | `oct_exec.agents` | None: fixed 64-entry `RoomWaiterBuf` register/drain only (`RoomAvailable` pushes happen after unlock) |
| leaf | The SampleTarget stack-bounds lock, an `atomic.Spin` | `octavian.profiler` | None: `TaskStackBounds` copy only (never acquired while any target thread is suspended) |
| leaf | The SamplerCollector ring lock, an `atomic.Spin` | `octavian.profiler` | None: fixed 128-entry `SampleRingState` push/drain only (never acquired while any target thread is suspended) |
| leaf | The data.Stores backing-store lock, an `atomic.Spin` | `oct_heap.data` | None: `BackingStoreTable`, `SharedRunAlloc`, `SharedSlabs`, `SharedAccounts`, and data-cage commit/decommit only |
| leaf | The MpscQueue ring lock, an `atomic.Spin` | `oct_platform.mpsc` | None: `MpscRing` buffer push/pop (and process-heap grow on push) only |
| leaf | The FsModuleHost path-table lock, an `atomic.Spin` | `octavian` | None: normalized path-table lookup/append/clear on process-heap lists only |
| leaf | The Test262AgentGroup state lock, an `atomic.Spin` | `octavian` | None: child agent id list, report queue, and broadcast descriptor fields on process-heap lists only |

`Atomics.Mutex` is a script-level lock and carries no internal rank: its lock and unlock paths take only a parking-table bucket, and an agent parks only after releasing that bucket.
