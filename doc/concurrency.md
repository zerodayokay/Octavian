# Realms, agents and clusters

Choose a **realm** for another set of globals. Choose an **agent** for an independent execution stack and job queue. Put agents in the same **cluster** when they need to coordinate through shared memory.

<EngineFigure>
  <img src="./assets/agents.svg" width="840" height="648" alt="Two agents have separate stacks, job queues and private heaps. A message carries an order from A to B. Views in both agents can point at the same shared backing store.">
</EngineFigure>

## Where state lives

| Owner | State |
| --- | --- |
| Engine | Process-wide reservations, CPU features, cluster registry and watchdog |
| Cluster | Virtual address ranges for objects and data, trusted code table, shared stores and agent registry |
| Agent | VM stack, private heap, pending exception, inbox and microtask queue |
| Realm | Global environment, built-in constructors and prototypes |

A cluster can contain multiple agents. An agent can enter multiple realms. The host starts one live engine in a process with `octavian.Run`. A second realm has its own `Array` constructor, even when its objects live in the same heap. That's why an array created in one realm can fail `instanceof Array` in another. Use `Array.isArray` when the question is whether the value is an array.

## Send an order

For a message containing `{ qty: 3 }`, the sender serializes the value. The receiver reads the message and creates an object in its own heap. Editing the receiver's `qty` doesn't change the sender's object. An object reference or root handle from the sender has no meaning in the receiver's private heap.

The Mk host can use `Inside.StructuredSerialize` and `Inside.StructuredDeserialize`. The variants ending in `With` accept an explicit serialization context. Keep the record's arena alive through delivery. A record that retains shared backing stores must release those references when it is consumed or discarded. See [the serialization entry points](../engine/api/inside.mk).

A queue can fill, and a target can exit before delivery. Check the result of each post. The [agent session](../engine/api/spawn.mk) tracks queued bytes and exposes room notifications so a host can apply backpressure.

## Share a counter

With shared memory enabled, agents can have separate wrapper objects for the same bytes. Coordinate access to the bytes with `Atomics`.

<!-- example: counter.js -->
```js
const bytes = new SharedArrayBuffer(Int32Array.BYTES_PER_ELEMENT)
const first = new Int32Array(bytes)
const second = new Int32Array(bytes)

print(Atomics.add(first, 0, 3))
print(Atomics.load(second, 0))
```

`octavian counter.js` prints `0` and then `3`. `add` returns the old value. The second view reads the new one. This short example uses one agent to demonstrate the storage relationship. A concurrent test also needs a second agent and an explicit synchronization protocol.

The shell enables shared memory. An embedder opts in through `ClusterOptions.shared_memory`. A pending waiter or a message that holds the backing store can keep the bytes alive after one agent drops its wrapper.

## Start and stop an agent

A host using `Cluster.SpawnAgent` sets limits and blocking behavior with `AgentSpawnOptions`. The call returns a linear `Agent` handle. Use `Agent.Ref` to address it from other work. Wait for the result if you need it and consume the owning handle when finished. The distinction between waiting, requesting termination and releasing ownership is spelled out in [the agent handle API](../engine/api/agent_handle.mk).

The engine supplies execution and messaging primitives. A browser-style `Worker` constructor and the policy for loading worker scripts belong to the host. For hostile input, read [security boundaries](./security.md) before choosing an isolation model.

## Lock hierarchy

If you change where a lock is taken, start with the row for the lock you already hold. A nested acquisition must have a strictly higher rank. Release a leaf before taking any other lock. In particular, a waiter bucket protects the queue. Wake the task or resolve its promise **after** dropping the bucket.

The second column matches the `// lock` comments in the source. `oct_lint` checks those names. Reviewers still need to check acquisition order in the calling code.

| Rank | Lock | What it protects |
|---|---|---|
| 0 | Claim on a parked agent | Gives one helper exclusive access to scan a parked agent. |
| 1 | Cluster's code lock | Serializes code indices, tier changes and patching. Installation can reach the next three ranks. |
| 1.25 | Shared installer users | Counts live users of a cluster's installer. The first and last use can take the process code-space lock. |
| 1.5 | Code-map range lock | Publishes or rolls back the canonical table of code ranges. |
| 2 | Process code-space lock | Hands out executable chunks, opens write windows and publishes code maps. Only the code-map area leaf can nest here. |
| 3 | Index block committer | Protects work registered with `on_index_block`. |
| 4 | Transition-table stripe | Adds a shape transition. Growth can reach the trusted allocator and the retired table list. |
| 5 | `ConcurrentTable`'s writer stripe | Copies a growing table and retires its old storage. |
| 6 | ClusterBlockMeta growth lock | Commits descriptor and chunk tables. May enter the trusted allocator. |
| 6 | BlockSlab commit lock | Commits a registry block and sets its initial contents. |
| leaf | Waiter-table | Adds and removes waiting agents in a parking bucket. |
| leaf | Carrier table | Creates dedicated carriers once and publishes their `Io` values. |
| leaf | Trusted allocator's cluster lock | Allocates slabs and page runs by size class. |
| leaf | Shape-id allocator lock | Hands out IDs and commits shape segments. |
| leaf | Claim table's writer lock | Registers cage and stack ranges and publishes fault sinks. |
| leaf | Code-map area lock | Reserves and commits space for the process's code-map snapshots. |
| leaf | Field-feedback run allocator | Allocates the feedback slots for a new shape. |
| leaf | AgentTraceSink ring lock | Appends and reads trace entries. |
| leaf | AgentExitTable buffer lock | Reads and writes the bounded exit history. |
| leaf | SupervisorMailbox buffer lock | Protects the command ring and replies. |
| leaf | ClusterAuxHost pending-start lock | Hands cluster settings to an agent about to start. |
| leaf | PublicSyncCatalog buffer lock | Reads and updates the synchronization catalog. |
| leaf | ChunkWindowAllocator state lock | Assigns disjoint chunk windows and tracks returned windows. |
| leaf | PublicWorklist queue lock | Reads and writes precommitted marking work. |
| leaf | ShapeMarkState growth lock | Grows the shape mark bitmap. |
| leaf | PublicMixedMap bitmap lock | Updates mixed-block bits. |
| leaf | PublicGC coordinator state lock | Protects collection watermarks, sweep hooks and public heap statistics. |
| leaf | PublicBlockPool pool_table growth lock | Grows the block pool table. |
| leaf | PublicBlockPool recycled stack + accept_pop gate lock | Controls when a recycled block can be reused. |
| leaf | PublicRequestQueue state lock | Queues requests and drains them in batches. |
| leaf | AgentInbox room-waiter lock | Tracks senders waiting for space. Send notifications after releasing the lock. |
| leaf | The SampleTarget stack-bounds lock | Copies stack bounds before suspension. |
| leaf | The SamplerCollector ring lock | Appends and drains profiler samples. Never take it with a target thread suspended. |
| leaf | data.Stores backing-store lock | Protects data cage commits, slab allocation and backing store accounts. |
| leaf | MpscQueue ring lock | Protects ring growth, push and pop. |
| leaf | FsModuleHost path-table lock | Maps a normalized path to its module ID. |
| leaf | Test262AgentGroup state lock | Protects child IDs, reports and broadcast state in the harness. |

A JavaScript `Atomics.Mutex` has no internal rank. Its implementation briefly holds a parking bucket and lets go before the agent parks.
