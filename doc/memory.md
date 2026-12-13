# How collection works

A collector can move an object while a program runs. The program must still see one object through every reference to it. The practical consequence for an embedder is simple. Keep a root for a value you need across a call that may allocate, then read the value back through the root.

## Two references to one order

Suppose a long-lived shopping cart points to a new order. A function on the VM stack also holds the order. Meanwhile a second, discarded order has no references left.

<!-- example: cart.js -->
```js
const cart = {}

function addOrder(cents) {
  const order = { cents }
  cart.latest = order
  for (let i = 0; i < 20000; i++) {
    cart.scratch = { cents: i }
  }
  print(order === cart.latest, cart.latest.cents)
}

addOrder(425)
```

Run `octavian --nursery=8 cart.js`. You should see `true 425`. The small nursery encourages collections. The example checks the identity that must survive them. It can't tell you the address or age of a particular object.

<EngineFigure>
  <img src="./assets/nursery.svg" width="840" height="604" alt="Both a stack slot and an older object follow A to its new location. Only one copy survives. B has no incoming reference and is reclaimed. A pinned block stays in place.">
</EngineFigure>

## Finding the order

Most small objects start in an agent's **nursery**. When the agent reaches a safe point for a collection, Halo walks the roots. These include VM frames, pending exceptions and live host handles.

The stack reference is easy to find. The cart is harder. If it has already moved to old space, walking every old object to find its new children would make each small collection expensive. Instead, a **write barrier** records the relevant old-to-young store when the program assigns `cart.latest`. The collector checks these remembered locations alongside the roots.

## Copy once, update twice

1. The first reference to the order leads the collector to a live young object. Halo copies it and puts a forwarding location in the old header.
2. The second reference reaches the same header. It follows the forwarding location, so the two new references still agree.
3. Halo scans the copied objects for more references. It rebuilds the remembered set for slots that still point into the nursery.
4. The discarded order receives no copy. Its old storage is available for reuse when the collector releases the block.

An ordinary survivor gets an age bit. An aged survivor can move into old space on its next collection. Some objects must stay at their current address. In that case Halo promotes the block in place. This is why a small number of pinned objects can keep more than their own size in memory.

## Roots and addresses

A host root keeps a value **reachable**. The collector can update the root when it moves the value. Pinning a block **in place** is a separate operation inside the allocator.

Use the handle and lifetime rules for your host language, [Mk](./embedding-mk.md) or [C](./embedding-c.md). Release roots when you finish with them. A rooted closure can also keep an entire captured object graph alive.

## What survives a yield

Suppose an async generator yields an order and pauses. Its caller can request the next ten orders before the first promise settles. The collector now needs to find two different sets of values.

- The [saved frame](../engine/exec/runtime/generator_frame.mk) holds the arguments and registers the generator will need when it resumes. The compiler records which registers are live at each suspension point.
- The [request queue](../engine/exec/runtime/async_queue.mk) holds the arguments and promises for pending calls to `next()`, `throw()` and `return()`. A request can outlive the body of the generator.

The collector follows a separate reference to each list. When the body finishes, the engine can release its frame even if a caller still holds the generator. A small queue can stay attached for reuse. After a burst grows the queue past four slots, draining the last request drops that larger allocation.

The [queue lifetime test](../tests/smoke/queue_lifetime.js) forces a collection while the generator is suspended and again after it finishes. The [stream measurements](./benchmarks.md#pending-reads) show the cost of keeping more requests in flight.

## When memory stays high

A program can finish a large batch and keep a large process working set. Check three different things before calling it a leak.

- **Live values.** Retained globals, queued promise reactions and outstanding handles keep their targets reachable.
- **Space for reuse.** The collector can reclaim cells while the process keeps some committed pages for subsequent allocations.
- **Storage outside the object heap.** Source text, verified code, generated machine code and buffer backing stores have their own owners. A cluster can outlive one of its agents.

Old space has a separate marking and sweeping cycle. A full collection finishes outstanding work and can evacuate sparsely used blocks. A second agent's private objects are outside this agent's nursery walk. See [agent boundaries](./concurrency.md).

The implementation starts in [the nursery collector](../engine/heap/halo/collect.mk). Follow the [copy loop](../engine/heap/halo/copier.mk) for forwarding and the [full collection path](../engine/heap/halo/full.mk) for memory pressure. The [release measurements](./changes.md) distinguish peak working set from retained memory.
