// Why: Verifies `Queue[T]` FIFO ordering, `CloseEach` cleanup, contention across tasks and foreign OS threads, and wrapped ring-buffer growth.
// What: Five `test` blocks covering basic push/pop, `CloseEach`, 16-producer/1M-message stress with a foreign OS thread, concurrent `Pop` safety, and wrapped growth with linear items.
// How: Combines Mk task scopes and `native.WithForeignThread` to stress ring resizing and atomic wakeups under contention.

import native
import std.atomic
import std.runtime

const A26Producers: int = 16
const A26TaskProducers: int = 15
const A26PerProducer: int = 62_500
const A26TotalMessages: int = 1_000_000

test "mpsc FIFO Push Pop Empty and Close" (sys: &System) {
    Assert(Layer() == 2)

    var q := Queue[u64].New(sys.heap) else {
        Assert(false)
        return
    }

    is_empty := match q.Pop() {
        .Empty { true }
        _ { false }
    }
    Assert(is_empty)

    q.Push(10) else {
        q.CloseEach(fn(x: u64) { _ = x })
        Assert(false)
        return
    }
    q.Push(20) else {
        q.CloseEach(fn(x: u64) { _ = x })
        Assert(false)
        return
    }
    q.Push(30) else {
        q.CloseEach(fn(x: u64) { _ = x })
        Assert(false)
        return
    }

    v1 := match q.Pop() {
        .Item(val) { val }
        _ { 0 }
    }
    v2 := match q.Pop() {
        .Item(val) { val }
        _ { 0 }
    }
    v3 := match q.Pop() {
        .Item(val) { val }
        _ { 0 }
    }
    Assert(v1 == 10 && v2 == 20 && v3 == 30)

    is_empty_after := match q.Pop() {
        .Empty { true }
        _ { false }
    }
    Assert(is_empty_after)

    // Push again after draining to verify stub re-enqueue cycle works repeatedly.
    q.Push(99) else {
        q.Close()
        Assert(false)
        return
    }
    v4 := match q.Pop() {
        .Item(val) { val }
        _ { 0 }
    }
    Assert(v4 == 99)

    q.Close()
}

test "mpsc CloseEach drains unconsumed items without leaking" (sys: &System) {
    var q := Queue[u64].New(sys.heap) else {
        Assert(false)
        return
    }
    q.Push(100) else {
        q.CloseEach(fn(x: u64) { _ = x })
        Assert(false)
        return
    }
    q.Push(200) else {
        q.CloseEach(fn(x: u64) { _ = x })
        Assert(false)
        return
    }
    q.Push(300) else {
        q.CloseEach(fn(x: u64) { _ = x })
        Assert(false)
        return
    }
    // Pop one item, leave two for CloseEach.
    v1 := match q.Pop() {
        .Item(val) { val }
        _ { 0 }
    }
    Assert(v1 == 100)

    q.CloseEach(fn(x: u64) {
        Assert(x == 200 || x == 300)
    })
}

struct A26Shared {
    q: &Queue[u64]
    waker: runtime.Waker
    received: atomic.Atomic[u64]
    order_ok: atomic.Atomic[u32]
}

A26RunProducer(shared: &A26Shared, pid: int) {
    base := Trunc[u64](pid) << 32
    var i := 0
    for i < A26PerProducer {
        msg := base | Trunc[u64](i)
        shared.q.Push(msg) else {
            shared.order_ok.Store(0, atomic.Release)
            return
        }
        shared.waker.Wake()
        i += 1
    }
}

A26TaskProducer(shared: &A26Shared, pid: int) {
    A26RunProducer(shared, pid)
}

A26ForeignProducer(shared: &A26Shared) {
    A26RunProducer(shared, A26TaskProducers)
}

A26LocalBody(shared: &A26Shared, io: Io) {
    scope sc := io.Scope() {
        sc.go A26Consumer(io, shared)
        var pid := 0
        for pid < A26TaskProducers {
            p := pid
            sc.go A26TaskProducer(shared, p)
            pid += 1
        }
    }
}

A26Consumer(io: Io, shared: &A26Shared) {
    var next_seq: [16]u32 = [0; 16]
    var count := 0
    for count < A26TotalMessages {
        res := shared.q.Pop()
        match res {
            .Item(val) {
                pid := Trunc[int](val >> 32)
                seq := Trunc[u32](val & 0xFFFF_FFFF)
                if pid < 0 || pid >= A26Producers || next_seq[pid] != seq {
                    // release; pairs with acquire load after scope exits
                    shared.order_ok.Store(0, atomic.Release)
                } else {
                    next_seq[pid] = seq +% 1
                }
                count += 1
            }
            .InProgress {
                io.Yield() else {}
            }
            .Empty {
                shared.waker.Wait(io) else {
                    break
                }
            }
        }
    }
    // release; pairs with acquire load after scope exits
    shared.received.Store(Trunc[u64](count), atomic.Release)
}

test "mpsc A26 stress: 16 producers (15 tasks + 1 foreign OS thread), 1_000_000 messages, Waker park" (sys: &System) {
    var q := Queue[u64].New(sys.heap) else {
        Assert(false)
        return
    }
    shared := A26Shared(
        q: &q,
        waker: runtime.Waker.New(),
        received: atomic.Atomic[u64].New(0),
        order_ok: atomic.Atomic[u32].New(1),
    )

    Assert(native.WithForeignThread(&shared, sys.io, A26ForeignProducer, A26LocalBody))
    // acquire; pairs with release stores in A26Consumer/A26RunProducer
    Assert(shared.received.Load(atomic.Acquire) == Trunc[u64](A26TotalMessages))
    Assert(shared.order_ok.Load(atomic.Acquire) == 1)

    empty_at_end := match q.Pop() {
        .Empty { true }
        _ { false }
    }
    Assert(empty_at_end)
    q.Close()
}

struct ConcurrentPopShared {
    q: &Queue[u64]
    popped_count: atomic.Atomic[u64]
    popped_sum: atomic.Atomic[u64]
    done_prod: atomic.Atomic[u32]
}

ConcurrentPopProducer(sh: &ConcurrentPopShared, count: u64) {
    var i: u64 = 1
    for i <= count {
        sh.q.Push(i) else {
            return
        }
        i += 1
    }
    // release; pairs with acquire load in ConcurrentPopWorker
    sh.done_prod.Store(1, atomic.Release)
}

ConcurrentPopWorker(io: Io, sh: &ConcurrentPopShared) {
    for {
        res := sh.q.Pop()
        match res {
            .Item(val) {
                // acq_rel; accumulates exact popped count across contending workers
                _ = sh.popped_count.FetchAdd(1, atomic.AcqRel)
                // acq_rel; accumulates exact popped sum across contending workers
                _ = sh.popped_sum.FetchAdd(val, atomic.AcqRel)
            }
            .InProgress {
                io.Yield() else {}
            }
            .Empty {
                // acquire; pairs with release store in ConcurrentPopProducer
                if sh.done_prod.Load(atomic.Acquire) != 0 {
                    // Re-check once after seeing done_prod == 1 to drain any last item.
                    r2 := sh.q.Pop()
                    match r2 {
                        .Item(val) {
                            // acq_rel; accumulates exact popped count across contending workers
                            _ = sh.popped_count.FetchAdd(1, atomic.AcqRel)
                            // acq_rel; accumulates exact popped sum across contending workers
                            _ = sh.popped_sum.FetchAdd(val, atomic.AcqRel)
                        }
                        .InProgress {
                            io.Yield() else {}
                        }
                        .Empty {
                            return
                        }
                    }
                } else {
                    io.Yield() else {}
                }
            }
        }
    }
}

test "mpsc concurrent Pop calls from safe tasks never race or double-pop" (sys: &System) {
    var q := Queue[u64].New(sys.heap) else {
        Assert(false)
        return
    }
    sh := ConcurrentPopShared(
        q: &q,
        popped_count: atomic.Atomic[u64].New(0),
        popped_sum: atomic.Atomic[u64].New(0),
        done_prod: atomic.Atomic[u32].New(0),
    )
    n: u64 = 20_000
    scope sc := sys.io.Scope() {
        sc.go ConcurrentPopProducer(&sh, n)
        sc.go ConcurrentPopWorker(sys.io, &sh)
        sc.go ConcurrentPopWorker(sys.io, &sh)
    }
    Assert(sh.popped_count.Load(atomic.Acquire) == n)
    Assert(sh.popped_sum.Load(atomic.Acquire) == (n * (n + 1)) / 2)
    q.Close()
}

linear struct LinearItem {
    id: u64
    freed: &atomic.Atomic[u64]
}

LinearItem.Free(self) {
    LinearItem(id: _, freed) := self
    _ = freed.FetchAdd(1, atomic.AcqRel)
}

test "mpsc wrapped ring growth and linear CloseEach preserve exact FIFO order and release all items" (sys: &System) {
    var q := Queue[u64].New(sys.heap).Must()
    // Advance head past 0 so growth exercises wrapped two-segment copy repeatedly.
    for round in 0..32 {
        base := Cast[u64](round) * 100
        for i in 0..7 {
            q.Push(base + Cast[u64](i)).Must()
        }
        for _ in 0..5 {
            got := match q.Pop() {
                .Item(val) { val }
                _ { u64(0xFFFF_FFFF) }
            }
            _ = got
        }
    }
    // Drain remaining 32 * 2 = 64 items and verify strict monotonicity within the wrapped buffer.
    var prev: u64 = 0
    var rem := 0
    for {
        match q.Pop() {
            .Item(val) {
                Assert(rem == 0 || val > prev)
                prev = val
                rem += 1
            }
            .Empty { break }
            .InProgress {}
        }
    }
    Assert(rem == 64)
    q.Close()

    // Linear item test: push 10 items (triggering multiple grows), pop 3, drain 7 via CloseEach.
    var freed := atomic.Atomic[u64].New(0)
    var lq := Queue[LinearItem].New(sys.heap).Must()
    for i in 0..10 {
        lq.Push(LinearItem(id: Cast[u64](i), freed: &freed)).Must()
    }
    for i in 0..3 {
        match lq.Pop() {
            .Item(val) {
                Assert(val.id == Cast[u64](i))
                val.Free()
            }
            _ { Assert(false) }
        }
    }
    lq.CloseEach(fn(it: LinearItem) { it.Free() })
    Assert(freed.Load(atomic.Acquire) == 10)
}
