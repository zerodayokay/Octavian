// Why: A long-running async iterator may always have several requests pending.
// What: [B-5] checks compaction before drain, full drain and rollback on error.
// How: Track the physical array length as each popped value is checked in FIFO order.

import oct_heap.word
import oct_object.closure
import oct_object.string

AsyncGenQueueCompactionAndRollback(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    t := ReserveTop(env, 12) else {
        ck.That(false)
        return
    }
    defer Release(env, t)

    // Allocate an AsyncGenerator cell with an empty queue `[qarr, 0]`.
    g := AllocGeneratorObj(env, GenKindAsyncGen, word.Undefined)
    ck.That(word.IsObject(g))
    t.Store(mut *env.vs, 0, g)

    qarr := NewArrayIn(env)
    ck.That(word.IsObject(qarr))
    t.Store(mut *env.vs, 1, qarr)
    var hq := HeapOf(mut *env.s)
    var qpair: [2]word.Value = [t.Load(&*env.vs, 1), word.BoxInt32(0)]
    qcl := closure.NewCaptureList(mut hq, &qpair) else {
        ck.That(false)
        return
    }
    t.Store(mut *env.vs, 2, word.EncodeObjectUnchecked(qcl))
    ck.That(GenSlotSetFrom(env, &t, 0, GenSlotAsyncQueue, 2))

    // Maintain a nonempty queue over multiple compactions. A fresh object
    // in the capability forces a reference-bearing store and write barriers.
    env.s.nursery.Attach(env.s.c, mut *env.s.agent_cx)
    for turn in 0..QueueTestTurns {
        t.Store(mut *env.vs, 3, word.BoxInt32(Trunc[i32](turn)))
        item := NewArrayIn(env)
        ck.That(word.IsObject(item))
        t.Store(mut *env.vs, 4, item)
        ck.That(SetItemIn(env, &t, 4, 0, t.Load(&*env.vs, 3)))
        ck.That(AsyncGenEnqueue(env, &t, 0, 0, 3, 4) == word.Undefined)
        if turn < QueueTestBacklog {
            continue
        }
        t.Store(mut *env.vs, 4, word.Undefined)
        if (turn - QueueTestBacklog) % JobPrefixThreshold == 0 {
            env.s.agent_cx.collect_due = 1
            Safepoint(env)
        }
        ck.That(AsyncGenPeekOrPopInto(env, word.RefIndex(t.Load(&*env.vs, 0)), true, &t, 7))
        expected := word.BoxInt32(Trunc[i32](turn - QueueTestBacklog))
        ck.That(t.Load(&*env.vs, 7 +% u64(AsyncReqOffVal)) == expected)
        ck.That(ItemIn(env, &t, 7 +% u64(AsyncReqOffPromise), 0) == expected)
        ck.That(ArrayLenIn(env, word.RefIndex(t.Load(&*env.vs, 1))) <= u32(QueueTestMaxSlots) * AsyncReqStride)
    }
    for _ in 0..QueueTestBacklog {
        ck.That(AsyncGenPeekOrPopInto(env, word.RefIndex(t.Load(&*env.vs, 0)), true, &t, 7))
    }
    ck.That(ArrayLenIn(env, word.RefIndex(t.Load(&*env.vs, 1))) == 0)

    // 1. Drain 100 sequential single-item requests and verify compaction resets `qarr.length == 0` and `head == 0` every time!
    var i: i32 = 0
    for i < 100 {
        t.Store(mut *env.vs, 3, word.BoxInt32(i))
        t.Store(mut *env.vs, 4, word.BoxInt32(1000 + i))
        t.Store(mut *env.vs, 5, word.BoxInt32(2000 + i))
        t.Store(mut *env.vs, 6, word.BoxInt32(3000 + i))
        ck.That(AsyncGenEnqueue(env, &t, 0, 0, 3, 4) == word.Undefined)
        ck.That(ArrayLenIn(env, word.RefIndex(t.Load(&*env.vs, 1))) == AsyncReqStride)
        ck.That(AsyncGenPeekOrPopInto(env, word.RefIndex(t.Load(&*env.vs, 0)), true, &t, 7))
        ck.That(word.UnboxInt32(t.Load(&*env.vs, 7 +% u64(AsyncReqOffVal))) == i)
        ck.That(ArrayLenIn(env, word.RefIndex(t.Load(&*env.vs, 1))) == 0)
        head_after := word.UnboxInt32(CaptureListAtIn(&*env, word.RefIndex(t.Load(&*env.vs, 2)), 2, 1))
        ck.That(head_after == 0)
        i += 1
    }

    // 2. Enqueue 2 requests back-to-back (10 slots), pop 1st (head=5, len=10), pop 2nd (compacted: head=0, len=0).
    t.Store(mut *env.vs, 3, word.BoxInt32(11))
    t.Store(mut *env.vs, 4, word.BoxInt32(12))
    t.Store(mut *env.vs, 5, word.BoxInt32(13))
    t.Store(mut *env.vs, 6, word.BoxInt32(14))
    ck.That(AsyncGenEnqueue(env, &t, 0, 0, 3, 4) == word.Undefined)
    t.Store(mut *env.vs, 3, word.BoxInt32(21))
    ck.That(AsyncGenEnqueue(env, &t, 0, 0, 3, 4) == word.Undefined)
    ck.That(ArrayLenIn(env, word.RefIndex(t.Load(&*env.vs, 1))) == 2 * AsyncReqStride)

    ck.That(AsyncGenPeekOrPopInto(env, word.RefIndex(t.Load(&*env.vs, 0)), true, &t, 7))
    ck.That(word.UnboxInt32(t.Load(&*env.vs, 7 +% u64(AsyncReqOffVal))) == 11)
    ck.That(word.UnboxInt32(CaptureListAtIn(&*env, word.RefIndex(t.Load(&*env.vs, 2)), 2, 1)) == Cast[i32](AsyncReqStride))
    ck.That(ArrayLenIn(env, word.RefIndex(t.Load(&*env.vs, 1))) == 2 * AsyncReqStride)

    ck.That(AsyncGenPeekOrPopInto(env, word.RefIndex(t.Load(&*env.vs, 0)), true, &t, 7))
    ck.That(word.UnboxInt32(t.Load(&*env.vs, 7 +% u64(AsyncReqOffVal))) == 21)
    ck.That(word.UnboxInt32(CaptureListAtIn(&*env, word.RefIndex(t.Load(&*env.vs, 2)), 2, 1)) == 0)
    ck.That(ArrayLenIn(env, word.RefIndex(t.Load(&*env.vs, 1))) == 0)

    // 3. Partial write + rollback restores `qarr.length` cleanly to `base_len` (preserving `len % 5 == 0`).
    t.Store(mut *env.vs, 3, word.BoxInt32(77))
    ck.That(AsyncGenEnqueue(env, &t, 0, 0, 3, 4) == word.Undefined)
    ck.That(ArrayLenIn(env, word.RefIndex(t.Load(&*env.vs, 1))) == AsyncReqStride)

    rb_t := ReserveTopWith(env, &[t.Load(&*env.vs, 1), BoxU64Num(u64(AsyncReqStride))]) else {
        ck.That(false)
        return
    }
    defer Release(env, rb_t)
    ck.That(AsyncGenAppendI32(env, &rb_t, 0) == word.Undefined)
    ck.That(AsyncGenAppendI32(env, &rb_t, 99) == word.Undefined)
    ck.That(ArrayLenIn(env, word.RefIndex(rb_t.Load(&*env.vs, 0))) == AsyncReqStride +% 2)
    AsyncGenRollbackQueue(env, &rb_t)
    ck.That(ArrayLenIn(env, word.RefIndex(rb_t.Load(&*env.vs, 0))) == AsyncReqStride)
}

test "[B-5]: AsyncGenerator queue compacts on drain and rolls back partial writes cleanly" (sys: &System) {
    Assert(WithEnv(sys, AsyncGenQueueCompactionAndRollback).Must())
}
