// Why: A long-running async iterator may always have several requests pending.
// What: Check growth, wraparound, rejected growth, full drain and reuse.
// How: Force collection while requests are pending and inspect the traced slots.

import oct_heap.word
import oct_object.string

AsyncGenQueueGrowth(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    t := ReserveTop(env, 10) else {
        ck.That(false)
        return
    }
    defer Release(env, t)
    g := AllocGeneratorObj(env, GenKindAsyncGen, word.Undefined, 0)
    ck.That(word.IsObject(g))
    t.Store(mut *env.vs, 0, g)

    // Maintain a nonempty queue over multiple laps. A fresh object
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
        q := ReadRequests(&*env, word.RefIndex(t.Load(&*env.vs, 0))) else {
            ck.That(false)
            return
        }
        ck.That(q.count == u32(QueueTestBacklog) && q.capacity <= u32(QueueTestMaxSlots))
        // The free slot no longer holds either the argument or promise.
        for j in 0..AsyncReqStride {
            ck.That(GenField(&q.data, q.Base(q.count) +% j) == word.Undefined)
        }
    }

    // Grow while wrapped and confirm a refused allocation cannot mutate
    // either cursor or expose a partial request.
    extra := 32
    for i in 0..extra {
        t.Store(mut *env.vs, 3, word.BoxInt32(Trunc[i32](QueueTestTurns + i)))
        ck.That(AsyncGenEnqueue(env, &t, 0, 0, 3, 4) == word.Undefined)
    }
    ck.That(GrowRequests(env, &t, 0, MaxAsyncRequests) == word.Exc)
    env.s.agent_cx.pending = word.Undefined

    // Completion releases the suspended frame without detaching pending
    // requests. Subsequent calls must also work with no execution state.
    ck.That(GenStateListIdx(&*env, TempIndex(&*env, &t, 0)).IsSome())
    ck.That(SetGenHeader(env, &t, 0, GenKindAsyncGen, GenStateCompleted, GenFlagInitialReturned))
    DiscardGenExecution(env, &t)
    ck.That(GenStateListIdx(&*env, TempIndex(&*env, &t, 0)).IsNone())
    for i in (QueueTestTurns - QueueTestBacklog)..(QueueTestTurns + extra) {
        for pop in [false, true] {
            ck.That(AsyncGenPeekOrPopInto(env, word.RefIndex(t.Load(&*env.vs, 0)), pop, &t, 7))
            ck.That(t.Load(&*env.vs, 7 +% u64(AsyncReqOffVal)) == word.BoxInt32(Trunc[i32](i)))
        }
    }
    ck.That(ReadRequests(&*env, word.RefIndex(t.Load(&*env.vs, 0))).IsNone())
    for i in 0..100 {
        t.Store(mut *env.vs, 3, word.BoxInt32(Trunc[i32](i)))
        ck.That(AsyncGenEnqueue(env, &t, 0, 0, 3, 4) == word.Undefined)
        ck.That(AsyncGenPeekOrPopInto(env, word.RefIndex(t.Load(&*env.vs, 0)), true, &t, 7))
        ck.That(t.Load(&*env.vs, 7 +% u64(AsyncReqOffVal)) == word.BoxInt32(Trunc[i32](i)))
        q := ReadRequests(&*env, word.RefIndex(t.Load(&*env.vs, 0))) else {
            ck.That(false)
            return
        }
        ck.That(q.head == 0 && q.count == 0 && q.capacity == InitialRequests)
    }
}

test "[B-5]: async requests survive growth and release consumed slots" (sys: &System) {
    Assert(WithEnv(sys, AsyncGenQueueGrowth).Must())
}
