// Why: Verifies automatic Halo weak-reference clearing, `KeptObjects` pinning, old-generation ephemeron cycles, and `FinalizationRegistry` cleanup job re-queueing at the runtime level.
// What: Weak-GC integration `test` block covering nursery weak clearing, `KeptObjects` pinning, old-space ephemeron cycles, and cleanup re-queueing.
// How: Triggers `Safepoint` and `DrainJobs` over unreachable nursery/old keys, `WeakRef.deref` pinning, and throwing cleanup callbacks.

import oct_heap.word
import oct_object.string
import runtime

BodyNurseryWeakSweepAndCleanup(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks, syms: &WeakTestSyms) {
    _ = sys
    env.s.nursery.Attach(env.s.c, mut *env.s.agent_cx)
    t := runtime.ReserveTop(env, 9) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)

    // Slots: 0 wm, 1 ws, 2 wr_live, 3 wr_dead, 4 fr, 5 live_key, 6 live_val, 7 out, 8 cb.
    t.Store(mut *env.vs, 0, NewWeakMap(env, None[..]))
    t.Store(mut *env.vs, 1, NewWeakSet(env, None[..]))
    t.Store(mut *env.vs, 5, Obj(env))
    t.Store(mut *env.vs, 6, Obj(env))
    t.Store(mut *env.vs, 2, NewWeakRef(env, [t.Load(&*env.vs, 5)][..]))
    t.Store(mut *env.vs, 7, ArrOf(env, None[..]))
    t.Store(mut *env.vs, 8, WeakCallback(env, 2))
    _ = SetProp(env, t.Load(&*env.vs, 8), "out", t.Load(&*env.vs, 7))
    t.Store(mut *env.vs, 4, NewFr(env, [t.Load(&*env.vs, 8)][..]))

    // Allocate unreachable targets in nursery inside an inner temp frame and drop strong refs before GC.
    if true {
        dt := runtime.ReserveTop(env, 5) else {
            ck.That(false)
            return
        }
        dt.Store(mut *env.vs, 0, Obj(env)) // dead key 1
        dt.Store(mut *env.vs, 1, Obj(env)) // dead key 2
        dt.Store(mut *env.vs, 2, Obj(env)) // dead val
        dt.Store(mut *env.vs, 3, Obj(env)) // held_obj (reachable ONLY via FR heldValue!)
        dt.Store(mut *env.vs, 4, Obj(env)) // dead_tok (for dead_key1 FR registration)
        _ = SetProp(env, dt.Load(&*env.vs, 3), "marker", word.BoxInt32(4242))

        t.Store(mut *env.vs, 3, NewWeakRef(env, [dt.Load(&*env.vs, 0)][..]))
        _ = CallWeakMap(env, "set", t.Load(&*env.vs, 0), [dt.Load(&*env.vs, 0), dt.Load(&*env.vs, 2)][..])
        _ = CallWeakMap(env, "set", t.Load(&*env.vs, 0), [t.Load(&*env.vs, 5), t.Load(&*env.vs, 6)][..])
        _ = CallWeakMap(env, "set", t.Load(&*env.vs, 0), [dt.Load(&*env.vs, 1), word.BoxInt32(77)][..])
        _ = CallWeakMap(env, "set", t.Load(&*env.vs, 0), [syms.unreg1, word.BoxInt32(88)][..])

        _ = CallWeakSet(env, "add", t.Load(&*env.vs, 1), [dt.Load(&*env.vs, 0)][..])
        _ = CallWeakSet(env, "add", t.Load(&*env.vs, 1), [t.Load(&*env.vs, 5)][..])
        _ = CallWeakSet(env, "add", t.Load(&*env.vs, 1), [dt.Load(&*env.vs, 1)][..])
        _ = CallWeakSet(env, "add", t.Load(&*env.vs, 1), [syms.unreg1][..])

        _ = CallFr(env, "register", t.Load(&*env.vs, 4), [dt.Load(&*env.vs, 0), dt.Load(&*env.vs, 3), dt.Load(&*env.vs, 4)][..])
        _ = CallFr(env, "register", t.Load(&*env.vs, 4), [t.Load(&*env.vs, 5), word.BoxInt32(999)][..])
        runtime.Release(env, dt)
    }

    // Trigger Collection 1 BEFORE ClearKeptObjects:
    // - dt[1] is NOT in KeptObjects -> collected immediately (wm drops 4 -> 3, ws drops 4 -> 3).
    // - dt[0] IS in KeptObjects (ECMA-262 26.1.1.1 step 4: `new WeakRef(dt[0])` calls AddToKeptObjects) -> survives!
    env.s.agent_cx.collect_due = 1
    runtime.Safepoint(env)
    ck.That(env.s.nursery.CollectionCount() == 1)
    ck.That(WeakTableEntryCount(&*env, word.RefIndex(t.Load(&*env.vs, 0)), WStrideMap) == 3)
    ck.That(WeakTableEntryCount(&*env, word.RefIndex(t.Load(&*env.vs, 1)), WStrideSet) == 3)
    ck.That(word.IsObject(CallWeakRef(env, "deref", t.Load(&*env.vs, 3), None[..])))
    ck.That(FrPendingCount(&*env, word.RefIndex(t.Load(&*env.vs, 4))) == 0)

    // ClearKeptObjects (end of job) + Collection 2: now dt[0] MUST be collected!
    runtime.ClearKeptObjects(env)
    env.s.agent_cx.collect_due = 1
    runtime.Safepoint(env)
    ck.That(env.s.nursery.CollectionCount() == 2)

    // Dead WeakMap/WeakSet entries collected; live key + unreg1 still look up cleanly!
    ck.That(WeakTableEntryCount(&*env, word.RefIndex(t.Load(&*env.vs, 0)), WStrideMap) == 2)
    ck.That(CallWeakMap(env, "get", t.Load(&*env.vs, 0), [t.Load(&*env.vs, 5)][..]) == t.Load(&*env.vs, 6))
    ck.That(CallWeakMap(env, "get", t.Load(&*env.vs, 0), [syms.unreg1][..]) == word.BoxInt32(88))

    ck.That(WeakTableEntryCount(&*env, word.RefIndex(t.Load(&*env.vs, 1)), WStrideSet) == 2)
    ck.That(CallWeakSet(env, "has", t.Load(&*env.vs, 1), [t.Load(&*env.vs, 5)][..]) == word.True)
    ck.That(CallWeakSet(env, "has", t.Load(&*env.vs, 1), [syms.unreg1][..]) == word.True)

    // WeakRef: live survives (and deref adds to KeptObjects), dead cleared.
    ck.That(CallWeakRef(env, "deref", t.Load(&*env.vs, 2), None[..]) == t.Load(&*env.vs, 5))
    ck.That(word.IsUndefined(CallWeakRef(env, "deref", t.Load(&*env.vs, 3), None[..])))
    ck.That(word.IsUndefined(WeakRefTargetOf(&*env, word.RefIndex(t.Load(&*env.vs, 3)))))

    // FR: dead_key0 transitioned to pending and Safepoint queued cleanup onto env.jobs!
    ck.That(FrPendingCount(&*env, word.RefIndex(t.Load(&*env.vs, 4))) == 1)
    ck.That(FrActiveCount(&*env, word.RefIndex(t.Load(&*env.vs, 4))) == 2)
    CheckWeakHeap(env, a, [t.Load(&*env.vs, 0), t.Load(&*env.vs, 1), t.Load(&*env.vs, 2), t.Load(&*env.vs, 3), t.Load(&*env.vs, 4)][..], ck)

    // DrainJobs fires the FR cleanup callback with surviving `held_obj`!
    runtime.DrainJobs(env) else {
        ck.That(false)
        return
    }
    ck.That(FrPendingCount(&*env, word.RefIndex(t.Load(&*env.vs, 4))) == 0)
    ck.That(FrActiveCount(&*env, word.RefIndex(t.Load(&*env.vs, 4))) == 1)
    held := TestArrAt(env, t.Load(&*env.vs, 7), 0)
    ck.That(word.IsObject(held))
    ck.That(Prop(env, held, "marker") == word.BoxInt32(4242))
    CheckWeakHeap(env, a, [t.Load(&*env.vs, 0), t.Load(&*env.vs, 1), t.Load(&*env.vs, 2), t.Load(&*env.vs, 3), t.Load(&*env.vs, 4)][..], ck)
}

BodyKeptObjectsAndOldCycle(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks, syms: &WeakTestSyms) {
    _ = syms
    _ = sys
    env.s.nursery.Attach(env.s.c, mut *env.s.agent_cx)
    t := runtime.ReserveTop(env, 6) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)

    // Slots: 0 wr, 1 wm, 2 live_key, 3 fr, 4 out, 5 cb.
    t.Store(mut *env.vs, 1, NewWeakMap(env, None[..]))
    t.Store(mut *env.vs, 2, Obj(env))
    t.Store(mut *env.vs, 4, ArrOf(env, None[..]))
    t.Store(mut *env.vs, 5, WeakCallback(env, 2))
    _ = SetProp(env, t.Load(&*env.vs, 5), "out", t.Load(&*env.vs, 4))
    t.Store(mut *env.vs, 3, NewFr(env, [t.Load(&*env.vs, 5)][..]))

    if true {
        dt := runtime.ReserveTop(env, 2) else {
            ck.That(false)
            return
        }
        dt.Store(mut *env.vs, 0, Obj(env)) // target held weakly by wr
        dt.Store(mut *env.vs, 1, Obj(env)) // obj_old for full GC
        t.Store(mut *env.vs, 0, NewWeakRef(env, [dt.Load(&*env.vs, 0)][..]))
        _ = CallWeakMap(env, "set", t.Load(&*env.vs, 1), [t.Load(&*env.vs, 2), word.BoxInt32(55)][..])
        _ = CallWeakMap(env, "set", t.Load(&*env.vs, 1), [dt.Load(&*env.vs, 1), word.BoxInt32(66)][..])
        _ = CallFr(env, "register", t.Load(&*env.vs, 3), [dt.Load(&*env.vs, 1), word.BoxInt32(999)][..])
        _ = CallFr(env, "register", t.Load(&*env.vs, 3), [dt.Load(&*env.vs, 0), word.BoxInt32(888)][..])

        // deref keeps dt[0] in KeptObjects before dt is released.
        ck.That(CallWeakRef(env, "deref", t.Load(&*env.vs, 0), None[..]) == dt.Load(&*env.vs, 0))
        runtime.Release(env, dt)
    }

    // Collection 1 (dt released, KeptObjects NOT cleared yet): wr target MUST survive, dt[1] dies in nursery!
    env.s.agent_cx.collect_due = 1
    runtime.Safepoint(env)
    derefed := CallWeakRef(env, "deref", t.Load(&*env.vs, 0), None[..])
    ck.That(word.IsObject(derefed))
    ck.That(WeakTableEntryCount(&*env, word.RefIndex(t.Load(&*env.vs, 1)), WStrideMap) == 1)

    // Throwing FR cleanup for 999 leaves pending=1 in FR until second DrainJobs (re-queue check);
    // ClearKeptObjects runs in DrainJobs, so target is unpinned before full GC.
    runtime.ClearKeptObjects(env)
    // Re-collect dt[0]: promote wr/wm/fr to old space and then run Full cycle so target dies!
    env.cycle.RequestFull()
    env.s.agent_cx.collect_due = 1
    runtime.Safepoint(env)

    // Now wr target MUST be dead and cleared!
    ck.That(word.IsUndefined(CallWeakRef(env, "deref", t.Load(&*env.vs, 0), None[..])))
    // FR had 999 (already pending) and now 888 (newly pending) -> pending == 2!
    ck.That(FrPendingCount(&*env, word.RefIndex(t.Load(&*env.vs, 3))) == 2)
    CheckWeakHeap(env, a, [t.Load(&*env.vs, 0), t.Load(&*env.vs, 1), t.Load(&*env.vs, 2), t.Load(&*env.vs, 3)][..], ck)

    // First DrainJobs hits 999 -> throws TypeError and re-queues remaining 888!
    var threw := false
    runtime.DrainJobs(env) else {
        threw = true
    }
    ck.That(threw)
    env.s.agent_cx.pending = word.Undefined
    ck.That(FrPendingCount(&*env, word.RefIndex(t.Load(&*env.vs, 3))) == 1)

    // Second DrainJobs drains the re-queued 888 cleanup cleanly!
    runtime.DrainJobs(env) else {
        ck.That(false)
        return
    }
    ck.That(FrPendingCount(&*env, word.RefIndex(t.Load(&*env.vs, 3))) == 0)
    ck.That(TestArrAt(env, t.Load(&*env.vs, 4), 0) == word.BoxInt32(888))
    CheckWeakHeap(env, a, [t.Load(&*env.vs, 0), t.Load(&*env.vs, 1), t.Load(&*env.vs, 2), t.Load(&*env.vs, 3)][..], ck)
}

test "Weak GC auto: WK4 nursery clearing, WK5 KeptObjects pinning, WK3 old cycle, and WK6 cleanup re-queue" (sys: &System) {
    Assert(try WeakWithEnv(sys, BodyNurseryWeakSweepAndCleanup))
    Assert(try WeakWithEnv(sys, BodyKeptObjectsAndOldCycle))
}
