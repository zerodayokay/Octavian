// Why: looking up a missing key and clearing a collection should not retain unrelated storage.
// What: regression coverage for collection identity hashes and ordered-table reclamation.
// How: inspect heap metadata between calls and drive live iterators through clear and re-insertion.

import oct_heap.cage
import oct_heap.word
import oct_object.string
import runtime

HasOverflow(env: &runtime.Env, key: word.Value): bool {
    return env.s.bt.CellLoadRef32(env.s.c, word.RefIndex(key), cage.ObjectHeaderBytes, cage.OffOverflow) != 0
}

StrongMissBody(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = a
    _ = sys
    t := runtime.ReserveTop(env, 3) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, NewMap(env, &None))
    t.Store(mut *env.vs, 1, NewSet(env, &None))
    t.Store(mut *env.vs, 2, Obj(env))
    ck.That(!HasOverflow(&*env, t.Load(&*env.vs, 2)))
    ck.That(CallMap(env, "has", t.Load(&*env.vs, 0), &[t.Load(&*env.vs, 2)]) == word.False)
    ck.That(!HasOverflow(&*env, t.Load(&*env.vs, 2)))
    _ = CallMap(env, "set", t.Load(&*env.vs, 0), &[word.True, word.False])
    _ = CallSet(env, "add", t.Load(&*env.vs, 1), &[word.True])
    ck.That(CallMap(env, "get", t.Load(&*env.vs, 0), &[t.Load(&*env.vs, 2)]) == word.Undefined)
    ck.That(CallMap(env, "delete", t.Load(&*env.vs, 0), &[t.Load(&*env.vs, 2)]) == word.False)
    ck.That(CallSet(env, "has", t.Load(&*env.vs, 1), &[t.Load(&*env.vs, 2)]) == word.False)
    ck.That(CallSet(env, "delete", t.Load(&*env.vs, 1), &[t.Load(&*env.vs, 2)]) == word.False)
    ck.That(!HasOverflow(&*env, t.Load(&*env.vs, 2)))
    _ = CallMap(env, "set", t.Load(&*env.vs, 0), &[t.Load(&*env.vs, 2), word.True])
    ck.That(HasOverflow(&*env, t.Load(&*env.vs, 2)))
    ck.That(CallMap(env, "get", t.Load(&*env.vs, 0), &[t.Load(&*env.vs, 2)]) == word.True)
}

test "Table storage: Map and Set misses do not install identity hashes" (sys: &System) {
    Assert(try WithEnv(sys, StrongMissBody))
}

WeakMissBody(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks, syms: &WeakTestSyms) {
    _ = a
    _ = sys
    t := runtime.ReserveTop(env, 3) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, NewWeakMap(env, &None))
    t.Store(mut *env.vs, 1, NewWeakSet(env, &None))
    t.Store(mut *env.vs, 2, Obj(env))
    _ = CallWeakMap(env, "set", t.Load(&*env.vs, 0), &[syms.unreg1, word.False])
    _ = CallWeakSet(env, "add", t.Load(&*env.vs, 1), &[syms.unreg1])
    ck.That(CallWeakMap(env, "get", t.Load(&*env.vs, 0), &[t.Load(&*env.vs, 2)]) == word.Undefined)
    ck.That(CallWeakMap(env, "delete", t.Load(&*env.vs, 0), &[t.Load(&*env.vs, 2)]) == word.False)
    ck.That(CallWeakSet(env, "has", t.Load(&*env.vs, 1), &[t.Load(&*env.vs, 2)]) == word.False)
    ck.That(CallWeakSet(env, "delete", t.Load(&*env.vs, 1), &[t.Load(&*env.vs, 2)]) == word.False)
    ck.That(!HasOverflow(&*env, t.Load(&*env.vs, 2)))
    _ = CallWeakSet(env, "add", t.Load(&*env.vs, 1), &[t.Load(&*env.vs, 2)])
    ck.That(HasOverflow(&*env, t.Load(&*env.vs, 2)))
    ck.That(CallWeakSet(env, "has", t.Load(&*env.vs, 1), &[t.Load(&*env.vs, 2)]) == word.True)
}

test "Table storage: WeakMap and WeakSet misses do not install identity hashes" (sys: &System) {
    Assert(try WeakWithEnv(sys, WeakMissBody))
}

ClearBody(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = a
    _ = sys
    t := runtime.ReserveTop(env, 4) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, NewMap(env, &None))
    t.Store(mut *env.vs, 1, NewSet(env, &None))
    for i in 0..64 {
        k := word.BoxInt32(Cast[i32](i))
        _ = CallMap(env, "set", t.Load(&*env.vs, 0), &[k, k])
        _ = CallSet(env, "add", t.Load(&*env.vs, 1), &[k])
    }
    t.Store(mut *env.vs, 2, CallMap(env, "keys", t.Load(&*env.vs, 0), &None))
    t.Store(mut *env.vs, 3, CallSet(env, "values", t.Load(&*env.vs, 1), &None))
    for _ in 0..5 {
        _ = CallIter(env, true, t.Load(&*env.vs, 2))
        _ = CallIter(env, false, t.Load(&*env.vs, 3))
    }
    ck.That(CallMap(env, "clear", t.Load(&*env.vs, 0), &None) == word.Undefined)
    ck.That(CallSet(env, "clear", t.Load(&*env.vs, 1), &None) == word.Undefined)
    _ = CallMap(env, "set", t.Load(&*env.vs, 0), &[word.True, word.True])
    _ = CallSet(env, "add", t.Load(&*env.vs, 1), &[word.True])
    map_table := TableRefOf(&*env, word.RefIndex(t.Load(&*env.vs, 0)))
    set_table := TableRefOf(&*env, word.RefIndex(t.Load(&*env.vs, 1)))
    ck.That(ViewTable(&*env, map_table, StrideMap).cap == MinTableEntries)
    ck.That(ViewTable(&*env, set_table, StrideSet).cap == MinTableEntries)
    ck.That(CheckKeys(env, t.Load(&*env.vs, 2), true, &[word.True]))
    ck.That(CheckKeys(env, t.Load(&*env.vs, 3), false, &[word.True]))
}

test "Table storage: clear releases large tables and preserves live iterators" (sys: &System) {
    Assert(try WithEnv(sys, ClearBody))
}

RefillBody(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = a
    _ = sys
    t := runtime.ReserveTop(env, 1) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, NewMap(env, &None))
    for round in 0..3 {
        for i in 0..64 {
            k := word.BoxInt32(Cast[i32](i))
            _ = CallMap(env, "set", t.Load(&*env.vs, 0), &[k, k])
        }
        ck.That(MapSize(env, t.Load(&*env.vs, 0)) == 64)
        ck.That(CallMap(env, "clear", t.Load(&*env.vs, 0), &None) == word.Undefined)
        ck.That(MapSize(env, t.Load(&*env.vs, 0)) == 0)
        table := TableRefOf(&*env, word.RefIndex(t.Load(&*env.vs, 0)))
        want := if round == 0 { MinTableEntries } else { u32(64) }
        tv := ViewTable(&*env, table, StrideMap)
        ck.That(tv.cap == want)
        if round != 0 {
            ck.That(TableSlot(&*env, &tv, TSlotUsed) == (u64(want) << CapacityShift))
            ck.That(CallMap(env, "has", t.Load(&*env.vs, 0), &[word.BoxInt32(0)]) == word.False)
        }
    }
    _ = CallMap(env, "set", t.Load(&*env.vs, 0), &[word.True, word.False])
    ck.That(CallMap(env, "get", t.Load(&*env.vs, 0), &[word.True]) == word.False)
    ck.That(CallMap(env, "has", t.Load(&*env.vs, 0), &[word.BoxInt32(0)]) == word.False)
    ck.That(CallMap(env, "clear", t.Load(&*env.vs, 0), &None) == word.Undefined)
    compact := TableRefOf(&*env, word.RefIndex(t.Load(&*env.vs, 0)))
    ck.That(ViewTable(&*env, compact, StrideMap).cap == MinTableEntries)
}

test "Table storage: repeated dense refills reuse capacity until the next sparse batch" (sys: &System) {
    Assert(try WithEnv(sys, RefillBody))
}

CursorRootBody(env: mut runtime.Env, a: &Arena, sys: &System, ck: mut string.Checks) {
    _ = a
    _ = sys
    env.s.nursery.Attach(env.s.c, mut *env.s.agent_cx)
    t := runtime.ReserveTop(env, 2) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)
    t.Store(mut *env.vs, 0, NewMap(env, &None))
    t.Store(mut *env.vs, 1, NewSet(env, &None))
    for i in 0..16 {
        k := word.BoxInt32(Cast[i32](i))
        v := word.BoxInt32(Cast[i32](i + 32))
        _ = CallMap(env, "set", t.Load(&*env.vs, 0), &[k, v])
        _ = CallSet(env, "add", t.Load(&*env.vs, 1), &[v])
    }

    // The two cursors now supply the only roots for their owners.
    t.Store(mut *env.vs, 0, CallMap(env, "values", t.Load(&*env.vs, 0), &None))
    t.Store(mut *env.vs, 1, CallSet(env, "keys", t.Load(&*env.vs, 1), &None))
    for i in 0..16 {
        if i == 1 || i == 8 {
            env.s.agent_cx.collect_due = 1
            runtime.Safepoint(env)
        }
        for j in 0..2 {
            step := CallIter(env, j == 0, t.Load(&*env.vs, Cast[u64](j)))
            ck.That(Prop(env, step, "value") == word.BoxInt32(Cast[i32](i + 32)))
        }
    }
    ck.That(env.s.nursery.CollectionCount() == 2)
    for j in 0..2 {
        step := CallIter(env, j == 0, t.Load(&*env.vs, Cast[u64](j)))
        ck.That(Prop(env, step, "done") == word.True)
        idx := word.RefIndex(t.Load(&*env.vs, Cast[u64](j)))
        ck.That(env.s.bt.CellLoadValue(env.s.c, idx, CursorBytes, OffCursorOwner) == word.Undefined)
    }
}

test "An iterator alone keeps its owner alive across evacuation and releases it on exhaustion" (sys: &System) {
    Assert(try WithEnv(sys, CursorRootBody))
}
