// Why: Replacer arrays compare string contents after conversion while retaining first occurrence order.
// What: Verify wide property lists and collision handling in IndexedListed.
// How: Exercise JSON.stringify and force three distinct strings into one hash bucket.

import builtins.array
import oct_heap.word
import oct_object.string
import runtime

PropertyListBody(env: mut runtime.Env, ck: mut string.Checks) {
    t := runtime.ReserveTop(env, ListCells) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)
    row := CallJ(env, "parse", &[T(env, "{\"2\":2,\"a\":3,\"z\":4,\"omit\":5}")])
    t.Store(mut *env.vs, ListOut, row)
    keys := CallJ(env, "parse", &[T(env, "[\"z\",2,\"a\",\"2\",1,2,3,4,5,6,7,8,9,10,11,12,\"z\",\"a\"]")])
    text := CallJ(env, "stringify", &[t.Load(&*env.vs, ListOut), keys])
    ck.That(IsText(env, text, "{\"z\":4,\"2\":2,\"a\":3}".AsBytes()))

    var scratch := env.scratch.Sub() else {
        ck.That(false)
        return
    }
    defer scratch.Free()
    var heads := Map[u32, u32].New(&scratch)
    var links := List[u32].New(&scratch)
    list := array.NewArray(env, 0)
    t.Store(mut *env.vs, ListOut, list)
    var index: u32 = 0
    for key in ["left", "middle", "right"] {
        t.Store(mut *env.vs, ListItem, T(env, key))
        ck.That(IndexedListed(env, &t, 0, mut heads, mut links) == word.False)
        r := array.StoreElement(env, word.RefIndex(t.Load(&*env.vs, ListOut)), index, t.Load(&*env.vs, ListItem))
        ck.That(!word.IsSentinel(r))
        index += 1
    }
    for key in ["middle", "left", "right"] {
        t.Store(mut *env.vs, ListItem, T(env, key))
        ck.That(IndexedListed(env, &t, 0, mut heads, mut links) == word.True)
    }
    ck.That(links.Len() == 3)
}

test "JSON.stringify wide replacer deduplication checks collisions and preserves order" (sys: &System) {
    Assert(try WithEnv(sys, PropertyListBody))
}
