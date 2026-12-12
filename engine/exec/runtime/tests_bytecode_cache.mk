// Why: Repairing damaged entries should cost space only for the live bytes.
// What: Reuse, shrink, grow, corrupt, and remove keys with shared prefixes.
// How: Check each neighbor after compaction, including a trailing empty entry.

import oct_front.lumen.cache
import std.simd

test "MemoryBytecodeCache keeps one copy after repeated replacement and repair" (sys: &System) {
    a := sys.arena
    var store := MemoryBytecodeCache.New(a)
    first: cache.Key = [0; 32]
    var mid := first
    var last := first
    var empty := first
    mid[mid.Len() - 1] = 1
    last[last.Len() - 1] = 2
    empty[empty.Len() - 1] = 3
    prefix := "begin".AsBytes()
    short := "x".AsBytes()
    long := "several more bytes".AsBytes()
    tail := "end".AsBytes()
    store.Put(&first, prefix).Must()
    store.Put(&mid, short).Must()
    store.Put(&last, tail).Must()
    store.Put(&empty, "".AsBytes()).Must()
    for _ in 0..512 {
        store.Put(&mid, long).Must()
        Assert(simd.Equal(store.Get(a, &mid).Must().Must(), long))
        store.Put(&mid, short).Must()
        store.Put(&mid, "a".AsBytes()).Must()
        Assert(simd.Equal(store.Get(a, &mid).Must().Must(), "a".AsBytes()))
        store.OnCorrupt(&mid)
        Assert(store.Get(a, &mid).Must().IsNone())
        Assert(store.blob.Len() == prefix.Len() + tail.Len())
        Assert(store.Get(a, &empty).Must().Must().Len() == 0)
        Assert(simd.Equal(store.Get(a, &first).Must().Must(), prefix))
        Assert(simd.Equal(store.Get(a, &last).Must().Must(), tail))
        store.Put(&mid, short).Must()
    }
    store.OnCorrupt(&first)
    store.OnCorrupt(&mid)
    store.OnCorrupt(&last)
    Assert(store.Get(a, &empty).Must().Must().Len() == 0)
    store.OnCorrupt(&empty)
    Assert(store.blob.Len() == 0 && store.slots.Len() == 0)
}
