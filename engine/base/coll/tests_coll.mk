// Why: Verifies `OrderedTable` insertion-order preservation, tombstone compaction, hash-flooding resilience, and `SmallVec` inline/spill behavior.
// What: Unit, property, 100k-key flooding, and OOM-on-spill tests for `OrderedTable` and `SmallVec`.
// How: Compares randomized operation sequences against a linear model and tests `SmallVec` spill OOM inside a tight `FixedHeap` so inline elements remain undisturbed.

import hash
import std.mem
import std.testing

NextCollRng(state: mut u64): u64 {
    var x := *state
    x = x ^ (x >> 12)
    x = x ^ (x << 25)
    x = x ^ (x >> 27)
    *state = x
    return x *% 0x2545_F491_4F6C_DD1D
}

test "coll layer and OrderedTable basic insert update delete order" (sys: &System) {
    Assert(Layer() == 3)
    a := sys.arena
    secret := hash.Secret.New(0x1111_2222_3333_4444, 0x5555_6666_7777_8888)
    var tbl := OrderedTable[u32, i32, ArenaTableStore[u32, i32]].New(ArenaTableStore[u32, i32].New(a))

    Assert(tbl.Len() == 0)
    Assert(tbl.Get(&1, hash.MixU32(1, secret)).IsNone())
    Assert(tbl.Delete(&1, hash.MixU32(1, secret)).IsNone())

    // Insert 4 distinct keys
    Assert(try tbl.Set(TableEntry[u32, i32](key: 10, val: 100), hash.MixU32(10, secret)))
    Assert(try tbl.Set(TableEntry[u32, i32](key: 20, val: 200), hash.MixU32(20, secret)))
    Assert(try tbl.Set(TableEntry[u32, i32](key: 30, val: 300), hash.MixU32(30, secret)))
    Assert(try tbl.Set(TableEntry[u32, i32](key: 40, val: 400), hash.MixU32(40, secret)))
    Assert(tbl.Len() == 4)

    // Updating existing key preserves insertion order
    Assert(!(try tbl.Set(TableEntry[u32, i32](key: 20, val: 222), hash.MixU32(20, secret))))
    Assert(tbl.Get(&20, hash.MixU32(20, secret)).Must() == 222)

    // Delete 20, re-insert 20 -> moves to end of insertion order per ECMA-262
    Assert(tbl.Delete(&20, hash.MixU32(20, secret)).Must() == 222)
    Assert(!tbl.Contains(&20, hash.MixU32(20, secret)))
    Assert(try tbl.Set(TableEntry[u32, i32](key: 20, val: 223), hash.MixU32(20, secret)))

    var keys := List[u32].New(a)
    for idx in 0..tbl.Used() {
        if ent := tbl.EntryAt(idx) {
            try keys.Push(ent.key)
        }
    }
    Assert(keys.Len() == 4)
    Assert(keys.Items()[0] == 10)
    Assert(keys.Items()[1] == 30)
    Assert(keys.Items()[2] == 40)
    Assert(keys.Items()[3] == 20)
}

test "coll tombstone compaction when tombstones exceed 50 percent" (sys: &System) {
    a := sys.arena
    secret := hash.Secret.New(0xAAAA_BBBB_CCCC_DDDD, 0x1234_5678_9ABC_DEF0)
    var tbl := OrderedTable[u32, u32, ArenaTableStore[u32, u32]].New(ArenaTableStore[u32, u32].New(a))

    // Insert 8 keys: used = 8, live = 8
    for i in 0..8 {
        k := Trunc[u32](i)
        Assert(try tbl.Set(TableEntry[u32, u32](key: k, val: k * 10), hash.MixU32(k, secret)))
    }
    Assert(tbl.Len() == 8 && tbl.Used() == 8)

    // Delete 4 keys (50% tombstones): compaction not yet triggered (4 * 2 == 8)
    for i in 0..4 {
        k := Trunc[u32](i)
        Assert(tbl.Delete(&k, hash.MixU32(k, secret)).Must() == k * 10)
    }
    Assert(tbl.Len() == 4 && tbl.Used() == 8)

    // Delete 5th key (5 > 50% of 8): triggers automatic compaction -> used == live == 3
    k4: u32 = 4
    Assert(tbl.Delete(&k4, hash.MixU32(k4, secret)).Must() == 40)
    Assert(tbl.Len() == 3 && tbl.Used() == 3)

    // Remaining keys preserve exact insertion order: 5, 6, 7
    Assert(tbl.EntryAt(0).Must().key == 5)
    Assert(tbl.EntryAt(1).Must().key == 6)
    Assert(tbl.EntryAt(2).Must().key == 7)
}

test "coll property test against linear list model across inserts deletes compactions" (sys: &System) {
    a := sys.arena
    secret := hash.Secret.New(0x0F0E_0D0C_0B0A_0908, 0x0706_0504_0302_0100)
    var tbl := OrderedTable[u32, u64, ArenaTableStore[u32, u64]].New(ArenaTableStore[u32, u64].New(a))
    var model_k := List[u32].New(a)
    var model_v := List[u64].New(a)

    var rng: u64 = 0xCAFE_BABE_DEAD_BEEF
    for step in 0..1500 {
        r := NextCollRng(mut rng)
        op := r % 10
        k := Trunc[u32]((r >> 8) % 64)
        v := r
        kh := hash.MixU32(k, secret)

        // Find k in model
        var midx := -1
        for i in 0..model_k.Len() {
            if model_k.Items()[i] == k {
                midx = i
                break
            }
        }

        if op < 5 {
            // Insert or update
            inserted := try tbl.Set(TableEntry[u32, u64](key: k, val: v), kh)
            if midx >= 0 {
                Assert(!inserted)
                model_v.ItemsMut()[midx] = v
            } else {
                Assert(inserted)
                try model_k.Push(k)
                try model_v.Push(v)
            }
        } else if op < 8 {
            // Delete
            got := tbl.Delete(&k, kh)
            if midx >= 0 {
                Assert(got.Must() == model_v.Items()[midx])
                _ = model_k.Remove(midx)
                _ = model_v.Remove(midx)
            } else {
                Assert(got.IsNone())
            }
        } else if op == 8 {
            // Lookup
            got := tbl.Get(&k, kh)
            if midx >= 0 {
                Assert(got.Must() == model_v.Items()[midx])
            } else {
                Assert(got.IsNone())
            }
        } else {
            if step % 100 == 99 {
                tbl.Compact()
            } else if step % 250 == 249 {
                tbl.Clear()
                model_k.Clear()
                model_v.Clear()
            }
        }

        Assert(tbl.Len() == model_k.Len())
        if tbl.Used() > 0 {
            Assert((tbl.Used() - tbl.Len()) * 2 <= tbl.Used())
        }
        if step % 25 == 0 {
            var oi := 0
            for slot in 0..tbl.Used() {
                if ent := tbl.EntryAt(slot) {
                    Assert(ent.key == model_k.Items()[oi])
                    Assert(ent.val == model_v.Items()[oi])
                    oi += 1
                }
            }
            Assert(oi == model_k.Len())
        }
    }
}

test "coll 100000-key flooding test using oct_base.hash (HS1, HS2)" (sys: &System) {
    a := sys.arena
    secret := hash.Secret.New(0x9E37_79B9_7F4A_7C15, 0xBF58_476D_1CE4_E5B9)
    var tbl := OrderedTable[u32, u32, ArenaTableStore[u32, u32]].New(ArenaTableStore[u32, u32].New(a))

    // Insert 100,000 sequential / adversarial patterned integer keys hashed with keyed Sip13 MixU32.
    // Unkeyed identity or weak mod-2^k hashes suffer O(n^2) clustering on multiples of 2^16 / 2^17;
    // keyed Sip13 keeps max probe bounded and average probe < 2.5.
    n := 100000
    for i in 0..n {
        // Mix sequential even keys and stride-65536 adversarial odd keys (all 100,000 distinct).
        k := if (i & 1) == 0 { Trunc[u32](i) } else { (Trunc[u32](i >> 1) << 16) | 1 }
        kh := hash.MixU32(k, secret)
        _ = try tbl.Set(TableEntry[u32, u32](key: k, val: Trunc[u32](i)), kh)
    }
    Assert(tbl.Len() == n)

    var total_probes := 0
    var max_probe := 0
    for i in 0..n {
        k := if (i & 1) == 0 { Trunc[u32](i) } else { (Trunc[u32](i >> 1) << 16) | 1 }
        kh := hash.MixU32(k, secret)
        p := tbl.ProbeLen(&k, kh)
        total_probes += p
        if p > max_probe {
            max_probe = p
        }
        Assert(tbl.Get(&k, kh).IsSome())
    }
    // Load factor <= 50% with SipHash-1-3: average probes < 2.5 and max probe O(log n) <= 64
    Assert(total_probes * 2 <= n * 5)
    Assert(max_probe <= 64)
}

test "coll SmallVec inline and spill behavior" (sys: &System) {
    a := sys.arena
    var v := SmallVec[i32, 4].New(a)
    Assert(v.IsEmpty() && v.Len() == 0 && v.Cap() == 4)
    Assert(v.Pop().IsNone())
    Assert(v.Get(0).IsNone())
    Assert(v.Get(-1).IsNone())
    Assert(!v.Set(0, 1))

    // Inline pushes (0..4)
    for i in 0..4 {
        try v.Push(Cast[i32](i * 10))
    }
    Assert(v.Len() == 4 && v.Cap() == 4)
    Assert(*v.Get(0).Must() == 0)
    Assert(*v.Get(3).Must() == 30)
    Assert(v.Set(2, 99))
    Assert(*v.Get(2).Must() == 99)

    // Spill past 4
    try v.Push(40)
    try v.Push(50)
    Assert(v.Len() == 6)
    Assert(*v.Get(0).Must() == 0)
    Assert(*v.Get(2).Must() == 99)
    Assert(*v.Get(4).Must() == 40)
    Assert(*v.Get(5).Must() == 50)
    Assert(v.Get(6).IsNone())

    if m := v.GetMut(1) {
        *m = 111
    } else {
        Assert(false)
    }
    Assert(*v.Get(1).Must() == 111)

    Assert(v.Pop().Must() == 50)
    Assert(v.Pop().Must() == 40)
    Assert(v.Len() == 4)

    v.Clear()
    Assert(v.IsEmpty() && v.Len() == 0)
    try v.Push(7)
    Assert(v.Len() == 1 && *v.Get(0).Must() == 7)
}

test "coll SmallVec OOM during spill preserves inline elements" {
    var buf: [32768]u8 = [0; 32768]
    fh := mem.FixedHeap.New(mut buf[0..32768])
    var a := try Arena.NewIn(fh.Alloc())
    defer a.Free()

    var v := SmallVec[u64, 4].New(&a)
    try v.Push(11)
    try v.Push(22)
    try v.Push(33)
    try v.Push(44)
    Assert(v.Len() == 4)

    // Exhaust remaining arena budget so spill List allocation fails with OutOfMemory.
    for {
        _ = a.Slice[u8](512) else { break }
    }
    for {
        _ = a.Slice[u8](16) else { break }
    }

    var oom := false
    v.Push(55) else { oom = true }
    Assert(oom)
    // Inline state must remain intact on OOM.
    Assert(v.Len() == 4)
    Assert(*v.Get(0).Must() == 11)
    Assert(*v.Get(1).Must() == 22)
    Assert(*v.Get(2).Must() == 33)
    Assert(*v.Get(3).Must() == 44)
}

test "coll" {
    testing.Fuzz(FuzzColl)
}
