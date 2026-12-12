// Why: ConcurrentTable must support multi-word Plain keys/values, lock-free reads during multi-carrier resizes, tombstone compaction, zero hashes, and compare-and-remove.
// What: unit tests covering basic CRUD, retired-table retention on growth, 8-carrier concurrent insert/lookup/remove stress, tombstone compaction, key/hash 0 races, and CompareAndRemove.
// How: drives multi-carrier concurrent readers and writers through repeated table resizes and validates zero lost or torn entries.

import oct_platform.vm
import std.atomic
import std.runtime

HashU64(k: u64): u64 {
    var h := k ^ 0x9E37_79B9_7F4A_7C15
    h = (h ^ (h >> 30)) *% 0xBF58_476D_1CE4_E5B9
    h = (h ^ (h >> 27)) *% 0x94D0_49BB_1331_11EB
    return h ^ (h >> 31)
}

EqU64(a: u64, b: u64): bool {
    return a == b
}

// Force probe collisions in unit tests by hashing everything to bucket 0.
HashCollideZero(k: u64): u64 {
    _ = k
    return 0
}

struct CompositeKey {
    a: u64
    b: u32
    c: u32
}

struct CompositeVal {
    x: u64
    y: u64
    tag: u32
    pad: u32
}

HashComposite(k: CompositeKey): u64 {
    return HashU64(k.a ^ (u64(k.b) << 32) ^ u64(k.c))
}

EqComposite(p: CompositeKey, q: CompositeKey): bool {
    return p.a == q.a && p.b == q.b && p.c == q.c
}

RunBasicTableCheck(ct: mut ConcurrentTable[u64, u64], pool: &TrustedPool): vm.Error!bool {
    if ct.Cap() != 16 || ct.Len() != 0 || ct.Generation() != 0 {
        return false
    }
    if !(try ct.Insert(pool, 100, 1000)) || !(try ct.Insert(pool, 200, 2000)) || !(try ct.Insert(pool, 300, 3000)) {
        return false
    }
    if ct.Len() != 3 || (try ct.Insert(pool, 200, 2222)) || ct.Len() != 3 {
        return false
    }

    // InsertIfAbsent returns existing value on hit and inserts on miss.
    r_hit := try ct.InsertIfAbsent(pool, 200, 9999)
    if r_hit.inserted || r_hit.value != 2222 {
        return false
    }
    r_miss := try ct.InsertIfAbsent(pool, 400, 4000)
    if !r_miss.inserted || r_miss.value != 4000 {
        return false
    }

    // Remove middle entry (200 at slot 1): carries SlotTagTombstone (3), fails every lookup, keeps probe chain intact!
    if ct.SlotTagAt(1) != SlotTagOccupied || !ct.Remove(200) || ct.Remove(200) {
        return false
    }
    if ct.SlotTagAt(1) != SlotTagTombstone || ct.Tombstones() != 1 || ct.Len() != 3 {
        return false
    }
    if bad := ct.Get(200) {
        _ = bad
        return false
    }
    // Masked out-of-range SlotTagAt wraps cleanly without fault (SX8).
    if ct.SlotTagAt(16 +% 1) != SlotTagTombstone {
        return false
    }

    // Entries after the tombstone in the probe chain remain reachable.
    if v300 := ct.Get(300) {
        if v300 != 3000 {
            return false
        }
    } else {
        return false
    }
    if v400 := ct.Get(400) {
        if v400 != 4000 {
            return false
        }
    } else {
        return false
    }

    // Inserting a new key reuses the tombstone slot cleanly.
    if !(try ct.Insert(pool, 500, 5000)) || ct.Tombstones() != 0 || ct.Len() != 4 {
        return false
    }
    if ct.SlotTagAt(1) != SlotTagOccupied {
        return false
    }
    if v500 := ct.Get(500) {
        if v500 != 5000 {
            return false
        }
    } else {
        return false
    }
    if bad2 := ct.Get(200) {
        _ = bad2
        return false
    }
    return true
}

RunCompositeTableCheck(comp: mut ConcurrentTable[CompositeKey, CompositeVal], pool: &TrustedPool): vm.Error!bool {
    k1 := CompositeKey(a: 0x1234_5678_9ABC_DEF0, b: 11, c: 22)
    v1 := CompositeVal(x: 0xCAFE_BABE, y: 0xDEAD_BEEF, tag: 7, pad: 0)
    if !(try comp.Insert(pool, k1, v1)) {
        return false
    }
    if got := comp.Get(k1) {
        if got.x != 0xCAFE_BABE || got.y != 0xDEAD_BEEF || got.tag != 7 {
            return false
        }
    } else {
        return false
    }
    if !comp.Remove(k1) {
        return false
    }
    if gone := comp.Get(k1) {
        _ = gone
        return false
    }
    return true
}

test "concurrent table basic insert, update, InsertIfAbsent, multi-word Plain K/V, and tombstone removal" (sys: &System) {
    Assert(SizeOf[atomic.Atomic[u64]]() == 8)

    var a := try Arena.New(sys.heap)
    defer a.Free()

    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()

    var ts := try TrustedSpace.New(&a, mut res_tbl, 10, 4 * 1024 * 1024)
    var pool := TrustedPool.New(mut ts, &res_tbl)

    // Test colliding keys, tombstone tag, lookup failure, and probe chain preservation.
    var ct := ConcurrentTable[u64, u64].New(&pool, 16, HashCollideZero, EqU64) else {
        pool.Close()
        _ = ts.Teardown(mut res_tbl)
        Assert(false)
        return
    }
    ok1 := RunBasicTableCheck(mut ct, &pool) else { false }
    ct.Release(&pool)

    // Multi-word Plain key and value struct test.
    var comp := ConcurrentTable[CompositeKey, CompositeVal].New(&pool, 8, HashComposite, EqComposite) else {
        pool.Close()
        _ = ts.Teardown(mut res_tbl)
        Assert(false)
        return
    }
    ok2 := RunCompositeTableCheck(mut comp, &pool) else { false }
    comp.Release(&pool)

    pool.Close()
    Assert(ts.Teardown(mut res_tbl) == 0)
    Assert(ok1)
    Assert(ok2)
}

RunGrowthCheck(ct: mut ConcurrentTable[u64, u64], pool: &TrustedPool): vm.Error!u32 {
    // Start at capacity 8 and insert 200 keys -> growths 8->16->32->64->128->256->512 (6 growths).
    for i in 0..200 {
        if !(try ct.Insert(pool, Trunc[u64](i + 1), Trunc[u64]((i + 1) * 17))) {
            return 0
        }
    }
    gens := ct.Generation()
    if gens != 6 || ct.Cap() != 512 || ct.Len() != 200 || pool.RetiredCount() != Cast[int](gens) {
        return 0
    }

    for i in 0..200 {
        if v := ct.Get(Trunc[u64](i + 1)) {
            if v != Trunc[u64]((i + 1) * 17) {
                return 0
            }
        } else {
            return 0
        }
    }
    return gens
}

test "concurrent table growth retires replaced tables onto TrustedSpace until Teardown (L-215)" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()

    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()

    var ts := try TrustedSpace.New(&a, mut res_tbl, 11, 8 * 1024 * 1024)
    var pool := TrustedPool.New(mut ts, &res_tbl)

    var ct := ConcurrentTable[u64, u64].New(&pool, 8, HashU64, EqU64) else {
        pool.Close()
        _ = ts.Teardown(mut res_tbl)
        Assert(false)
        return
    }
    gens := RunGrowthCheck(mut ct, &pool) else { 0 }

    // Releasing ct frees only the active table; replaced tables remain on TrustedSpace's retired list until Teardown().
    ct.Release(&pool)
    Assert(gens == 6)
    Assert(pool.RetiredCount() == Cast[int](gens))
    pool.Close()
    Assert(ts.RetiredCount() == Cast[int](gens))
    Assert(ts.Teardown(mut res_tbl) == Cast[int](gens))
    Assert(res_tbl.LiveCount() == 0)
}

ConcurrentWriterRun(
    ct: &ConcurrentTable[u64, u64],
    pool: &TrustedPool,
    worker_id: int,
    writers_done: &atomic.Atomic[u32],
    errors: &atomic.Atomic[u32],
) {
    base := Trunc[u64](worker_id) *% 1000 +% 1
    // Insert 300 keys per writer (4 writers = 1200 keys, racing multiple growths from init_cap=16 -> 4096).
    for i in 0..300 {
        k := base +% Trunc[u64](i)
        v := k *% 13 +% 5
        _ = ct.Insert(pool, k, v) else {
            // acq_rel; pairs with Acquire in test assertion
            _ = errors.FetchAdd(1, atomic.AcqRel)
        }
    }
    // Remove every 5th key (60 keys per writer) and verify immediate lookup failure.
    var r := 0
    for r < 300 {
        k := base +% Trunc[u64](r)
        if !ct.Remove(k) {
            // acq_rel; pairs with Acquire in test assertion
            _ = errors.FetchAdd(1, atomic.AcqRel)
        }
        if bad := ct.Get(k) {
            _ = bad
            // acq_rel; pairs with Acquire in test assertion
            _ = errors.FetchAdd(1, atomic.AcqRel)
        }
        r += 5
    }
    // Update every 7th kept key and verify updated value.
    var u := 1
    for u < 300 {
        if (u % 5) != 0 {
            k := base +% Trunc[u64](u)
            new_v := k *% 29 +% 11
            inserted := ct.Insert(pool, k, new_v) else {
                // acq_rel; pairs with Acquire in test assertion
                _ = errors.FetchAdd(1, atomic.AcqRel)
                false
            }
            if inserted {
                // acq_rel; pairs with Acquire in test assertion
                _ = errors.FetchAdd(1, atomic.AcqRel)
            }
        }
        u += 7
    }
    // acq_rel; pairs with Acquire in ConcurrentReaderRun and test verification
    _ = writers_done.FetchAdd(1, atomic.AcqRel)
}

ConcurrentReaderRun(
    ct: &ConcurrentTable[u64, u64],
    reader_id: int,
    writers_done: &atomic.Atomic[u32],
    reads_done: &atomic.Atomic[u64],
    errors: &atomic.Atomic[u32],
) {
    var round: u64 = 0
    for {
        // Check keys from all 4 writers while writes and growths are in flight.
        for w in 0..4 {
            k := Trunc[u64](w) *% 1000 +% 1 +% ((round +% Trunc[u64](reader_id)) % 300)
            if v := ct.Get(k) {
                expected1 := k *% 13 +% 5
                expected2 := k *% 29 +% 11
                if v != expected1 && v != expected2 {
                    // acq_rel; pairs with Acquire in test assertion
                    _ = errors.FetchAdd(1, atomic.AcqRel)
                }
            }
        }
        // acq_rel; pairs with Acquire in test assertion
        _ = reads_done.FetchAdd(1, atomic.AcqRel)
        round = round +% 1
        // acquire; pairs with AcqRel FetchAdd in ConcurrentWriterRun
        if writers_done.Load(atomic.Acquire) >= 4 && round >= 200 {
            break
        }
    }
}

ConcurrentWriterCarrier(
    d_io: Io,
    ct: &ConcurrentTable[u64, u64],
    pool: &TrustedPool,
    worker_id: int,
    writers_done: &atomic.Atomic[u32],
    errors: &atomic.Atomic[u32],
) {
    scope s := d_io.Scope() {
        s.go ConcurrentWriterRun(ct, pool, worker_id, writers_done, errors)
    }
}

ConcurrentReaderCarrier(
    d_io: Io,
    ct: &ConcurrentTable[u64, u64],
    reader_id: int,
    writers_done: &atomic.Atomic[u32],
    reads_done: &atomic.Atomic[u64],
    errors: &atomic.Atomic[u32],
) {
    scope s := d_io.Scope() {
        s.go ConcurrentReaderRun(ct, reader_id, writers_done, reads_done, errors)
    }
}

test "8-carrier concurrent insert/lookup/remove stress test with readers racing multiple growths" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()

    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()

    var ts := try TrustedSpace.New(&a, mut res_tbl, 12, 16 * 1024 * 1024)
    var pool := TrustedPool.New(mut ts, &res_tbl)
    var ct := ConcurrentTable[u64, u64].New(&pool, 16, HashU64, EqU64) else {
        pool.Close()
        _ = ts.Teardown(mut res_tbl)
        Assert(false)
        return
    }

    writers_done := atomic.Atomic[u32].New(0)
    reads_done := atomic.Atomic[u64].New(0)
    errors := atomic.Atomic[u32].New(0)

    scope sh := sys.io.Scope() {
        // 4 writer carriers + 4 reader carriers = 8 dedicated carriers racing concurrently.
        for w in 0..4 {
            dw := runtime.Dedicated(sys.io)
            sh.go ConcurrentWriterCarrier(dw, &ct, &pool, w, &writers_done, &errors)
        }
        for r in 0..4 {
            dr := runtime.Dedicated(sys.io)
            sh.go ConcurrentReaderCarrier(dr, &ct, r, &writers_done, &reads_done, &errors)
        }
    }

    // acquire; pairs with AcqRel FetchAdd in workers
    Assert(writers_done.Load(atomic.Acquire) == 4)
    // acquire; pairs with AcqRel FetchAdd in workers
    Assert(errors.Load(atomic.Acquire) == 0)
    // acquire; pairs with AcqRel FetchAdd in readers
    Assert(reads_done.Load(atomic.Acquire) >= 800)

    // Verify multiple table growths occurred and all replaced tables sit on TrustedSpace's retired list.
    gens := ct.Generation()
    Assert(gens >= 5)
    Assert(ct.Len() == 960) // 4 * (300 - 60)
    Assert(pool.RetiredCount() == Cast[int](gens))

    // Verify every single kept key has its exact expected value and every removed key fails lookup.
    for w in 0..4 {
        base := Trunc[u64](w) *% 1000 +% 1
        for i in 0..300 {
            k := base +% Trunc[u64](i)
            if (i % 5) == 0 {
                if bad := ct.Get(k) {
                    _ = bad
                    Assert(false)
                }
            } else {
                expected := if ((i - 1) % 7) == 0 && i >= 1 { k *% 29 +% 11 } else { k *% 13 +% 5 }
                if got := ct.Get(k) {
                    Assert(got == expected)
                } else {
                    Assert(false)
                }
            }
        }
    }

    ct.Release(&pool)
    Assert(pool.RetiredCount() == Cast[int](gens))
    pool.Close()
    Assert(ts.RetiredCount() == Cast[int](gens))
    Assert(ts.Teardown(mut res_tbl) == Cast[int](gens))
    Assert(res_tbl.LiveCount() == 0)
}

test "concurrent table compacts tombstone-saturated tables without infinite probe loops" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()

    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()

    var ts := try TrustedSpace.New(&a, mut res_tbl, 13, 4 * 1024 * 1024)
    var pool := TrustedPool.New(mut ts, &res_tbl)
    var ct := ConcurrentTable[u64, u64].New(&pool, 8, HashCollideZero, EqU64) else {
        pool.Close()
        _ = ts.Teardown(mut res_tbl)
        Assert(false)
        return
    }

    // Repeatedly insert and delete keys on capacity-8 table to saturate tombstones and trigger compaction without doubling.
    for round in 0..10 {
        for i in 0..3 {
            k := Trunc[u64](round * 10 + i)
            _ = ct.Insert(&pool, k, k *% 3 +% 1) else {
                Assert(false)
                ct.Release(&pool)
                pool.Close()
                _ = ts.Teardown(mut res_tbl)
                return
            }
        }
        for i in 0..3 {
            k := Trunc[u64](round * 10 + i)
            Assert(ct.Remove(k))
            if bad := ct.Get(k) {
                _ = bad
                Assert(false)
            }
        }
    }
    Assert(ct.Len() == 0)
    // Compaction keeps capacity at 8 (since live == 0) while resetting tombstones and bumping generation.
    Assert(ct.Cap() == 8)
    Assert(ct.Generation() >= 1)
    Assert(ct.Tombstones() < 8)

    ct.Release(&pool)
    pool.Close()
    _ = ts.Teardown(mut res_tbl)
}

ZeroHashRaceWorker(
    d_io: Io,
    ct: &ConcurrentTable[u64, u64],
    pool: &TrustedPool,
    worker_id: int,
    errors: &atomic.Atomic[u32],
) {
    scope s := d_io.Scope() {
        s.go ZeroHashRaceRun(ct, pool, worker_id, errors)
    }
}

ZeroHashRaceRun(
    ct: &ConcurrentTable[u64, u64],
    pool: &TrustedPool,
    worker_id: int,
    errors: &atomic.Atomic[u32],
) {
    // Keys 0..3 use hashes 0, 8, 16, 24 so all collide at bucket 0 in cap=8 while holding distinct writer stripes (0, 8, 16, 24).
    for iter in 0..200 {
        k := Trunc[u64]((worker_id + iter) % 4)
        h := k *% 8
        res := ct.InsertIfAbsentWithHash(pool, k, k +% 100, h) else {
            // acq_rel; pairs with Acquire in test assertion
            _ = errors.FetchAdd(1, atomic.AcqRel)
            (inserted: false, value: 0)
        }
        if !res.inserted && res.value != (k +% 100) {
            // acq_rel; pairs with Acquire in test assertion
            _ = errors.FetchAdd(1, atomic.AcqRel)
        }
        if (iter % 3) == 0 {
            _ = ct.RemoveWithHash(k, h)
        }
        if v := ct.GetWithHash(k, h) {
            if v != (k +% 100) {
                // acq_rel; pairs with Acquire in test assertion
                _ = errors.FetchAdd(1, atomic.AcqRel)
            }
        }
    }
}

test "concurrent table cross-stripe InsertIfAbsent/Remove/Get with key 0 and hash 0 never tears" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()

    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()

    var ts := try TrustedSpace.New(&a, mut res_tbl, 14, 4 * 1024 * 1024)
    var pool := TrustedPool.New(mut ts, &res_tbl)
    var ct := ConcurrentTable[u64, u64].New(&pool, 8, HashCollideZero, EqU64) else {
        pool.Close()
        _ = ts.Teardown(mut res_tbl)
        Assert(false)
        return
    }
    errors := atomic.Atomic[u32].New(0)
    scope sh := sys.io.Scope() {
        for w in 0..8 {
            dw := runtime.Dedicated(sys.io)
            sh.go ZeroHashRaceWorker(dw, &ct, &pool, w, &errors)
        }
    }
    // acquire; pairs with AcqRel FetchAdd in ZeroHashRaceRun
    Assert(errors.Load(atomic.Acquire) == 0)
    ct.Release(&pool)
    pool.Close()
    _ = ts.Teardown(mut res_tbl)
}

test "concurrent table compare-and-remove removes only the expected value (F28)" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try TrustedSpace.New(&a, mut res_tbl, 11, 1_048_576)
    {
        var pool := TrustedPool.New(mut ts, &res_tbl)
        defer pool.Close()
        var ct := ConcurrentTable[u64, u64].New(&pool, 16, HashCollideZero, EqU64).Must()

        _ = ct.Insert(&pool, 7, 70).Must()
        _ = ct.Insert(&pool, 8, 80).Must()
        // A free that read value 70 and lost the race to a re-insert of 71 leaves the newer entry (F28).
        _ = ct.Insert(&pool, 7, 71).Must()
        Assert(!ct.CompareAndRemove(7, 70) && ct.Get(7).Must() == 71 && ct.Len() == 2)
        // The expected value removes it: tombstone tag, every lookup fails, the probe chain still finds 8.
        Assert(ct.CompareAndRemove(7, 71) && ct.Get(7).IsNone() && ct.Get(8).Must() == 80 && ct.Len() == 1)
        Assert(ct.SlotTagAt(0) == SlotTagTombstone && ct.Tombstones() == 1)
        Assert(!ct.CompareAndRemove(7, 71) && !ct.CompareAndRemove(9, 90))
        // A plain remove still removes whatever value the key holds.
        Assert(ct.Remove(8) && ct.Len() == 0)

        ct.Release(&pool)
    }
    _ = ts.Teardown(mut res_tbl)
}
