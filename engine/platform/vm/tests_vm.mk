// Why: Verifies `Reservation`, `ReservationTable`, `TrustedTable`, `CarrierTable`, and the single-engine atomic guard.
// What: Nine `test` blocks covering commit/protect/decommit/release, per-cluster table cleanup, masked `TrustedTable` indexing/growth across carriers, carrier reuse, and `TryAcquireEngine`.
// How: Exercises single-threaded edge cases and multi-carrier concurrent `TrustedTable.Set` vs `Grow` to confirm zero torn reads.

import std.atomic
import std.raw
import std.runtime

struct SampleEntry {
    tag: u32
    payload: u32
}

struct WideEntry {
    tag: u64
    a: u64
    b: u64
}

test "vm layer and reservation region commit protect decommit release" {
    Assert(Layer() == 4)

    r := Reservation.ReserveRegion(131072) else {
        Assert(false)
        return
    }
    defer r.Release()

    Assert(!r.IsNative())
    Assert(r.Size() == 131072)
    Assert((r.Base() & 65535) == 0)

    try r.Commit(0, BlockBytes)
    if QuerySupported() {
        q_rw := r.QueryPage(0)
        Assert(q_rw.ok && q_rw.is_committed && q_rw.prot == 2)
    }

    // Write sentinel, toggle Read -> None -> ReadWrite, decommit, recommit -> reads 0.
    unsafe "invariant: [0, BlockBytes) was committed read-write above; established by: r.Commit above" {
        raw.Write[u8](raw.FromAddr[u8](Trunc[uint](r.Base())), 0xA5)
    }
    try r.Protect(0, BlockBytes, Prot.Read)
    var b: u8 = 0
    unsafe "invariant: [0, BlockBytes) is committed read-only; established by: r.Protect above" {
        b = raw.Read[u8](raw.FromAddr[u8](Trunc[uint](r.Base())))
    }
    Assert(b == 0xA5)

    try r.Protect(0, BlockBytes, Prot.None)
    try r.Protect(0, BlockBytes, Prot.ReadWrite)
    try r.Decommit(0, BlockBytes)
    if QuerySupported() {
        q_decom := r.QueryPage(0)
        Assert(q_decom.ok && q_decom.is_reserved && !q_decom.is_committed && q_decom.prot == 0)
    }
    try r.Commit(0, BlockBytes)
    unsafe "invariant: [0, BlockBytes) was recommitted read-write and zero-filled by OS; established by: r.Commit above" {
        b = raw.Read[u8](raw.FromAddr[u8](Trunc[uint](r.Base())))
    }
    Assert(b == 0)

    // Misaligned / out-of-range calls return status errors, never panic.
    var bad := false
    r.Commit(1, PageBytes) else { bad = true }
    Assert(bad)
    bad = false
    r.Commit(131072, PageBytes) else { bad = true }
    Assert(bad)
}

test "vm reservation table tracks and releases by cluster" (sys: &System) {
    var tbl := ReservationTable.New(sys.arena)
    defer tbl.Close()

    h1 := tbl.Reserve(1, 65536, false) else {
        Assert(false)
        return
    }
    h2 := tbl.Reserve(1, 65536, true) else {
        Assert(false)
        return
    }
    h3 := tbl.Reserve(2, 65536, false) else {
        Assert(false)
        return
    }
    Assert(tbl.LiveCount() == 3)

    try tbl.Commit(h1, 0, PageBytes)
    try tbl.Commit(h2, 0, PageBytes)
    try tbl.Decommit(h1, 0, PageBytes)
    try tbl.Decommit(h2, 0, PageBytes)

    // Forged handle with mismatched cluster_id is rejected.
    bad_h := ReservationHandle(slot: h1.slot, epoch: h1.epoch, cluster_id: 99, base: h1.base, size: h1.size, is_native: h1.is_native)
    var bad_commit := false
    tbl.Commit(bad_h, 0, PageBytes) else { bad_commit = true }
    Assert(bad_commit)
    Assert(!tbl.Release(bad_h))

    // Release cluster 1: releases h1 and h2, leaves h3 live.
    Assert(tbl.ReleaseCluster(1) == 2)
    Assert(tbl.LiveCount() == 1)
    Assert(!tbl.Release(h1))

    // Release cluster 2.
    Assert(tbl.Release(h3))
    Assert(tbl.LiveCount() == 0)
}

test "vm TrustedTable masked Get never hits uncommitted pages and Grow doubles" {
    free := SampleEntry(tag: 0, payload: 0xDEAD)
    // Reserve 4096 entries (32 KiB = 8 pages), start with 512 entries (4 KiB = 1 page committed).
    var tt := TrustedTable[SampleEntry].New(4096, 512, free) else {
        Assert(false)
        return
    }
    defer tt.Release()

    Assert(tt.CommittedLen() == 512)
    Assert(tt.MaxLen() == 4096)

    // Page at entry 1024 (offset 8 KiB) must still be uncommitted (MEM_RESERVE on Windows).
    if QuerySupported() {
        q_uncom := tt.QueryPage(1024)
        Assert(q_uncom.ok && q_uncom.is_reserved && !q_uncom.is_committed && q_uncom.prot == 0)
        // Out-of-bounds entry index past max_entries returns ok == false.
        Assert(!tt.QueryPage(4096).ok)
    }

    Assert(tt.Set(7, SampleEntry(tag: 1, payload: 777)))
    Assert(!tt.Set(512, SampleEntry(tag: 2, payload: 888)))

    // In-range Get returns stored entry.
    e7 := tt.Get(7)
    Assert(e7.tag == 1 && e7.payload == 777)

    // Out-of-range indices mask into [0, 512): 512 + 7 -> 7; 0xFFFF_FFFF -> 511 (free-tagged).
    e_wrap := tt.Get(519)
    Assert(e_wrap.tag == 1 && e_wrap.payload == 777)
    e_max := tt.Get(0xFFFF_FFFF)
    Assert(e_max.tag == 0 && e_max.payload == 0xDEAD)

    // Grow doubles committed size: 512 -> 1024 -> 2048 -> 4096.
    n1 := tt.Grow(free) else {
        Assert(false)
        return
    }
    Assert(n1 == 1024 && tt.CommittedLen() == 1024)
    Assert(tt.Get(519).tag == 0 && tt.Get(519).payload == 0xDEAD)
    Assert(tt.Set(1023, SampleEntry(tag: 3, payload: 1023)))
    Assert(tt.Get(1023).tag == 3 && tt.Get(2047).tag == 3)

    n2 := tt.Grow(free) else {
        Assert(false)
        return
    }
    Assert(n2 == 2048)
    n3 := tt.Grow(free) else {
        Assert(false)
        return
    }
    Assert(n3 == 4096)
    // Further Grow past max_entries returns OutOfMemory, never panics.
    var grew_past := true
    _ = tt.Grow(free) else { grew_past = false }
    Assert(!grew_past)

    // Non-power-of-two entry size (24 bytes) with init_entries = 1 grows cleanly across page boundaries.
    wfree := WideEntry(tag: 0xAA, a: 1, b: 2)
    var wt := TrustedTable[WideEntry].New(512, 1, wfree) else {
        Assert(false)
        return
    }
    defer wt.Release()
    Assert(wt.Get(0).tag == 0xAA && wt.Get(999).tag == 0xAA)
    Assert(wt.Set(0, WideEntry(tag: 0xBB, a: 3, b: 4)))
    Assert(wt.Get(12345).tag == 0xBB)
    var g := 0
    for g < 9 {
        _ = wt.Grow(wfree) else {
            Assert(false)
            return
        }
        g += 1
    }
    Assert(wt.CommittedLen() == 512)
    Assert(wt.Get(511).tag == 0xAA)
}

test "vm TrustedTable entry addresses: EntryAddr masks, ExactEntryAddr refuses past the committed length" {
    var tt := TrustedTable[WideEntry].New(1024, 16, WideEntry(tag: 0, a: 0, b: 0)) else {
        Assert(false)
        return
    }
    defer tt.Release()
    base := tt.EntryAddr(0)
    Assert(tt.EntryAddr(5) == base +% 120 && tt.EntryAddr(16 +% 5) == tt.EntryAddr(5))
    Assert(tt.EntryAddr(0xFFFF_FFFF) == base +% (15 *% 24))
    Assert(tt.ExactEntryAddr(15).Must() == tt.EntryAddr(15) && tt.ExactEntryAddr(16).IsNone())
    _ = tt.Grow(WideEntry(tag: 0, a: 0, b: 0)) else {
        Assert(false)
        return
    }
    Assert(tt.ExactEntryAddr(16).Must() == base +% (16 *% 24) && tt.ExactEntryAddr(32).IsNone())
    // An index past the length that a mispredicted bound would let through is masked first.
    Assert(tt.ExactEntryAddr(0xFFFF_FFFF).IsNone() && tt.ExactEntryAddr(31).Must() == tt.EntryAddr(31 +% 32))
}

test "vm TrustedTable entries of 1, 2 and 4 bytes are set, grown and read whole (Q3)" {
    var t8 := TrustedTable[u8].New(4096, 16, 0xA5) else {
        Assert(false)
        return
    }
    defer t8.Release()
    var t16 := TrustedTable[u16].New(4096, 16, 0xBEEF) else {
        Assert(false)
        return
    }
    defer t16.Release()
    var t32 := TrustedTable[u32].New(4096, 16, 0xDEAD_BEEF) else {
        Assert(false)
        return
    }
    defer t32.Release()
    Assert(t8.Set(3, 0x5A) && t16.Set(3, 0x1234) && t32.Set(3, 0x0BAD_F00D))
    Assert(t8.Get(3) == 0x5A && t16.Get(3) == 0x1234 && t32.Get(3) == 0x0BAD_F00D)
    // Masked reads alias index 3, and a neighbour keeps the free entry: each store wrote its own width only.
    Assert(t8.Get(19) == 0x5A && t16.Get(19) == 0x1234 && t32.Get(19) == 0x0BAD_F00D)
    Assert(t8.Get(4) == 0xA5 && t16.Get(2) == 0xBEEF && t32.Get(4) == 0xDEAD_BEEF)
    _ = t8.Grow(0xA5) else {
        Assert(false)
        return
    }
    _ = t16.Grow(0xBEEF) else {
        Assert(false)
        return
    }
    _ = t32.Grow(0xDEAD_BEEF) else {
        Assert(false)
        return
    }
    Assert(t8.Get(19) == 0xA5 && t16.Get(31) == 0xBEEF && t32.Get(16) == 0xDEAD_BEEF && t32.Get(3) == 0x0BAD_F00D)
}

test "vm TrustedTable GrowZeroed publishes committed entries that read zero, for an all-zero free entry" {
    zero := WideEntry(tag: 0, a: 0, b: 0)
    var tt := TrustedTable[WideEntry].New(1 << 16, 16, zero) else {
        Assert(false)
        return
    }
    defer tt.Release()
    Assert(tt.Set(15, WideEntry(tag: 7, a: 8, b: 9)))
    // 16 -> 2048 entries: 48 KiB, so most of it on pages this growth commits.
    for _ in 0..7 {
        _ = tt.GrowZeroed() else {
            Assert(false)
            return
        }
    }
    Assert(tt.CommittedLen() == 2048 && tt.Get(15).tag == 7)
    if QuerySupported() {
        Assert(tt.QueryPage(2047).is_committed && !tt.QueryPage(4096).is_committed)
    }
    // The entries past the old length read the free entry, the tail of the first page and the new pages alike.
    Assert(tt.Get(16).tag == 0 && tt.Get(170).a == 0 && tt.Get(2047).b == 0 && tt.Get(2048 +% 15).tag == 7)
    Assert(tt.Set(2047, WideEntry(tag: 1, a: 2, b: 3)) && tt.Get(0xFFFF_FFFF).tag == 1)
}

/// A word-sized entry whose two halves always agree, so a torn read shows as halves that differ.
WordPattern(i: u32, round: u32): u64 {
    v := u64(i *% 0x9E37 +% round) | 1
    return v | (v << 32)
}

/// The race test's free entry: nonzero, so a read of a slot published before its initialization (fresh pages read 0)
/// fails, and its halves differ, so no pattern equals it.
const RaceFreeEntry: u64 = 0xF4EE_0000_0000_0001

/// Reads random entries while the writer sets and grows; each read is the free entry or a whole pattern.
TableReaderRun(tt: &TrustedTable[u64], seed: u32, done: &atomic.Atomic[u32], errors: &atomic.Atomic[u32]) {
    var x := seed | 1
    for {
        // acquire; pairs with the writer's release store after its last Set
        stop := done.Load(atomic.Acquire) != 0
        for _ in 0..256 {
            x = x ^ (x << 13)
            x = x ^ (x >> 17)
            x = x ^ (x << 5)
            v := tt.Get(x)
            if v != RaceFreeEntry && (v == 0 || Trunc[u32](v) != Trunc[u32](v >> 32)) {
                // acq_rel; pairs with the acquire load after the scope joins
                _ = errors.FetchAdd(1, atomic.AcqRel)
            }
        }
        if stop {
            return
        }
    }
}

TableReaderCarrier(d_io: Io, tt: &TrustedTable[u64], seed: u32, done: &atomic.Atomic[u32], errors: &atomic.Atomic[u32]) {
    scope s := d_io.Scope() {
        s.go TableReaderRun(tt, seed, done, errors)
    }
}

/// The one writer: sets every committed entry over several rounds and grows the table through `&`.
TableWriterRun(tt: &TrustedTable[u64], done: &atomic.Atomic[u32], errors: &atomic.Atomic[u32]) {
    for round in 0..u32(8) {
        for i in 0..tt.CommittedLen() {
            if !tt.Set(i, WordPattern(i, round)) {
                // acq_rel; pairs with the acquire load after the scope joins
                _ = errors.FetchAdd(1, atomic.AcqRel)
            }
        }
        if tt.CommittedLen() < tt.MaxLen() {
            _ = tt.Grow(RaceFreeEntry) else {
                // acq_rel; as above
                _ = errors.FetchAdd(1, atomic.AcqRel)
            }
        }
    }
    // release; pairs with the readers' acquire load
    done.Store(1, atomic.Release)
}

TableWriterCarrier(d_io: Io, tt: &TrustedTable[u64], done: &atomic.Atomic[u32], errors: &atomic.Atomic[u32]) {
    scope s := d_io.Scope() {
        s.go TableWriterRun(tt, done, errors)
    }
}

test "vm TrustedTable grows through a shared reference while readers on other carriers race Set (Q3)" (sys: &System) {
    tt := TrustedTable[u64].New(1 << 16, 512, RaceFreeEntry) else {
        Assert(false)
        return
    }
    done := atomic.Atomic[u32].New(0)
    errors := atomic.Atomic[u32].New(0)
    scope sh := sys.io.Scope() {
        sh.go TableWriterCarrier(runtime.Dedicated(sys.io), &tt, &done, &errors)
        for r in 0..4 {
            sh.go TableReaderCarrier(runtime.Dedicated(sys.io), &tt, Trunc[u32](r +% 1) *% 0x2545_F491, &done, &errors)
        }
    }
    // acquire; pairs with the tasks' AcqRel FetchAdd
    Assert(errors.Load(atomic.Acquire) == 0)
    // Seven growths took 512 entries to 2^16, and the eighth round set every one.
    Assert(tt.CommittedLen() == (1 << 16) && tt.Get(65535) == WordPattern(65535, 7) && tt.Get(7) == WordPattern(7, 7))
    tt.Release()
}

SetRanFlag(out: mut int) {
    *out = 1
}

test "vm CarrierTable creates once per kind and reuses" (sys: &System) {
    r1 := CarrierTable.Acquire(sys.io, CarrierKind.Watchdog) else {
        Assert(false)
        return
    }
    Assert(r1.created)
    r2 := CarrierTable.Acquire(sys.io, CarrierKind.Watchdog) else {
        Assert(false)
        return
    }
    Assert(!r2.created)

    g1 := CarrierTable.Acquire(sys.io, CarrierKind.GcHelper0) else {
        Assert(false)
        return
    }
    Assert(g1.created)
    g2 := CarrierTable.Acquire(sys.io, CarrierKind.GcHelper0) else {
        Assert(false)
        return
    }
    Assert(!g2.created)

    var ran := 0
    scope s := r2.ded.Scope() {
        s.go SetRanFlag(mut ran)
    }
    Assert(ran == 1)

    var ran_gc := 0
    scope s2 := g2.ded.Scope() {
        s2.go SetRanFlag(mut ran_gc)
    }
    Assert(ran_gc == 1)
}

test "vm one-engine atomic guard acquires once, rejects second, releases cleanly" {
    Assert(!IsEngineAlive())
    Assert(TryAcquireEngine())
    Assert(IsEngineAlive())
    Assert(!TryAcquireEngine())
    ReleaseEngine()
    Assert(!IsEngineAlive())
    Assert(TryAcquireEngine())
    ReleaseEngine()
    Assert(!IsEngineAlive())
}
