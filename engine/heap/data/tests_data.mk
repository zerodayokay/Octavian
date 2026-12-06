// Why: verifies data-cage allocation, resizing, detach/transfer semantics, reference counting, sweeping, pressure triggers, and concurrent cluster `Stores` safety.
// What: unit and concurrency tests covering `BackingStoreTable`, `Slabs`, `RunAlloc`, `Stores`, `Account`, and `cage` data bulk operations.
// How: reserves isolated Compact cluster cages for single-agent and multi-task scenarios and asserts byte accounting, memory bounds, and zero leaks.

import cage
import oct_platform.vm
import std.atomic
import std.mem
import trusted

const Kib: u64 = 1024
const Mib: u64 = 1_048_576

// The first page of a run of `n` pages, 0 when there is none.
TakeOr0(r: mut RunAlloc, n: u32): u32 {
    return r.Take(n) else {
        return 0
    }
}

test "C13 table: index 0 never handed out, growth, free list and generations, masked reads" {
    var t := trusted.BackingStoreTable.New(8, 2) else {
        Assert(false)
        return
    }
    defer t.Release()
    var e := trusted.EmptyBackingStore
    e.flags = trusted.StoreFlagLive
    var i: u32 = 1
    for i <= 5 {
        e.byte_len = u64(i) *% 10
        idx := t.Insert(e) else {
            Assert(false)
            return
        }
        Assert(idx.raw == i)
        i = i +% 1
    }
    Assert(t.CommittedLen() == 8 && t.LiveCount() == 5 && t.ByteLength(trusted.NoStore) == 0)
    // A masked read: index 9 reads entry 1 (9 & 7), never past the committed entries.
    Assert(t.ByteLength(trusted.StoreIndex(raw: 9)) == 10 && t.ByteLength(trusted.StoreIndex(raw: 0xFFFF_FFFF)) == 0)
    three := trusted.StoreIndex(raw: 3)
    Assert(t.Remove(three) && !t.Remove(three) && !t.Remove(trusted.NoStore))
    Assert(t.ByteLength(three) == 0 && t.Generation(three) == 1 && t.Flags(three) == 0)
    e.byte_len = 99
    again := t.Insert(e) else {
        Assert(false)
        return
    }
    Assert(again.raw == 3 && t.ByteLength(three) == 99 && t.Generation(three) == 1)
    // Update writes the length last; SetByteLength writes only it, never past the maximum (a slot's class bytes past it
    // are not zeroed on reuse) nor past the committed bytes.
    var upd := t.Get(three)
    upd.max_len = 500
    upd.byte_len = 400
    upd.committed = 512
    Assert(t.Update(three, upd) && t.ByteLength(three) == 400 && t.MaxByteLength(three) == 500)
    Assert(t.SetByteLength(three, 7) && t.View(three).byte_len == 7)
    Assert(!t.SetByteLength(three, 501) && !t.SetByteLength(three, 512) && t.ByteLength(three) == 7)
    Assert(t.SetByteLength(three, 500) && t.ByteLength(three) == 500)
    upd.max_len = 8192
    Assert(t.Update(three, upd) && !t.SetByteLength(three, 513) && t.SetByteLength(three, 512))
    Assert(!t.SetByteLength(trusted.NoStore, 7) && !t.Update(trusted.StoreIndex(raw: 6), upd))
    // Entries 6 and 7 fill the table; the eighth insert is OutOfMemory (index 0 is never handed out).
    _ = t.Insert(e) else {
        Assert(false)
        return
    }
    _ = t.Insert(e) else {
        Assert(false)
        return
    }
    var full := false
    match t.Insert(e) {
        ok(_) {}
        err(_) { full = true }
    }
    Assert(full && t.LiveCount() == 7)
    // The marker's byte.
    t.Mark(three, 5)
    Assert(t.MarkEpoch(three) == 5)
}

test "C13 entry layout: 64 bytes, offset and length first, all-zero empty entry" {
    Assert(trusted.BackingStoreSize == 64)
    Assert(trusted.OffStoreOffset == 0 && trusted.OffStoreByteLen == 8 && trusted.OffStoreMaxLen == 16)
    Assert(trusted.OffStoreReserved == 24 && trusted.OffStoreCommitted == 32 && trusted.OffStoreOwner == 40)
    Assert(trusted.OffStoreGeneration == 44 && trusted.OffStoreRefs == 48 && trusted.OffStoreFlags == 52)
    Assert(trusted.OffStoreClass == 53 && trusted.OffStoreMark == 54 && trusted.OffStoreNextFree == 56)
    Assert(mem.OffsetOf[trusted.StoreView]("byte_len") == 8)
    Assert(trusted.NoStore.raw == 0)
}

test "XM1 a store per size class: class, alignment, zero bytes, reuse zeroed" (sys: &System) {
    var rt := vm.ReservationTable.New(sys.arena)
    defer rt.Close()
    c := cage.Cage.Reserve(mut rt, 1, vm.ClusterPreset.Compact, 0) else {
        Assert(false)
        return
    }
    defer c.Release(mut rt)
    var st := Stores.New(sys.arena, &c, 4096) else {
        Assert(false)
        return
    }
    defer st.Close()

    var k: u8 = 0
    for k < 9 {
        size := ClassBytes(k)
        idx := st.Allocate(&c, &rt, 1, size) else {
            Assert(false)
            return
        }
        e := st.Table().Get(idx)
        Assert(e.class == k && e.reserved == size && e.committed == size && e.byte_len == size)
        Assert((e.offset & (size -% 1)) == 0)
        Assert(e.offset >= u64(DataLowGuardPages) *% DataPageBytes)
        Assert(c.DataLoad8(e.offset) == 0 && c.DataLoad8(e.offset +% size -% 1) == 0)
        // Dirty the slot, free it, and take it again: the reused slot reads zero.
        c.DataStore64(e.offset, 0xDEAD_BEEF_0102_0304)
        c.DataStore8(e.offset +% size -% 1, 0x5A)
        Assert(st.Detach(&c, &rt, idx))
        Assert(st.Sweep(&c, &rt, 1) == 0)
        st.SetMarkEpoch(1, k +% 1) else {
            Assert(false)
        }
        Assert(st.Sweep(&c, &rt, 1) >= 1)
        again := st.Allocate(&c, &rt, 1, size) else {
            Assert(false)
            return
        }
        Assert(st.Table().Offset(again) == e.offset)
        Assert(c.DataLoad64(e.offset) == 0 && c.DataLoad8(e.offset +% size -% 1) == 0)
        k = k +% 1
    }
    // A 1-byte and a 17-byte store take classes 16 and 32; a 0-byte store owns no bytes.
    one := st.Allocate(&c, &rt, 1, 1) else {
        Assert(false)
        return
    }
    Assert(st.Table().Get(one).class == 0)
    odd := st.Allocate(&c, &rt, 1, 17) else {
        Assert(false)
        return
    }
    Assert(st.Table().Get(odd).class == 1)
    empty := st.Allocate(&c, &rt, 1, 0) else {
        Assert(false)
        return
    }
    Assert(st.Table().Get(empty).class == trusted.StoreClassNone && st.Table().ByteLength(empty) == 0)
    Assert(st.Slots().SlabCount() == 9)
}

test "XM1 a store per page run: page aligned, committed to its pages, decommitted space reused" (sys: &System) {
    var rt := vm.ReservationTable.New(sys.arena)
    defer rt.Close()
    c := cage.Cage.Reserve(mut rt, 1, vm.ClusterPreset.Compact, 0) else {
        Assert(false)
        return
    }
    defer c.Release(mut rt)
    var st := Stores.New(sys.arena, &c, 4096) else {
        Assert(false)
        return
    }
    defer st.Close()

    sizes: [4]u64 = [4097, 64 * Kib, Mib + 1, 16 * Mib]
    for i in 0..4 {
        n := sizes[i]
        idx := st.Allocate(&c, &rt, 1, n) else {
            Assert(false)
            return
        }
        e := st.Table().Get(idx)
        pages := (n +% 4095) & ~u64(4095)
        Assert(e.class == trusted.StoreClassPageRun && e.reserved == pages && e.committed == pages)
        Assert((e.offset & 4095) == 0 && e.byte_len == n && e.max_len == n)
        Assert(c.DataLoad8(e.offset +% n -% 1) == 0)
        c.DataStore8(e.offset +% n -% 1, 7)
        Assert(c.DataLoad8(e.offset +% n -% 1) == 7)
        Assert(st.AccountOf(1).committed >= pages)
    }
    Assert(st.AccountOf(1).committed == 8192 + 64 * Kib + (Mib + 4096) + 16 * Mib)
    // Free everything; the run allocator folds it all back into the never-used tail.
    st.SetMarkEpoch(1, 1) else {
        Assert(false)
    }
    Assert(st.Sweep(&c, &rt, 1) == 4)
    Assert(st.AccountOf(1).committed == 0)
    Assert(st.Runs().FreeRunCount() == 0 && st.Runs().BumpPage() == DataLowGuardPages)
    // A new run reuses the decommitted space, and reads zero.
    idx := st.Allocate(&c, &rt, 1, 4097) else {
        Assert(false)
        return
    }
    e := st.Table().Get(idx)
    Assert(e.offset == u64(DataLowGuardPages) *% DataPageBytes)
    Assert(c.DataLoad8(e.offset +% 4096) == 0)
}

test "XM1 run allocator: best fit and coalescing of both neighbours" (sys: &System) {
    var r := RunAlloc.New(sys.arena, 1 << 30)
    a := r.Take(4) else {
        Assert(false)
        return
    }
    b := r.Take(8) else {
        Assert(false)
        return
    }
    d := r.Take(2) else {
        Assert(false)
        return
    }
    e := r.Take(1) else {
        Assert(false)
        return
    }
    Assert(a == DataLowGuardPages && b == a + 4 && d == b + 8 && e == d + 2)
    Assert(r.Give(a, 4) && r.Give(d, 2))
    Assert(r.FreeRunCount() == 2)
    // Best fit: a 2-page request takes the 2-page hole, not the 4-page one.
    Assert(TakeOr0(mut r, 2) == d)
    Assert(r.Give(d, 2))
    // Freeing b joins a, b and d into one run of 14 pages.
    Assert(r.Give(b, 8))
    Assert(r.FreeRunCount() == 1)
    Assert(TakeOr0(mut r, 14) == a)
    Assert(r.Give(a, 14))
    // Freeing e, the run below the bump page, folds everything back into the tail.
    Assert(r.Give(e, 1))
    Assert(r.FreeRunCount() == 0 && r.BumpPage() == DataLowGuardPages)
    // Past the data cage: none.
    Assert(TakeOr0(mut r, 0xFFFF_FFF0) == 0)
}

test "XM1 a growable store is reserved at its maximum, committed as it grows, and never moves" (sys: &System) {
    var rt := vm.ReservationTable.New(sys.arena)
    defer rt.Close()
    c := cage.Cage.Reserve(mut rt, 1, vm.ClusterPreset.Compact, 0) else {
        Assert(false)
        return
    }
    defer c.Release(mut rt)
    var st := Stores.New(sys.arena, &c, 4096) else {
        Assert(false)
        return
    }
    defer st.Close()

    idx := st.AllocateWith(&c, &rt, 1, 100, 8 * Mib, trusted.StoreFlagResizable) else {
        Assert(false)
        return
    }
    e0 := st.Table().Get(idx)
    Assert(e0.reserved == 8 * Mib && e0.committed == 4096 && e0.byte_len == 100)
    Assert(st.AccountOf(1).committed == 4096 && st.AccountOf(1).reserved_uncommitted == 8 * Mib - 4096)
    if vm.QuerySupported() {
        q := rt.QueryPage(c.DataHandle(), e0.offset +% 4096)
        Assert(q.ok && !q.is_committed)
    }
    c.DataStore8(e0.offset +% 99, 9)
    // Grow to 3 MiB: same offset, pages committed, the old byte kept, the new ones zero.
    st.Resize(&c, &rt, idx, 3 * Mib) else {
        Assert(false)
        return
    }
    e1 := st.Table().Get(idx)
    Assert(e1.offset == e0.offset && e1.byte_len == 3 * Mib && e1.committed == 3 * Mib)
    Assert(c.DataLoad8(e0.offset +% 99) == 9 && c.DataLoad8(e0.offset +% 3 * Mib -% 1) == 0)
    Assert(st.AccountOf(1).committed == 3 * Mib && st.AccountOf(1).reserved_uncommitted == 5 * Mib)
    // Shrink, dirtying nothing, then write past the new length's page-in and regrow: the regrown bytes read zero.
    c.DataStore8(e0.offset +% 2 * Mib, 0x77)
    st.Resize(&c, &rt, idx, 50) else {
        Assert(false)
        return
    }
    Assert(st.Table().ByteLength(idx) == 50 && st.Table().Offset(idx) == e0.offset)
    st.Resize(&c, &rt, idx, 8 * Mib) else {
        Assert(false)
        return
    }
    Assert(c.DataLoad8(e0.offset +% 99) == 0 && c.DataLoad8(e0.offset +% 2 * Mib) == 0)
    Assert(st.Table().Offset(idx) == e0.offset && st.Table().Get(idx).committed == 8 * Mib)
    // Past the maximum: RangeError, nothing changed.
    var past := false
    st.Resize(&c, &rt, idx, 8 * Mib + 1) else {
        past = true
    }
    Assert(past && st.Table().ByteLength(idx) == 8 * Mib)
    // A fixed store does not resize; a small resizable store grows inside its slot.
    fixed := st.Allocate(&c, &rt, 1, 64) else {
        Assert(false)
        return
    }
    var refused := false
    st.Resize(&c, &rt, fixed, 32) else {
        refused = true
    }
    Assert(refused)
    small := st.AllocateWith(&c, &rt, 1, 0, 1000, trusted.StoreFlagResizable) else {
        Assert(false)
        return
    }
    s0 := st.Table().Offset(small)
    c.DataStore8(s0, 1)
    st.Resize(&c, &rt, small, 1000) else {
        Assert(false)
        return
    }
    Assert(st.Table().Offset(small) == s0 && st.Table().Get(small).class == 6)
}

test "XM1 caps: a store past 4 GiB, and reserved space past an agent's eighth of the cage, are RangeErrors" (sys: &System) {
    var rt := vm.ReservationTable.New(sys.arena)
    defer rt.Close()
    c := cage.Cage.Reserve(mut rt, 1, vm.ClusterPreset.Compact, 0) else {
        Assert(false)
        return
    }
    defer c.Release(mut rt)
    var st := Stores.New(sys.arena, &c, 4096) else {
        Assert(false)
        return
    }
    defer st.Close()

    var big := false
    match st.Allocate(&c, &rt, 1, MaxStoreBytes + 1) {
        ok(_) {}
        err(_) { big = true }
    }
    Assert(big)
    // Compact's data cage is 64 GiB, so an agent may hold 8 GiB reserved and uncommitted: two empty 4 GiB stores.
    var n: u32 = 0
    var capped := false
    for n < 3 {
        match st.AllocateWith(&c, &rt, 1, 0, MaxStoreBytes, trusted.StoreFlagResizable) {
            ok(_) { n = n +% 1 }
            err(_) {
                capped = true
                break
            }
        }
    }
    Assert(capped && n == 2)
    // Another agent has its own cap.
    match st.AllocateWith(&c, &rt, 2, 0, MaxStoreBytes, trusted.StoreFlagResizable) {
        ok(_) {}
        err(_) { Assert(false) }
    }
    // A fixed store's maximum must be its length.
    var mismatch := false
    match st.AllocateWith(&c, &rt, 1, 10, 20, 0) {
        ok(_) {}
        err(_) { mismatch = true }
    }
    Assert(mismatch)
}

test "XM2 detach: length 0 at the old index, bytes freed, entry freed by the sweep" (sys: &System) {
    var rt := vm.ReservationTable.New(sys.arena)
    defer rt.Close()
    c := cage.Cage.Reserve(mut rt, 1, vm.ClusterPreset.Compact, 0) else {
        Assert(false)
        return
    }
    defer c.Release(mut rt)
    var st := Stores.New(sys.arena, &c, 4096) else {
        Assert(false)
        return
    }
    defer st.Close()

    idx := st.Allocate(&c, &rt, 1, 2 * Mib) else {
        Assert(false)
        return
    }
    Assert(!st.Table().IsDetached(idx) && st.Table().ByteLength(idx) == 2 * Mib)
    Assert(st.Detach(&c, &rt, idx))
    // The views still holding idx read length 0 and offset 0 (01 TA4); the bytes are uncharged.
    v := st.Table().View(idx)
    Assert(v.byte_len == 0 && v.offset == 0 && st.Table().IsDetached(idx))
    Assert(st.AccountOf(1).committed == 0)
    Assert(!st.Detach(&c, &rt, idx))
    // The cleared field reads the empty entry.
    Assert(st.Table().ByteLength(trusted.NoStore) == 0 && st.Table().IsDetached(trusted.NoStore))
    // The entry stays until a sweep in which no cell marked it; its generation then moves on.
    g := st.Table().Generation(idx)
    Assert(st.Table().LiveCount() == 1)
    st.SetMarkEpoch(1, 1) else {
        Assert(false)
    }
    Assert(st.Sweep(&c, &rt, 1) == 1)
    Assert(st.Table().LiveCount() == 0 && st.Table().Generation(idx) == g +% 1)
    Assert(st.Table().ByteLength(idx) == 0)
}

test "XM2 transfer: a new index names the bytes, the old one reads length 0, the charge moves" (sys: &System) {
    var rt := vm.ReservationTable.New(sys.arena)
    defer rt.Close()
    c := cage.Cage.Reserve(mut rt, 1, vm.ClusterPreset.Compact, 0) else {
        Assert(false)
        return
    }
    defer c.Release(mut rt)
    var st := Stores.New(sys.arena, &c, 4096) else {
        Assert(false)
        return
    }
    defer st.Close()

    old := st.Allocate(&c, &rt, 1, 100 * Kib) else {
        Assert(false)
        return
    }
    off := st.Table().Offset(old)
    c.DataStore32(off +% 10, 0xCAFE_F00D)
    moved := st.Transfer(old, 2) else {
        Assert(false)
        return
    }
    Assert(moved.raw != old.raw)
    Assert(st.Table().Offset(moved) == off && st.Table().ByteLength(moved) == 100 * Kib && st.Table().Owner(moved) == 2)
    Assert(c.DataLoad32(off +% 10) == 0xCAFE_F00D)
    Assert(st.Table().ByteLength(old) == 0 && st.Table().IsDetached(old))
    Assert(st.AccountOf(1).committed == 0 && st.AccountOf(2).committed == 100 * Kib)
    // The receiver marks its entry; the sweep frees the old entry only, and the bytes stay the receiver's.
    st.SetMarkEpoch(1, 1) else {
        Assert(false)
    }
    st.Table().Mark(moved, 1)
    Assert(st.Sweep(&c, &rt, 1) == 1)
    Assert(st.Table().ByteLength(moved) == 100 * Kib && c.DataLoad32(off +% 10) == 0xCAFE_F00D)
    // A detached store does not transfer.
    var refused := false
    match st.Transfer(old, 2) {
        ok(_) {}
        err(_) { refused = true }
    }
    Assert(refused)
}

test "XM2 shared stores: reference counted, freed at zero, never detached; XM3 the cluster takes an ended agent's" (sys: &System) {
    var rt := vm.ReservationTable.New(sys.arena)
    defer rt.Close()
    c := cage.Cage.Reserve(mut rt, 1, vm.ClusterPreset.Compact, 0) else {
        Assert(false)
        return
    }
    defer c.Release(mut rt)
    var st := Stores.New(sys.arena, &c, 4096) else {
        Assert(false)
        return
    }
    defer st.Close()

    sab := st.AllocateWith(&c, &rt, 1, 64 * Kib, 64 * Kib, trusted.StoreFlagShared) else {
        Assert(false)
        return
    }
    Assert(st.Table().Refs(sab) == 1 && !st.Detach(&c, &rt, sab))
    Assert(st.Retain(sab) && st.Table().Refs(sab) == 2)
    // The sweep leaves shared stores to their count.
    st.SetMarkEpoch(1, 1) else {
        Assert(false)
    }
    Assert(st.Sweep(&c, &rt, 1) == 0)
    // Agent 1 ends: the cluster takes the charge.
    moved := st.AgentEnded(1) else {
        Assert(false)
        return
    }
    Assert(moved == 1)
    Assert(st.Table().Owner(sab) == 0 && st.AccountOf(0).committed == 64 * Kib && st.AccountOf(1).committed == 0)
    Assert(st.ReleaseShared(&c, &rt, sab) && st.Table().Refs(sab) == 1)
    Assert(st.ReleaseShared(&c, &rt, sab))
    Assert(st.Table().LiveCount() == 0 && st.AccountOf(0).committed == 0)
    Assert(!st.ReleaseShared(&c, &rt, sab))
    // A growable shared store grows and refuses to shrink.
    g := st.AllocateWith(&c, &rt, 2, 8 * Kib, 1 * Mib, trusted.StoreFlagShared | trusted.StoreFlagResizable) else {
        Assert(false)
        return
    }
    st.Resize(&c, &rt, g, 512 * Kib) else {
        Assert(false)
        return
    }
    var shrink := false
    st.Resize(&c, &rt, g, 4 * Kib) else {
        shrink = true
    }
    Assert(shrink && st.Table().ByteLength(g) == 512 * Kib)
}

test "XM3 accounting per agent, host-reported memory and host buffers (XM6)" (sys: &System) {
    var rt := vm.ReservationTable.New(sys.arena)
    defer rt.Close()
    c := cage.Cage.Reserve(mut rt, 1, vm.ClusterPreset.Compact, 0) else {
        Assert(false)
        return
    }
    defer c.Release(mut rt)
    var st := Stores.New(sys.arena, &c, 4096) else {
        Assert(false)
        return
    }
    defer st.Close()

    a := st.Allocate(&c, &rt, 1, 10 * Kib) else {
        Assert(false)
        return
    }
    match st.Allocate(&c, &rt, 2, 100) {
        ok(_) {}
        err(_) { Assert(false) }
    }
    Assert(st.AccountOf(1).committed == 12 * Kib && st.AccountOf(2).committed == 128)
    st.ReportHostBytes(1, 5000) else {
        Assert(false)
        return
    }
    Assert(st.AccountOf(1).committed == 12 * Kib + 5000 && st.AccountOf(1).host == 5000)
    st.ReleaseHostBytes(1, 6000)
    Assert(st.AccountOf(1).committed == 12 * Kib && st.AccountOf(1).host == 0)
    Assert(st.Detach(&c, &rt, a) && st.AccountOf(1).committed == 0)
    // A host's bytes outside the data cage are copied in (XM6).
    bytes: [5]u8 = [1, 2, 3, 4, 5]
    h := st.AdoptHostBytes(&c, &rt, 2, bytes[..]) else {
        Assert(false)
        return
    }
    Assert((st.Table().Flags(h) & trusted.StoreFlagHost) != 0 && st.Table().ByteLength(h) == 5)
    Assert(c.DataLoad8(st.Table().Offset(h) +% 4) == 5 && st.AccountOf(2).committed == 128 + 16)
}

test "XM5 64 MiB of short-lived buffers call for a cycle (OS1's XM5 trigger)" (sys: &System) {
    var rt := vm.ReservationTable.New(sys.arena)
    defer rt.Close()
    c := cage.Cage.Reserve(mut rt, 1, vm.ClusterPreset.Compact, 0) else {
        Assert(false)
        return
    }
    defer c.Release(mut rt)
    var st := Stores.New(sys.arena, &c, 4096) else {
        Assert(false)
        return
    }
    defer st.Close()

    // An old space larger than 64 MiB: the 64 MiB floor is what starts the cycle.
    old_live: u64 = 100 * Mib
    var i: u32 = 0
    for i < 64 {
        Assert(!st.PressureDue(1, old_live))
        idx := st.Allocate(&c, &rt, 1, Mib) else {
            Assert(false)
            return
        }
        Assert(st.Detach(&c, &rt, idx))
        i = i +% 1
    }
    // 64 MiB allocated since the last cycle, though none is live: the next slow path starts a cycle.
    Assert(st.AccountOf(1).committed == 0 && st.PressureDue(1, old_live))
    Assert(!st.PressureDue(2, old_live))
    st.CycleStarted(1)
    Assert(!st.PressureDue(1, old_live) && st.AccountOf(1).since_cycle == 0)
    // A small old space: external bytes past its live bytes start a cycle before the floor.
    small := st.Allocate(&c, &rt, 1, 3 * Mib) else {
        Assert(false)
        return
    }
    Assert(st.PressureDue(1, 2 * Mib) && !st.PressureDue(1, 3 * Mib) && !st.PressureDue(1, 10 * Mib))
    Assert(st.Detach(&c, &rt, small))
}

test "XM4 sweep frees unmarked stores and keeps marked and newly allocated ones" (sys: &System) {
    var rt := vm.ReservationTable.New(sys.arena)
    defer rt.Close()
    c := cage.Cage.Reserve(mut rt, 1, vm.ClusterPreset.Compact, 0) else {
        Assert(false)
        return
    }
    defer c.Release(mut rt)
    var st := Stores.New(sys.arena, &c, 4096) else {
        Assert(false)
        return
    }
    defer st.Close()

    // Four live stores.
    a := st.Allocate(&c, &rt, 1, 32) else {
        Assert(false)
        return
    }
    b := st.Allocate(&c, &rt, 1, 8 * Kib) else {
        Assert(false)
        return
    }
    d := st.Allocate(&c, &rt, 1, 64) else {
        Assert(false)
        return
    }
    e := st.Allocate(&c, &rt, 1, 128) else {
        Assert(false)
        return
    }
    Assert(st.Table().LiveCount() == 4)
    // Cycle 1 marks a and d; e is allocated while it marks, so it is black.
    st.SetMarkEpoch(1, 1) else {
        Assert(false)
    }
    st.Table().Mark(a, 1)
    st.Table().Mark(d, 1)
    f := st.Allocate(&c, &rt, 1, 16) else {
        Assert(false)
        return
    }
    Assert(st.Sweep(&c, &rt, 1) == 2)
    Assert(st.Table().ByteLength(a) == 32 && st.Table().ByteLength(d) == 64 && st.Table().ByteLength(f) == 16)
    Assert(st.Table().ByteLength(b) == 0 && st.Table().ByteLength(e) == 0 && st.Table().LiveCount() == 3)
    Assert(st.AccountOf(1).committed == 32 + 64 + 16)
    // Freed entries are reused, last freed first.
    g := st.Allocate(&c, &rt, 1, 16) else {
        Assert(false)
        return
    }
    Assert(g.raw == e.raw || g.raw == b.raw)
}

test "XM1 XM4 large-buffer churn keeps committed bytes and data-cage space bounded" (sys: &System) {
    var rt := vm.ReservationTable.New(sys.arena)
    defer rt.Close()
    c := cage.Cage.Reserve(mut rt, 1, vm.ClusterPreset.Compact, 0) else {
        Assert(false)
        return
    }
    defer c.Release(mut rt)
    var st := Stores.New(sys.arena, &c, 4096) else {
        Assert(false)
        return
    }
    defer st.Close()

    // 2,000 buffers of 1 to 8 MiB, at most 4 live at once (16 GiB allocated in all).
    var live: [4]trusted.StoreIndex = [trusted.NoStore; 4]
    var max_bump: u32 = 0
    var i: u32 = 0
    for i < 2000 {
        slot := Cast[int](i & 3)
        if live[slot].raw != 0 {
            Assert(st.Detach(&c, &rt, live[slot]))
        }
        n := (u64((i *% 2_654_435_761) % 8) +% 1) *% Mib +% u64(i % 4096)
        idx := st.Allocate(&c, &rt, 1, n) else {
            Assert(false)
            return
        }
        c.DataStore8(st.Table().Offset(idx) +% n -% 1, 1)
        live[slot] = idx
        if st.Runs().BumpPage() > max_bump {
            max_bump = st.Runs().BumpPage()
        }
        if (i % 64) == 63 {
            st.SetMarkEpoch(1, Trunc[u8](i >> 6) +% 1) else {
                Assert(false)
            }
            for j in 0..4 {
                st.Table().Mark(live[j], st.MarkEpoch(1))
            }
            _ = st.Sweep(&c, &rt, 1)
        }
        Assert(st.AccountOf(1).committed <= 4 * (9 * Mib))
        i = i +% 1
    }
    // The live set never exceeds 36 MiB, and the address space handed out stays within a small multiple of it.
    Assert(u64(max_bump) *% DataPageBytes <= 256 * Mib)
    Assert(st.Table().LiveCount() <= 4 + 64)
}

test "C9 data access: every width at any alignment, masking, floats" (sys: &System) {
    var rt := vm.ReservationTable.New(sys.arena)
    defer rt.Close()
    c := cage.Cage.Reserve(mut rt, 1, vm.ClusterPreset.Compact, 0) else {
        Assert(false)
        return
    }
    defer c.Release(mut rt)
    var st := Stores.New(sys.arena, &c, 4096) else {
        Assert(false)
        return
    }
    defer st.Close()

    idx := st.Allocate(&c, &rt, 1, 256) else {
        Assert(false)
        return
    }
    base := st.Table().Offset(idx)
    for o in 0..9 {
        off := base +% Cast[u64](o)
        c.DataStore16(off, 0xA1B2)
        Assert(c.DataLoad16(off) == 0xA1B2 && c.DataLoad8(off) == 0xB2 && c.DataLoad8(off +% 1) == 0xA1)
        c.DataStore32(off +% 16, 0x0102_0304)
        Assert(c.DataLoad32(off +% 16) == 0x0102_0304 && c.DataLoad8(off +% 16) == 4)
        c.DataStore64(off +% 32, 0x1122_3344_5566_7788)
        Assert(c.DataLoad64(off +% 32) == 0x1122_3344_5566_7788 && c.DataLoad8(off +% 39) == 0x11)
        c.DataStoreF32(off +% 64, 1.5)
        Assert(c.DataLoadF32(off +% 64) == 1.5)
        c.DataStoreF64(off +% 80, -2.25)
        Assert(c.DataLoadF64(off +% 80) == -2.25)
    }
    // An offset with bits above the mask reaches the same byte (C9).
    c.DataStore8(base +% 200, 42)
    Assert(c.DataLoad8((base +% 200) | (u64(1) << 40)) == 42)
    Assert(c.DataLoad8((base +% 200) +% c.DataUsableSize()) == 42)
}

test "C9 data bulk: memmove overlap, fill, repeat, copy in and out, ranges past the cage refused" (sys: &System) {
    var rt := vm.ReservationTable.New(sys.arena)
    defer rt.Close()
    c := cage.Cage.Reserve(mut rt, 1, vm.ClusterPreset.Compact, 0) else {
        Assert(false)
        return
    }
    defer c.Release(mut rt)
    var st := Stores.New(sys.arena, &c, 4096) else {
        Assert(false)
        return
    }
    defer st.Close()

    idx := st.Allocate(&c, &rt, 1, 64 * Kib) else {
        Assert(false)
        return
    }
    base := st.Table().Offset(idx)
    for i in 0..16 {
        c.DataStore8(base +% Cast[u64](i), Trunc[u8](i))
    }
    // Overlapping copies both ways.
    Assert(c.DataCopy(base +% 4, base, 8))
    Assert(c.DataLoad8(base +% 4) == 0 && c.DataLoad8(base +% 11) == 7)
    Assert(c.DataCopy(base, base +% 4, 8))
    Assert(c.DataLoad8(base) == 0 && c.DataLoad8(base +% 7) == 7)
    // Fill and repeat of each width.
    Assert(c.DataFill(base +% 100, 0xEE, 50) && c.DataLoad8(base +% 149) == 0xEE && c.DataLoad8(base +% 150) == 0)
    c.DataStore32(base +% 1024, 0x0A0B_0C0D)
    Assert(c.DataRepeat(base +% 1024, 4, 1000))
    Assert(c.DataLoad32(base +% 1024 +% 4 *% 999) == 0x0A0B_0C0D && c.DataLoad32(base +% 1024 +% 4000) == 0)
    c.DataStore64(base +% 8192, 0x0102_0304_0506_0708)
    Assert(c.DataRepeat(base +% 8192, 8, 3) && c.DataLoad64(base +% 8192 +% 16) == 0x0102_0304_0506_0708)
    c.DataStore16(base +% 9000, 0xBEEF)
    Assert(c.DataRepeat(base +% 9000, 2, 1) && c.DataRepeat(base +% 9000, 2, 7))
    Assert(c.DataLoad16(base +% 9012) == 0xBEEF && c.DataLoad16(base +% 9014) == 0)
    Assert(!c.DataRepeat(base, 3, 4) && !c.DataRepeat(base, 8, 0xFFFF_FFFF_FFFF_FFFF))
    // Copy in and out of Mk memory.
    src: [4]u8 = [9, 8, 7, 6]
    Assert(c.DataCopyIn(base +% 20000, src[..]))
    var dst: [4]u8 = [0; 4]
    Assert(c.DataCopyOut(mut dst[..], base +% 20000))
    Assert(dst[0] == 9 && dst[3] == 6)
    // A range that leaves the usable data cage is refused and touches nothing.
    usable := c.DataUsableSize()
    Assert(!c.DataCopy(usable -% 8, base, 16) && !c.DataFill(usable -% 1, 0, 2) && !c.DataCopyIn(usable -% 2, src[..]))
    Assert(c.DataFill(base, 0, 0))
}

test "XM4 sweeps are per agent: one agent's cycle leaves another's stores, and frees its own detached entries" (sys: &System) {
    var rt := vm.ReservationTable.New(sys.arena)
    defer rt.Close()
    c := cage.Cage.Reserve(mut rt, 1, vm.ClusterPreset.Compact, 0) else {
        Assert(false)
        return
    }
    defer c.Release(mut rt)
    var st := Stores.New(sys.arena, &c, 4096) else {
        Assert(false)
        return
    }
    defer st.Close()

    mine := st.Allocate(&c, &rt, 1, 64 * Kib) else {
        Assert(false)
        return
    }
    theirs := st.Allocate(&c, &rt, 2, 64 * Kib) else {
        Assert(false)
        return
    }
    c.DataStore8(st.Table().Offset(theirs), 3)
    gone := st.Allocate(&c, &rt, 1, 100) else {
        Assert(false)
        return
    }
    Assert(st.Detach(&c, &rt, gone) && st.Table().Owner(gone) == 1)
    // Agent 1's cycle marks only its live buffer; nothing marks agent 2's, which is in no cycle.
    st.SetMarkEpoch(1, 7) else {
        Assert(false)
    }
    st.Table().Mark(mine, 7)
    Assert(st.Sweep(&c, &rt, 1) == 1)
    Assert(st.Table().LiveCount() == 2 && st.Table().ByteLength(theirs) == 64 * Kib)
    Assert(c.DataLoad8(st.Table().Offset(theirs)) == 3 && st.AccountOf(2).committed == 64 * Kib)
    // Agent 2's own sweep with the epoch it has frees nothing; with a new epoch and no mark it frees its buffer.
    Assert(st.Sweep(&c, &rt, 2) == 0)
    st.SetMarkEpoch(2, 1) else {
        Assert(false)
    }
    Assert(st.Sweep(&c, &rt, 2) == 1 && st.AccountOf(2).committed == 0 && st.Table().ByteLength(mine) == 64 * Kib)
    // A store allocated after agent 1's epoch moved is black for that cycle.
    black := st.Allocate(&c, &rt, 1, 16) else {
        Assert(false)
        return
    }
    Assert(st.Table().MarkEpoch(black) == 7 && st.Sweep(&c, &rt, 1) == 0)
}

test "XM2 a transfer to the same agent (ArrayBuffer.prototype.transfer) nets its charge to zero" (sys: &System) {
    var rt := vm.ReservationTable.New(sys.arena)
    defer rt.Close()
    c := cage.Cage.Reserve(mut rt, 1, vm.ClusterPreset.Compact, 0) else {
        Assert(false)
        return
    }
    defer c.Release(mut rt)
    var st := Stores.New(sys.arena, &c, 4096) else {
        Assert(false)
        return
    }
    defer st.Close()

    a := st.AllocateWith(&c, &rt, 1, 8 * Kib, 64 * Kib, trusted.StoreFlagResizable) else {
        Assert(false)
        return
    }
    before := st.AccountOf(1)
    b := st.Transfer(a, 1) else {
        Assert(false)
        return
    }
    after := st.AccountOf(1)
    Assert(after.committed == before.committed && after.reserved_uncommitted == before.reserved_uncommitted)
    Assert(after.since_cycle == before.since_cycle && st.Table().ByteLength(b) == 8 * Kib && st.Table().ByteLength(a) == 0)
    // The receiver's store is still resizable in place.
    st.Resize(&c, &rt, b, 64 * Kib) else {
        Assert(false)
        return
    }
    Assert(st.AccountOf(1).committed == 64 * Kib && st.AccountOf(1).reserved_uncommitted == 0)
}

ConcurrentStoresWorker(
    st: &Stores,
    c: &cage.Cage,
    rt: &vm.ReservationTable,
    owner: u32,
    shared_idx: trusted.StoreIndex,
    failures: &atomic.Atomic[u32],
) {
    if !st.Retain(shared_idx) {
        // acq_rel; pairs with final acquire load in concurrent Stores test
        _ = failures.FetchAdd(1, atomic.AcqRel)
        return
    }
    var i: u32 = 0
    for i < 16 {
        len: u64 = if (i & 1) == 0 { 64 } else { 8 * Kib }
        idx := st.Allocate(c, rt, owner, len) else {
            // acq_rel; pairs with final acquire load in concurrent Stores test
            _ = failures.FetchAdd(1, atomic.AcqRel)
            _ = st.ReleaseShared(c, rt, shared_idx)
            return
        }
        off := st.Table().Offset(idx)
        c.DataStore32(off, owner *% 1000 +% i)
        if c.DataLoad32(off) != owner *% 1000 +% i {
            // acq_rel; pairs with final acquire load in concurrent Stores test
            _ = failures.FetchAdd(1, atomic.AcqRel)
        }
        if (i & 3) == 0 {
            _ = st.Detach(c, rt, idx)
        }
        i = i +% 1
    }
    _ = st.SweepAllAgentNonShared(c, rt, owner)
    _ = st.AgentEnded(owner) else {
        // acq_rel; pairs with final acquire load in concurrent Stores test
        _ = failures.FetchAdd(1, atomic.AcqRel)
    }
    if !st.ReleaseShared(c, rt, shared_idx) {
        // acq_rel; pairs with final acquire load in concurrent Stores test
        _ = failures.FetchAdd(1, atomic.AcqRel)
    }
}

test "O08 cluster Stores is Send + Share under concurrent allocate, retain, release, sweep and AgentEnded" (sys: &System) {
    var rt := vm.ReservationTable.New(sys.arena)
    defer rt.Close()
    c := cage.Cage.Reserve(mut rt, 1, vm.ClusterPreset.Compact, 0) else {
        Assert(false)
        return
    }
    defer c.Release(mut rt)
    var st := Stores.NewCluster(&c, 4096) else {
        Assert(false)
        return
    }
    defer {
        _ = st.ReleaseAll(&c, &rt)
        st.Close()
    }
    shared := st.AllocateWith(&c, &rt, 1, 4096, 8192, trusted.StoreFlagShared | trusted.StoreFlagResizable) else {
        Assert(false)
        return
    }
    c.DataStore32(st.Table().Offset(shared), 0x1234_5678)
    var failures := atomic.Atomic[u32].New(0)
    scope s := sys.io.Scope() {
        var w: u32 = 2
        for w < 10 {
            s.go ConcurrentStoresWorker(&st, &c, &rt, w, shared, &failures)
            w = w +% 1
        }
    }
    // acquire; pairs with AcqRel FetchAdd in ConcurrentStoresWorker
    Assert(failures.Load(atomic.Acquire) == 0)
    Assert(c.DataLoad32(st.Table().Offset(shared)) == 0x1234_5678)
    st.Resize(&c, &rt, shared, 8192) else {
        Assert(false)
        return
    }
    Assert(st.Table().ByteLength(shared) == 8192)
    Assert(st.Table().Refs(shared) == 1)
    for w2 in 2..10 {
        Assert(st.AccountOf(Cast[u32](w2)).committed == 0)
    }
    Assert(st.ReleaseShared(&c, &rt, shared))
    Assert(st.Table().ByteLength(shared) == 0)
}
