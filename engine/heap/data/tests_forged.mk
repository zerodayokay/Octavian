// Why: verifies that forged or out-of-bounds backing-store indices cannot corrupt table state and that entry layouts match codegen expectations.
// What: tests for forged index rejection across `Stores` writers, shared-store grow zeroing rules, and 64-byte table entry alignment.
// How: invokes `Resize`, `Detach`, `Transfer`, `Retain`, and `ReleaseShared` with invalid/uncommitted indices and inspects committed entry state.

import cage
import oct_platform.vm
import std.mem
import trusted

const FKib: u64 = 1024
const FMib: u64 = 1_048_576

test "C13 a forged index past the committed entries reaches no writer" (sys: &System) {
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

    fixed := st.Allocate(&c, &rt, 1, 100 * FKib) else {
        Assert(false)
        return
    }
    grow := st.AllocateWith(&c, &rt, 1, 8 * FKib, 1 * FMib, trusted.StoreFlagResizable) else {
        Assert(false)
        return
    }
    sab := st.AllocateWith(&c, &rt, 1, 64 * FKib, 64 * FKib, trusted.StoreFlagShared) else {
        Assert(false)
        return
    }
    // Each forged index masks to its real entry for readers, and names no entry for writers.
    n := st.Table().CommittedLen()
    ff := trusted.StoreIndex(raw: fixed.raw +% n)
    fg := trusted.StoreIndex(raw: grow.raw +% n)
    fs := trusted.StoreIndex(raw: sab.raw +% n)
    Assert(st.Table().ByteLength(ff) == 100 * FKib && st.Table().GetExact(ff).IsNone())
    committed := st.AccountOf(1).committed
    live := st.Table().LiveCount()
    var refused := false
    match st.Transfer(ff, 2) {
        ok(_) {}
        err(_) { refused = true }
    }
    Assert(refused && st.Table().LiveCount() == live && st.AccountOf(2).committed == 0)
    Assert(!st.Detach(&c, &rt, ff) && !st.Table().IsDetached(fixed))
    var not_grown := false
    st.Resize(&c, &rt, fg, 512 * FKib) else {
        not_grown = true
    }
    Assert(not_grown && st.Table().ByteLength(grow) == 8 * FKib && st.Table().Get(grow).committed == 8 * FKib)
    Assert(!st.Retain(fs) && st.Table().Refs(sab) == 1)
    Assert(!st.ReleaseShared(&c, &rt, fs) && st.Table().Refs(sab) == 1 && !st.Table().IsDetached(sab))
    Assert(st.AccountOf(1).committed == committed && st.Table().LiveCount() == live)
    // Index 0 names no entry for writers either.
    Assert(!st.Detach(&c, &rt, trusted.NoStore) && !st.Retain(trusted.NoStore))
    Assert(!st.ReleaseShared(&c, &rt, trusted.NoStore) && st.Table().GetExact(trusted.NoStore).IsNone())
    // The real indexes still work, and each frees its bytes once.
    Assert(st.Detach(&c, &rt, fixed) && st.ReleaseShared(&c, &rt, sab) && st.Table().LiveCount() == live -% 1)
    Assert(st.AccountOf(1).committed == 8 * FKib)
}

test "XM1 growing a shared store writes none of its bytes; a store that is not shared zeroes what it exposes" (sys: &System) {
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

    // A byte past each store's length, as only a write outside JavaScript's bounds leaves one. Growing the shared
    // store leaves it, since a plain fill never touches shared bytes (04 A31) and a shared store's bytes past its
    // length read zero without one; growing the other store zeroes it.
    g := st.AllocateWith(&c, &rt, 1, 100, 1 * FMib, trusted.StoreFlagShared | trusted.StoreFlagResizable) else {
        Assert(false)
        return
    }
    goff := st.Table().Offset(g)
    Assert(c.DataLoad8(goff +% 200) == 0)
    c.DataStore8(goff +% 200, 0x77)
    st.Resize(&c, &rt, g, 4096) else {
        Assert(false)
        return
    }
    Assert(c.DataLoad8(goff +% 200) == 0x77 && st.Table().ByteLength(g) == 4096)
    r := st.AllocateWith(&c, &rt, 1, 100, 1 * FMib, trusted.StoreFlagResizable) else {
        Assert(false)
        return
    }
    roff := st.Table().Offset(r)
    c.DataStore8(roff +% 200, 0x77)
    st.Resize(&c, &rt, r, 4096) else {
        Assert(false)
        return
    }
    Assert(c.DataLoad8(roff +% 200) == 0 && st.Table().ByteLength(r) == 4096)
}

test "C13 entry layout for generated code: pads, alignment, each entry its own 64-byte line" {
    var t := trusted.BackingStoreTable.New(8, 2) else {
        Assert(false)
        return
    }
    defer t.Release()
    Assert(mem.OffsetOf[trusted.BackingStore]("pad0") == 55 && mem.OffsetOf[trusted.BackingStore]("pad1") == 60)
    Assert(AlignOf[trusted.BackingStore]() == 8 && trusted.BackingStoreSize == 64)
    // The base is page-aligned and entries are 64 bytes, so the hot pair (offset 0, byte_len 8) shares one line.
    Assert((t.EntryBase() & 4095) == 0 && trusted.OffStoreByteLen + 8 <= 64)
}
