// Why: verifies frozen `EntryRecord` field offsets, live-stack bounds rejection, `ExitRecord`/`NativeMarker` pairing, and `StackMaps` lookup.
// What: tests for `EntryRecord`, `ReadEntryRecord`, `ExitOf`, `ReadNativeMarker`, `EncodeMapSlot`/`DecodeMapSlot`, and `StackMaps.Lookup`.
// How: checks `mem.OffsetOf` invariants, tests misaligned/heap/off-stack entry pointers, and exercises empty/malformed stack-map tables.

import cx
import std.mem
import std.raw
import stdrt = std.runtime

test "entry record prefix: entry fields at offsets 0 to 48, read back through its address" {
    Assert(mem.OffsetOf[EntryRecord]("caller_vm_sp") == 0)
    Assert(mem.OffsetOf[EntryRecord]("prev_entry_top") == 8)
    Assert(mem.OffsetOf[EntryRecord]("prev_exit_fp") == 16)
    Assert(mem.OffsetOf[EntryRecord]("prev_exit_pc") == 24)
    Assert(mem.OffsetOf[EntryRecord]("caller_realm") == 32)
    Assert(mem.OffsetOf[EntryRecord]("start_rbp") == 40)
    Assert(mem.OffsetOf[EntryRecord]("env") == 48)
    Assert(Cast[u64](SizeOf[EntryRecord]()) == EntryRecordPrefixBytes)

    rec := EntryRecord(caller_vm_sp: 0x180, prev_entry_top: 0, prev_exit_fp: 0x7FF0_0100, prev_exit_pc: 0x7FF1_2345, caller_realm: 0x40, start_rbp: 0x7FF0_0200, env: 0x7FF0_0500)
    got := ReadEntryRecord(u64(raw.Addr(raw.Of(&rec)))) else {
        Assert(false)
        return
    }
    Assert(got.caller_vm_sp == 0x180 && got.prev_entry_top == 0 && got.caller_realm == 0x40 && got.start_rbp == 0x7FF0_0200)
    Assert(got.env == 0x7FF0_0500)
    saved := got.SavedExit()
    Assert(saved.fp == 0x7FF0_0100 && saved.pc == 0x7FF1_2345)
}

test "entry record reads: refused off the running task's live stack, before any read (07 3.3, review P1)" {
    rec := EntryRecord(caller_vm_sp: 1, prev_entry_top: 2, prev_exit_fp: 3, prev_exit_pc: 4, caller_realm: 5, start_rbp: 6, env: 0)
    at := u64(raw.Addr(raw.Of(&rec)))
    Assert(ReadEntryRecord(at).IsSome())
    Assert(ReadEntryRecord(at + 4).IsNone())
    // An aligned address in the null region, which would fault if read, and a committed VM-stack address that is no
    // task's stack.
    Assert(ReadEntryRecord(0).IsNone())
    Assert(ReadEntryRecord(0x1000).IsNone())
    var st := VmStack.New(65_536, 65_536) else {
        Assert(false)
        return
    }
    defer st.Release()
    Assert(ReadEntryRecord(st.Base()).IsNone())
    // The live stack's ends: the last whole record below the top is read, one straddling the top is not, and the
    // stack's usable low bound, below the stack pointer, is not.
    (lo, hi) := stdrt.StackBounds()
    top := u64(hi) & 0xFFFF_FFFF_FFFF_FFF8
    Assert(top > EntryRecordPrefixBytes)
    Assert(ReadEntryRecord(top - EntryRecordPrefixBytes).IsSome())
    Assert(ReadEntryRecord(top - 40).IsNone())
    Assert(ReadEntryRecord(top).IsNone())
    Assert(ReadEntryRecord((u64(lo) + 7) & 0xFFFF_FFFF_FFFF_FFF8).IsNone())
}

test "exit record from cx and the native marker's link cells (CT1.2, CT1.4)" {
    var c := cx.NewCx()
    c.exit_fp = 0x7FF0_0300
    c.exit_pc = 0x7FF1_0042
    e := ExitOf(&c)
    Assert(e.fp == 0x7FF0_0300 && e.pc == 0x7FF1_0042)

    var st := VmStack.New(65_536, 65_536) else {
        Assert(false)
        return
    }
    defer st.Release()
    st.WriteNativeMarker(96, 40, 0x7FF0_0400)
    Assert(IsNativeMarkerCell(st.ReadFrameCell(96, CellCodeRecord)))
    m := st.ReadNativeMarker(96)
    Assert(m.caller_vm_sp == 40 && m.entry_record == 0x7FF0_0400)
}

test "stack-map slot words round-trip at the field's ends and refuse what does not fit" {
    offsets: [6]i64 = [-8, -24, 8, 0, -8_589_934_592, 8_589_934_584]
    for i in 0..offsets.Len() {
        for t in 0..2 {
            tagged := t == 1
            w := EncodeMapSlot(offsets[i], tagged) else {
                Assert(false)
                return
            }
            s := DecodeMapSlot(w)
            Assert(s.rbp_offset == offsets[i] && s.tagged == tagged)
        }
    }
    Assert(EncodeMapSlot(-12, true).IsNone())
    Assert(EncodeMapSlot(-8_589_934_600, false).IsNone())
    Assert(EncodeMapSlot(8_589_934_592, false).IsNone())
}

// Slot word for `off`, a test value that fits; 0 otherwise, which decodes to an offset no test expects.
Slot(off: i64, tagged: bool): u32 {
    return EncodeMapSlot(off, tagged) else {
        return 0
    }
}

test "stack maps: each safepoint's pc finds its map, identical maps shared, other pcs find none (CT3.2)" {
    // Three safepoints; the first and third share one map.
    words: [12]u32 = [
        3,
        0x10, 0x24, 0x80,
        7, 10, 7,
        2, Slot(-24, true), Slot(-32, false),
        1, Slot(-40, true),
    ]
    maps := StackMaps.Of(words[..])
    Assert(maps.Count() == 3)
    pcs: [3]u32 = [0x10, 0x24, 0x80]
    lens: [3]int = [2, 1, 2]
    for i in 0..3 {
        m := maps.Lookup(pcs[i]) else {
            Assert(false)
            return
        }
        Assert(m.Len() == lens[i])
    }
    shared := maps.Lookup(0x80) else {
        Assert(false)
        return
    }
    s0 := shared.Slot(0)
    s1 := shared.Slot(1)
    Assert(s0.rbp_offset == -24 && s0.tagged && s1.rbp_offset == -32 && !s1.tagged)
    one := maps.Lookup(0x24) else {
        Assert(false)
        return
    }
    Assert(one.Slot(0).rbp_offset == -40)
    misses: [8]u32 = [0, 0x0F, 0x11, 0x23, 0x25, 0x7F, 0x81, 0xFFFF_FFFF]
    for pc in misses {
        Assert(maps.Lookup(pc).IsNone())
    }
}

test "stack maps: an empty or malformed table finds no map and never panics (G1)" {
    var empty: [0]u32 = []
    Assert(StackMaps.Of(empty[..]).Count() == 0 && StackMaps.Of(empty[..]).Lookup(0).IsNone())
    // N larger than the words hold.
    big: [3]u32 = [5, 0x10, 3]
    Assert(StackMaps.Of(big[..]).Count() == 0 && StackMaps.Of(big[..]).Lookup(0x10).IsNone())
    // A map index past the end.
    past: [4]u32 = [1, 0x10, 9, 0]
    Assert(StackMaps.Of(past[..]).Lookup(0x10).IsNone())
    // A slot count past the end.
    long: [5]u32 = [1, 0x10, 3, 4, Slot(-8, true)]
    Assert(StackMaps.Of(long[..]).Lookup(0x10).IsNone())
    // A map with no slots is a valid empty map (Glint, stubs).
    none_slots: [4]u32 = [1, 0x10, 3, 0]
    empty_map := StackMaps.Of(none_slots[..])
    m := empty_map.Lookup(0x10) else {
        Assert(false)
        return
    }
    Assert(m.Len() == 0)
}
