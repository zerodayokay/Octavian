// Why: verifies alignment checks, width-isolated byte reads/writes, multi-task seq-cst atomics, and data-mask wrapping on shared memory accessors.
// What: tests for `Aligned`, misaligned panic behavior, single-element width isolation, concurrent `Add8`/`Add32` correctness, and `Atomic[u32]` layout.
// How: reserves a 64 KiB data-cage window and runs single-task and multi-task atomic updates checking zero neighbor corruption.

import cage
import oct_platform.vm
import std.atomic
import std.testing

// Window is a committed 64 KiB range at the start of a test cluster's data cage.
const Window: u64 = 65536

// Base is the data-cage offset the tests use as a shared block's first byte: page-aligned, as a block is (A30).
const Base: u64 = 4096

NewCage(tbl: mut vm.ReservationTable): cage.Cage {
    c := cage.Cage.Reserve(tbl, 1, vm.ClusterPreset.Compact, 0) else {
        // INVARIANT TEST-SM-RESERVE: a test cluster's reservation fits the test machine; a failure is the test's failure.
        Panic("reserve")
    }
    c.CommitDataRange(&*tbl, 0, Window) else {
        // INVARIANT TEST-SM-COMMIT: committing the test's 64 KiB window fits the test machine; a failure is the test's failure.
        Panic("commit")
    }
    return c
}

// Untouched reports whether the bytes just outside [off, off + width) still hold the fill byte 0xA5.
Untouched(c: &cage.Cage, off: u64, width: u64): bool {
    return c.ReadDataByte(off - 1) == 0xA5 && c.ReadDataByte(off + width) == 0xA5
}

test "A30: Aligned refuses every misaligned address of each width and accepts aligned ones" {
    widths := [1, 2, 4, 8]
    for w in widths {
        Assert(Aligned(Base, w))
        Assert(Aligned(Base + Cast[u64](w) * 3, w))
        for k in 1..w {
            Assert(!Aligned(Base + Cast[u64](k), w))
        }
    }
}

test "A30: a misaligned shared store panics before accessing the element" (sys: &System) {
    var tbl := vm.ReservationTable.New(sys.arena)
    defer tbl.Close()
    c := NewCage(mut tbl)
    defer c.Release(mut tbl)
    testing.ExpectPanic("assert")
    Store16(&c, Base + 1, 0)
}

test "C9: each preset's data mask is one below its usable size, so At's aligned element never leaves the usable cage" {
    // At's unsafe reason rests on this: off & mask plus an aligned width of at most 8 ends at or below the usable end.
    Assert(vm.CompactDataMask + 1 == vm.CompactDataUsableBytes)
    Assert(vm.BrowserDataMask + 1 == vm.BrowserDataUsableBytes)
}

test "A30, 14.3: each width's accessors read and write only their own bytes" (sys: &System) {
    var tbl := vm.ReservationTable.New(sys.arena)
    defer tbl.Close()
    c := NewCage(mut tbl)
    defer c.Release(mut tbl)
    Fill8(&c, 0, 0xA5, Window)

    // 1 byte.
    o8 := Base + 17
    Store8(&c, o8, 0x7F)
    Assert(Load8(&c, o8) == 0x7F && LoadSeqCst8(&c, o8) == 0x7F)
    StoreSeqCst8(&c, o8, 0xFE)
    Assert(Add8(&c, o8, 3) == 0xFE && Load8(&c, o8) == 0x01)
    Assert(Sub8(&c, o8, 2) == 0x01 && Load8(&c, o8) == 0xFF)
    Assert(And8(&c, o8, 0x0F) == 0xFF && Load8(&c, o8) == 0x0F)
    Assert(Or8(&c, o8, 0x80) == 0x0F && Load8(&c, o8) == 0x8F)
    Assert(Xor8(&c, o8, 0xFF) == 0x8F && Load8(&c, o8) == 0x70)
    Assert(Exchange8(&c, o8, 0x11) == 0x70)
    Assert(CompareExchange8(&c, o8, 0x22, 0x33) == 0x11 && Load8(&c, o8) == 0x11)
    Assert(CompareExchange8(&c, o8, 0x11, 0x33) == 0x11 && Load8(&c, o8) == 0x33)
    Assert(Untouched(&c, o8, 1))

    // 2 bytes.
    o16 := Base + 34
    Store16(&c, o16, 0xFFFF)
    Assert(Load16(&c, o16) == 0xFFFF && LoadSeqCst16(&c, o16) == 0xFFFF)
    Assert(Add16(&c, o16, 2) == 0xFFFF && Load16(&c, o16) == 1)
    Assert(Sub16(&c, o16, 2) == 1 && Load16(&c, o16) == 0xFFFF)
    Assert(And16(&c, o16, 0x00F0) == 0xFFFF && Load16(&c, o16) == 0x00F0)
    Assert(Or16(&c, o16, 0x8000) == 0x00F0 && Load16(&c, o16) == 0x80F0)
    Assert(Xor16(&c, o16, 0x80FF) == 0x80F0 && Load16(&c, o16) == 0x000F)
    StoreSeqCst16(&c, o16, 0x1234)
    Assert(Exchange16(&c, o16, 0xBEEF) == 0x1234)
    Assert(CompareExchange16(&c, o16, 0, 1) == 0xBEEF && Load16(&c, o16) == 0xBEEF)
    Assert(CompareExchange16(&c, o16, 0xBEEF, 1) == 0xBEEF && Load16(&c, o16) == 1)
    Assert(Untouched(&c, o16, 2))

    // 4 bytes.
    o32 := Base + 68
    Store32(&c, o32, 0xFFFF_FFFF)
    Assert(Load32(&c, o32) == 0xFFFF_FFFF && LoadSeqCst32(&c, o32) == 0xFFFF_FFFF)
    Assert(Add32(&c, o32, 1) == 0xFFFF_FFFF && Load32(&c, o32) == 0)
    Assert(Sub32(&c, o32, 1) == 0 && Load32(&c, o32) == 0xFFFF_FFFF)
    Assert(And32(&c, o32, 0x0000_FF00) == 0xFFFF_FFFF && Load32(&c, o32) == 0x0000_FF00)
    Assert(Or32(&c, o32, 0x8000_0000) == 0x0000_FF00 && Load32(&c, o32) == 0x8000_FF00)
    Assert(Xor32(&c, o32, 0x8000_0001) == 0x8000_FF00 && Load32(&c, o32) == 0x0000_FF01)
    StoreSeqCst32(&c, o32, 7)
    Assert(Exchange32(&c, o32, 9) == 7)
    Assert(CompareExchange32(&c, o32, 7, 1) == 9 && Load32(&c, o32) == 9)
    Assert(CompareExchange32(&c, o32, 9, 1) == 9 && Load32(&c, o32) == 1)
    Assert(Untouched(&c, o32, 4))

    // 8 bytes.
    o64 := Base + 136
    Store64(&c, o64, 0xFFFF_FFFF_FFFF_FFFF)
    Assert(Load64(&c, o64) == 0xFFFF_FFFF_FFFF_FFFF && LoadSeqCst64(&c, o64) == 0xFFFF_FFFF_FFFF_FFFF)
    Assert(Add64(&c, o64, 1) == 0xFFFF_FFFF_FFFF_FFFF && Load64(&c, o64) == 0)
    Assert(Sub64(&c, o64, 1) == 0 && Load64(&c, o64) == 0xFFFF_FFFF_FFFF_FFFF)
    Assert(And64(&c, o64, 0xFF00_0000_0000_00FF) == 0xFFFF_FFFF_FFFF_FFFF && Load64(&c, o64) == 0xFF00_0000_0000_00FF)
    Assert(Or64(&c, o64, 0x0000_0001_0000_0000) == 0xFF00_0000_0000_00FF && Load64(&c, o64) == 0xFF00_0001_0000_00FF)
    Assert(Xor64(&c, o64, 0xFF00_0000_0000_0000) == 0xFF00_0001_0000_00FF && Load64(&c, o64) == 0x0000_0001_0000_00FF)
    StoreSeqCst64(&c, o64, 0x0123_4567_89AB_CDEF)
    Assert(Exchange64(&c, o64, 5) == 0x0123_4567_89AB_CDEF)
    Assert(CompareExchange64(&c, o64, 4, 6) == 5 && Load64(&c, o64) == 5)
    Assert(CompareExchange64(&c, o64, 5, 6) == 5 && Load64(&c, o64) == 6)
    Assert(Untouched(&c, o64, 8))

    // Mixed sizes over the same bytes (A34): each access is its own width, little-endian as x86-64's.
    Store32(&c, o32, 0x4433_2211)
    Assert(Load8(&c, o32) == 0x11 && Load8(&c, o32 + 3) == 0x44 && Load16(&c, o32 + 2) == 0x4433)
    Assert(Add8(&c, o32 + 1, 1) == 0x22 && Load32(&c, o32) == 0x4433_2311)
}

AddMany(c: &cage.Cage, off: u64, rounds: int) {
    for _ in 0..rounds {
        _ = Add32(c, off, 1)
        _ = Add8(c, off + 4, 1)
    }
}

test "14.3: seq-cst adds from several tasks lose no update, and a byte add never touches its neighbours" (sys: &System) {
    var tbl := vm.ReservationTable.New(sys.arena)
    defer tbl.Close()
    c := NewCage(mut tbl)
    defer c.Release(mut tbl)
    Fill8(&c, 0, 0, Window)
    off := Base + 64
    scope s := sys.io.Scope() {
        for _ in 0..4 {
            s.go AddMany(&c, off, 10_000)
        }
    }
    Assert(Load32(&c, off) == 40_000)
    // 40,000 byte adds wrap modulo 256 and carry into no neighbour.
    Assert(Load8(&c, off + 4) == Trunc[u8](40_000 % 256))
    Assert(Load8(&c, off + 5) == 0 && Load8(&c, off + 3) == 0)
}

test "L-202, A31: Atomic[u32] matches u32 size and alignment for baseline PtrCast" {
    Assert(SizeOf[atomic.Atomic[u32]]() == SizeOf[u32]() && AlignOf[atomic.Atomic[u32]]() == AlignOf[u32]())
}
