// Why: verifies that data-cage element and bulk accessors stay within usable bounds and handle the 64 KiB tail guard safely.
// What: tests for data-mask/usable-size relations, last-byte element and bulk edge cases, and non-power-of-two `DataRepeat` counts.
// How: reserves a Compact cage, commits boundary pages, and tests exact inclusive/exclusive end offsets.

import oct_platform.vm

const Kib: u64 = 1024

test "C9 the element accessors' bound: the mask is one below the usable size and the tail guard holds the widest access" (sys: &System) {
    // Both presets: the usable size is a power of two, the mask one below it, so a masked start is a usable byte and
    // an access of 8 bytes from it ends inside the 64 KiB tail guard.
    Assert(vm.CompactDataMask +% 1 == vm.CompactDataUsableBytes && (vm.CompactDataUsableBytes & vm.CompactDataMask) == 0)
    Assert(vm.CompactDataTotalBytes -% vm.CompactDataUsableBytes == 64 * Kib)
    Assert(vm.BrowserDataMask +% 1 == vm.BrowserDataUsableBytes && (vm.BrowserDataUsableBytes & vm.BrowserDataMask) == 0)
    Assert(vm.BrowserDataTotalBytes -% vm.BrowserDataUsableBytes == 64 * Kib)
    var rt := vm.ReservationTable.New(sys.arena)
    defer rt.Close()
    c := Cage.Reserve(mut rt, 1, vm.ClusterPreset.Compact, 0) else {
        Assert(false)
        return
    }
    defer c.Release(mut rt)
    Assert(c.DataMask() +% 1 == c.DataUsableSize() && c.DataTotalSize() -% c.DataUsableSize() == 64 * Kib)
    // Every offset masks into the usable cage, the all-ones one to its last byte, the usable size to its first.
    Assert(c.DataAddr(0xFFFF_FFFF_FFFF_FFFF) == Trunc[uint](c.DataBase() +% c.DataMask()))
    Assert(c.DataAddr(c.DataUsableSize()) == Trunc[uint](c.DataBase()))
}

test "C9 data access at the last usable bytes: elements, and bulk ranges that end there or cross it" (sys: &System) {
    var rt := vm.ReservationTable.New(sys.arena)
    defer rt.Close()
    c := Cage.Reserve(mut rt, 1, vm.ClusterPreset.Compact, 0) else {
        Assert(false)
        return
    }
    defer c.Release(mut rt)
    usable := c.DataUsableSize()
    last := usable -% vm.PageBytes
    c.CommitDataRange(&rt, last, vm.PageBytes) else {
        Assert(false)
        return
    }
    // Each unaligned write leaves its neighbouring bytes intact and stores least-significant byte first.
    c.DataStore8(last, 0xA5)
    c.DataStore16(last + 1, 0x0201)
    Assert(c.DataLoad16(last + 1) == 0x0201 && c.DataLoad8(last + 1) == 1 && c.DataLoad8(last + 3) == 0)
    c.DataStore32(last + 1, 0x0403_0201)
    Assert(c.DataLoad32(last + 1) == 0x0403_0201 && c.DataLoad8(last + 4) == 4 && c.DataLoad8(last + 5) == 0)
    c.DataStore64(last + 1, 0x0807_0605_0403_0201)
    Assert(c.DataLoad64(last + 1) == 0x0807_0605_0403_0201 && c.DataLoad8(last + 8) == 8)
    Assert(c.DataLoad8(last) == 0xA5 && c.DataLoad8(last + 9) == 0)

    // The widest element ending at the last usable byte, and an all-ones offset masked to that byte.
    c.DataStore64(usable -% 8, 0x0102_0304_0506_0708)
    Assert(c.DataLoad64(usable -% 8) == 0x0102_0304_0506_0708 && c.DataLoad8(0xFFFF_FFFF_FFFF_FFFF) == 1)
    c.DataStore8(0xFFFF_FFFF_FFFF_FFFF, 0x5A)
    Assert(c.DataLoad8(usable -% 1) == 0x5A)

    // Length 0 at the last byte and at the end; a range ending exactly at the end; one byte more refused, untouched.
    Assert(c.DataFill(usable -% 1, 0, 0) && c.DataFill(usable, 0, 0) && c.DataCopy(usable -% 1, usable -% 1, 0))
    Assert(c.DataFill(usable -% 16, 0xAB, 16) && c.DataLoad8(usable -% 16) == 0xAB && c.DataLoad8(usable -% 1) == 0xAB)
    Assert(!c.DataFill(usable -% 16, 0, 17) && c.DataLoad8(usable -% 16) == 0xAB)
    // A start that wraps u64 is masked (0xFFFF..F8 is usable - 8), and its length is still bounded by the cage's end.
    Assert(!c.DataFill(0xFFFF_FFFF_FFFF_FFF8, 0, 16) && c.DataFill(0xFFFF_FFFF_FFFF_FFF8, 0xCD, 8))
    Assert(c.DataLoad8(usable -% 8) == 0xCD && c.DataLoad8(usable -% 9) == 0xAB)
    // Lengths near 2^64 are refused whatever the start.
    Assert(!c.DataFill(last, 0, 0xFFFF_FFFF_FFFF_FFFF) && !c.DataCopy(last, last, 0xFFFF_FFFF_FFFF_FFFF))
    Assert(!c.DataRepeat(last, 8, 0x1FFF_FFFF_FFFF_FFFF))

    // DataCopy: either range crossing the end is refused, src == dst leaves the bytes, overlaps move both ways.
    Assert(c.DataFill(last, 0, vm.PageBytes))
    for i in 0..16 {
        c.DataStore8(usable -% 16 +% Cast[u64](i), Trunc[u8](i))
    }
    Assert(!c.DataCopy(last, usable -% 4, 8) && !c.DataCopy(usable -% 4, last, 8) && c.DataLoad8(last) == 0)
    Assert(c.DataCopy(usable -% 16, usable -% 16, 16) && c.DataLoad8(usable -% 16) == 0 && c.DataLoad8(usable -% 1) == 15)
    Assert(c.DataCopy(usable -% 12, usable -% 16, 12) && c.DataLoad8(usable -% 12) == 0 && c.DataLoad8(usable -% 1) == 11)
    Assert(c.DataCopy(usable -% 16, usable -% 12, 12) && c.DataLoad8(usable -% 16) == 0 && c.DataLoad8(usable -% 5) == 11)

    // Copies in and out of Mk slices: the slice's own length is the count; crossing the end is refused, untouched.
    src: [8]u8 = [1, 2, 3, 4, 5, 6, 7, 8]
    Assert(!c.DataCopyIn(usable -% 4, src[..]) && c.DataLoad8(usable -% 4) == 8)
    Assert(c.DataCopyIn(usable -% 8, src[..]) && c.DataLoad8(usable -% 8) == 1 && c.DataLoad8(usable -% 1) == 8)
    var out: [16]u8 = [0; 16]
    Assert(!c.DataCopyOut(mut out[..], usable -% 8) && out[0] == 0)
    Assert(c.DataCopyOut(mut out[0..8], usable -% 8) && out[0] == 1 && out[7] == 8 && out[8] == 0)

    // DataRepeat: 7 elements of 4 bytes ending at the last byte, each checked; 8 cross the end and write nothing.
    start := usable -% 28
    Assert(c.DataFill(last, 0, vm.PageBytes))
    c.DataStore32(start, 0xA1B2_C3D4)
    Assert(!c.DataRepeat(start, 4, 8) && c.DataLoad32(start +% 4) == 0)
    Assert(c.DataRepeat(start, 4, 7))
    for i in 0..7 {
        Assert(c.DataLoad32(start +% 4 *% Cast[u64](i)) == 0xA1B2_C3D4)
    }
    Assert(c.DataLoad8(start -% 1) == 0)
}

test "C9 DataRepeat past its longest copy, at counts that are no power of two" (sys: &System) {
    var rt := vm.ReservationTable.New(sys.arena)
    defer rt.Close()
    c := Cage.Reserve(mut rt, 1, vm.ClusterPreset.Compact, 0) else {
        Assert(false)
        return
    }
    defer c.Release(mut rt)
    base: u64 = 1_048_576
    c.CommitDataRange(&rt, base, 256 * Kib) else {
        Assert(false)
        return
    }
    // 20,001 elements of 8 bytes: copies double to RepeatChunkBytes, then repeat it; the byte after is untouched.
    n: u64 = 20_001
    c.DataStore8(base +% 8 *% n, 0xEE)
    c.DataStore64(base, 0x1122_3344_5566_7788)
    Assert(c.DataRepeat(base, 8, n))
    var bad: u64 = 0
    var i: u64 = 0
    for i < n {
        if c.DataLoad64(base +% 8 *% i) != 0x1122_3344_5566_7788 {
            bad = bad +% 1
        }
        i = i +% 1
    }
    Assert(bad == 0 && c.DataLoad8(base +% 8 *% n) == 0xEE)
    // A 2-byte element at an odd offset, 3 and 1 elements (the second copies nothing).
    c.DataStore16(base +% 1, 0xBEEF)
    Assert(c.DataRepeat(base +% 1, 2, 3) && c.DataLoad16(base +% 3) == 0xBEEF && c.DataLoad16(base +% 5) == 0xBEEF)
    Assert(c.DataLoad8(base +% 7) == 0x11)
    Assert(c.DataRepeat(base +% 1, 2, 1) && c.DataRepeat(base +% 1, 2, 0))
}
