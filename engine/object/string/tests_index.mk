// Why: rope flattening, CharCodeAt breadcrumbs, agent cursor caching, empty/boundary substrings, and fuzzing must match UTF-16 semantics.
// What: charCodeAt fuzz test and tests for depth-64 rope flattening, CharCodeAt vs UTF-16, boundary substrings, and planted T12/T13 check failures.
// How: constructs mixed-width WTF-8 buffers alongside UTF-16 reference arrays and verifies every unit and substring slice.

import oct_heap.cx
import std.testing
import tuning

test "charCodeAt" {
    testing.Fuzz(FuzzCharCodeAt)
}

/// `n` units of mixed width: ASCII, two-, three- and four-byte sequences in turn, written as WTF-8 to `out` and as
/// UTF-16 to `ref`; returns the byte count.
MixedText(n: int, out: mut []u8, ref: mut []u16): int {
    var units: [1024]u16 = [0; 1024]
    var i := 0
    var k := 0
    for i < n {
        sel := k % 4
        if sel == 0 {
            units[i] = Trunc[u16](0x41 + k % 26)
        } else if sel == 1 {
            units[i] = Trunc[u16](0xE0 + k % 16)
        } else if sel == 2 {
            units[i] = Trunc[u16](0x4E00 + k % 512)
        } else if i + 1 < n {
            units[i] = 0xD83D
            i += 1
            units[i] = Trunc[u16](0xDE00 + k % 64)
        } else {
            units[i] = 0x7A
        }
        i += 1
        k += 1
    }
    for j in 0..n {
        ref[j] = units[j]
    }
    return EncodeUnits(units[0..n], out)
}

FlattenBody(input: []u8, a: &Arena, h: mut StrHeap, env: &HeapEnv, ck: mut Checks): HeapError!void {
    _ = input
    _ = a
    _ = env
    var buf: [40]u8 = [0; 40]
    for i in 0..40 {
        buf[i] = Trunc[u8](0x30 + i % 10)
    }
    piece := try h.NewFlat(buf[0..40])
    // T12: `+=` sixty-four times makes a rope of depth 64, the limit, each step O(1).
    var acc := piece
    for _ in 0..64 {
        acc = try h.Concat(acc, piece)
    }
    cl := h.Cells()
    ck.That(cl.Form(acc) == FormRope && cl.Depth(acc) == tuning.MaxRopeDepth && cl.Units(acc) == 65 * 40)
    ck.That(CheckString(cl, acc, none) == cx.CheckPassed)
    // Indexing flattens it once: one flat cell of its size is allocated, and the rope becomes thin.
    before := h.agent_cx.alloc_top
    ck.That(UnitIs(try h.CharCodeAt(acc, 2599), 0x39))
    after := h.agent_cx.alloc_top
    ck.That(u64(after -% before) == FlatCellSize(2600))
    ck.That(h.Cells().Form(acc) == FormThin)
    ck.That(UnitIs(try h.CharCodeAt(acc, 1234), 0x34) && h.agent_cx.alloc_top == after)
    // T11: one more `+=` past the limit flattens the deeper side first, so no rope grows past 64.
    var deep := piece
    for _ in 0..64 {
        deep = try h.Concat(deep, piece)
    }
    deeper := try h.Concat(deep, piece)
    ck.That(h.Cells().Depth(deeper) == 1 && h.Cells().Form(deep) == FormThin)
    ck.That(CheckString(h.Cells(), deeper, none) == cx.CheckPassed)
}

test "L1-28 T12: a rope of depth 64 built by += flattens once, on first index" (sys: &System) {
    Assert(try WithHeap(sys, TestSecret, FlattenBody))
}

IndexBody(input: []u8, a: &Arena, h: mut StrHeap, env: &HeapEnv, ck: mut Checks): HeapError!void {
    _ = input
    _ = a
    _ = env
    var bytes: [4096]u8 = [0; 4096]
    var ref: [1024]u16 = [0; 1024]
    n := 700
    k := MixedText(n, mut bytes[0..4096], mut ref[0..1024])
    s := try h.NewFlat(bytes[0..k])
    // T1 needs no index; units below the first stride scan from 0 and build nothing.
    ck.That(UnitIs(try h.CharCodeAt(s, 10), ref[10]))
    ck.That((h.Cells().Flags(s) & FlagHasIndex) == 0)
    // T13: the first random access past the stride builds the breadcrumbs, once.
    ck.That(UnitIs(try h.CharCodeAt(s, 600), ref[600]))
    ck.That((h.Cells().Flags(s) & FlagHasIndex) != 0)
    crumbs := h.Cells().Ref(s)
    ck.That(h.Cells().Form(crumbs) == u32(InstanceInternalStringIndex))
    // Random order, then sequential order, all agree with the reference; the cursor follows the last access.
    var x: u32 = 12345
    for _ in 0..2000 {
        x = x *% 1103515245 +% 12345
        i := Cast[int]((x >> 8) % Cast[u32](n))
        ck.That(UnitIs(try h.CharCodeAt(s, Cast[u64](i)), ref[i]))
    }
    for i in 0..n {
        ck.That(UnitIs(try h.CharCodeAt(s, Cast[u64](i)), ref[i]))
    }
    entry := h.state.GetCursorCache(CursorSlot(s))
    ck.That(entry.ok && entry.str_key == u64(s) && (entry.packed_cursor >> 32) & 0x7FFF_FFFF == Cast[u64](n - 1))
    ck.That(h.Cells().Ref(s) == crumbs)
    ck.That(CheckString(h.Cells(), s, none) == cx.CheckPassed)
    // A slice indexes through its parent's breadcrumbs.
    sl := try h.Substring(s, 100, 650)
    ck.That(h.Cells().Form(sl) == FormSlice)
    for i in [0, 1, 63, 64, 300, 549] {
        ck.That(UnitIs(try h.CharCodeAt(sl, Cast[u64](i)), ref[100 + i]))
    }
    // The same text as a rope of two halves cut inside a pair (T5 rejoins it) indexes the same.
    k1 := EncodeUnits(ref[0..351], mut bytes[0..4096])
    left := try h.NewFlat(bytes[0..k1])
    k2 := EncodeUnits(ref[351..n], mut bytes[0..4096])
    right := try h.NewFlat(bytes[0..k2])
    r := try h.Concat(left, right)
    for i in 0..n {
        ck.That(UnitIs(try h.CharCodeAt(r, Cast[u64](i)), ref[i]))
    }
}

test "L1-28 T1, T2, T13: charCodeAt through breadcrumbs and the cursor agrees with UTF-16" (sys: &System) {
    Assert(try WithHeap(sys, TestSecret, IndexBody))
}

PlantCrumbsBody(input: []u8, a: &Arena, h: mut StrHeap, env: &HeapEnv, ck: mut Checks): HeapError!void {
    _ = input
    _ = a
    _ = env
    var bytes: [4096]u8 = [0; 4096]
    var ref: [1024]u16 = [0; 1024]
    k := MixedText(300, mut bytes[0..4096], mut ref[0..1024])
    s := try h.NewFlat(bytes[0..k])
    _ = try h.CharCodeAt(s, 200)
    var buf: [40]u8 = [0; 40]
    for i in 0..40 {
        buf[i] = 0x61
    }
    piece := try h.NewFlat(buf[0..40])
    r := try h.Concat(piece, piece)
    cl := h.Cells()
    ck.That(CheckString(cl, s, none) == cx.CheckPassed && CheckString(cl, r, none) == cx.CheckPassed)
    // T12: a rope with the hash-computed bit, the atom bit, or deeper than T11's limit.
    cl.SetFlags(r, FlagHash)
    ck.That(CheckString(cl, r, none) == T12Failed)
    ck.That(cl.c.WriteObjectByte((u64(r) << 3) +% 4, FlagAscii | FlagUtf8 | FlagAtom))
    ck.That(CheckString(cl, r, none) == T12Failed)
    ck.That(cl.c.WriteObjectByte((u64(r) << 3) +% 4, FlagAscii | FlagUtf8))
    ck.That(cl.bt.CellCasAux16(cl.c, r, FixedCellBytes, 1, tuning.MaxRopeDepth + 1).ok)
    ck.That(CheckString(cl, r, none) == T12Failed)
    ck.That(cl.bt.CellCasAux16(cl.c, r, FixedCellBytes, tuning.MaxRopeDepth + 1, 1).ok)
    ck.That(CheckString(cl, r, none) == cx.CheckPassed)
    // T13: a breadcrumb that names the wrong byte.
    crumbs := cl.Ref(s)
    size := IndexCellSize(CrumbCount(300))
    good := cl.bt.CellLoadRef32(cl.c, crumbs, size, OffCrumbs + 8)
    _ = cl.bt.CellStoreRef32(cl.c, crumbs, size, OffCrumbs + 8, good +% 1)
    ck.That(CheckString(cl, s, none) == T13Failed)
    _ = cl.bt.CellStoreRef32(cl.c, crumbs, size, OffCrumbs + 8, good)
    ck.That(CheckString(cl, s, none) == cx.CheckPassed)
}

EndBody(input: []u8, a: &Arena, h: mut StrHeap, env: &HeapEnv, ck: mut Checks): HeapError!void {
    _ = input
    _ = a
    _ = env
    // A substring to the end of a non-ASCII string whose length is a multiple of the stride: the end has no
    // breadcrumb of its own (`s.substring(5)` at 128 and 192 units).
    var bytes: [4096]u8 = [0; 4096]
    var ref: [1024]u16 = [0; 1024]
    for n in [128, 192] {
        k := MixedText(n, mut bytes[0..4096], mut ref[0..1024])
        s := try h.NewFlat(bytes[0..k])
        _ = try h.CharCodeAt(s, Cast[u64](n - 1))
        tail := try h.Substring(s, 5, Cast[u64](n))
        ck.That(Cast[int](h.Cells().Units(tail)) == n - 5)
        for i in 0..n - 5 {
            ck.That(UnitIs(try h.CharCodeAt(tail, Cast[u64](i)), ref[5 + i]))
        }
        ck.That(CheckString(h.Cells(), tail, none) == cx.CheckPassed)
    }
}

EmptyCutBody(input: []u8, a: &Arena, h: mut StrHeap, env: &HeapEnv, ck: mut Checks): HeapError!void {
    _ = input
    _ = a
    _ = env
    // An empty range at a pair's second half (`"😀".substring(1, 1)`) is the empty string, as at any other unit.
    var two: [8]u8 = [0xF0, 0x9F, 0x98, 0x80, 0xF0, 0x9F, 0x98, 0x81]
    s := try h.NewFlat(two[0..8])
    for k in [0, 1, 2, 3, 4] {
        e := try h.Substring(s, Cast[u64](k), Cast[u64](k))
        cl := h.Cells()
        ck.That(cl.Units(e) == 0 && cl.ByteLen(e) == 0 && CheckString(cl, e, none) == cx.CheckPassed)
    }
}

test "L1-28 T11: an empty substring at any unit, a pair's second half included, is empty" (sys: &System) {
    Assert(try WithHeap(sys, TestSecret, EmptyCutBody))
}

test "L1-28 T13: a substring to the end of a string a whole number of strides long" (sys: &System) {
    Assert(try WithHeap(sys, TestSecret, EndBody))
}

test "L1-28 HV1-lite's T12 and T13 checks each fail on a planted violation" (sys: &System) {
    Assert(try WithHeap(sys, TestSecret, PlantCrumbsBody))
}
