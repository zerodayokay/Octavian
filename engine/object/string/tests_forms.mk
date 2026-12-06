// Why: string forms, WTF-8 validation, surrogate rejoining, length caps, block-edge bounds, and str views must hold across all transitions.
// What: tests for forms/flags, surrogate-pair seam rejoining, StringTooLong refusal, thin/slice transitions, block-boundary over-read safety, planted verifier failures, and Summarize cutoffs.
// How: exercises WTF-8 construction and planted corruptions inside WithHeap.

import oct_heap.cage
import oct_heap.cx
import oct_heap.roots
import oct_heap.trusted
import std.mem
import tuning

/// U+D83D's lone three bytes (a high surrogate).
const High: [3]u8 = [0xED, 0xA0, 0xBD]
/// U+DE00's lone three bytes (a low surrogate).
const Low: [3]u8 = [0xED, 0xB8, 0x80]
/// U+1F600, the pair High and Low make (T5).
const Pair: [4]u8 = [0xF0, 0x9F, 0x98, 0x80]

/// `n` ASCII letters, cycling through the alphabet, written to `out`.
Letters(out: mut []u8, n: int): []u8 from out {
    for i in 0..n {
        out[i] = Trunc[u8](0x61 + i % 26)
    }
    return out[0..n]
}

FormsBody(input: []u8, a: &Arena, h: mut StrHeap, env: &HeapEnv, ck: mut Checks): HeapError!void {
    _ = a
    _ = input
    _ = env
    // ASCII, two- and three-byte BMP text, an astral scalar, a lone surrogate.
    ascii := try h.NewFlat("hello".AsBytes())
    cl := h.Cells()
    ck.That(cl.Form(ascii) == FormFlat && cl.Units(ascii) == 5 && cl.ByteLen(ascii) == 5)
    ck.That(cl.Flags(ascii) == FlagAscii | FlagUtf8)
    var bmp_b: [5]u8 = [0xC3, 0xA9, 0xE2, 0x82, 0xAC]
    bmp := try h.NewFlat(bmp_b[0..5])
    var astral_b: [4]u8 = [0xF0, 0x9F, 0x98, 0x80]
    astral := try h.NewFlat(astral_b[0..4])
    lone := try h.NewFlat(High[0..3])
    cl2 := h.Cells()
    ck.That(cl2.Units(bmp) == 2 && cl2.Flags(bmp) == FlagUtf8)
    ck.That(cl2.Units(astral) == 2 && cl2.Flags(astral) == FlagUtf8)
    ck.That(cl2.Units(lone) == 1 && cl2.Flags(lone) == 0)
    ck.That(cl2.CellSize(ascii) == 32 && FlatCellSize(9) == 40 && FlatCellSize(40) == 64)
    ck.That((try HoldsBytes(mut *h, bmp, bmp_b[0..5])))
    // Heavy-path CopyInto stack fits any 32-bit string (<= 33 entries), Leaves ring stack is power-of-two, and ChunkCrumbs matches CrumbStride.
    ck.That(CopyStackCap >= 64 && StackCap >= 65 && (StackCap & (StackCap - 1)) == 0 && ChunkCrumbs == ChunkBytes / Cast[int](tuning.CrumbStride) + 1)

    // T9 at the host boundary: a separated pair, an overlong form and a stray continuation byte are refused.
    var pair_b: [6]u8 = [0xED, 0xA0, 0x80, 0xED, 0xB0, 0x80]
    var overlong: [2]u8 = [0xC0, 0x80]
    var stray: [1]u8 = [0x80]
    for bad in [pair_b[0..6], overlong[0..2], stray[0..1]] {
        ck.That(Outcome(h.NewFlat(bad)) == 1)
    }
}

test "L1-27 forms, flags and T9's host validation" (sys: &System) {
    Assert(try WithHeap(sys, TestSecret, FormsBody))
}

SurrogateBody(input: []u8, a: &Arena, h: mut StrHeap, env: &HeapEnv, ck: mut Checks): HeapError!void {
    _ = a
    _ = input
    _ = env
    hi := try h.NewFlat(High[0..3])
    lo := try h.NewFlat(Low[0..3])
    // High then low rejoin into the pair's four bytes; low then high stay two lone surrogates (T5, T9).
    joined := try h.Concat(hi, lo)
    ck.That((try HoldsBytes(mut *h, joined, Pair[0..4])))
    ck.That(h.Cells().Units(joined) == 2 && h.Cells().Flags(joined) == FlagUtf8)
    apart := try h.Concat(lo, hi)
    var six: [6]u8 = [0xED, 0xB8, 0x80, 0xED, 0xA0, 0xBD]
    ck.That((try HoldsBytes(mut *h, apart, six[0..6])) && h.Cells().Flags(apart) == 0)

    // The same at the seam of long strings, the high half at the end of a rope's right leaf.
    var buf: [40]u8 = [0; 40]
    left_text := try h.NewFlat(Letters(mut buf[0..40], 40))
    left := try h.Concat(left_text, hi)
    right := try h.Concat(lo, left_text)
    ck.That(h.Cells().Form(left) == FormRope)
    long := try h.Concat(left, right)
    var want: [84]u8 = [0; 84]
    _ = Letters(mut want[0..40], 40)
    for i in 0..4 {
        want[40 + i] = Pair[i]
    }
    _ = Letters(mut want[44..84], 40)
    ck.That((try HoldsBytes(mut *h, long, want[0..84])))
    ck.That(h.Cells().Units(long) == 82 && h.Cells().Flags(long) == FlagUtf8)
}

test "L1-27 T5: a high and a low surrogate rejoin into one pair in that order only" (sys: &System) {
    Assert(try WithHeap(sys, TestSecret, SurrogateBody))
}

JoinSharesBody(input: []u8, a: &Arena, h: mut StrHeap, env: &HeapEnv, ck: mut Checks): HeapError!void {
    _ = a
    _ = input
    _ = env
    // A UTF-16 decoder appends a pair's halves one at a time (`s += hi; s += lo`). Each rejoin (T5) shares the long
    // side instead of copying it, so a step allocates a few fixed cells however long the string is (T11).
    var buf: [2000]u8 = [0; 2000]
    text := Letters(mut buf[0..2000], 2000)
    var s := try h.NewFlat(text)
    hi := try h.NewFlat(High[0..3])
    lo := try h.NewFlat(Low[0..3])
    for _ in 0..50 {
        s = try h.Concat(s, hi)
        before := h.agent_cx.alloc_top
        s = try h.Concat(s, lo)
        // The pair's flat cell and one rope: never a copy of the 2,000 bytes before them.
        ck.That(u64(h.agent_cx.alloc_top -% before) == 2 * FixedCellBytes)
        ck.That(CheckString(h.Cells(), s, none) == cx.CheckPassed)
    }
    var want: [2200]u8 = [0; 2200]
    for i in 0..2000 {
        want[i] = text[i]
    }
    for k in 0..50 {
        for j in 0..4 {
            want[2000 + 4 * k + j] = Pair[j]
        }
    }
    ck.That(h.Cells().Units(s) == 2100 && (try HoldsBytes(mut *h, s, want[0..2200])))

    // Long flat strings on both sides: each keeps its bytes as a slice of itself around the pair's own cell.
    var tb: [43]u8 = [0; 43]
    _ = Letters(mut tb[0..40], 40)
    for j in 0..3 {
        tb[40 + j] = High[j]
    }
    left := try h.NewFlat(tb[0..43])
    for j in 0..3 {
        tb[j] = Low[j]
    }
    _ = Letters(mut tb[3..43], 40)
    right := try h.NewFlat(tb[0..43])
    j := try h.Concat(left, right)
    cl := h.Cells()
    head := cl.Ref(cl.Ref(j))
    tail := cl.Word3(j)
    ck.That(cl.Form(j) == FormRope && cl.Units(j) == 82 && cl.ByteLen(j) == 84)
    ck.That(cl.Form(head) == FormSlice && cl.Ref(head) == left && cl.Units(head) == 40)
    ck.That(cl.Form(tail) == FormSlice && cl.Ref(tail) == right && cl.Word3(tail) == 3 && cl.Word3Hi(tail) == 1)
    for x in [j, head, tail] {
        ck.That(CheckString(cl, x, none) == cx.CheckPassed)
    }
    var joined: [84]u8 = [0; 84]
    _ = Letters(mut joined[0..40], 40)
    for i in 0..4 {
        joined[40 + i] = Pair[i]
    }
    _ = Letters(mut joined[44..84], 40)
    ck.That((try HoldsBytes(mut *h, j, joined[0..84])))

    // Leaves that hold more than the lone half: inside a rope, the leaf less its surrogate is a short copy and the
    // rope above it is rebuilt around it.
    var ab: [5]u8 = [0x61, 0x62, 0xED, 0xA0, 0xBD]
    var cd: [5]u8 = [0xED, 0xB8, 0x80, 0x63, 0x64]
    x := try h.Concat((try h.NewFlat(Letters(mut buf[0..40], 40))), (try h.NewFlat(ab[0..5])))
    y := try h.Concat(x, (try h.NewFlat(cd[0..5])))
    ck.That(h.Cells().Units(y) == 46 && CheckString(h.Cells(), y, none) == cx.CheckPassed)
    var xy: [48]u8 = [0; 48]
    _ = Letters(mut xy[0..40], 40)
    xy[40] = 0x61
    xy[41] = 0x62
    for i in 0..4 {
        xy[42 + i] = Pair[i]
    }
    xy[46] = 0x63
    xy[47] = 0x64
    ck.That((try HoldsBytes(mut *h, y, xy[0..48])))
}

test "L1-27 T5: a rejoined pair shares both sides' bytes, so appending halves stays linear" (sys: &System) {
    Assert(try WithHeap(sys, TestSecret, JoinSharesBody))
}

LimitBody(input: []u8, a: &Arena, h: mut StrHeap, env: &HeapEnv, ck: mut Checks): HeapError!void {
    _ = a
    _ = input
    _ = env
    // Doubling a 32-unit string 25 times makes 2^30 units, past T10's limit; every step is an O(1) rope.
    var buf: [32]u8 = [0; 32]
    var s := try h.NewFlat(Letters(mut buf[0..32], 32))
    for _ in 0..24 {
        s = try h.Concat(s, s)
    }
    ck.That(u64(h.Cells().Units(s)) == 1 << 29 && h.Cells().Depth(s) == 24)
    top := h.agent_cx.alloc_top
    ck.That(Outcome(h.Concat(s, s)) == 2)
    // T10: refused before anything was allocated, and the agent goes on.
    ck.That(h.agent_cx.alloc_top == top)
    t := try h.Concat(s, (try h.NewFlat("!".AsBytes())))
    ck.That(u64(h.Cells().Units(t)) == (1 << 29) + 1)
    ck.That(CheckString(h.Cells(), t, none) == cx.CheckPassed)
}

test "L1-27 T10: concatenation past the length limit is refused before it allocates" (sys: &System) {
    Assert(try WithHeap(sys, TestSecret, LimitBody))
}

FormsTransitionsBody(input: []u8, a: &Arena, h: mut StrHeap, env: &HeapEnv, ck: mut Checks): HeapError!void {
    _ = input
    _ = env
    var buf: [100]u8 = [0; 100]
    text := Letters(mut buf[0..100], 100)
    s := try h.NewFlat(text)
    // T11: a long substring with byte-boundary ends is a slice sharing the parent's bytes; a short one is a copy.
    long := try h.Substring(s, 10, 60)
    short := try h.Substring(s, 10, 20)
    cl := h.Cells()
    ck.That(cl.Form(long) == FormSlice && cl.Ref(long) == s && cl.Units(long) == 50)
    ck.That(cl.Form(short) == FormFlat && cl.Units(short) == 10)
    ck.That((try HoldsBytes(mut *h, long, text[10..60])) && (try HoldsBytes(mut *h, short, text[10..20])))
    // A slice of a slice shares the first parent.
    inner := try h.Substring(long, 5, 45)
    ck.That(h.Cells().Form(inner) == FormSlice && h.Cells().Ref(inner) == s && (try HoldsBytes(mut *h, inner, text[15..55])))

    // A cut through a surrogate pair copies, keeping the cut half as a lone surrogate (T11).
    var astral: [41]u8 = [0; 41]
    astral[0] = 0x78
    for i in 0..10 {
        for j in 0..4 {
            astral[1 + i * 4 + j] = Pair[j]
        }
    }
    p := try h.NewFlat(astral[0..41])
    cut := try h.Substring(p, 2, 21)
    var want: [41]u8 = [0; 41]
    for j in 0..3 {
        want[j] = Low[j]
    }
    for i in 0..9 {
        for j in 0..4 {
            want[3 + i * 4 + j] = Pair[j]
        }
    }
    ck.That(h.Cells().Form(cut) == FormFlat && h.Cells().Units(cut) == 19 && h.Cells().Flags(cut) == 0)
    ck.That((try HoldsBytes(mut *h, cut, want[0..39])))

    // A rope flattens once into a thin string forwarding to its flat result (T6), and every form passes its checks.
    r := try h.Concat(s, long)
    ck.That(h.Cells().Form(r) == FormRope && CheckString(h.Cells(), r, none) == cx.CheckPassed)
    flat := try h.Flatten(r)
    cl2 := h.Cells()
    ck.That(cl2.Form(r) == FormThin && cl2.Ref(r) == flat && cl2.Word3(r) == 32 && cl2.Depth(r) == 0)
    for x in [s, long, short, inner, p, cut, r, flat] {
        ck.That(CheckString(cl2, x, some(TestSecret)) == cx.CheckPassed)
    }

    // T4 and T16: the `str` of each form holds the bytes flattening gives (read by another path): flat, slice, thin,
    // a live rope, and a rope whose seam rejoined a pair (T5); a lone surrogate arrives as U+FFFD. The view's loan is
    // a `Heap`'s; this one stands on a context of its own, since `h` holds the agent's.
    live := try h.Concat(long, s)
    lone_hi := try h.NewFlat(High[0..3])
    lone_lo := try h.NewFlat(Low[0..3])
    hi_end := try h.Concat(s, lone_hi)
    lo_start := try h.Concat(lone_lo, long)
    joined := try h.Concat(hi_end, lo_start)
    ck.That(h.Cells().Form(live) == FormRope && h.Cells().Form(joined) == FormRope && h.Cells().Units(joined) == 152 && h.Cells().ByteLen(joined) == 154)
    var view_cx_blk := try trusted.AgentBlock.NewUnpublished()
    defer {
        _ = view_cx_blk.Free()
    }
    var view_cx := view_cx_blk.Split()
    var hp := roots.Heap.Of(mut view_cx)
    for x in [s, long, r, live, joined] {
        var vbuf: [4096]u8 = [0; 4096]
        v := try View(roots.MakeRef[roots.StrTag](&hp, x), h.Cells(), a)
        n := v.Len()
        (mut vbuf[0..n]).CopyFrom(v.AsBytes())
        ck.That((try HoldsBytes(mut *h, x, vbuf[0..n])))
    }
    // T4: a flat string and a slice of valid UTF-8 are viewed in place: through an arena that can give no more bytes
    // their views still succeed, where a lone surrogate's, which is converted into the arena, fails.
    var exhausted := mem.Failing.NewFrom(a.Alloc(), 1)
    var full := Arena.NewIn(exhausted.Alloc()) else {
        ck.That(false)
        return
    }
    defer full.Free()
    for {
        _ = full.Slice[u8](1) else {
            break
        }
    }
    for x in [s, long] {
        in_place := View(roots.MakeRef[roots.StrTag](&hp, x), h.Cells(), &full) else {
            ck.That(false)
            return
        }
        ck.That(in_place.Len() == Cast[int](h.Cells().ByteLen(x)))
    }
    var copied := true
    _ = View(roots.MakeRef[roots.StrTag](&hp, lone_hi), h.Cells(), &full) else { copied = false }
    ck.That(!copied)
    vs := try View(roots.MakeRef[roots.StrTag](&hp, long), h.Cells(), a)
    // Not UTF-8 would give the empty string, which the 50-unit view is not.
    view_want := str.From(text[10..60]) else { "" }
    ck.That(vs == view_want)
    vc := try View(roots.MakeRef[roots.StrTag](&hp, cut), h.Cells(), a)
    vb := vc.AsBytes()
    ck.That(vc.Len() == 39 && vb[0] == 0xEF && vb[1] == 0xBF && vb[2] == 0xBD)
}

test "L1-27 T11 form transitions, T6's thin form and T16's views" (sys: &System) {
    Assert(try WithHeap(sys, TestSecret, FormsTransitionsBody))
}

OverReadBody(input: []u8, a: &Arena, h: mut StrHeap, env: &HeapEnv, ck: mut Checks): HeapError!void {
    _ = input
    _ = env
    // Fill the nursery block so the last string's last byte is the block's last byte: three 8 KiB cells, then two
    // 4 KiB ones holding the same bytes, a twin before the string.
    var fill: [8168]u8 = [0x61; 8168]
    for _ in 0..3 {
        _ = try h.NewFlat(fill[0..8168])
    }
    var text: [4072]u8 = [0; 4072]
    for i in 0..2036 {
        text[2 * i] = 0xC3
        text[2 * i + 1] = 0xA9
    }
    twin := try h.NewFlat(text[0..4072])
    s := try h.NewFlat(text[0..4072])
    cl := h.Cells()
    block := s >> 12
    ck.That((u64(s) << 3) +% cl.CellSize(s) == u64(block +% 1) *% cage.BlockSize)
    // The next block of the chunk was never acquired, so it is not committed: a read past the string would fault.
    ck.That(cl.bt.GetDesc(block +% 1).state == trusted.BlockStateFree)

    // Every kernel over the string, each over its bytes in place: validation and summary, random and sequential access
    // (breadcrumbs cannot be allocated in the full block, so the scans run from the cursor), hashing, the view and the
    // atom probe.
    ck.That(CheckString(cl, s, none) == cx.CheckPassed)
    // T14's probe of a cell string (`SpansEqual`), both ways round; the bytes are equal, so it compares to the last.
    ck.That(cl.SpansEqual(cl.FlatSpan(twin), cl.FlatSpan(s)) && cl.SpansEqual(cl.FlatSpan(s), cl.FlatSpan(twin)))
    for i in [0, 1, 63, 64, 2034, 2035, 1000, 2035] {
        ck.That(UnitIs(try h.CharCodeAt(s, Cast[u64](i)), 0xE9))
    }
    ck.That((try h.CharCodeAt(s, 2036)).IsNone())
    _ = try h.HashOf(s)
    var view_cx_blk := try trusted.AgentBlock.NewUnpublished()
    defer {
        _ = view_cx_blk.Free()
    }
    var view_cx := view_cx_blk.Split()
    var hp := roots.Heap.Of(mut view_cx)
    v := try View(roots.MakeRef[roots.StrTag](&hp, s), h.Cells(), a)
    ck.That(v.Len() == 4072)
}

test "L1-27 T9: no string kernel reads past a string that ends at its block's last byte" (sys: &System) {
    Assert(try WithHeap(sys, TestSecret, OverReadBody))
}

PlantBody(input: []u8, a: &Arena, h: mut StrHeap, env: &HeapEnv, ck: mut Checks): HeapError!void {
    _ = a
    _ = input
    _ = env
    var buf: [40]u8 = [0; 40]
    text := Letters(mut buf[0..40], 40)
    s := try h.NewFlat(text)
    t := try h.NewFlat(text)
    r := try h.Concat(s, t)
    sl := try h.Substring(s, 0, 35)
    var long_text: [600]u8 = [0x61; 600]
    long := try h.NewFlat(long_text[0..600])
    cl := h.Cells()
    size := cl.CellSize(s)
    for x in [s, t, r, sl] {
        ck.That(CheckString(cl, x, none) == cx.CheckPassed)
    }
    // T9: a high surrogate followed at once by a low one, then flags that disagree with the bytes.
    var sep: [6]u8 = [0xED, 0xA0, 0x80, 0xED, 0xB0, 0x80]
    cl.WriteBytes(s, size, OffData, sep[0..6])
    ck.That(CheckString(cl, s, none) == T9Failed)
    cl.WriteBytes(s, size, OffData, text[0..6])
    ck.That(CheckString(cl, s, none) == cx.CheckPassed)
    // A missing flag is only slower; a flag the bytes do not earn is a T9 failure.
    ck.That(cl.c.WriteObjectByte((u64(s) << 3) +% cage.OffAux8, FlagUtf8))
    ck.That(CheckString(cl, s, none) == cx.CheckPassed)
    var e_acute: [2]u8 = [0xC3, 0xA9]
    cl.WriteBytes(s, size, OffData, e_acute[0..2])
    _ = cl.bt.CellStoreRef32(cl.c, s, FixedCellBytes, OffUnits, 39)
    cl.SetFlags(s, FlagAscii)
    ck.That(CheckString(cl, s, none) == T9Failed)
    cl.WriteBytes(s, size, OffData, text[0..2])
    _ = cl.bt.CellStoreRef32(cl.c, s, FixedCellBytes, OffUnits, 40)
    ck.That(CheckString(cl, s, none) == cx.CheckPassed)
    // T9 across the validator's chunk edge: a separated pair whose low half starts two bytes before a cut.
    var hi3: [3]u8 = [0xED, 0xA0, 0x80]
    var lo3: [3]u8 = [0xED, 0xB0, 0x80]
    cl3 := cl
    lsize := cl3.CellSize(long)
    cl3.WriteBytes(long, lsize, OffData +% 508, hi3[0..3])
    cl3.WriteBytes(long, lsize, OffData +% 511, lo3[0..3])
    _ = cl3.bt.CellStoreRef32(cl3.c, long, FixedCellBytes, OffUnits, 600 - 4)
    _ = cl3.c.WriteObjectByte((u64(long) << 3) +% cage.OffAux8, 0)
    ck.That(!cl3.ValidSpan(cl3.FlatSpan(long)) && CheckString(cl3, long, none) == T9Failed)
    // T10: a length past the limit.
    _ = cl.bt.CellStoreRef32(cl.c, t, FixedCellBytes, OffUnits, Trunc[u32](tuning.StringMaxUnits +% 1))
    ck.That(CheckString(cl, t, none) == T10Failed)
    _ = cl.bt.CellStoreRef32(cl.c, t, FixedCellBytes, OffUnits, 40)
    // T11: a rope whose length is not its children's, a slice of a rope.
    _ = cl.bt.CellStoreRef32(cl.c, r, FixedCellBytes, OffByteLen, 79)
    ck.That(CheckString(cl, r, none) == T11Failed)
    _ = cl.bt.CellStoreRef32(cl.c, r, FixedCellBytes, OffByteLen, 80)
    _ = cl.bt.CellStoreRef32(cl.c, sl, FixedCellBytes, OffRef, r)
    ck.That(CheckString(cl, sl, none) == T11Failed)
    _ = cl.bt.CellStoreRef32(cl.c, sl, FixedCellBytes, OffRef, s)
    ck.That(CheckString(cl, sl, none) == cx.CheckPassed)
    ck.That(CheckString(cl, r, none) == cx.CheckPassed)
    // T9 on a rope: an ASCII flag one child does not hold.
    _ = cl.c.WriteObjectByte((u64(t) << 3) +% cage.OffAux8, FlagUtf8)
    ck.That(CheckString(cl, r, none) == T9Failed)
    _ = cl.c.WriteObjectByte((u64(t) << 3) +% cage.OffAux8, FlagAscii | FlagUtf8)
    ck.That(CheckString(cl, r, none) == cx.CheckPassed)
    // T13 and T14 on a slice: breadcrumbs, the atom bit, a cached hash that is not its bytes'.
    for bad in [FlagHasIndex, FlagAtom] {
        _ = cl.c.WriteObjectByte((u64(sl) << 3) +% cage.OffAux8, FlagAscii | FlagUtf8 | bad)
        want: u32 = if bad == FlagHasIndex { T13Failed } else { T14Failed }
        ck.That(CheckString(cl, sl, none) == want)
    }
    _ = cl.c.WriteObjectByte((u64(sl) << 3) +% cage.OffAux8, FlagAscii | FlagUtf8 | FlagHash)
    _ = cl.bt.CellStoreRef32(cl.c, sl, FixedCellBytes, OffHash, HashBytes(text[0..35], TestSecret))
    ck.That(CheckString(cl, sl, some(TestSecret)) == cx.CheckPassed)
    _ = cl.bt.CellStoreRef32(cl.c, sl, FixedCellBytes, OffHash, HashBytes(text[0..35], TestSecret) ^ 1)
    ck.That(CheckString(cl, sl, some(TestSecret)) == T14Failed)
}

SubstringFlagsBody(input: []u8, a: &Arena, h: mut StrHeap, env: &HeapEnv, ck: mut Checks): HeapError!void {
    _ = input
    _ = a
    _ = env
    // An ASCII substring of a non-ASCII string: the slice inherits the parent's flags in O(1), the copy earns exact
    // ones, and both pass T9's check.
    var text: [42]u8 = [0; 42]
    text[0] = 0xC3
    text[1] = 0xA9
    _ = Letters(mut text[2..42], 40)
    s := try h.NewFlat(text[0..42])
    sl := try h.Substring(s, 1, 41)
    cp := try h.Substring(s, 1, 11)
    cl := h.Cells()
    ck.That(cl.Form(sl) == FormSlice && (cl.Flags(sl) & FlagAscii) == 0)
    ck.That(cl.Form(cp) == FormFlat && (cl.Flags(cp) & (FlagAscii | FlagUtf8)) == FlagAscii | FlagUtf8)
    ck.That(CheckString(cl, sl, none) == cx.CheckPassed && CheckString(cl, cp, none) == cx.CheckPassed)
}

test "L1-27 T9: substrings carry flags their bytes earn" (sys: &System) {
    Assert(try WithHeap(sys, TestSecret, SubstringFlagsBody))
}

test "L1-27 HV1-lite's T9, T10 and T11 checks each fail on a planted violation" (sys: &System) {
    Assert(try WithHeap(sys, TestSecret, PlantBody))
}

test "L1-27 6.1: Summarize counts lone surrogates, pairs and BMP text below its cutoff and at every vector width's edges" (sys: &System) {
    _ = sys
    var buf: [600]u8 = [0; 600]
    // Lone high, lone low, low then high (two lone halves, canonical), the pair, two- and three-byte text; each with
    // its UTF-16 units and whether it is UTF-8.
    var low_high: [6]u8 = [0; 6]
    (mut low_high[0..3]).CopyFrom(Low[..])
    (mut low_high[3..6]).CopyFrom(High[..])
    high := High
    low := Low
    pair := Pair
    bmp: [5]u8 = [0xC3, 0xA9, 0xE2, 0x82, 0xAC]
    pieces := [high[..], low[..], low_high[..], pair[..], bmp[..]]
    units: [5]u64 = [1, 1, 2, 2, 2]
    utf8: [5]bool = [false, false, false, true, true]
    // Below `SummarizeVectorMin` one scalar pass counts; from it, std's kernels, held to that pass as the reference.
    lens := [7, 8, 14, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129, 255, 256, 257, 511, 512, 513, 600]
    for p in 0..pieces.Len() {
        piece := pieces[p]
        for n in lens {
            // The piece at the start, the middle, one byte before the end and at the very end of `n` bytes.
            for at in [0, (n - piece.Len()) / 2, n - piece.Len() - 1, n - piece.Len()] {
                _ = Letters(mut buf[0..n], n)
                (mut buf[at..at + piece.Len()]).CopyFrom(piece)
                got := Summarize(buf[0..n])
                want := SummarizeScalar(buf[0..n])
                Assert(Valid(buf[0..n]))
                Assert(got.units == want.units && got.units == Cast[u64](n - piece.Len()) + units[p])
                Assert(got.utf8 == want.utf8 && got.utf8 == utf8[p] && !got.ascii)
            }
        }
    }
    // The pieces alone, and the empty run.
    for p in 0..pieces.Len() {
        got := Summarize(pieces[p])
        Assert(got.units == units[p] && got.utf8 == utf8[p])
    }
    empty := Summarize(buf[0..0])
    Assert(empty.units == 0 && empty.ascii && empty.utf8)
}
