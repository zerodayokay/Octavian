// Why: PrepareForPublish must flatten ropes, unthin slices, compute numeric/index bits, and pass CheckPublishedString before public publication.
// What: test verifying canonical numeric bits, rope/thin/slice preparation, breadcrumb promotion, and planted T15 failure detection.
// How: exercises PrepareForPublish across numeric strings, ropes, and slices inside WithHeap.

import oct_heap.cage
import oct_heap.cx

PreparePublishBody(input: []u8, a: &Arena, h: mut StrHeap, env: &HeapEnv, ck: mut Checks): HeapError!void {
    _ = input
    _ = a
    _ = env

    // 1. Canonical numeric flags & array-index bits on flat strings.
    s_num := try h.NewFlat("42".AsBytes())
    s_neg0 := try h.NewFlat("-0".AsBytes())
    s_nan := try h.NewFlat("NaN".AsBytes())
    s_float := try h.NewFlat("1.5".AsBytes())
    s_word := try h.NewFlat("hello".AsBytes())
    ck.That(!h.Cells().IsPreparedForPublish(s_num))

    for idx in [s_num, s_neg0, s_nan, s_float, s_word] {
        p := try h.PrepareForPublish(idx)
        ck.That(p == idx)
        ck.That(h.Cells().IsPreparedForPublish(p))
    }

    cl := h.Cells()
    ck.That((cl.Flags(s_num) & (FlagHash | FlagArrayIndex | FlagCanonicalNumericComputed | FlagCanonicalNumeric)) == (FlagHash | FlagArrayIndex | FlagCanonicalNumericComputed | FlagCanonicalNumeric))
    ck.That((cl.Flags(s_neg0) & (FlagCanonicalNumericComputed | FlagCanonicalNumeric | FlagArrayIndex)) == (FlagCanonicalNumericComputed | FlagCanonicalNumeric))
    ck.That((cl.Flags(s_nan) & (FlagCanonicalNumericComputed | FlagCanonicalNumeric)) == (FlagCanonicalNumericComputed | FlagCanonicalNumeric))
    ck.That((cl.Flags(s_float) & (FlagCanonicalNumericComputed | FlagCanonicalNumeric | FlagArrayIndex)) == (FlagCanonicalNumericComputed | FlagCanonicalNumeric))
    ck.That((cl.Flags(s_word) & (FlagHash | FlagCanonicalNumericComputed | FlagCanonicalNumeric)) == (FlagHash | FlagCanonicalNumericComputed))

    // 2. Non-ASCII rope > 64 units: PrepareForPublish flattens, builds public pinned breadcrumbs, and prepares.
    var part: [90]u8 = [0; 90]
    for i in 0..45 {
        part[2 * i] = 0xD0
        part[2 * i + 1] = Trunc[u8](0x90 + i % 32)
    }
    left := try h.NewFlat(part[0..90])
    right := try h.NewFlat(part[0..90])
    rope := try h.Concat(left, right)
    ck.That(h.Cells().Form(rope) == FormRope && !h.Cells().IsPreparedForPublish(rope))
    flat_rope := try h.PrepareForPublish(rope)
    ck.That(h.Cells().Form(flat_rope) == FormFlat && h.Cells().IsPreparedForPublish(flat_rope))
    ck.That((h.Cells().Flags(flat_rope) & FlagHasIndex) != 0)
    crumbs := h.Cells().FlatCrumbs(flat_rope) else {
        ck.That(false)
        return
    }
    ck.That((h.Cells().Gc(crumbs) & (cage.GcPublic | cage.GcPinned)) == (cage.GcPublic | cage.GcPinned))

    // 3. Slice pointing through a thin parent: PrepareForPublish unthins and prepares parent.
    var wide_src: [80]u8 = [0; 80]
    for i in 0..80 {
        wide_src[i] = Trunc[u8](0x61 + (i % 26))
    }
    parent_flat := try h.NewFlat(wide_src[0..80])
    sl := try h.Substring(parent_flat, 5, 55)
    var atoms := try AtomTable.New(h.pool)
    defer atoms.Release(h.pool)
    atom := try h.Intern(&atoms, parent_flat)
    ck.That(h.Cells().Form(parent_flat) == FormThin)
    sp0 := h.Cells().SliceParent(sl) else {
        ck.That(false)
        return
    }
    ck.That(sp0 == parent_flat)

    prep_sl := try h.PrepareForPublish(sl)
    ck.That(prep_sl == sl)
    sp1 := h.Cells().SliceParent(sl) else {
        ck.That(false)
        return
    }
    ck.That(sp1 == atom)
    ck.That(h.Cells().IsPreparedForPublish(sl))
    ck.That(CheckPublishedString(h.Cells(), atom, some(TestSecret)) == cx.CheckPassed)

    // 4. Planted T15 check on a public string missing canonical-numeric or hash bits.
    _ = h.Cells().c.WriteObjectByte((u64(atom) << 3) +% cage.OffAux8, h.Cells().Flags(atom) & ~FlagCanonicalNumericComputed)
    ck.That(CheckPublishedString(h.Cells(), atom, some(TestSecret)) == T15Failed)
    _ = h.Cells().c.WriteObjectByte((u64(atom) << 3) +% cage.OffAux8, h.Cells().Flags(atom) | FlagCanonicalNumericComputed)
    ck.That(CheckPublishedString(h.Cells(), atom, some(TestSecret)) == cx.CheckPassed)
}

test "L6-05 string H7 Step 1 PrepareForPublish, canonical numeric flags, breadcrumbs and T15" (sys: &System) {
    Assert(try WithHeap(sys, TestSecret, PreparePublishBody))
}
