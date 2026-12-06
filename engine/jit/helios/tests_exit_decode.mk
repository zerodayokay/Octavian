// Why: The exit-descriptor decoder must reject any malformed, out-of-range, padded-varint, or structurally unsafe byte stream without panicking so the deopt shim never consumes invalid indices.
// What: `ExitDecodes`, `ExitPut`, `ExitOneFrame`, `ExitOneObject`, `ExitCounts`, and 10 `test` blocks targeting single-field boundary violations against accepted control descriptors.
// How: Mutates one byte or field at a time in valid minimal streams (pending registers, const/slot indices, scratch registers, raw `argc`, padded varints, allocating recipes in results, bounds, offsets, and delta bases) and asserts rejection.

// The one-descriptor stream of `body`, opened, and whether descriptor 0 decodes.
ExitDecodes(a: &Arena, body: []u8): bool {
    starts := [0]
    bytes := ExitTestStream(a, body, starts[..]) else { return false }
    t := ExitTable.Open(bytes) else { return false }
    return t.Descriptor(0).IsSome()
}

// Appends `bytes` to `body`; false when the arena is exhausted.
ExitPut(body: mut List[u8], bytes: []u8): bool {
    for c in bytes {
        body.Push(c) else { return false }
    }
    return true
}

// A full one-frame descriptor of one register: `flags`, kind none, no objects, the result recipe `result` (empty for
// none), the frame's `p` (pending register + 1, a varint), header recipes with argc `Keep` and register 1's
// recipe `last`: whether it decodes.
ExitOneFrame(flags: u8, result: []u8, p: []u8, last: []u8, a: &Arena): bool {
    var body := List[u8].New(a)
    head := [flags, ExitNoKind, 0, 0, 1]
    code_offset := [u8(0), 0]
    regs := [u8(1), 0, 15, 0, 0]
    ok := ExitPut(mut body, head[..]) && ExitPut(mut body, result) && ExitPut(mut body, code_offset[..]) && ExitPut(mut body, p) && ExitPut(mut body, regs[..]) && ExitPut(mut body, last)
    return ok && ExitDecodes(a, body.Items())
}

test "L5-13 exitdesc: a pending register past the frame's registers, or a result with nowhere to go, is refused" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    und := [u8(0)]
    rax := [u8(10), 0]
    // Register 1 is the highest destination. This (0) and 2 are invalid.
    Assert(ExitOneFrame(ExitFlagResult, rax[..], [u8(2)][..], und[..], a))
    Assert(!ExitOneFrame(ExitFlagResult, rax[..], [u8(1)][..], und[..], a))
    Assert(!ExitOneFrame(ExitFlagResult, rax[..], [u8(3)][..], und[..], a))
    Assert(!ExitOneFrame(ExitFlagResult, rax[..], [u8(0xFF), 0xFF, 0xFF, 0xFF, 0x0F][..], und[..], a))
    Assert(!ExitOneFrame(ExitFlagResult, rax[..], [u8(2)][..], [u8(1)][..], a))
    // A result recipe and no pending register; a pending register and no result recipe.
    Assert(!ExitOneFrame(ExitFlagResult, rax[..], [u8(0)][..], und[..], a))
    Assert(!ExitOneFrame(0, rax[0..0], [u8(2)][..], und[..], a))
}

test "L5-13 exitdesc: a Const index past i32 and a slot that is no value's are refused" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    p0 := [u8(0)]
    none_r := p0[0..0]
    // Const 2^31 - 1 decodes; Const 2^31 would be a negative index.
    Assert(ExitOneFrame(0, none_r, p0[..], [u8(3), 0xFF, 0xFF, 0xFF, 0xFF, 0x07][..], a))
    Assert(!ExitOneFrame(0, none_r, p0[..], [u8(3), 0x80, 0x80, 0x80, 0x80, 0x08][..], a))
    // Slot -3 (the closure) and -4 (the first spill slot) decode; -2 (the Lumen-frame offset), -1 (the descriptor
    // word), 0 (the saved rbp), 1 (the return address) and 60 (the caller's frame) do not, by zigzag code.
    Assert(ExitOneFrame(0, none_r, p0[..], [u8(4), 5][..], a))
    Assert(ExitOneFrame(0, none_r, p0[..], [u8(4), 7][..], a))
    for z in [u8(3), 1, 0, 2, 4, 120] {
        Assert(!ExitOneFrame(0, none_r, p0[..], [u8(4), z][..], a))
    }
    // The return address's low half boxed as an object index.
    Assert(!ExitOneFrame(0, none_r, p0[..], [u8(9), 2, 6][..], a))
    Assert(ExitOneFrame(0, none_r, p0[..], [u8(9), 7, 6][..], a))
}

test "L5-13 exitdesc: scratch registers and an unknown index kind are refused" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    p := [u8(0)]
    Assert(ExitOneFrame(0, p[0..0], p[..], [u8(10), 0][..], a))
    Assert(!ExitOneFrame(0, p[0..0], p[..], [u8(10), 11][..], a))
    Assert(ExitOneFrame(0, p[0..0], p[..], [u8(16), 14][..], a))
    Assert(!ExitOneFrame(0, p[0..0], p[..], [u8(16), 15][..], a))
    Assert(!ExitOneFrame(0, p[0..0], p[..], [u8(9), 7, 14][..], a))
}

test "L5-13 exitdesc: a raw argc recipe and a ledger site's presence have distinct rules" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    Assert(!ExitDecodes(a, [u8(0), ExitNoKind, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0][..]))
    // An inlined argc must have a constant entry; there is no preexisting inlined Lumen frame.
    Assert(!ExitDecodes(a, [u8(0), ExitNoKind, 0, 0, 2, 0, 0, 0, 0, 0, 15, 0, 0, 1, 0, 0, 0, 0, 15, 0, 0][..]))
    // A check records its own site when either the record or the offset differs.
    Assert(ExitDecodes(a, [ExitFlagSite, u8(0), 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 15, 0, 0][..]))
    Assert(ExitDecodes(a, [ExitFlagSite, u8(0), 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 15, 0, 0][..]))
    Assert(!ExitDecodes(a, [ExitFlagSite, u8(0), 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 15, 0, 0][..]))
    // A call result and guard ledger kind cannot share a descriptor.
    Assert(!ExitDecodes(a, [ExitFlagResult, u8(0), 0, 0, 1, 10, 0, 0, 0, 2, 1, 0, 15, 0, 0, 0][..]))
}

test "L5-13 exitdesc: a padded varint is refused (one descriptor, one byte string)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    p0 := [u8(0)]
    // Register 0's recipe `Const 5`, written in one byte, then padded to two and to five.
    Assert(ExitOneFrame(0, p0[0..0], p0[..], [u8(3), 5][..], a))
    Assert(!ExitOneFrame(0, p0[0..0], p0[..], [u8(3), 0x85, 0x00][..], a))
    Assert(!ExitOneFrame(0, p0[0..0], p0[..], [u8(3), 0x85, 0x80, 0x80, 0x80, 0x00][..], a))
    // The pending field padded.
    Assert(!ExitOneFrame(0, p0[0..0], [u8(0x80), 0x00][..], [u8(0)][..], a))
    // A site for an exit that records no ledger kind.
    Assert(!ExitOneFrame(ExitFlagSite, p0[0..0], p0[..], [u8(0)][..], a))
}

// A full one-frame descriptor of one register with one `Remat` object of one field: `flags`, its result recipe,
// `p`, register 0's recipe and the field's recipe.
ExitOneObject(flags: u8, result: []u8, p: u8, cell: u8, field: []u8, a: &Arena): bool {
    var body := List[u8].New(a)
    head := [flags, ExitNoKind, 1, 1, 1]
    frame := [u8(0), 0, p, 1, 0, 15, 0, 0]
    // Register 0's recipe: `cell`, with object id 0 when it is `Remat`.
    remat := [cell, 0]
    cell_bytes := if cell == 17 { remat[..] } else { remat[0..1] }
    object := [u8(40), 1]
    ok := ExitPut(mut body, head[..]) && ExitPut(mut body, result) && ExitPut(mut body, frame[..]) && ExitPut(mut body, cell_bytes) && ExitPut(mut body, object[..]) && ExitPut(mut body, field)
    return ok && ExitDecodes(a, body.Items())
}

test "L5-13 exitdesc: allocating recipes stay out of the result and Arguments out of an object's fields" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    rax := [u8(10), 0]
    // The controls: register 0 is object 0, whose field is `undefined`, a constant, or object 0 itself.
    Assert(ExitOneObject(0, rax[0..0], 0, 17, [u8(0)][..], a))
    Assert(ExitOneObject(0, rax[0..0], 0, 17, [u8(3), 9][..], a))
    Assert(ExitOneObject(0, rax[0..0], 0, 17, [u8(17), 0][..], a))
    Assert(ExitOneObject(ExitFlagResult, rax[..], 2, 0, [u8(0)][..], a))
    // A lazy result that rematerializes object 0, or materializes an `arguments` object, would allocate during exit reconstruction
    // step 2; `Keep` has no cell to keep.
    Assert(!ExitOneObject(ExitFlagResult, [u8(17), 0][..], 2, 0, [u8(0)][..], a))
    Assert(!ExitOneObject(ExitFlagResult, [u8(18)][..], 2, 0, [u8(0)][..], a))
    Assert(!ExitOneObject(ExitFlagResult, [u8(15)][..], 2, 0, [u8(0)][..], a))
    // An `arguments` field names no frame; a `Keep` field no cell.
    Assert(!ExitOneObject(0, rax[0..0], 0, 0, [u8(18)][..], a))
    Assert(!ExitOneObject(0, rax[0..0], 0, 0, [u8(15)][..], a))
}

// A full descriptor whose object count, field count and frame count are `counts` (varints), followed by one frame
// of no registers and nothing else: whether it decodes.
ExitCounts(counts: [3][]u8, a: &Arena): bool {
    var body := List[u8].New(a)
    head := [u8(0), ExitNoKind]
    frame := [u8(0), 0, 0, 0, 0, 15, 0, 0]
    var ok := ExitPut(mut body, head[..])
    for f in counts {
        ok = ok && ExitPut(mut body, f)
    }
    return ok && ExitPut(mut body, frame[..]) && ExitDecodes(a, body.Items())
}

test "L5-13 exitdesc: counts the bytes cannot hold are refused (the shim's Roots scope is bounded by the stream)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    big := [u8(0xFF), 0xFF, 0xFF, 0xFF, 0x0F]
    zero := [u8(0)]
    one := [u8(1)]
    // The control: no objects, no fields, one frame.
    Assert(ExitCounts([zero[..], zero[..], one[..]], a))
    // 2^32 - 1 objects, fields or frames in a 15-byte descriptor: every accepted count is walked, so each object
    // costs two bytes, each field one and each frame four, and a count is at most the stream's length.
    Assert(!ExitCounts([big[..], zero[..], one[..]], a))
    Assert(!ExitCounts([zero[..], big[..], one[..]], a))
    Assert(!ExitCounts([zero[..], zero[..], big[..]], a))
}

test "L5-13 exitdesc: descriptor offsets are exact extents, not hints" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    n := ExitNoKind
    full := [u8(0), n, 0, 0, 1, 0, 0, 0, 0, 0, 15, 0, 0]
    Assert(ExitDecodes(a, full[..]))
    Assert(ExitTable.Open([u8(0), 0, 0, 0][..]).IsSome())
    Assert(ExitTable.Open([u8(0), 0, 0, 0, 0][..]).IsNone())

    var body := List[u8].New(a)
    Assert(ExitPut(mut body, full[..]) && ExitPut(mut body, [u8(0)][..]))
    Assert(!ExitDecodes(a, body.Items()))

    // Put the second descriptor exactly where the first's last recipe was expected. Its flags byte must not
    // supply the truncated recipe. The second descriptor is itself still valid.
    body.Clear()
    Assert(ExitPut(mut body, full[0..12]) && ExitPut(mut body, full[..]))
    bytes := try ExitTestStream(a, body.Items(), [0, 12][..])
    t := ExitTable.Open(bytes) else {
        Assert(false)
        return
    }
    Assert(t.Descriptor(0).IsNone() && t.Descriptor(1).IsSome())
    aliased := try ExitTestStream(a, body.Items(), [0, 0][..])
    repeated := ExitTable.Open(aliased) else {
        Assert(false)
        return
    }
    Assert(repeated.Descriptor(0).IsNone() && repeated.Descriptor(1).IsNone())
    gap := try ExitTestStream(a, body.Items(), [1][..])
    Assert(ExitTable.Open(gap).IsNone())
}

test "L5-13 exitdesc: delta bases must be valid and replacement recipes must differ" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    n := ExitNoKind
    full := [u8(0), n, 0, 0, 1, 0, 0, 0, 0, 0, 15, 0, 0]
    delta := [ExitFlagBase, n, 0, 1, 0, 1, 0, 0, 1, 2, 1]
    for k in 0..3 {
        var base := full
        var change := delta
        if k == 1 {
            base[3] = 1 // The full base claims a field without any object or field bytes.
        } else if k == 2 {
            change[10] = 0 // Equal to the base's recipe.
        }
        var body := List[u8].New(a)
        Assert(ExitPut(mut body, base[..]) && ExitPut(mut body, change[..]))
        bytes := try ExitTestStream(a, body.Items(), [0, 13][..])
        t := ExitTable.Open(bytes) else {
            Assert(false)
            return
        }
        Assert(t.Descriptor(0).IsSome() == (k != 1))
        Assert(t.Descriptor(1).IsSome() == (k == 0))
    }
}

test "L5-13 exitdesc: only the sole outer argc can Keep in a rebuilding exit" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    n := ExitNoKind
    Assert(ExitDecodes(a, [u8(0), n, 0, 0, 1, 0, 0, 0, 0, 0, 15, 0, 0][..]))
    Assert(ExitDecodes(a, [u8(0), n, 0, 0, 1, 0, 0, 0, 0, 15, 15, 15, 15][..]))
    Assert(!ExitDecodes(a, [u8(0), n, 0, 0, 1, 0, 0, 0, 0, 0, 15, 0, 15][..]))
}
