// Why: verify lossless trusted-image serialization, fixed-offset header access, and safe rejection of
// corrupted images.
//
// What: FullBuilder helper and image round-trip, O(1) offset, malformed-input, and fuzz tests.
//
// How: constructs a CodeRecord with every section populated, verifies ReadImage(WriteImage(rec))
// round-trips byte-for-byte, and mutates headers/bounds to ensure clean errors.

import oct_base.bits
import spectrum.ops
import spectrum.sem
import std.mem
import std.testing

// The builder of a generator record with every table of the image non-empty: constants with payloads, a switch
// table, feedback slots, a handler, a suspend point, captures, TDZ registers, names and source positions.
FullBuilder(a: &Arena): LumenError!CodeBuilder from a {
    var cb := CodeBuilder.New(a, FunctionKind.Generator, 2)
    cb.SetFlags(FlagStrict | FlagUsesThis)
    cb.SetRegisters(3, 6)
    cb.SetLength(1)
    name := try cb.consts.AddAtom(42, "gen")
    cb.SetMetadata(name, 100, 250)
    k_dbl := try cb.consts.AddFloat(-0.0)
    _ = try cb.consts.AddBigInt("12345678901234567890")
    _ = try cb.consts.AddFunction(9)
    try cb.MarkTdzReg(2)
    _ = try cb.AddCapture(CaptureKind.Value, CaptureSrc.ParentReg, 1)
    _ = try cb.AddCapture(CaptureKind.Cell, CaptureSrc.ParentCapture, 0)
    try cb.AddName(101, NamePlace.Cell, 2)
    try_start := try cb.NewLabel()
    try_end := try cb.NewLabel()
    catch_lbl := try cb.NewLabel()
    sw_def := try cb.NewLabel()
    try cb.AddHandler(try_start, try_end, catch_lbl, HandlerKind.Finally)
    cases := [PendingSwitchCase(is_str: false, int_key: 7, str_atom: 0, target_label: sw_def)]
    k_sw := try cb.EmitSwitchTable(sw_def, &cases)
    try cb.BindLabel(try_start)
    try cb.MarkSource(100, true)
    _ = try cb.Emit(ops.Op.LdConst, &[OpReg(3), OpConst(k_dbl)])
    slot := try cb.AllocSlot(sem.SlotKind.Arith)
    _ = try cb.Emit(ops.Op.Add, &[OpReg(4), OpReg(3), OpReg(3), OpSlot(slot)])
    try cb.MarkSource(120, false)
    y := try cb.Emit(ops.Op.Yield, &[OpReg(3), OpReg(4), OpIndex(0)])
    _ = try cb.AddSuspend(y, &[u16(1), u16(4)])
    _ = try cb.Emit(ops.Op.GenResumeMode, &[OpReg(3), OpReg(4)])
    _ = try cb.Emit(ops.Op.SwitchInt, &[OpReg(3), OpConst(k_sw)])
    try cb.BindLabel(try_end)
    try cb.BindLabel(sw_def)
    _ = try cb.Emit(ops.Op.Return, &[OpReg(3)])
    try cb.BindLabel(catch_lbl)
    _ = try cb.Emit(ops.Op.GetPending, &[OpReg(4), OpReg(5)])
    _ = try cb.Emit(ops.Op.ReThrow, &[OpReg(5)])
    return cb
}

// Whether ReadImage refuses `img`.
Refused(a: &Arena, img: []u8): bool {
    _ = ReadImage(a, img) else {
        return true
    }
    return false
}

// The directory's offset of section `s` in `img`.
DirOff(img: []u8, s: int): int {
    return int(bits.ReadU32LE(img, ImageDirOffset + 8 * s) else { 0 })
}

test "image: every table round-trips, and the writer's bytes are a fixed point of read then write" (sys: &System) {
    var cb := FullBuilder(sys.arena).Must()
    rec := cb.Build().Must()
    img := WriteImage(sys.arena, &rec).Must()
    back := ReadImage(sys.arena, img).Must()
    // The decoded record is the record: its cache encoding, which covers every field and table, is the same.
    Assert(BytesEqual(back.Encode(sys.arena).Must().Items(), rec.Encode(sys.arena).Must().Items()))
    Assert(back.positions.Len() == rec.positions.Len() && back.positions.Len() == 2)
    // The writer's bytes are a fixed point: read and written again, they come back unchanged.
    Assert(BytesEqual(WriteImage(sys.arena, &back).Must(), img))
}

test "image: suspend maps select live registers and reject wrong or truncated rows" (sys: &System) {
    var cb := FullBuilder(sys.arena).Must()
    rec := cb.Build().Must()
    img := WriteImage(sys.arena, &rec).Must()
    pc := rec.suspends.Items()[0].suspend_pc
    regs := u32(rec.reg_count)
    live := ImageSuspendMap(img, 0, pc, regs).Must()
    Assert(!live.KeepsReg(0) && live.KeepsReg(1) && !live.KeepsReg(2) && live.KeepsReg(4))
    Assert(!live.KeepsReg(regs) && ImageSuspendMap(img, 1, pc, regs).IsNone())
    Assert(ImageSuspendMap(img, 0, pc + 1, regs).IsNone())
    Assert(ImageSuspendMap(img, 0, pc, regs + 1).IsNone())
    Assert(ImageSuspendMap(img[0..DirOff(img, SecBitmaps)], 0, pc, regs).IsNone())
    Assert(ImageSuspendMap(img[0..ImageDirOffset], 0, pc, regs).IsNone())
}

test "image: the code sits at a constant offset, and constants and handler entries are O(1) from the directory" (sys: &System) {
    var cb := FullBuilder(sys.arena).Must()
    rec := cb.Build().Must()
    img := WriteImage(sys.arena, &rec).Must()
    code := rec.code.Items()
    Assert(BytesEqual(img[ImageCodeOffset..ImageCodeOffset + code.Len()], code))
    Assert(ImageCodeOffset % 8 == 0 && DirOff(img, 0) == ImageCodeOffset)
    for s in 1..11 {
        Assert(DirOff(img, s) % 8 == 0 && DirOff(img, s) >= DirOff(img, s - 1))
    }
    consts := DirOff(img, ImageSecConsts)
    blob := DirOff(img, ImageSecBlob)
    for i in 0..rec.consts.Len() {
        e := rec.consts.Get(Trunc[u32](i)).Must()
        at := consts + ImageConstBytes * i
        Assert(bits.ReadU64LE(img, at).Must() == e.u64_val && img[at + 28] == ConstTagToU8(e.tag))
        off := blob + int(bits.ReadU32LE(img, at + 20).Must())
        n := int(bits.ReadU32LE(img, at + 24).Must())
        Assert(BytesEqual(img[off..off + n], rec.consts.BlobSlice(e)))
    }
    h := rec.handlers.Items()[0]
    at := DirOff(img, ImageSecHandlers)
    Assert(bits.ReadU32LE(img, at).Must() == h.start_pc && bits.ReadU32LE(img, at + 8).Must() == h.handler_pc)
    Assert(img[at + 12] == 1)
}

test "image: ReadImage refuses a truncated, re-laid-out or mistagged image and never panics (G1)" (sys: &System) {
    var cb := FullBuilder(sys.arena).Must()
    rec := cb.Build().Must()
    img := WriteImage(sys.arena, &rec).Must()
    // Every proper prefix, and the image with one byte more, is refused.
    for n in 0..img.Len() {
        Assert(Refused(sys.arena, img[0..n]))
    }
    var longer := List[u8].New(sys.arena)
    for b in img {
        longer.Push(b).Must()
    }
    longer.Push(0).Must()
    Assert(Refused(sys.arena, longer.Items()))

    var bad := sys.arena.Slice[u8](img.Len()).Must()
    // A directory offset other than the one its counts give is refused, so Ray never reads an unchecked place.
    bad.CopyFrom(img)
    bad[ImageDirOffset + 8 * ImageSecConsts] ^= 8
    Assert(Refused(sys.arena, bad[..]))
    // A constant tag, a handler kind or a function kind outside its enum is refused.
    bad.CopyFrom(img)
    bad[DirOff(img, ImageSecConsts) + 28] = 200
    Assert(Refused(sys.arena, bad[..]))
    bad.CopyFrom(img)
    bad[DirOff(img, ImageSecHandlers) + 12] = 2
    Assert(Refused(sys.arena, bad[..]))
    bad.CopyFrom(img)
    bad[0] = 16
    Assert(Refused(sys.arena, bad[..]))

    // Any single byte changed anywhere gives a record or an error, never a panic.
    for i in 0..img.Len() {
        bad.CopyFrom(img)
        bad[i] ^= 0xFF
        _ = ReadImage(sys.arena, bad[..]) else {}
    }
}

// The fuzz target: any bytes decode as a record or an error without panicking, and a record read back writes
// to an image that reads as the same record and writes the same bytes again.
FuzzImage(data: []u8) {
    var scratch: [65536]u8 = [0; 65536]
    fh := mem.FixedHeap.New(mut scratch[0..65536])
    var a := Arena.NewIn(fh.Alloc()) else {
        return
    }
    defer a.Free()
    rec := ReadImage(&a, data) else {
        return
    }
    img := WriteImage(&a, &rec) else {
        return
    }
    // Only the fixed heap can fail now: the writer's own bytes always read back.
    again := ReadImage(&a, img) else err {
        match err {
            OutOfMemory {}
            // INVARIANT IMAGE-READBACK: the writer lays out only what the reader validates, so no check fails.
            _ { Assert(false) }
        }
        return
    }
    rewritten := WriteImage(&a, &again) else {
        return
    }
    // INVARIANT IMAGE-ROUNDTRIP: a record read back writes the very bytes it was read from.
    Assert(BytesEqual(rewritten, img))
}

test "lumen_image" {
    testing.Fuzz(FuzzImage)
}
