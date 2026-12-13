// Why: compiled bytecode must live in a flat, bounds-checked trusted-space byte image that the
// verifier decodes and Ray executes in place.
//
// What: ImageCodeOffset, ImageDirOffset, ImageSec*, ImageOff*, WriteImage, ReadImage,
// ImageFunctionInfo, ImageFunction, ImageSuspendMap, ImageCaptureCount, ImageCapture, ImageFlags, and ImageImportCell.
//
// How: lays out a 112-byte little-endian header plus section directory followed by 8-byte-aligned
// sections; ReadLayout validates every offset, alignment, and total size before decoding.

import oct_base.bits
import spectrum.sem

// The trusted-space image of a code record (03 2.1, 2.7; (2)): the bytes a function state record's code
// pointer names. oct_heap.trusted copies them into trusted space (CodeTable.AllocLumenFunction) and knows only
// their length. This file is the image's one writer (WriteImage) and one reader (ReadImage): lumen/verify runs
// Verify over what ReadImage decodes from the trusted bytes before the verified bit is set), and Ray
// reads the same bytes in place. Little-endian throughout; padding is written zero and read by nothing.
//
//   offset  bytes  header field
//   0       1      kind (FunctionKindToU8), then a zero byte
//   2       2      flags
//   4       2      A, the declared parameter count
//   6       2      local count
//   8       2      R, the register count
//   10      2      length
//   12      4      name atom
//   16      4      source start
//   20      4      source length
//   24      88     the section directory: per section, in the order below, its offset (u32) and count (u32)
//   112            the sections
//
// The code starts right after the header, at ImageCodeOffset, and each later section 8-aligned right after the one
// before. A section holds `count` entries of one size, so entry i is at offset + i * size (O(1)):
//
//   section    bytes  entry
//   code       1      the instruction bytes; `cx.code` is the image's address plus ImageCodeOffset
//   consts     32     u64 payload, i32 payload, u32 a, u32 b, u32 blob offset, u32 blob length, u8 ConstTag
//   blob       1      the constants' variable-length payloads; a blob offset counts from this section
//   slots      1      the feedback slots' kinds (SlotKindToU8)
//   handlers   16     u32 start pc, u32 end pc, u32 handler pc, u8 kind (HandlerKindToU8)
//   suspends   16     u32 suspend pc, u32 resume pc, u32 bitmap offset, u16 bitmap bits
//   bitmaps    1      the suspend points' live-register bitmaps
//   captures   8      u8 kind (CaptureKindToU8, with TdzCapableFlag), u8 source (CaptureSrcToU8), 2 pad, u32 index
//   tdz        1      the TDZ register bitmap
//   positions  1      the checkpointed source map (EncodeSourceMap's form, read by LookupSourcePosEncoded)
//   names      12     u32 atom, u32 index, u8 place (NamePlaceToU8, with TdzCapableFlag and ConstBindingFlag)
//
// ReadImage refuses a directory whose offsets are not the ones its counts give, or whose end is not the image's,
// so what Ray finds through the directory is what the verifier checked.

/// Offset of the instruction array in an image, right after the header: Ray's `cx.code` is the image's address
/// plus this.
export const ImageCodeOffset: int = 112

/// Offset of the section directory: per section an offset (u32) and a count (u32), in section order.
export const ImageDirOffset: int = 24

/// The constants' section in the directory: constant i is at its offset + ImageConstBytes * i.
export const ImageSecConsts: int = 1

/// The constant payloads' section: a constant's payload is at its offset + the constant's blob offset.
export const ImageSecBlob: int = 2

/// The exception table's section: handler entry i is at its offset + ImageHandlerBytes * i.
export const ImageSecHandlers: int = 4

/// Bytes of a constant entry.
export const ImageConstBytes: int = 32

/// Bytes of an exception-table entry.
export const ImageHandlerBytes: int = 16

// The other sections, in directory order.
const SecCode: int = 0
const SecSlots: int = 3
const SecSuspends: int = 5
const SecBitmaps: int = 6
const SecCaptures: int = 7
const SecTdz: int = 8
const SecPositions: int = 9
const SecNames: int = 10
const SecCount: int = 11

// Entry bytes of each section, in directory order.
const SecEntryBytes: [SecCount]int = [1, ImageConstBytes, 1, 1, ImageHandlerBytes, 16, 1, 8, 1, 1, 12]

// Section directory entries are (offset, count) u32 pairs. A suspension
// row contains a PC pair followed by a bitmap offset and its width.
const DirEntryBytes: int = 8
const DirCountOffset: int = 4
const SuspendMapOffset: int = 8
const SuspendMapWidth: int = 12
const MapBitsPerByte: int = 8

// The header fields' offsets, exported for oct_jit.layout: generated code and the compilers read the header in place.

/// Offset of the function kind, a u8 followed by a zero byte.
export const ImageOffKind: int = 0

/// Offset of the flags, a u16.
export const ImageOffFlags: int = 2

/// Offset of A, the declared parameter count, a u16.
export const ImageOffParams: int = 4

/// Offset of the local count, a u16.
export const ImageOffLocals: int = 6

/// Offset of R, the register count, a u16.
export const ImageOffRegs: int = 8

/// Offset of `Function.prototype.length`, a u16.
export const ImageOffLength: int = 10

/// Offset of the name atom, a u32.
export const ImageOffName: int = 12

/// Offset of the source start, a u32.
export const ImageOffSourceStart: int = 16

/// Offset of the source length, a u32.
export const ImageOffSourceLen: int = 20

// An image's sections: their counts, the offsets the counts give, and the image's length.
struct Layout {
    counts: [SecCount]int
    offs: [SecCount]int
    total: int
}

// The layout of `counts`: the code at ImageCodeOffset, each later section 8-aligned after the one before. A count is a
// u32 or a list's length, so no sum overflows an int.
LayoutOf(counts: [SecCount]int): Layout {
    var offs: [SecCount]int = [0; SecCount]
    var at := ImageCodeOffset
    for s in 0..SecCount {
        at = (at + 7) & ~7
        offs[s] = at
        at += counts[s] * SecEntryBytes[s]
    }
    return Layout(counts: counts, offs: offs, total: at)
}

// Section `s`'s bytes in `img`, an image of `lay`.
// INVARIANT IMG1: lay is LayoutOf's, whose sections lie in [0, lay.total), and the caller made img lay.total long.
Section(img: []u8, lay: &Layout, s: int): []u8 from img {
    off := lay.offs[s]
    return img[off..off + lay.counts[s] * SecEntryBytes[s]]
}

// Copies `src`, section `s`'s bytes, into it; `img` is lay.total long (IMG1).
PutBytes(img: mut []u8, lay: &Layout, s: int, src: []u8) {
    off := lay.offs[s]
    (mut img[off..off + src.Len()]).CopyFrom(src)
}

// Little-endian stores into an image the layout sized, so every store is inside it.
Put16(b: mut []u8, off: int, v: u16) {
    b[off] = Trunc[u8](v)
    b[off + 1] = Trunc[u8](v >> 8)
}

Put32(b: mut []u8, off: int, v: u32) {
    _ = bits.WriteU32LE(b, off, v)
}

// The little-endian u16 and u32 at `off` of `b`, an entry or header that holds them.
U16Of(b: []u8, off: int): u16 {
    return ReadU16LEAt(b, off) else { 0 }
}

U32Of(b: []u8, off: int): u32 {
    return bits.ReadU32LE(b, off) else { 0 }
}

/// Writes `rec`'s image into `a`: the bytes CodeTable.AllocLumenFunction copies into trusted space. BadRecordTable
/// if the image would reach 4 GiB; BadSourceMap as EncodeSourceMap.
export WriteImage(a: &Arena, rec: &CodeRecord): LumenError![]u8 from a {
    positions := try SourceMapBytes(a, rec)
    counts := [
        rec.code.Len(),
        rec.consts.entries.Len(),
        rec.consts.blob.Len(),
        rec.slots.Len(),
        rec.handlers.Len(),
        rec.suspends.Len(),
        rec.suspend_bitmaps.Len(),
        rec.captures.Len(),
        rec.tdz_bitmap.Len(),
        positions.Len(),
        rec.names.Len(),
    ]
    lay := LayoutOf(counts)
    // The directory's offsets and counts are u32s.
    if lay.total > 0xFFFF_FFFF {
        fail BadRecordTable
    }
    img := try a.Slice[u8](lay.total)
    PutHeader(img, rec, &lay)
    PutBytes(img, &lay, SecCode, rec.code.Items())
    PutConsts(img, &lay, rec.consts.entries.Items())
    PutBytes(img, &lay, ImageSecBlob, rec.consts.blob.Items())
    PutSmallTables(img, &lay, rec)
    PutBytes(img, &lay, SecBitmaps, rec.suspend_bitmaps.Items())
    PutBytes(img, &lay, SecTdz, rec.tdz_bitmap.Items())
    PutBytes(img, &lay, SecPositions, positions)
    return img[..]
}

// The header's fields and the directory.
PutHeader(img: mut []u8, rec: &CodeRecord, lay: &Layout) {
    img[ImageOffKind] = FunctionKindToU8(rec.kind)
    Put16(img, ImageOffFlags, rec.flags)
    Put16(img, ImageOffParams, rec.param_count)
    Put16(img, ImageOffLocals, rec.local_count)
    Put16(img, ImageOffRegs, rec.reg_count)
    Put16(img, ImageOffLength, rec.length)
    Put32(img, ImageOffName, rec.name_atom)
    Put32(img, ImageOffSourceStart, rec.source_start)
    Put32(img, ImageOffSourceLen, rec.source_len)
    for s in 0..SecCount {
        Put32(img, ImageDirOffset + 8 * s, Trunc[u32](lay.offs[s]))
        Put32(img, ImageDirOffset + 8 * s + 4, Trunc[u32](lay.counts[s]))
    }
}

// The constant entries.
PutConsts(img: mut []u8, lay: &Layout, entries: []ConstEntry) {
    var at := lay.offs[ImageSecConsts]
    for e in entries {
        _ = bits.WriteU64LE(img, at, e.u64_val)
        Put32(img, at + 8, bits.I32Bits(e.i32_val))
        Put32(img, at + 12, e.u32_a)
        Put32(img, at + 16, e.u32_b)
        Put32(img, at + 20, e.blob_off)
        Put32(img, at + 24, e.blob_len)
        img[at + 28] = ConstTagToU8(e.tag)
        at += ImageConstBytes
    }
}

// The slot kinds, the exception table, the suspend points, the captures and the names.
PutSmallTables(img: mut []u8, lay: &Layout, rec: &CodeRecord) {
    var at := lay.offs[SecSlots]
    for sk in rec.slots.Items() {
        img[at] = SlotKindToU8(sk)
        at += 1
    }
    at = lay.offs[ImageSecHandlers]
    for h in rec.handlers.Items() {
        Put32(img, at, h.start_pc)
        Put32(img, at + 4, h.end_pc)
        Put32(img, at + 8, h.handler_pc)
        img[at + 12] = HandlerKindToU8(h.kind)
        at += ImageHandlerBytes
    }
    at = lay.offs[SecSuspends]
    for sp in rec.suspends.Items() {
        Put32(img, at, sp.suspend_pc)
        Put32(img, at + 4, sp.resume_pc)
        Put32(img, at + SuspendMapOffset, sp.live_bitmap_off)
        Put16(img, at + SuspendMapWidth, sp.live_bitmap_bits)
        at += SecEntryBytes[SecSuspends]
    }
    at = lay.offs[SecCaptures]
    for i in 0..rec.captures.Len() {
        c := rec.captures.Items()[i]
        img[at] = CaptureKindToU8(c.kind) | TdzFlagIf(rec.IsTdzCapture(i))
        img[at + 1] = CaptureSrcToU8(c.src_kind)
        Put32(img, at + 4, c.index)
        at += SecEntryBytes[SecCaptures]
    }
    at = lay.offs[SecNames]
    for i in 0..rec.names.Len() {
        nm := rec.names.Items()[i]
        Put32(img, at, nm.atom)
        Put32(img, at + 4, nm.index)
        img[at + 8] = NamePlaceToU8(nm.place) | TdzFlagIf(rec.IsTdzName(i)) | ConstFlagIf(rec.IsConstName(i))
        at += SecEntryBytes[SecNames]
    }
}

// The layout `img`'s directory states, if its offsets are the ones its counts give and it ends where `img` does.
ReadLayout(img: []u8): LumenError!Layout {
    if img.Len() < ImageCodeOffset {
        fail TruncatedInstruction
    }
    var counts: [SecCount]int = [0; SecCount]
    for s in 0..SecCount {
        counts[s] = int(U32Of(img, ImageDirOffset + 8 * s + 4))
    }
    lay := LayoutOf(counts)
    if lay.total != img.Len() {
        fail BadRecordTable
    }
    for s in 0..SecCount {
        if int(U32Of(img, ImageDirOffset + 8 * s)) != lay.offs[s] {
            fail BadRecordTable
        }
    }
    return lay
}

/// Decodes an image into a code record in `a`: the record Verify checks before the image's verified bit is set
/// (via VerifyAndPublish). Any bytes yield a record or an error and never panic. It checks the
/// layout and every enum byte; the rest is Verify's.
export ReadImage(a: &Arena, img: []u8): LumenError!CodeRecord from a {
    lay := try ReadLayout(img)
    kind := FunctionKindFromU8(img[ImageOffKind]) else {
        fail BadRecordHeader
    }
    positions := Section(img, &lay, SecPositions)
    captures := Section(img, &lay, SecCaptures)
    names := Section(img, &lay, SecNames)
    return CodeRecord(
        kind: kind,
        flags: U16Of(img, ImageOffFlags),
        param_count: U16Of(img, ImageOffParams),
        local_count: U16Of(img, ImageOffLocals),
        reg_count: U16Of(img, ImageOffRegs),
        length: U16Of(img, ImageOffLength),
        name_atom: U32Of(img, ImageOffName),
        source_start: U32Of(img, ImageOffSourceStart),
        source_len: U32Of(img, ImageOffSourceLen),
        code: try ByteList(a, Section(img, &lay, SecCode)),
        consts: ConstPool.Of(a, try ReadConsts(a, Section(img, &lay, ImageSecConsts)), try ByteList(a, Section(img, &lay, ImageSecBlob))),
        slots: try ReadSlots(a, Section(img, &lay, SecSlots)),
        handlers: try ReadHandlers(a, Section(img, &lay, ImageSecHandlers)),
        suspends: try ReadSuspends(a, Section(img, &lay, SecSuspends)),
        suspend_bitmaps: try ByteList(a, Section(img, &lay, SecBitmaps)),
        captures: try ReadCaptures(a, captures),
        tdz_bitmap: try ByteList(a, Section(img, &lay, SecTdz)),
        tdz_captures: try TdzFlags(a, captures, SecEntryBytes[SecCaptures], 0),
        tdz_names: try TdzFlags(a, names, SecEntryBytes[SecNames], 8),
        const_names: try EntryFlags(a, names, SecEntryBytes[SecNames], 8, ConstBindingFlag),
        positions: try DecodeSourceMap(a, positions),
        positions_encoded: try ByteList(a, positions),
        names: try ReadNames(a, names),
    )
}

// The TDZ-capable bitmap of a section of `size`-byte entries whose byte `flag_at` carries
// TdzCapableFlag.
TdzFlags(a: &Arena, sec: []u8, size: int, flag_at: int): OutOfMemory!List[u8] from a {
    return try EntryFlags(a, sec, size, flag_at, TdzCapableFlag)
}

// The bitmap of the entries of a section of `size`-byte entries whose byte `flag_at` carries `flag`.
EntryFlags(a: &Arena, sec: []u8, size: int, flag_at: int, flag: u8): OutOfMemory!List[u8] from a {
    n := sec.Len() / size
    var bm := try NewBitmap(a, n)
    for i in 0..n {
        if sec[i * size + flag_at] & flag != 0 {
            SetBit(bm.ItemsMut(), i)
        }
    }
    return bm
}

// A list in `a` holding `bytes`.
ByteList(a: &Arena, bytes: []u8): OutOfMemory!List[u8] from a {
    var l := List[u8].New(a)
    try l.Extend(bytes)
    return l
}

// The constant entries of a constants section.
ReadConsts(a: &Arena, sec: []u8): LumenError!List[ConstEntry] from a {
    var l := try List[ConstEntry].WithCapacity(a, sec.Len() / ImageConstBytes)
    for i in 0..sec.Len() / ImageConstBytes {
        e := sec[i * ImageConstBytes..(i + 1) * ImageConstBytes]
        tag := ConstTagFromU8(e[28]) else {
            fail BadConstEntry
        }
        try l.Push(ConstEntry(
            tag: tag,
            u64_val: bits.ReadU64LE(e, 0) else { 0 },
            i32_val: bits.U32AsI32(U32Of(e, 8)),
            u32_a: U32Of(e, 12),
            u32_b: U32Of(e, 16),
            blob_off: U32Of(e, 20),
            blob_len: U32Of(e, 24),
        ))
    }
    return l
}

// The feedback slot kinds of a slots section.
ReadSlots(a: &Arena, sec: []u8): LumenError!List[sem.SlotKind] from a {
    var l := try List[sem.SlotKind].WithCapacity(a, sec.Len())
    for b in sec {
        sk := SlotKindFromU8(b) else {
            fail BadRecordTable
        }
        try l.Push(sk)
    }
    return l
}

// The exception table of a handlers section.
ReadHandlers(a: &Arena, sec: []u8): LumenError!List[ExceptionHandler] from a {
    var l := try List[ExceptionHandler].WithCapacity(a, sec.Len() / ImageHandlerBytes)
    for i in 0..sec.Len() / ImageHandlerBytes {
        e := sec[i * ImageHandlerBytes..(i + 1) * ImageHandlerBytes]
        kind := HandlerKindFromU8(e[12]) else {
            fail BadRecordTable
        }
        try l.Push(ExceptionHandler(start_pc: U32Of(e, 0), end_pc: U32Of(e, 4), handler_pc: U32Of(e, 8), kind: kind))
    }
    return l
}

// The suspend points of a suspends section.
ReadSuspends(a: &Arena, sec: []u8): OutOfMemory!List[SuspendEntry] from a {
    size := SecEntryBytes[SecSuspends]
    var l := try List[SuspendEntry].WithCapacity(a, sec.Len() / size)
    for i in 0..sec.Len() / size {
        e := sec[i * size..(i + 1) * size]
        try l.Push(SuspendEntry(
            suspend_pc: U32Of(e, 0),
            resume_pc: U32Of(e, 4),
            live_bitmap_off: U32Of(e, SuspendMapOffset),
            live_bitmap_bits: U16Of(e, SuspendMapWidth),
        ))
    }
    return l
}

// The capture descriptors of a captures section.
ReadCaptures(a: &Arena, sec: []u8): LumenError!List[CaptureDesc] from a {
    size := SecEntryBytes[SecCaptures]
    var l := try List[CaptureDesc].WithCapacity(a, sec.Len() / size)
    for i in 0..sec.Len() / size {
        e := sec[i * size..(i + 1) * size]
        kind := CaptureKindFromU8(e[0] & ~TdzCapableFlag) else {
            fail BadRecordTable
        }
        src := CaptureSrcFromU8(e[1]) else {
            fail BadRecordTable
        }
        try l.Push(CaptureDesc(kind: kind, src_kind: src, index: U32Of(e, 4)))
    }
    return l
}

// The name slots of a names section.
ReadNames(a: &Arena, sec: []u8): LumenError!List[NameSlot] from a {
    size := SecEntryBytes[SecNames]
    var l := try List[NameSlot].WithCapacity(a, sec.Len() / size)
    for i in 0..sec.Len() / size {
        e := sec[i * size..(i + 1) * size]
        place := NamePlaceFromU8(e[8] & ~NamePlaceFlagMask) else {
            fail BadRecordTable
        }
        try l.Push(NameSlot(atom: U32Of(e, 0), place: place, index: U32Of(e, 4)))
    }
    return l
}

/// What the runtime reads of a verified image's function to make its closure (ECMA-262 10.2.9, 10.2.10): its
/// kind, whether its code is strict, its `length` and its name atom (the agent's atom, or NoAtom for none:
/// ScriptEvaluation's AtomMap).
export struct ImageFunctionInfo {
    export kind: FunctionKind
    export strict: bool
    export length: u16
    export name_atom: u32
}

/// The header fields ImageFunctionInfo holds, of image `img`; none for an image too short for its header or a kind
/// byte no kind has (only a corrupt image yields none, without panicking).
export ImageFunction(img: []u8): ?ImageFunctionInfo {
    if img.Len() < ImageCodeOffset {
        return none
    }
    kind := FunctionKindFromU8(img[ImageOffKind]) else {
        return none
    }
    return some(ImageFunctionInfo(kind: kind, strict: (U16Of(img, ImageOffFlags) & FlagStrict) != 0, length: U16Of(img, ImageOffLength), name_atom: U32Of(img, ImageOffName)))
}

/// Live locals and temporaries of one suspension point. Register zero
/// here is the first local, after this and the formal arguments.
export view struct SuspendMap {
    bitmap: []u8
    width: u32
}

/// Whether the saved register must survive a suspension at this row.
export SuspendMap.KeepsReg(&self, reg: u32): bool {
    return reg < self.width && BitmapHas(self.bitmap, int(reg))
}

/// Resolve a bytecode PC through the image's checkpointed source map.
/// Truncated, absent or invalid positions leave the caller with the PC.
export ImageSourcePosition(img: []u8, pc: u32): ?u32 {
    at := ImageDirOffset + DirEntryBytes * SecPositions
    start := bits.ReadU32LE(img, at) else { return none }
    len := bits.ReadU32LE(img, at + DirCountOffset) else { return none }
    end := u64(start) +% u64(len)
    if len == 0 || end > Cast[u64](img.Len()) {
        return none
    }
    hit := (LookupSourcePosEncoded(img[int(start)..Cast[int](end)], pc) else { none }) else {
        return none
    }
    return some(hit.source_pos)
}

/// Read a verified suspension map in place. Validate both directory
/// entries, the matching instruction and register width before slicing.
export ImageSuspendMap(img: []u8, index: u32, pc: u32, regs: u32): ?SuspendMap from img {
    if img.Len() < ImageCodeOffset {
        return none
    }
    rows := ImageDirOffset + DirEntryBytes * SecSuspends
    maps := ImageDirOffset + DirEntryBytes * SecBitmaps
    if index >= U32Of(img, rows + DirCountOffset) {
        return none
    }
    at := int(U32Of(img, rows)) + int(index) * SecEntryBytes[SecSuspends]
    if at < ImageCodeOffset || at + SecEntryBytes[SecSuspends] > img.Len() ||
        U32Of(img, at) != pc || u32(U16Of(img, at + SuspendMapWidth)) != regs {
        return none
    }
    off := int(U32Of(img, maps))
    len := int(U32Of(img, maps + DirCountOffset))
    first := int(U32Of(img, at + SuspendMapOffset))
    span := (int(regs) + MapBitsPerByte - 1) / MapBitsPerByte
    if off < ImageCodeOffset || off + len > img.Len() || first + span > len {
        return none
    }
    return some(SuspendMap(bitmap: img[off + first..off + first + span], width: regs))
}

/// Whether a verified function has any suspension points. Async functions
/// without await require a promise but no storage for a suspended frame.
export ImageHasSuspensions(img: []u8): bool {
    count := bits.ReadU32LE(img, ImageDirOffset + 8 * SecSuspends + 4) else { return false }
    return count != 0
}

/// The number of capture descriptors of image `img`: what CreateClosure copies into the closure, or 0 for a
/// directory outside `img`.
export ImageCaptureCount(img: []u8): int {
    count := bits.ReadU32LE(img, ImageDirOffset + 8 * SecCaptures + 4) else {
        return 0
    }
    return Cast[int](count)
}

/// Capture descriptor `i` of image `img`, read in place with no allocation; none past the section or
/// for an invalid kind or source byte.
export ImageCapture(img: []u8, i: int): ?CaptureDesc {
    off := bits.ReadU32LE(img, ImageDirOffset + 8 * SecCaptures) else {
        return none
    }
    at := Cast[int](off) + i * SecEntryBytes[SecCaptures]
    if i < 0 || i >= ImageCaptureCount(img) || at + SecEntryBytes[SecCaptures] > img.Len() {
        return none
    }
    kind := CaptureKindFromU8(img[at] & ~TdzCapableFlag) else {
        return none
    }
    src := CaptureSrcFromU8(img[at + 1]) else {
        return none
    }
    index := bits.ReadU32LE(img, at + 4) else {
        return none
    }
    return some(CaptureDesc(kind: kind, src_kind: src, index: index))
}

/// The number of binding-name entries (`SecNames`) in image `img` (`03 2.1`). 0 if directory is truncated (`G1`).
export ImageNameCount(img: []u8): int {
    count := bits.ReadU32LE(img, ImageDirOffset + 8 * SecNames + 4) else {
        return 0
    }
    return Cast[int](count)
}

/// Name slot `i` of image `img` (`SecNames`, `03 2.1`), read in place with no allocation; `none` if out of bounds or corrupt (`G1`).
export ImageName(img: []u8, i: int): ?NameSlot {
    off := bits.ReadU32LE(img, ImageDirOffset + 8 * SecNames) else {
        return none
    }
    at := Cast[int](off) + i * SecEntryBytes[SecNames]
    if i < 0 || i >= ImageNameCount(img) || at + SecEntryBytes[SecNames] > img.Len() {
        return none
    }
    atom := bits.ReadU32LE(img, at) else {
        return none
    }
    index := bits.ReadU32LE(img, at + 4) else {
        return none
    }
    place := NamePlaceFromU8(img[at + 8] & ~NamePlaceFlagMask) else {
        return none
    }
    return some(NameSlot(atom: atom, place: place, index: index))
}

/// Whether name slot `i` of image `img` binds an immutable binding (ConstBindingFlag: `const`, `using`, an
/// import), read in place; false if out of bounds (`G1`). A debugger never writes such a binding.
export ImageNameIsConst(img: []u8, i: int): bool {
    off := bits.ReadU32LE(img, ImageDirOffset + 8 * SecNames) else {
        return false
    }
    at := Cast[int](off) + i * SecEntryBytes[SecNames]
    if i < 0 || i >= ImageNameCount(img) || at + SecEntryBytes[SecNames] > img.Len() {
        return false
    }
    return img[at + 8] & ConstBindingFlag != 0
}

/// Flags word of verified image `img`, or 0 for an image shorter than `ImageCodeOffset`.
export ImageFlags(img: []u8): u16 {
    if img.Len() < ImageCodeOffset {
        return 0
    }
    return U16Of(img, ImageOffFlags)
}

/// Resolves an `ImportCell` capture `cap_idx` of `img` into `(module_id, export_index, name_atom)`,
/// reading directly from the verified image's capture and constant-pool sections with zero allocation.
export ImageImportCell(img: []u8, cap_idx: int): ?(module_id: u32, export_index: u32, name_atom: u32) {
    cap := ImageCapture(img, cap_idx) else {
        return none
    }
    if cap.kind != CaptureKind.ImportCell || cap.src_kind != CaptureSrc.ImportCell {
        return none
    }
    off := bits.ReadU32LE(img, ImageDirOffset + 8 * ImageSecConsts) else {
        return none
    }
    count := bits.ReadU32LE(img, ImageDirOffset + 8 * ImageSecConsts + 4) else {
        return none
    }
    if cap.index >= count {
        return none
    }
    at := Cast[int](off) + Cast[int](cap.index) * ImageConstBytes
    if at + ImageConstBytes > img.Len() || img[at + 28] != ConstTagToU8(ConstTag.ImportCell) {
        return none
    }
    name_bits := bits.ReadU32LE(img, at + 8) else {
        return none
    }
    mod_id := bits.ReadU32LE(img, at + 12) else {
        return none
    }
    exp_idx := bits.ReadU32LE(img, at + 16) else {
        return none
    }
    return some((module_id: mod_id, export_index: exp_idx, name_atom: name_bits))
}
