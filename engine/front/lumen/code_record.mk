// Why: compiled Lumen functions need an immutable, self-contained bytecode record with compact source
// maps and binary serialization.
//
// What: HandlerKind, ExceptionHandler, SuspendEntry, CaptureKind, CaptureSrc, CaptureDesc, NamePlace,
// NameSlot, SourceMapEntry, TdzCapableFlag, EncodeSourceMap, DecodeSourceMap, LookupSourcePosEncoded,
// LookupSourcePos, CodeRecord, and DecodeCodeRecord.
//
// How: stores bytecode alongside side tables, encodes source positions as checkpointed LEB128 deltas
// for O(64) bounded lookup, and validates all counts, tags, and bounds on decode.

import oct_base.bits
import spectrum.sem

/// Exception handler entry kind.
export enum HandlerKind {
    /// JavaScript `catch` handler.
    Catch
    /// JavaScript `finally` handler (runs on normal completion and EXC, skipped on TERM).
    Finally
}

/// Exception/finally handler table entry covering half-open range [start_pc, end_pc).
export struct ExceptionHandler {
    /// Inclusive start bytecode offset of the guarded region.
    export start_pc: u32
    /// Exclusive end bytecode offset of the guarded region.
    export end_pc: u32
    /// Entry bytecode offset of the handler (starts with GetPending).
    export handler_pc: u32
    /// Whether this entry is a catch or finally handler.
    export kind: HandlerKind
}

/// Generator/async suspend point table entry.
export struct SuspendEntry {
    /// Bytecode offset of the Yield or Await instruction.
    export suspend_pc: u32
    /// Bytecode offset of the resume target (next instruction, GenResumeMode for Yield).
    export resume_pc: u32
    /// Byte offset into CodeRecord.suspend_bitmaps for live register bitmap.
    export live_bitmap_off: u32
    /// Number of register bits in this suspend point's live bitmap.
    export live_bitmap_bits: u16
}

/// Closure capture storage kind.
export enum CaptureKind {
    /// Copied by value into the closure at CreateClosure (read via LdCapture).
    Value
    /// Shared mutable cell reference (read/written via LdCell / StCell / LdCellChecked / StCellChecked).
    Cell
    /// Isolated import-cell indirection naming a `ConstTag.ImportCell` `(module_id, export_index)`.
    ImportCell
}

/// Source location in enclosing function from which a closure slot is captured.
export enum CaptureSrc {
    /// Captured from a parent frame register.
    ParentReg
    /// Captured from a parent frame local cell register.
    ParentCell
    /// Forwarded from one of the parent closure's own capture slots.
    ParentCapture
    /// Resolved at call time through the running agent's import-cell table.
    ImportCell
}

/// Capture descriptor in CodeRecord.captures.
export struct CaptureDesc {
    /// Whether this slot holds a copied value or a cell reference.
    export kind: CaptureKind
    /// Where the enclosing function supplies this capture from.
    export src_kind: CaptureSrc
    /// Register or capture index in the enclosing function.
    export index: u32
}

/// Binding storage kind for the debugger/inspector name table.
export enum NamePlace {
    /// Frame register slot.
    Reg
    /// Closure capture slot.
    Capture
    /// Heap cell slot.
    Cell
    /// A private identity captured for direct eval, never an identifier binding.
    Private
}

/// Binding metadata slot in CodeRecord.names.
export struct NameSlot {
    /// Atom identifier of the binding name.
    export atom: u32
    /// Storage kind (Reg, Capture, or Cell).
    export place: NamePlace
    /// Slot index within that storage kind.
    export index: u32
}

/// Bytecode-to-source position entry with statement-start bit.
export struct SourceMapEntry {
    /// Bytecode offset (instruction start).
    export pc: u32
    /// Byte offset in the owning source record.
    export source_pos: u32
    /// True iff this entry marks a statement start for debugger stepping/breakpoints.
    export is_stmt: bool
}

/// Checkpoint stride for O(64) encoded source-map lookup.
export const SourceMapCheckpointStride: int = 64

// The byte forms of the record's small enums, shared by Encode, DecodeCodeRecord and the image (image.mk).

// Encodes a handler kind: 0 catch, 1 finally.
HandlerKindToU8(k: HandlerKind): u8 {
    return match k {
        HandlerKind.Catch { 0 }
        HandlerKind.Finally { 1 }
    }
}

// Decodes HandlerKindToU8's byte, or none.
HandlerKindFromU8(b: u8): ?HandlerKind {
    return match b {
        0 { some(HandlerKind.Catch) }
        1 { some(HandlerKind.Finally) }
        _ { none }
    }
}

// Encodes a capture kind: 0 value, 1 cell, 2 import cell.
CaptureKindToU8(k: CaptureKind): u8 {
    return match k {
        CaptureKind.Value { 0 }
        CaptureKind.Cell { 1 }
        CaptureKind.ImportCell { 2 }
    }
}

// Decodes CaptureKindToU8's byte, or none.
CaptureKindFromU8(b: u8): ?CaptureKind {
    return match b {
        0 { some(CaptureKind.Value) }
        1 { some(CaptureKind.Cell) }
        2 { some(CaptureKind.ImportCell) }
        _ { none }
    }
}

// Encodes a capture source: 0 parent register, 1 parent cell, 2 parent capture, 3 import cell.
CaptureSrcToU8(s: CaptureSrc): u8 {
    return match s {
        CaptureSrc.ParentReg { 0 }
        CaptureSrc.ParentCell { 1 }
        CaptureSrc.ParentCapture { 2 }
        CaptureSrc.ImportCell { 3 }
    }
}

// Decodes CaptureSrcToU8's byte, or none.
CaptureSrcFromU8(b: u8): ?CaptureSrc {
    return match b {
        0 { some(CaptureSrc.ParentReg) }
        1 { some(CaptureSrc.ParentCell) }
        2 { some(CaptureSrc.ParentCapture) }
        3 { some(CaptureSrc.ImportCell) }
        _ { none }
    }
}

// Encodes a name's place: 0 register, 1 capture, 2 cell.
NamePlaceToU8(p: NamePlace): u8 {
    return match p {
        NamePlace.Reg { 0 }
        NamePlace.Capture { 1 }
        NamePlace.Cell { 2 }
        NamePlace.Private { 3 }
    }
}

// Decodes NamePlaceToU8's byte, or none.
NamePlaceFromU8(b: u8): ?NamePlace {
    return match b {
        0 { some(NamePlace.Reg) }
        1 { some(NamePlace.Capture) }
        2 { some(NamePlace.Cell) }
        3 { some(NamePlace.Private) }
        _ { none }
    }
}

/// The flag of an encoded capture's kind byte and of an encoded name's place byte: the binding has
/// a TDZ (let, const, class), so a cell of it may hold the hole and is read with LdCellChecked
/// so it is read with LdCellChecked.
export const TdzCapableFlag: u8 = 0x80

/// The flag of an encoded name's place byte: the binding is immutable (`const`, `using`, `await using`,
/// an import), so a debugger evaluating code in its frame binds it as `const` and never writes it back
/// (`CDP Debugger.evaluateOnCallFrame`, D3`, review `B-3`). Since Lumen format version 3.
export const ConstBindingFlag: u8 = 0x40

/// Every flag an encoded name's place byte may carry beside its `NamePlaceToU8` value.
export const NamePlaceFlagMask: u8 = TdzCapableFlag | ConstBindingFlag

// TdzCapableFlag when `on`, else 0.
TdzFlagIf(on: bool): u8 {
    return if on { TdzCapableFlag } else { 0 }
}

// ConstBindingFlag when `on`, else 0.
ConstFlagIf(on: bool): u8 {
    return if on { ConstBindingFlag } else { 0 }
}

// Whether bit `i` of bitmap `bm` is set; false past its end.
BitmapHas(bm: []u8, i: int): bool {
    if i < 0 || i / 8 >= bm.Len() {
        return false
    }
    return (bm[i / 8] >> Trunc[u8](i % 8)) & 1 != 0
}

// A zeroed bitmap of `bits` bits.
NewBitmap(a: &Arena, bits: int): OutOfMemory!List[u8] from a {
    var bm := List[u8].New(a)
    for _ in 0..(bits + 7) / 8 {
        try bm.Push(0)
    }
    return bm
}

// Sets bit `i` of `bm`, which has it.
SetBit(bm: mut []u8, i: int) {
    bm[i / 8] = bm[i / 8] | (u8(1) << Trunc[u8](i % 8))
}

// ZigZag-encodes signed 64-bit delta to unsigned 64-bit integer.
ZigZagEncode(d: i64): u64 {
    return Trunc[u64]((d << 1) ^ (d >> 63))
}

// ZigZag-decodes unsigned 64-bit integer back to signed 64-bit delta.
ZigZagDecode(u: u64): i64 {
    half := Trunc[i64](u >> 1)
    if (u & 1) != 0 {
        return -half - 1
    }
    return half
}

// Encodes u as unsigned LEB128 into out.
WriteVarU64(out: mut List[u8], val: u64): OutOfMemory!void {
    var v := val
    for {
        low := Trunc[u8](v & 0x7F)
        v = v >> 7
        if v == 0 {
            try out.Push(low)
            return
        }
        try out.Push(low | 0x80)
    }
}

// Decodes unsigned LEB128 from data starting at *pos_ref; rejects truncated or >10-byte varints cleanly.
ReadVarU64(data: []u8, pos_ref: mut int): BadSourceMap!u64 {
    var pos := *pos_ref
    var result: u64 = 0
    var shift: u32 = 0
    for step in 0..10 {
        if pos < 0 || pos >= data.Len() {
            fail BadSourceMap
        }
        b := data[pos]
        pos += 1
        if step == 9 && b > 1 {
            fail BadSourceMap
        }
        result = result | (u64(b & 0x7F) << shift)
        if (b & 0x80) == 0 {
            *pos_ref = pos
            return result
        }
        shift += 7
    }
    fail BadSourceMap
}

/// Encodes `entries` into a checkpointed varint position table.
/// Checkpoints are placed every 64 entries so encoded lookup runs in O(64) time.
/// Requires non-decreasing `pc` across entries; returns BadSourceMap otherwise.
export EncodeSourceMap(a: &Arena, entries: []SourceMapEntry, out: mut List[u8]): LumenError!void {
    n := entries.Len()
    if n == 0 {
        try PushU32LE(out, 0)
        try PushU32LE(out, 0)
        return
    }

    var stream := List[u8].New(a)
    var cp_stream_offs := List[u32].New(a)
    var cp_pcs := List[u32].New(a)
    var cp_srcs := List[u32].New(a)
    var cp_stmts := List[u32].New(a)

    var prev_pc: u32 = 0
    var prev_src: i64 = 0
    for i in 0..n {
        e := entries[i]
        if i > 0 && e.pc < prev_pc {
            fail BadSourceMap
        }
        pc_delta := u64(e.pc) -% u64(prev_pc)
        src_delta := i64(e.source_pos) - prev_src
        stmt_bit: u64 = if e.is_stmt { 1 } else { 0 }
        packed_src := (ZigZagEncode(src_delta) << 1) | stmt_bit

        try WriteVarU64(mut stream, pc_delta)
        try WriteVarU64(mut stream, packed_src)

        if (i % SourceMapCheckpointStride) == 0 {
            try cp_stream_offs.Push(Trunc[u32](stream.Len()))
            try cp_pcs.Push(e.pc)
            try cp_srcs.Push(e.source_pos)
            try cp_stmts.Push(if e.is_stmt { 1 } else { 0 })
        }
        prev_pc = e.pc
        prev_src = i64(e.source_pos)
    }

    cp_count := cp_pcs.Len()
    try PushU32LE(out, Trunc[u32](n))
    try PushU32LE(out, Trunc[u32](cp_count))
    for k in 0..cp_count {
        try PushU32LE(out, cp_stream_offs.Items()[k])
        try PushU32LE(out, cp_pcs.Items()[k])
        try PushU32LE(out, cp_srcs.Items()[k])
        try PushU32LE(out, cp_stmts.Items()[k])
    }
    for b in stream.Items() {
        try out.Push(b)
    }
}

/// Decodes a checkpointed varint position table into SourceMapEntry items without panicking.
export DecodeSourceMap(a: &Arena, data: []u8): LumenError!List[SourceMapEntry] from a {
    if data.Len() < 8 {
        fail BadSourceMap
    }
    count_u32 := bits.ReadU32LE(data, 0) else { fail BadSourceMap }
    cp_u32 := bits.ReadU32LE(data, 4) else { fail BadSourceMap }
    count := Cast[int](count_u32)
    cp_count := Cast[int](cp_u32)
    if count == 0 {
        if cp_count != 0 || data.Len() != 8 {
            fail BadSourceMap
        }
        return List[SourceMapEntry].New(a)
    }
    expected_cps := ((count - 1) / SourceMapCheckpointStride) + 1
    if cp_count != expected_cps || count > 4_000_000 {
        fail BadSourceMap
    }
    header_bytes := 8 + cp_count * 16
    if header_bytes > data.Len() {
        fail BadSourceMap
    }
    stream_len := data.Len() - header_bytes
    for k in 0..cp_count {
        off := 8 + k * 16
        s_off := bits.ReadU32LE(data, off) else { fail BadSourceMap }
        if Cast[int](s_off) > stream_len {
            fail BadSourceMap
        }
    }

    var out := List[SourceMapEntry].New(a)
    var pos := header_bytes
    var cur_pc: u64 = 0
    var cur_src: i64 = 0
    for i in 0..count {
        pc_delta := try ReadVarU64(data, mut pos)
        packed := try ReadVarU64(data, mut pos)
        if pc_delta > 0xFFFF_FFFF - cur_pc {
            fail BadSourceMap
        }
        cur_pc = cur_pc + pc_delta
        is_stmt := (packed & 1) != 0
        src_delta := ZigZagDecode(packed >> 1)
        cur_src = cur_src + src_delta
        if cur_src < 0 || cur_src > 0xFFFF_FFFF {
            fail BadSourceMap
        }
        _ = i
        try out.Push(SourceMapEntry(
            pc: Trunc[u32](cur_pc),
            source_pos: Trunc[u32](cur_src),
            is_stmt: is_stmt,
        ))
    }
    if pos != data.Len() {
        fail BadSourceMap
    }
    return out
}

/// Looks up the covering SourceMapEntry (`entry.pc <= pc`, largest pc) directly in encoded bytes
/// using checkpoints for O(64) lookup time without decoding the whole table.
export LookupSourcePosEncoded(data: []u8, pc: u32): LumenError!?SourceMapEntry {
    if data.Len() < 8 {
        fail BadSourceMap
    }
    count_u32 := bits.ReadU32LE(data, 0) else { fail BadSourceMap }
    cp_u32 := bits.ReadU32LE(data, 4) else { fail BadSourceMap }
    count := Cast[int](count_u32)
    cp_count := Cast[int](cp_u32)
    if count == 0 {
        if cp_count != 0 || data.Len() != 8 {
            fail BadSourceMap
        }
        return none
    }
    expected_cps := ((count - 1) / SourceMapCheckpointStride) + 1
    if cp_count != expected_cps || 8 + cp_count * 16 > data.Len() {
        fail BadSourceMap
    }

    // Check first checkpoint; if its pc > pc, no entry covers pc.
    cp0_pc := bits.ReadU32LE(data, 12) else { fail BadSourceMap }
    if cp0_pc > pc {
        return none
    }

    // Binary search checkpoints for the last checkpoint with cp_pc <= pc.
    var lo := 0
    var hi := cp_count - 1
    for lo < hi {
        mid := lo + ((hi - lo + 1) / 2)
        mid_pc := bits.ReadU32LE(data, 8 + mid * 16 + 4) else { fail BadSourceMap }
        if mid_pc <= pc {
            lo = mid
        } else {
            hi = mid - 1
        }
    }

    cp_off := 8 + lo * 16
    stream_rel := bits.ReadU32LE(data, cp_off) else { fail BadSourceMap }
    cp_pc := bits.ReadU32LE(data, cp_off + 4) else { fail BadSourceMap }
    cp_src := bits.ReadU32LE(data, cp_off + 8) else { fail BadSourceMap }
    cp_stmt := bits.ReadU32LE(data, cp_off + 12) else { fail BadSourceMap }

    header_bytes := 8 + cp_count * 16
    if Cast[int](stream_rel) > data.Len() - header_bytes {
        fail BadSourceMap
    }
    var best := SourceMapEntry(pc: cp_pc, source_pos: cp_src, is_stmt: cp_stmt != 0)
    var cur_pc: u64 = u64(cp_pc)
    var cur_src: i64 = i64(cp_src)
    var pos := header_bytes + Cast[int](stream_rel)

    start_idx := lo * SourceMapCheckpointStride + 1
    end_idx := if (lo + 1) * SourceMapCheckpointStride < count { (lo + 1) * SourceMapCheckpointStride } else { count }
    var idx := start_idx
    for idx < end_idx {
        pc_delta := try ReadVarU64(data, mut pos)
        packed := try ReadVarU64(data, mut pos)
        if pc_delta > 0xFFFF_FFFF - cur_pc {
            fail BadSourceMap
        }
        cur_pc = cur_pc + pc_delta
        is_stmt := (packed & 1) != 0
        src_delta := ZigZagDecode(packed >> 1)
        cur_src = cur_src + src_delta
        if cur_src < 0 || cur_src > 0xFFFF_FFFF {
            fail BadSourceMap
        }
        next_pc := Trunc[u32](cur_pc)
        if next_pc > pc {
            break
        }
        best = SourceMapEntry(pc: next_pc, source_pos: Trunc[u32](cur_src), is_stmt: is_stmt)
        idx += 1
    }
    return some(best)
}

/// Binary-searches decoded SourceMapEntry slice for the covering entry (`entry.pc <= pc`, largest pc).
export LookupSourcePos(entries: []SourceMapEntry, pc: u32): ?SourceMapEntry {
    n := entries.Len()
    if n == 0 || entries[0].pc > pc {
        return none
    }
    var lo := 0
    var hi := n - 1
    for lo < hi {
        mid := lo + ((hi - lo + 1) / 2)
        if entries[mid].pc <= pc {
            lo = mid
        } else {
            hi = mid - 1
        }
    }
    return some(entries[lo])
}

/// Immutable compiled bytecode record for a single JavaScript/TypeScript function.
export view struct CodeRecord {
    /// Function compilation kind (Normal, Arrow, Script, Module, etc.).
    export kind: FunctionKind
    /// Compilation/runtime flag bits (FlagStrict, FlagUsesThis, FlagArgs*, FlagUsesDynEnv, etc.).
    export flags: u16
    /// Declared parameter count A (Lumen frame cells 8..7+A).
    export param_count: u16
    /// Local variable register count (subset of reg_count).
    export local_count: u16
    /// Total register count R (locals + deepest temporary stack, cells 8+A..7+A+R).
    export reg_count: u16
    /// Function.prototype.length (parameters before first default or rest).
    export length: u16
    /// Atom index of the function's name.
    export name_atom: u32
    /// Start byte offset in the owning source record.
    export source_start: u32
    /// Byte length in the owning source record (for Function.prototype.toString).
    export source_len: u32
    /// Relaxed bytecode instruction stream.
    export code: List[u8]
    /// Deduplicated constant pool.
    export consts: ConstPool
    /// Per-slot feedback slot kinds (one byte per Slot operand).
    export slots: List[sem.SlotKind]
    /// Innermost-first exception/finally handler table.
    export handlers: List[ExceptionHandler]
    /// Generator/async suspend point table.
    export suspends: List[SuspendEntry]
    /// Packed live-register bitmaps referenced by suspend entries.
    export suspend_bitmaps: List[u8]
    /// Closure capture descriptors.
    export captures: List[CaptureDesc]
    /// TDZ register bitmap (R bits, verified by LV14).
    export tdz_bitmap: List[u8]
    /// One bit per capture descriptor: its binding has a TDZ (TdzCapableFlag).
    export tdz_captures: List[u8]
    /// One bit per `names` entry: its binding has a TDZ (TdzCapableFlag).
    export tdz_names: List[u8]
    /// One bit per `names` entry: its binding is immutable (ConstBindingFlag; D3`).
    export const_names: List[u8]
    /// Decoded source position entries covering throwing, calling, and breakpoint pcs.
    export positions: List[SourceMapEntry]
    /// Checkpointed varint-encoded source position table.
    export positions_encoded: List[u8]
    /// Scope/binding metadata table for debugger and inspector lookups.
    export names: List[NameSlot]
}

/// Returns total frame cell count (8 + A + R).
export CodeRecord.FrameCells(&self): int {
    return 8 + Cast[int](self.param_count) + Cast[int](self.reg_count)
}

/// Returns true iff local/frame register `reg` is marked in the TDZ register bitmap.
export CodeRecord.IsTdzReg(&self, reg: u16): bool {
    return BitmapHas(self.tdz_bitmap.Items(), Cast[int](reg))
}

/// Whether capture descriptor `i`'s binding has a TDZ, so it may hold the hole.
export CodeRecord.IsTdzCapture(&self, i: int): bool {
    return BitmapHas(self.tdz_captures.Items(), i)
}

/// Whether `names` entry `i`'s binding has a TDZ.
export CodeRecord.IsTdzName(&self, i: int): bool {
    return BitmapHas(self.tdz_names.Items(), i)
}

/// Whether `names` entry `i`'s binding is immutable (`const`, `using`, an import; D3`).
export CodeRecord.IsConstName(&self, i: int): bool {
    return BitmapHas(self.const_names.Items(), i)
}

// Serializes a sem.SlotKind to canonical u8 tag.
SlotKindToU8(sk: sem.SlotKind): u8 {
    return match sk {
        sem.SlotKind.None { 0 }
        sem.SlotKind.Arith { 1 }
        sem.SlotKind.Compare { 2 }
        sem.SlotKind.Prop { 3 }
        sem.SlotKind.KeyedProp { 4 }
        sem.SlotKind.Call { 5 }
        sem.SlotKind.Alloc { 6 }
        sem.SlotKind.Iter { 7 }
        sem.SlotKind.Loop { 8 }
    }
}

// Decodes canonical u8 tag to sem.SlotKind.
SlotKindFromU8(b: u8): ?sem.SlotKind {
    return match b {
        0 { some(sem.SlotKind.None) }
        1 { some(sem.SlotKind.Arith) }
        2 { some(sem.SlotKind.Compare) }
        3 { some(sem.SlotKind.Prop) }
        4 { some(sem.SlotKind.KeyedProp) }
        5 { some(sem.SlotKind.Call) }
        6 { some(sem.SlotKind.Alloc) }
        7 { some(sem.SlotKind.Iter) }
        8 { some(sem.SlotKind.Loop) }
        _ { none }
    }
}

// The record's checkpointed source map: its encoded table, or else its decoded entries encoded into `a`.
SourceMapBytes(a: &Arena, rec: &CodeRecord): LumenError![]u8 from a, rec {
    if rec.positions_encoded.Len() > 0 {
        return rec.positions_encoded.Items()
    }
    var out := List[u8].New(a)
    try EncodeSourceMap(a, rec.positions.Items(), mut out)
    return out.Done()[..]
}

/// Encodes this CodeRecord into a self-contained binary byte buffer for round-trip/cache storage.
export CodeRecord.Encode(&self, a: &Arena): LumenError!List[u8] from a {
    var out := List[u8].New(a)
    // Magic "LREC" + format version (u32 LE)
    try out.Push(76)
    try out.Push(82)
    try out.Push(69)
    try out.Push(67)
    try PushU32LE(mut out, LumenFormatVersion)

    // Header scalars
    try out.Push(FunctionKindToU8(self.kind))
    try PushU16LE(mut out, self.flags)
    try PushU16LE(mut out, self.param_count)
    try PushU16LE(mut out, self.local_count)
    try PushU16LE(mut out, self.reg_count)
    try PushU16LE(mut out, self.length)
    try PushU32LE(mut out, self.name_atom)
    try PushU32LE(mut out, self.source_start)
    try PushU32LE(mut out, self.source_len)

    // Bytecode stream
    try PushU32LE(mut out, Trunc[u32](self.code.Len()))
    for b in self.code.Items() {
        try out.Push(b)
    }

    // Constant pool
    try self.consts.Encode(mut out)

    // Feedback slots
    try PushU32LE(mut out, Trunc[u32](self.slots.Len()))
    for sk in self.slots.Items() {
        try out.Push(SlotKindToU8(sk))
    }

    // Exception handlers
    try PushU32LE(mut out, Trunc[u32](self.handlers.Len()))
    for h in self.handlers.Items() {
        try PushU32LE(mut out, h.start_pc)
        try PushU32LE(mut out, h.end_pc)
        try PushU32LE(mut out, h.handler_pc)
        try out.Push(HandlerKindToU8(h.kind))
    }

    // Suspend entries + live bitmaps
    try PushU32LE(mut out, Trunc[u32](self.suspends.Len()))
    try PushU32LE(mut out, Trunc[u32](self.suspend_bitmaps.Len()))
    for s in self.suspends.Items() {
        try PushU32LE(mut out, s.suspend_pc)
        try PushU32LE(mut out, s.resume_pc)
        try PushU32LE(mut out, s.live_bitmap_off)
        try PushU16LE(mut out, s.live_bitmap_bits)
    }
    for b in self.suspend_bitmaps.Items() {
        try out.Push(b)
    }

    // Capture descriptors
    try PushU16LE(mut out, Trunc[u16](self.captures.Len()))
    for i in 0..self.captures.Len() {
        c := self.captures.Items()[i]
        try out.Push(CaptureKindToU8(c.kind) | TdzFlagIf(self.IsTdzCapture(i)))
        try out.Push(CaptureSrcToU8(c.src_kind))
        try PushU32LE(mut out, c.index)
    }

    // TDZ bitmap
    try PushU32LE(mut out, Trunc[u32](self.tdz_bitmap.Len()))
    for b in self.tdz_bitmap.Items() {
        try out.Push(b)
    }

    // Encoded source map
    pos_bytes := try SourceMapBytes(a, self)
    try PushU32LE(mut out, Trunc[u32](pos_bytes.Len()))
    for b in pos_bytes {
        try out.Push(b)
    }

    // Name slots
    try PushU32LE(mut out, Trunc[u32](self.names.Len()))
    for i in 0..self.names.Len() {
        nm := self.names.Items()[i]
        try PushU32LE(mut out, nm.atom)
        try out.Push(NamePlaceToU8(nm.place) | TdzFlagIf(self.IsTdzName(i)) | ConstFlagIf(self.IsConstName(i)))
        try PushU32LE(mut out, nm.index)
    }

    return out
}

/// Decodes a binary serialized CodeRecord from `data`, validating header and all table bounds without panicking.
export DecodeCodeRecord(a: &Arena, data: []u8): LumenError!CodeRecord from a {
    // Magic(4) + Version(4) + Header(23) = 31 bytes minimum
    if data.Len() < 31 {
        fail TruncatedInstruction
    }
    if data[0] != 76 || data[1] != 82 || data[2] != 69 || data[3] != 67 {
        fail BadRecordHeader
    }
    ver := bits.ReadU32LE(data, 4) else { fail TruncatedInstruction }
    if ver != LumenFormatVersion {
        fail BadRecordHeader
    }

    kind := FunctionKindFromU8(data[8]) else { fail BadRecordHeader }
    flags := ReadU16LEAt(data, 9) else { fail TruncatedInstruction }
    param_count := ReadU16LEAt(data, 11) else { fail TruncatedInstruction }
    local_count := ReadU16LEAt(data, 13) else { fail TruncatedInstruction }
    reg_count := ReadU16LEAt(data, 15) else { fail TruncatedInstruction }
    fn_length := ReadU16LEAt(data, 17) else { fail TruncatedInstruction }
    name_atom := bits.ReadU32LE(data, 19) else { fail TruncatedInstruction }
    source_start := bits.ReadU32LE(data, 23) else { fail TruncatedInstruction }
    source_len := bits.ReadU32LE(data, 27) else { fail TruncatedInstruction }

    if 8 + Cast[int](param_count) + Cast[int](reg_count) >= MaxFrameCells {
        fail FrameLimitExceeded
    }
    if local_count > reg_count {
        fail BadRecordHeader
    }

    var pos := 31
    // Bytecode stream
    code_len_u32 := bits.ReadU32LE(data, pos) else { fail TruncatedInstruction }
    pos += 4
    code_len := Cast[int](code_len_u32)
    if code_len < 0 || code_len > data.Len() - pos {
        fail TruncatedInstruction
    }
    var code := List[u8].New(a)
    for _ in 0..code_len {
        try code.Push(data[pos])
        pos += 1
    }

    // Constant pool
    consts := try DecodeConstPool(a, data, mut pos)

    // Feedback slots
    slot_cnt_u32 := bits.ReadU32LE(data, pos) else { fail TruncatedInstruction }
    pos += 4
    slot_cnt := Cast[int](slot_cnt_u32)
    if slot_cnt < 0 || slot_cnt > data.Len() - pos {
        fail TruncatedInstruction
    }
    var slots := List[sem.SlotKind].New(a)
    for _ in 0..slot_cnt {
        sk := SlotKindFromU8(data[pos]) else { fail BadRecordTable }
        pos += 1
        try slots.Push(sk)
    }

    // Exception handlers (13 bytes each)
    h_cnt_u32 := bits.ReadU32LE(data, pos) else { fail TruncatedInstruction }
    pos += 4
    h_cnt := Cast[int](h_cnt_u32)
    if h_cnt < 0 || h_cnt > (data.Len() - pos) / 13 {
        fail TruncatedInstruction
    }
    var handlers := List[ExceptionHandler].New(a)
    for _ in 0..h_cnt {
        spc := bits.ReadU32LE(data, pos) else { fail TruncatedInstruction }
        epc := bits.ReadU32LE(data, pos + 4) else { fail TruncatedInstruction }
        hpc := bits.ReadU32LE(data, pos + 8) else { fail TruncatedInstruction }
        hk := HandlerKindFromU8(data[pos + 12]) else { fail BadRecordTable }
        pos += 13
        try handlers.Push(ExceptionHandler(start_pc: spc, end_pc: epc, handler_pc: hpc, kind: hk))
    }

    // Suspend entries (14 bytes each) + bitmaps
    s_cnt_u32 := bits.ReadU32LE(data, pos) else { fail TruncatedInstruction }
    pos += 4
    sb_len_u32 := bits.ReadU32LE(data, pos) else { fail TruncatedInstruction }
    pos += 4
    s_cnt := Cast[int](s_cnt_u32)
    sb_len := Cast[int](sb_len_u32)
    if s_cnt < 0 || s_cnt > (data.Len() - pos) / 14 {
        fail TruncatedInstruction
    }
    if sb_len < 0 || sb_len > data.Len() - (pos + s_cnt * 14) {
        fail TruncatedInstruction
    }
    var suspends := List[SuspendEntry].New(a)
    for _ in 0..s_cnt {
        sp := bits.ReadU32LE(data, pos) else { fail TruncatedInstruction }
        rp := bits.ReadU32LE(data, pos + 4) else { fail TruncatedInstruction }
        bo := bits.ReadU32LE(data, pos + 8) else { fail TruncatedInstruction }
        bb := ReadU16LEAt(data, pos + 12) else { fail TruncatedInstruction }
        pos += 14
        try suspends.Push(SuspendEntry(suspend_pc: sp, resume_pc: rp, live_bitmap_off: bo, live_bitmap_bits: bb))
    }
    var suspend_bitmaps := List[u8].New(a)
    for _ in 0..sb_len {
        try suspend_bitmaps.Push(data[pos])
        pos += 1
    }

    // Captures (6 bytes each)
    cap_cnt_u16 := ReadU16LEAt(data, pos) else { fail TruncatedInstruction }
    pos += 2
    cap_cnt := Cast[int](cap_cnt_u16)
    if cap_cnt * 6 > data.Len() - pos {
        fail TruncatedInstruction
    }
    var captures := List[CaptureDesc].New(a)
    var tdz_captures := try NewBitmap(a, cap_cnt)
    for i in 0..cap_cnt {
        idx := bits.ReadU32LE(data, pos + 2) else { fail TruncatedInstruction }
        if data[pos] & TdzCapableFlag != 0 {
            SetBit(tdz_captures.ItemsMut(), i)
        }
        ck := CaptureKindFromU8(data[pos] & ~TdzCapableFlag) else { fail BadRecordTable }
        cs := CaptureSrcFromU8(data[pos + 1]) else { fail BadRecordTable }
        pos += 6
        try captures.Push(CaptureDesc(kind: ck, src_kind: cs, index: idx))
    }

    // TDZ bitmap
    tdz_len_u32 := bits.ReadU32LE(data, pos) else { fail TruncatedInstruction }
    pos += 4
    tdz_len := Cast[int](tdz_len_u32)
    if tdz_len < 0 || tdz_len > data.Len() - pos {
        fail TruncatedInstruction
    }
    var tdz_bitmap := List[u8].New(a)
    for _ in 0..tdz_len {
        try tdz_bitmap.Push(data[pos])
        pos += 1
    }

    // Source map
    pos_len_u32 := bits.ReadU32LE(data, pos) else { fail TruncatedInstruction }
    pos += 4
    pos_len := Cast[int](pos_len_u32)
    if pos_len < 0 || pos_len > data.Len() - pos {
        fail TruncatedInstruction
    }
    pos_slice := data[pos..pos + pos_len]
    var positions_encoded := List[u8].New(a)
    for b in pos_slice {
        try positions_encoded.Push(b)
    }
    pos += pos_len
    positions := try DecodeSourceMap(a, pos_slice)

    // Name slots (9 bytes each)
    name_cnt_u32 := bits.ReadU32LE(data, pos) else { fail TruncatedInstruction }
    pos += 4
    name_cnt := Cast[int](name_cnt_u32)
    if name_cnt < 0 || name_cnt > (data.Len() - pos) / 9 {
        fail TruncatedInstruction
    }
    var names := List[NameSlot].New(a)
    var tdz_names := try NewBitmap(a, name_cnt)
    var const_names := try NewBitmap(a, name_cnt)
    for i in 0..name_cnt {
        at := bits.ReadU32LE(data, pos) else { fail TruncatedInstruction }
        ix := bits.ReadU32LE(data, pos + 5) else { fail TruncatedInstruction }
        if data[pos + 4] & TdzCapableFlag != 0 {
            SetBit(tdz_names.ItemsMut(), i)
        }
        if data[pos + 4] & ConstBindingFlag != 0 {
            SetBit(const_names.ItemsMut(), i)
        }
        np := NamePlaceFromU8(data[pos + 4] & ~NamePlaceFlagMask) else { fail BadRecordTable }
        pos += 9
        try names.Push(NameSlot(atom: at, place: np, index: ix))
    }

    if pos != data.Len() {
        fail BadRecordTable
    }

    return CodeRecord(
        kind: kind,
        flags: flags,
        param_count: param_count,
        local_count: local_count,
        reg_count: reg_count,
        length: fn_length,
        name_atom: name_atom,
        source_start: source_start,
        source_len: source_len,
        code: code,
        consts: consts,
        slots: slots,
        handlers: handlers,
        suspends: suspends,
        suspend_bitmaps: suspend_bitmaps,
        captures: captures,
        tdz_bitmap: tdz_bitmap,
        tdz_captures: tdz_captures,
        tdz_names: tdz_names,
        const_names: const_names,
        positions: positions,
        positions_encoded: positions_encoded,
        names: names,
    )
}
