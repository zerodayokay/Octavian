// Linux x86-64 DWARF `.eh_frame` tables for live JS code objects, the SysV counterpart of the
// Win64 `.pdata` rows built by `unwind_info.mk` (12 3.9). A table is one CIE, one FDE per native range and a
// zero terminator, placed in the code object's unwind prefix: `std.vm.CodeRegion.RegisterUnwind` reads it from
// the executable view, so every table starts 4-aligned. Encodings follow the System V x86-64 psABI 3.6.2 and
// DWARF 4 6.4 (CIE version 1, empty augmentation, absolute 8-byte `pc_begin`/`pc_range`).
// 100% safe Mk (zero unsafe).

import layout
import masm
import oct_platform.vm

/// Bytes of the shared CIE: its length word and 16-byte body.
const EhCieBytes: int = 20
/// Bytes of an FDE length word, of its CIE pointer and of the zero terminator.
const EhWordBytes: int = 4
/// Bytes of an absolute `pc_begin` or `pc_range` (`DW_EH_PE_absptr` on x86-64).
const EhAddrBytes: int = 8
/// The largest table: the CIE, two frame FDEs or one entry FDE, and the terminator. It fits a
/// `FirstUnwindPrefixBytes` prefix, the smallest unwind prefix any live code object reserves.
const EhTableCapacity: int = FirstUnwindPrefixBytes
const EhCieVersion: u8 = 1
const EhCodeAlign: u8 = 1
/// SLEB128 of the data alignment factor -8: every saved slot is a multiple of eight below the CFA.
const EhDataAlignSleb: u8 = 0x78
const EhDataAlign: int = 8
/// CFA at a call's target: rsp plus the return address.
const EhCallCfa: int = 8
/// CFA once `push rbp` has run, with the caller's rbp at CFA - 16.
const EhPushedCfa: int = 16

// DWARF x86-64 register numbers (psABI figure 3.36).
const DwRbx: u8 = 3
const DwRsi: u8 = 4
const DwRdi: u8 = 5
const DwRbp: u8 = 6
const DwRsp: u8 = 7
const DwR12: u8 = 12
const DwR13: u8 = 13
const DwR14: u8 = 14
const DwR15: u8 = 15
const DwReturn: u8 = 16

// The `masm.EntryUnwind.gpr` slots of rdi and rsi (the record order rbx, rbp, rdi, rsi, r12..r15), which SysV
// leaves unsaved: both must stay zero in a SysV entry.
const EhEntryGprRdi: int = 2
const EhEntryGprRsi: int = 3

// Call frame instructions (DWARF 4 6.4.2).
const DwCfaNop: u8 = 0x00
const DwCfaAdvanceLoc1: u8 = 0x02
const DwCfaAdvanceLoc2: u8 = 0x03
const DwCfaDefCfa: u8 = 0x0C
const DwCfaDefCfaRegister: u8 = 0x0D
const DwCfaDefCfaOffset: u8 = 0x0E
const DwCfaAdvanceLoc: u8 = 0x40
const DwCfaOffset: u8 = 0x80
/// The operand range of a primary opcode's low six bits.
const DwCfaLowLimit: int = 64
const DwAdvance1Limit: int = 256
const DwAdvance2Limit: int = 65_536
const UlebMore: u8 = 0x80
const UlebPayloadMask: int = 0x7F
const UlebShift: int = 7

/// A bounded `.eh_frame` table under construction. A failed append leaves it unusable (`Finish` returns false).
export struct EhFrameTable {
    bytes: [EhTableCapacity]u8
    used: int
    fde_at: int
    loc: int
    ok: bool
}

/// Returns a table holding the shared CIE: CFA = rsp + 8 and the return address at CFA - 8.
export EhFrameTable.New(): EhFrameTable {
    var t := EhFrameTable(bytes: [0; EhTableCapacity], used: 0, fde_at: -1, loc: 0, ok: true)
    t.U32(Trunc[u32](EhCieBytes - EhWordBytes))
    t.U32(0)
    t.Byte(EhCieVersion)
    // The empty augmentation string's terminator.
    t.Byte(0)
    t.Byte(EhCodeAlign)
    t.Byte(EhDataAlignSleb)
    t.Byte(DwReturn)
    t.Byte(DwCfaDefCfa)
    t.Uleb(int(DwRsp))
    t.Uleb(EhCallCfa)
    t.Byte(DwCfaOffset | DwReturn)
    t.Uleb(EhCallCfa / EhDataAlign)
    t.Pad()
    if t.used != EhCieBytes {
        t.ok = false
    }
    return t
}

EhFrameTable.Byte(mut self, b: u8) {
    if self.used >= EhTableCapacity {
        self.ok = false
        return
    }
    self.bytes[self.used] = b
    self.used += 1
}

EhFrameTable.U32(mut self, v: u32) {
    for i in 0..EhWordBytes {
        self.Byte(Trunc[u8](v >> Trunc[u32](8 * i)))
    }
}

EhFrameTable.U64(mut self, v: u64) {
    for i in 0..EhAddrBytes {
        self.Byte(Trunc[u8](v >> Trunc[u64](8 * i)))
    }
}

EhFrameTable.Uleb(mut self, v: int) {
    if v < 0 {
        self.ok = false
        return
    }
    var rest := v
    for rest > UlebPayloadMask {
        self.Byte(Trunc[u8](rest & UlebPayloadMask) | UlebMore)
        rest = rest >> UlebShift
    }
    self.Byte(Trunc[u8](rest))
}

// Pads the open record with DW_CFA_nop to a 4-byte boundary so the next record and the terminator stay aligned.
EhFrameTable.Pad(mut self) {
    for self.used % EhWordBytes != 0 {
        self.Byte(DwCfaNop)
    }
}

EhFrameTable.PatchU32(mut self, at: int, v: u32) {
    if at < 0 || at + EhWordBytes > self.used {
        self.ok = false
        return
    }
    for i in 0..EhWordBytes {
        self.bytes[at + i] = Trunc[u8](v >> Trunc[u32](8 * i))
    }
}

// Opens an FDE for [start, start + len). Its CIE pointer is the distance from that field back to the CIE.
EhFrameTable.Begin(mut self, start: u64, len: int) {
    if self.fde_at >= 0 || len <= 0 {
        self.ok = false
        return
    }
    self.fde_at = self.used
    self.loc = 0
    self.U32(0)
    self.U32(Trunc[u32](self.used))
    self.U64(start)
    self.U64(Cast[u64](len))
}

// Moves the FDE's location to `to`, an instruction end relative to its `pc_begin`. Locations only increase.
EhFrameTable.Advance(mut self, to: int) {
    delta := to - self.loc
    if delta <= 0 {
        self.ok = false
        return
    }
    if delta < DwCfaLowLimit {
        self.Byte(DwCfaAdvanceLoc | Trunc[u8](delta))
    } else if delta < DwAdvance1Limit {
        self.Byte(DwCfaAdvanceLoc1)
        self.Byte(Trunc[u8](delta))
    } else if delta < DwAdvance2Limit {
        self.Byte(DwCfaAdvanceLoc2)
        self.Byte(Trunc[u8](delta))
        self.Byte(Trunc[u8](delta >> 8))
    } else {
        self.ok = false
        return
    }
    self.loc = to
}

// Records that `reg` is saved `below` bytes under the CFA.
EhFrameTable.Saved(mut self, reg: u8, below: int) {
    if below <= 0 || below % EhDataAlign != 0 {
        self.ok = false
        return
    }
    self.Byte(DwCfaOffset | reg)
    self.Uleb(below / EhDataAlign)
}

EhFrameTable.End(mut self) {
    if self.fde_at < 0 {
        self.ok = false
        return
    }
    self.Pad()
    self.PatchU32(self.fde_at, Trunc[u32](self.used - self.fde_at - EhWordBytes))
    self.fde_at = -1
}

/// Adds the FDE of a shared JS frame (`push rbp; mov rbp, rsp; ...`, 12 3.9) covering [start, start + len).
/// After the frame base is set the CFA is rbp + 16 for the rest of the range, including cold paths that keep rbp
/// (the chained Win64 rows) and the stack changes below the descriptor, which an rbp-based CFA does not track.
export EhFrameTable.Frame(mut self, start: u64, len: int, ends: masm.FrameUnwind) {
    if ends.push_rbp <= 0 || ends.set_rbp <= ends.push_rbp || len <= ends.set_rbp {
        self.ok = false
        return
    }
    self.Begin(start, len)
    self.Advance(ends.push_rbp)
    self.Byte(DwCfaDefCfaOffset)
    self.Uleb(EhPushedCfa)
    self.Saved(DwRbp, EhPushedCfa)
    self.Advance(ends.set_rbp)
    self.Byte(DwCfaDefCfaRegister)
    self.Uleb(int(DwRbp))
    self.End()
}

/// Adds the FDE of the SysV CT2 route-3 entry (`Frame.EntryRouteSysVUnwind`) covering [start, start + len).
/// Its CFA stays rsp-based: the adopted rbp is the entry record, not a frame base.
export EhFrameTable.EntrySysV(mut self, start: u64, len: int, ends: masm.EntryUnwind) {
    if !EhEntrySysVOk(ends) || len <= ends.call_return {
        self.ok = false
        return
    }
    cfa := ends.stack_bytes + EhCallCfa
    regs: [8]u8 = [DwRbx, DwRbp, DwRdi, DwRsi, DwR12, DwR13, DwR14, DwR15]
    slots: [8]int = [layout.EntrySysVRbx, layout.EntrySysVRbp, 0, 0, layout.EntrySysVR12, layout.EntrySysVR13,
        layout.EntrySysVR14, layout.EntrySysVR15]
    self.Begin(start, len)
    self.Advance(ends.allocation)
    self.Byte(DwCfaDefCfaOffset)
    self.Uleb(cfa)
    for k in 0..regs.Len() {
        if ends.gpr[k] != 0 {
            self.Advance(ends.gpr[k])
            self.Saved(regs[k], cfa - slots[k])
        }
    }
    self.End()
}

/// True iff `ends` describes the SysV route-3 entry: one allocation of the record plus the word that realigns the
/// incoming rsp (8 mod 16), then
/// the six SysV saves in record order and no XMM save.
export EhEntrySysVOk(ends: masm.EntryUnwind): bool {
    if ends.allocation <= 0 || ends.stack_bytes != layout.EntrySysVBytes + layout.FrameWordBytes ||
        ends.gpr[EhEntryGprRdi] != 0 || ends.gpr[EhEntryGprRsi] != 0 || ends.call_return <= 0 {
        return false
    }
    for end in ends.xmm {
        if end != 0 {
            return false
        }
    }
    var last := ends.allocation
    for k in 0..ends.gpr.Len() {
        if k == EhEntryGprRdi || k == EhEntryGprRsi {
            continue
        }
        if ends.gpr[k] <= last {
            return false
        }
        last = ends.gpr[k]
    }
    return last < ends.call_return
}

/// Closes the table with its zero terminator. False if any record failed; the table is then unusable.
export EhFrameTable.Finish(mut self): bool {
    if self.fde_at >= 0 {
        self.ok = false
    }
    self.U32(0)
    return self.ok
}

/// Returns the finished table's bytes, the length to register.
export EhFrameTable.Bytes(&self): []u8 from self {
    return self.bytes[0..self.used]
}

/// Writes the one-FDE table of a shared JS frame for [start, start + len) into the start of `dst` and returns the
/// length to register, or none if `ends` or the bounds are invalid.
export EhWriteFrameTable(dst: mut []u8, start: u64, len: int, ends: masm.FrameUnwind): ?int {
    var t := EhFrameTable.New()
    t.Frame(start, len, ends)
    return EhWrite(dst, mut t)
}

/// Writes the one-FDE table of the SysV route-3 entry for [start, start + len) into the start of `dst`.
export EhWriteEntryTable(dst: mut []u8, start: u64, len: int, ends: masm.EntryUnwind): ?int {
    var t := EhFrameTable.New()
    t.EntrySysV(start, len, ends)
    return EhWrite(dst, mut t)
}

EhWrite(dst: mut []u8, t: mut EhFrameTable): ?int {
    if !t.Finish() {
        return none
    }
    bytes := t.Bytes()
    if bytes.Len() > dst.Len() {
        return none
    }
    (mut dst[0..bytes.Len()]).CopyFrom(bytes)
    return some(bytes.Len())
}

/// Maps a failed unwind registration to the compile error an install reports.
UnwRegisterError(err: vm.CodeSpaceError): layout.CompileError {
    return match err {
        vm.Unsupported { layout.CompileError(kind: layout.CompileErrorKind.Unsupported) }
        vm.RangeError | vm.Misaligned { layout.CompileError.Verify() }
        _ { layout.CompileError.Internal() }
    }
}
