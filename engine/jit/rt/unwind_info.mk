// Why: Win64 JIT code needs serialized VERSION 1 UNWIND_INFO templates and RUNTIME_FUNCTION records for shared JS frames and entry stubs.
// What: UnwindInfo and BuildFrameUnwind, BuildEntryUnwind, BuildEntryGprOnlyUnwind, and BuildUnwindFunction.
// How: Encodes descending-offset unwind codes for stack allocations, frame register setup, and nonvolatile GPR/XMM saves with DWORD alignment and checked region RVA spans.

import layout
import masm

const UnwVersion: u8 = 1
const UnwPushNonvol: u8 = 0
const UnwAllocLarge: u8 = 1
const UnwAllocSmall: u8 = 2
const UnwSetFrame: u8 = 3
const UnwSaveNonvol: u8 = 4
const UnwSaveXmm: u8 = 8
const UnwRbp: u8 = 5
const UnwMaxPrologue: int = 255
const UnwHeaderBytes: int = 4
const UnwRuntimeFunctionBytes: int = 12
const UnwEntrySaveCount: int = 18
// A two-slot stack allocation and two slots for each entry save. Shared frames need at most six slots.
const UnwInfoCapacity: int = UnwHeaderBytes + 2 * (2 + 2 * UnwEntrySaveCount)

/// Bounded bytes of a Win64 UNWIND_INFO template, built from the machine emitter's operation ends.
export struct UnwindInfo {
    bytes: [UnwInfoCapacity]u8
    used: int
}

UnwindInfo.Begin(prologue: int, frame: u8): UnwindInfo {
    var out := UnwindInfo(bytes: [0; UnwInfoCapacity], used: UnwHeaderBytes)
    out.bytes[0] = UnwVersion
    out.bytes[1] = Trunc[u8](prologue)
    out.bytes[3] = frame
    return out
}

UnwindInfo.Code(mut self, end: int, op: u8, info: u8) {
    self.bytes[self.used] = Trunc[u8](end)
    self.bytes[self.used + 1] = (info << 4) | op
    self.used += 2
}

UnwindInfo.Word(mut self, n: int) {
    self.bytes[self.used] = Trunc[u8](n)
    self.bytes[self.used + 1] = Trunc[u8](n >> 8)
    self.used += 2
}

UnwindInfo.Alloc(mut self, end: int, bytes: int) {
    if bytes <= 128 {
        self.Code(end, UnwAllocSmall, Trunc[u8](bytes / 8 - 1))
    } else if bytes < 524_288 {
        self.Code(end, UnwAllocLarge, 0)
        self.Word(bytes / 8)
    } else {
        self.Code(end, UnwAllocLarge, 1)
        self.Word(bytes)
        self.Word(bytes >> 16)
    }
}

UnwindInfo.Complete(mut self) {
    slots := (self.used - UnwHeaderBytes) / 2
    self.bytes[2] = Trunc[u8](slots)
    self.used += (slots % 2) * 2
}

/// Returns the DWORD-aligned serialized unwind template, including padding after an odd slot count.
export UnwindInfo.Bytes(&self): []u8 from self {
    return self.bytes[0..self.used]
}

/// Builds the Win64 unwind template for a shared JS frame. A template may be shared by equal instruction
/// layouts and frame sizes. The descriptor push is an additional eight-byte stack allocation.
export BuildFrameUnwind(ends: masm.FrameUnwind): ?UnwindInfo {
    bytes := ends.stack_bytes
    if ends.push_rbp <= 0 || ends.set_rbp <= ends.push_rbp || ends.descriptor <= ends.set_rbp ||
        ends.allocation <= ends.descriptor || ends.allocation > UnwMaxPrologue ||
        bytes < 8 || bytes % 16 != 8 || bytes > 0x7FFF_FFFF + layout.FrameDescriptor {
        return none
    }
    var out := UnwindInfo.Begin(ends.allocation, UnwRbp)
    out.Alloc(ends.allocation, bytes)
    out.Alloc(ends.descriptor, 8)
    out.Code(ends.set_rbp, UnwSetFrame, 0)
    out.Code(ends.push_rbp, UnwPushNonvol, UnwRbp)
    out.Complete()
    return some(out)
}

/// Builds the Win64 entry stub unwind template. Its fixed saves are based on rsp and the adopted rbp is an engine link
/// written after the prologue, so the entry stub's unwind info has no Win64 frame register.
export BuildEntryUnwind(ends: masm.EntryUnwind): ?UnwindInfo {
    if ends.allocation <= 0 || ends.stack_bytes != layout.EntryWin64Bytes + masm.ShimShadowBytes + 8 ||
        ends.xmm[9] > UnwMaxPrologue {
        return none
    }
    var last := ends.allocation
    for end in ends.gpr {
        if end <= last {
            return none
        }
        last = end
    }
    for end in ends.xmm {
        if end <= last {
            return none
        }
        last = end
    }
    var out := UnwindInfo.Begin(last, 0)
    for i in 0..ends.xmm.Len() {
        k := ends.xmm.Len() - i - 1
        out.Code(ends.xmm[k], UnwSaveXmm, Trunc[u8](k + 6))
        out.Word((masm.ShimShadowBytes + layout.EntryWin64Xmm6 + k * layout.EntryXmmBytes) / 16)
    }
    gpr_regs: [8]u8 = [3, 5, 7, 6, 12, 13, 14, 15]
    gpr_slots := [layout.EntryWin64Rbx, layout.EntryWin64Rbp, layout.EntryWin64Rdi, layout.EntryWin64Rsi,
        layout.EntryWin64R12, layout.EntryWin64R13, layout.EntryWin64R14, layout.EntryWin64R15]
    for i in 0..ends.gpr.Len() {
        k := ends.gpr.Len() - i - 1
        out.Code(ends.gpr[k], UnwSaveNonvol, gpr_regs[k])
        out.Word((masm.ShimShadowBytes + gpr_slots[k]) / 8)
    }
    out.Alloc(ends.allocation, ends.stack_bytes)
    out.Complete()
    return some(out)
}

/// Builds the lightweight GPR-only Win64 entry stub unwind template when `xmm6..xmm15` are clean.
export BuildEntryGprOnlyUnwind(ends: masm.EntryUnwind): ?UnwindInfo {
    if ends.allocation <= 0 || ends.stack_bytes != layout.EntryWin64Xmm6 + masm.ShimShadowBytes + 8 ||
        ends.gpr[7] > UnwMaxPrologue {
        return none
    }
    var last := ends.allocation
    for end in ends.gpr {
        if end <= last {
            return none
        }
        last = end
    }
    var out := UnwindInfo.Begin(last, 0)
    gpr_regs: [8]u8 = [3, 5, 7, 6, 12, 13, 14, 15]
    gpr_slots := [layout.EntryWin64Rbx, layout.EntryWin64Rbp, layout.EntryWin64Rdi, layout.EntryWin64Rsi,
        layout.EntryWin64R12, layout.EntryWin64R13, layout.EntryWin64R14, layout.EntryWin64R15]
    for i in 0..ends.gpr.Len() {
        k := ends.gpr.Len() - i - 1
        out.Code(ends.gpr[k], UnwSaveNonvol, gpr_regs[k])
        out.Word((masm.ShimShadowBytes + gpr_slots[k]) / 8)
    }
    out.Alloc(ends.allocation, ends.stack_bytes)
    out.Complete()
    return some(out)
}

// RUNTIME_FUNCTION has three DWORD RVAs from the region's registered executable base.
UnwPutRva(dst: mut [12]u8, at: int, rva: u32) {
    for i in 0..4 {
        dst[at + i] = Trunc[u8](rva >> Trunc[u32](i * 8))
    }
}

/// Builds a Win64 RUNTIME_FUNCTION row. All arguments are offsets from the registered executable region's base.
/// The template occupies a full checked and aligned span. The code cannot overlap it or extend beyond the region.
export BuildUnwindFunction(region_bytes: u32, lo: u32, hi: u32, template_at: u32, info: &UnwindInfo): ?[12]u8 {
    n := Trunc[u32](info.used)
    if lo >= hi || hi > region_bytes || n < Trunc[u32](UnwHeaderBytes) || n > region_bytes ||
        template_at % 4 != 0 || template_at > region_bytes - n ||
        (template_at < hi && lo < template_at + n) || hi - lo <= u32(info.bytes[1]) {
        return none
    }
    var row: [12]u8 = [0; UnwRuntimeFunctionBytes]
    UnwPutRva(mut row, 0, lo)
    UnwPutRva(mut row, 4, hi)
    UnwPutRva(mut row, 8, template_at)
    return some(row)
}
