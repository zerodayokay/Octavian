// Why: allocators, selectors, and verifiers need shared x86-64 register numbers,
// allocatable sets, pinned registers, and Win64/SysV/fast-JS calling convention masks.
// What: Gpr, XmmScratch, Abi, RegSet, AllocatableRegs, ScratchRegs, PinnedRegs,
// JsCallClobbers, ShimCallClobbers, ShimArgGpr, FastArgGpr, and Name helpers.
// How: Gpr tags match x86-64 hardware encodings 0..15; RegSet packs GPRs (bits 0..15)
// and XMMs (bits 16..31) into one u32 so clobber and constraint tests are single ANDs.

import std.math

/// A general register; the tag is its hardware number (the tag of `masm_x64.Gpr`).
export enum Gpr: u8 {
    Rax
    Rcx
    Rdx
    Rbx
    Rsp
    Rbp
    Rsi
    Rdi
    R8
    R9
    R10
    R11
    R12
    R13
    R14
    R15
}

/// The XMM register that breaks parallel-move cycles of XMM values; never allocated.
export const XmmScratch: u8 = 15

/// The C ABI a shim call follows; decides the callee-saved and argument registers.
export enum Abi: u8 {
    /// Windows x64.
    Win64
    /// System V AMD64 (Linux).
    SysV
}

/// A set of registers: bit r for general register r, bit 16 + x for `xmm<x>`.
export struct RegSet {
    export bits: u32
}

/// The empty set.
export RegSet.None(): RegSet {
    return RegSet(bits: 0)
}

/// The set holding general register `r`.
export RegSet.OfGpr(r: Gpr): RegSet {
    return RegSet(bits: u32(1) << u32(u8(r)))
}

/// The set holding `xmm<x>` (x below 16; higher bits are dropped).
export RegSet.OfXmm(x: u8): RegSet {
    return RegSet(bits: u32(1) << (16 + u32(x & 15)))
}

/// True when general register `r` is in the set.
export RegSet.HasGpr(self, r: Gpr): bool {
    return (self.bits & (u32(1) << u32(u8(r)))) != 0
}

/// True when `xmm<x>` is in the set.
export RegSet.HasXmm(self, x: u8): bool {
    return (self.bits & (u32(1) << (16 + u32(x & 15)))) != 0
}

/// The union.
export RegSet.Union(self, other: RegSet): RegSet {
    return RegSet(bits: self.bits | other.bits)
}

/// The intersection.
export RegSet.Intersect(self, other: RegSet): RegSet {
    return RegSet(bits: self.bits & other.bits)
}

/// The set less `other`.
export RegSet.Minus(self, other: RegSet): RegSet {
    return RegSet(bits: self.bits & ~other.bits)
}

/// True when every register of `other` is in the set.
export RegSet.Covers(self, other: RegSet): bool {
    return (other.bits & ~self.bits) == 0
}

/// True when the set is empty.
export RegSet.IsEmpty(self): bool {
    return self.bits == 0
}

/// The number of registers in the set.
export RegSet.Count(self): int {
    return math.OnesCount32(self.bits)
}

/// The general registers of the set (bits 0 to 15).
export RegSet.Gprs(self): RegSet {
    return RegSet(bits: self.bits & 0xFFFF)
}

/// The XMM registers of the set (bits 16 to 31).
export RegSet.Xmms(self): RegSet {
    return RegSet(bits: self.bits & 0xFFFF_0000)
}

// Bit masks for the x86-64 register file according to Helios register and ABI conventions.
//   rax 0, rcx 1, rdx 2, rbx 3, rsp 4, rbp 5, rsi 6, rdi 7, r8 8, r9 9, r10 10, r11 11, r12 12, r13 13, r14 14, r15 15.
const MachAllocGpr: u32 = 0x370F | 0xC0          // rax rcx rdx rbx, rsi rdi, r8 r9 r10, r12 r13
const MachAllocXmm: u32 = 0x7FFF_0000            // xmm0..xmm14
const MachWin64Saved: u32 = 0x30C8 | 0xFFC0_0000 // rbx rsi rdi r12 r13, xmm6..xmm15
const MachSysVSaved: u32 = 0x3008                // rbx r12 r13

/// The registers Helios allocates: `rax`, `rcx`, `rdx`, `rbx`, `rsi`, `rdi`, `r8`, `r9`, `r10`,
/// `r12`, `r13` and `xmm0` to `xmm14`. Never `rsp`, `rbp`, `r11`, `r14`, `r15` or `xmm15`.
export AllocatableRegs(): RegSet {
    return RegSet(bits: MachAllocGpr | MachAllocXmm)
}

/// The cycle-breaking scratch registers of the parallel-move resolver: `r11` and `xmm15`.
export ScratchRegs(): RegSet {
    return RegSet(bits: (u32(1) << 11) | (u32(1) << 31))
}

/// The registers generated code pins: `rsp`; `rbp`, the frame base; `r14`, `cage_base`; `r15`,
/// `cx`. `rbx` and `r12` are not pinned in Helios and are allocatable.
export PinnedRegs(): RegSet {
    return RegSet(bits: (u32(1) << 4) | (u32(1) << 5) | (u32(1) << 14) | (u32(1) << 15))
}

/// The allocatable registers a C-ABI shim call preserves: Win64 `rbx`, `rsi`, `rdi`, `r12`,
/// `r13`, `xmm6` to `xmm14`; SysV `rbx`, `r12`, `r13` and no XMM register. Only non-reference values may stay in
/// them across a shim.
export CalleeSavedRegs(abi: Abi): RegSet {
    bits := match abi {
        .Win64 { MachWin64Saved }
        .SysV { MachSysVSaved }
    }
    return RegSet(bits: bits & (MachAllocGpr | MachAllocXmm))
}

/// What a JS call clobbers: every allocatable register and the scratch registers.
export JsCallClobbers(): RegSet {
    return AllocatableRegs().Union(ScratchRegs())
}

/// What a C-ABI shim call clobbers: every allocatable and scratch register the ABI does not preserve.
export ShimCallClobbers(abi: Abi): RegSet {
    return JsCallClobbers().Minus(CalleeSavedRegs(abi))
}

/// The `i`-th integer argument register of a shim call under `abi` (Win64 `rcx`, `rdx`, `r8`, `r9`; SysV
/// `rdi`, `rsi`, `rdx`, `rcx`, `r8`, `r9`), or none past the last (the argument goes on the stack).
/// C argument 0 is `cx`; lifted IR input `k` is C argument `k + 1`.
export ShimArgGpr(abi: Abi, i: int): ?Gpr {
    if i < 0 {
        return none
    }
    match abi {
        .Win64 {
            return match i {
                0 { some(Gpr.Rcx) }
                1 { some(Gpr.Rdx) }
                2 { some(Gpr.R8) }
                3 { some(Gpr.R9) }
                _ { none }
            }
        }
        .SysV {
            return match i {
                0 { some(Gpr.Rdi) }
                1 { some(Gpr.Rsi) }
                2 { some(Gpr.Rdx) }
                3 { some(Gpr.Rcx) }
                4 { some(Gpr.R8) }
                5 { some(Gpr.R9) }
                _ { none }
            }
        }
    }
}

/// The register of the native fast path's argument `i`: 0 the closure in `r10`, 1 `this` in `rdi`, then
/// the first five arguments in `rsi`, `rdx`, `rcx`, `r8`, `r9`; none past them (outgoing stack slots).
export FastArgGpr(i: int): ?Gpr {
    return match i {
        0 { some(Gpr.R10) }
        1 { some(Gpr.Rdi) }
        2 { some(Gpr.Rsi) }
        3 { some(Gpr.Rdx) }
        4 { some(Gpr.Rcx) }
        5 { some(Gpr.R8) }
        6 { some(Gpr.R9) }
        _ { none }
    }
}

/// The text name of general register `r` (`rax` ... `r15`).
export Gpr.Name(self): str {
    return match self {
        .Rax { "rax" }
        .Rcx { "rcx" }
        .Rdx { "rdx" }
        .Rbx { "rbx" }
        .Rsp { "rsp" }
        .Rbp { "rbp" }
        .Rsi { "rsi" }
        .Rdi { "rdi" }
        .R8 { "r8" }
        .R9 { "r9" }
        .R10 { "r10" }
        .R11 { "r11" }
        .R12 { "r12" }
        .R13 { "r13" }
        .R14 { "r14" }
        .R15 { "r15" }
    }
}
