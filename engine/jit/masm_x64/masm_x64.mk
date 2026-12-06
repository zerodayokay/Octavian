// Why: Defines core operand types, condition codes, memory operands, encoder faults, and pinned-register predicates for `oct_jit.masm_x64`.
// What: `Layer`, `Gpr`, `Width`, `Scale`, `Cond`, `Fault`, `Mem` (`At`, `Plus`, `Indexed`, `Rip`), and `IsPinned`.
// How: Encodes hardware register numbers and condition nibbles directly in enum tags, enforces `oct_jit.layout` displacement provenance, and identifies pinned registers (`rbx`, `rbp`, `r14`, `r15`) for stub/frame checking.

import oct_base.bits
import oct_platform.cpu

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + bits.Layer() + cpu.Layer()
}

/// A general-purpose register; the tag is its 4-bit hardware number (Intel SDM vol. 2 table 2-2).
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

/// An operand size. Every form takes the width of its operation; W16 adds the 0x66 prefix, W64 sets REX.W.
export enum Width: u8 {
    W8
    W16
    W32
    W64
}

/// The index scale of a memory operand; the tag is SIB.scale.
export enum Scale: u8 {
    S1
    S2
    S4
    S8
}

/// A condition code; the tag is the `cc` nibble of `jcc`, `setcc` and `cmovcc` (Intel SDM vol. 2 appendix B.1.4.7).
export enum Cond: u8 {
    /// Overflow.
    O
    /// No overflow.
    No
    /// Below (unsigned <), carry.
    B
    /// Above or equal (unsigned >=), no carry.
    Ae
    /// Equal, zero.
    E
    /// Not equal, not zero.
    Ne
    /// Below or equal (unsigned <=).
    Be
    /// Above (unsigned >).
    A
    /// Sign.
    S
    /// No sign.
    Ns
    /// Parity even.
    P
    /// Parity odd.
    Np
    /// Less (signed <).
    L
    /// Greater or equal (signed >=).
    Ge
    /// Less or equal (signed <=).
    Le
    /// Greater (signed >).
    G
}

/// Why an encoder stopped emitting (sticky: the first one is kept, and nothing is emitted after it). `Finish`
/// reports any of them as `CompileError.Internal`.
export enum Fault: u8 {
    /// Nothing failed.
    None
    /// The code buffer's arena could not grow.
    OutOfMemory
    /// Stub mode refused a write to a pinned register (rbx, rbp, r14, r15) or an explicit
    /// write to rsp.
    PinnedWrite
    /// The operands name no encodable form (an 8-bit width where the form has none, `rsp` as an index, an immediate
    /// that does not fit its field, a memory operand with neither a base nor a label), or a label is misused (bound
    /// twice, not this encoder's, a branch to a pool entry); a compiler bug, never input.
    BadForm
    /// The form needs a CPU feature outside the code object's feature set; a selector bug, never input.
    NoFeature
    /// `Finish` found a label a fixup names unbound, or a displacement too wide for its field.
    Unresolved
    /// `Finish` ran: the encoder takes no more forms, and `Bytes` is the finished code object.
    Finished
}

/// A memory operand `[base + index * scale + disp]`, or `[rip + target + disp]`. Build it with
/// `Mem.At`, `Mem.Plus`, `Mem.Indexed` or `Mem.Rip`; `oct_lint`'s `jit-disp` checks their `disp` parameter.
export struct Mem {
    /// The base register; none is the RIP-relative form, which names `target`.
    export base: ?Gpr
    /// The index register, never `rsp` (SIB.index 100 means no index; the encoder refuses it).
    export index: ?Gpr
    /// The index scale; ignored without an index.
    export scale: Scale
    /// The displacement: a field offset from `oct_jit.layout`; for the RIP-relative form, an offset from the
    /// target.
    export disp: i32
    /// The label, pool entry or jump table a RIP-relative operand reaches; set only when base is none.
    export target: ?Label
}

// A register-indirect operand has no displacement at all, which is not a structure offset.
const NoDisp: i32 = 0

/// `[base]`: register-indirect, no displacement.
export Mem.At(base: Gpr): Mem {
    return Mem(base: some(base), index: none, scale: Scale.S1, disp: NoDisp, target: none)
}

/// `[base + disp]`.
export Mem.Plus(base: Gpr, disp: i32): Mem {
    return Mem(base: some(base), index: none, scale: Scale.S1, disp: disp, target: none)
}

/// `[base + index * scale + disp]`; cage-index decode is `Mem.Indexed(R14, i, S8, field)`.
export Mem.Indexed(base: Gpr, index: Gpr, scale: Scale, disp: i32): Mem {
    return Mem(base: some(base), index: some(index), scale: scale, disp: disp, target: none)
}

/// `[rip + l]`: the RIP-relative operand of a code label, a pool constant or a jump table. Its
/// displacement is measured from the end of the instruction, after any immediate, and filled by `Finish`.
export Mem.Rip(l: Label): Mem {
    return Mem(base: none, index: none, scale: Scale.S1, disp: NoDisp, target: some(l))
}

/// True for the registers no stub writes: rbx (Glint's Lumen base), rbp (frame base), r14 (cage base), and r15
/// (agent context).
export IsPinned(r: Gpr): bool {
    return r == Gpr.Rbx || r == Gpr.Rbp || r == Gpr.R14 || r == Gpr.R15
}
