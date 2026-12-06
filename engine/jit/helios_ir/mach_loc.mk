// Why: register allocation, parallel-move resolution, stack maps, and exit recipes all
// need a single compact value type naming where an operand or live value resides.
// What: LocKind, SlotClosure, SlotLumen, SlotSpillStart, and Location (8 bytes).
// How: Location encodes None, Gpr, Xmm, rbp-relative 8-byte Slot offsets (slot -3 is
// [rbp-24] for the closure), or MachFunc constant-table indices for rematerialization.

/// Storage kind of a machine operand location.
export enum LocKind: u8 {
    /// No location: an unassigned operand, a dead value.
    None
    /// A general register (`Location.reg` is its `Gpr` number).
    Gpr
    /// An XMM register (`Location.reg` is 0 to 15; the low 64 bits for a scalar, the whole register for a vector).
    Xmm
    /// A spill slot (`Location.at` is its offset from `rbp` in 8-byte units, negative).
    Slot
    /// A constant (`Location.at` is its constant-table index).
    Const
}

/// The offset of the closure's fixed slot `[rbp-24]` in 8-byte units.
export const SlotClosure: i32 = -3

/// The offset of the Lumen-frame slot `[rbp-16]` in 8-byte units.
export const SlotLumenFrame: i32 = -2

/// The offset of the first spill slot: below the fixed slots `[rbp-8]` (descriptor), `[rbp-16]` and `[rbp-24]`
/// The fast entry's slow-path slots `[rbp-32]` to `[rbp-72]` are treated as regular spill slots.
export const SlotFirstSpill: i32 = -4

/// A place a value lives in (see the file comment). Build with the constructors; compare with `==`.
export struct Location {
    /// What the location names.
    export kind: LocKind
    /// The register number of a `Gpr` or `Xmm` location; 0 otherwise.
    export reg: u8
    /// The slot offset of a `Slot`, the constant index of a `Const`; 0 otherwise.
    export at: i32
}

/// No location.
export Location.None(): Location {
    return Location(kind: LocKind.None, reg: 0, at: 0)
}

/// General register `r`.
export Location.InGpr(r: Gpr): Location {
    return Location(kind: LocKind.Gpr, reg: u8(r), at: 0)
}

/// `xmm<x>` (x below 16; higher bits are dropped).
export Location.InXmm(x: u8): Location {
    return Location(kind: LocKind.Xmm, reg: x & 15, at: 0)
}

/// The spill slot at `[rbp + 8 * off]` (`off` negative).
export Location.InSlot(off: i32): Location {
    return Location(kind: LocKind.Slot, reg: 0, at: off)
}

/// Constant-table entry `index`.
export Location.OfConst(index: u32): Location {
    return Location(kind: LocKind.Const, reg: 0, at: Trunc[i32](u64(index)))
}

/// True for a register location (general or XMM).
export Location.IsReg(self): bool {
    return self.kind == LocKind.Gpr || self.kind == LocKind.Xmm
}

/// True for no location.
export Location.IsNone(self): bool {
    return self.kind == LocKind.None
}

/// The general register of a `Gpr` location (`Rax` for any other kind; test `kind` first).
export Location.Gpr(self): Gpr {
    return Cast[Gpr](self.reg & 15)
}

/// The register set naming this location's register, or the empty set for a slot, a constant or none.
export Location.Regs(self): RegSet {
    return match self.kind {
        .Gpr { RegSet.OfGpr(Cast[Gpr](self.reg & 15)) }
        .Xmm { RegSet.OfXmm(self.reg) }
        _ { RegSet.None() }
    }
}

/// True when two locations name the same place.
export Location.Same(self, other: Location): bool {
    return self.kind == other.kind && self.reg == other.reg && self.at == other.at
}
