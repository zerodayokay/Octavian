// Why: deoptimization exits must reconstruct Lumen VM frame cells from wherever
// Helios O1/O2 code left each value (register, spill slot, constant, or scalar-replaced).
// What: RecipeTag, Recipe (with constructors and IsWellFormed), and RematObj.
// How: each 8-byte Recipe tags how to materialize one value (including 64-bit XMM scalars
// and boxed cage indices); MachAllocBuild validates every recipe via IsWellFormed.

/// Materialization tag for a deoptimization exit value recipe.
export enum RecipeTag: u8 {
    /// `undefined` (also every dead register's cell).
    Undefined
    /// `true`.
    True
    /// `false`.
    False
    /// Constant-table entry `at` (a primitive or shared public constant).
    Const
    /// The tagged word in slot `at` (8-byte units from `rbp`).
    Slot
    /// The int32 in slot `at`, boxed.
    SlotI32
    /// The uint32 in slot `at`, boxed.
    SlotU32
    /// The double in slot `at`, boxed with NaN canonicalized.
    SlotF64
    /// The bit in slot `at`, boxed as a boolean.
    SlotBit
    /// The `u32` cage index in slot `at`, boxed with the tag of kind `kind`.
    SlotIdx
    /// The tagged word in general register `reg` (from the exit stub's save area).
    Reg
    /// The int32 in general register `reg`, boxed.
    RegI32
    /// The uint32 in general register `reg`, boxed.
    RegU32
    /// The bit in general register `reg`, boxed.
    RegBit
    /// The cage index in general register `reg`, boxed with the tag of kind `kind`.
    RegIdx
    /// Leave the cell as it is: used only by in-place exits of an OSR or resume entry.
    Keep
    /// The low 64 bits of `xmm<reg>` as a double, boxed with NaN canonicalized.
    Xmm
    /// Rematerialize object `at` of the exit's object table.
    Remat
    /// Materialize the frame's `arguments` object from its argument recipes.
    Arguments
}

/// One exit recipe. Construct via the factory methods.
export struct Recipe {
    /// The tag.
    export tag: RecipeTag
    /// The register number of a `Reg*` or `Xmm` recipe; 0 otherwise.
    export reg: u8
    /// The tag kind a `SlotIdx` or `RegIdx` boxes with (Object, String, Symbol or BigInt); `Object` otherwise.
    export kind: TagKind
    /// The slot offset, constant index or object id; 0 otherwise.
    export at: i32
}

/// A recipe with no operand: `Undefined`, `True`, `False`, `Keep`, `Arguments`; none for any other tag.
export Recipe.Plain(tag: RecipeTag): ?Recipe {
    return match tag {
        .Undefined | .True | .False | .Keep | .Arguments { some(Recipe(tag: tag, reg: 0, kind: TagKind.Object, at: 0)) }
        _ { none }
    }
}

/// `Const` of constant-table entry `index`.
export Recipe.Constant(index: u32): Recipe {
    return Recipe(tag: RecipeTag.Const, reg: 0, kind: TagKind.Object, at: Trunc[i32](u64(index)))
}

/// `Remat` of object `id` of the exit's object table.
export Recipe.RematOf(id: u32): Recipe {
    return Recipe(tag: RecipeTag.Remat, reg: 0, kind: TagKind.Object, at: Trunc[i32](u64(id)))
}

// True for a reference kind a cage index can be boxed with (object, string, symbol, or BigInt).
MachIndexKind(kind: TagKind): bool {
    return match kind {
        .Object | .String | .Symbol | .BigInt { true }
        _ { false }
    }
}

/// The recipe that reads a value of representation `rep` from `loc` (slot, register, XMM, or constant
/// location gives `Const`), with `kind` the tag of an `Index32` value. None when the value has no recipe form there:
/// an `Addr`, `Word64`, `Vec` or `None` value, a double in a general register, an integer in an XMM register, a
/// cage index of a kind that is no reference, no location, or a place no exit reads (`IsWellFormed`: a pinned or
/// scratch register, or a reserved non-value frame slot).
export Recipe.FromLocation(loc: Location, rep: Rep, kind: TagKind): ?Recipe {
    if loc.kind == LocKind.Const {
        return some(Recipe(tag: RecipeTag.Const, reg: 0, kind: TagKind.Object, at: loc.at))
    }
    if rep == Rep.Index32 && !MachIndexKind(kind) {
        return none
    }
    tag := match loc.kind {
        .Slot { MachSlotTag(rep) }
        .Gpr { MachRegTag(rep) }
        .Xmm { if rep == Rep.Float64 { some(RecipeTag.Xmm) } else { none } }
        _ { none }
    }
    t := tag else { return none }
    k := if rep == Rep.Index32 { kind } else { TagKind.Object }
    r := Recipe(tag: t, reg: loc.reg, kind: k, at: loc.at)
    return if r.IsWellFormed() { some(r) } else { none }
}

/// True when the recipe has valid tag operands and nothing else: a `Reg*` names a register the exit stub
/// saves (not `rsp`, `rbp`, `r14`, `r15`, nor the scratch `r11`, which holds no value between instructions); an `Xmm`
/// names `xmm0` to `xmm14` (not the scratch `xmm15`); a `Slot*` names a slot that holds a value: the closure slot
/// `[rbp-24]` and below, or an incoming argument from `[rbp+16]` up (never the saved `rbp`, the return address, the
/// descriptor word or the Lumen frame offset); a `SlotIdx` or `RegIdx` boxes with a reference kind, every other tag
/// with `Object`; `Const` and `Remat` name a non-negative index; the rest have no operand.
export Recipe.IsWellFormed(self): bool {
    idx := self.tag == RecipeTag.SlotIdx || self.tag == RecipeTag.RegIdx
    if (idx && !MachIndexKind(self.kind)) || (!idx && self.kind != TagKind.Object) {
        return false
    }
    return match self.tag {
        .Undefined | .True | .False | .Keep | .Arguments { self.reg == 0 && self.at == 0 }
        .Const | .Remat { self.reg == 0 && self.at >= 0 }
        .Slot | .SlotI32 | .SlotU32 | .SlotF64 | .SlotBit | .SlotIdx { self.reg == 0 && (self.at <= SlotClosure || self.at >= 2) }
        .Reg | .RegI32 | .RegU32 | .RegBit | .RegIdx { self.at == 0 && MachExitGpr(self.reg) }
        .Xmm { self.at == 0 && self.reg < XmmScratch }
    }
}

// True for a general register number the exit stub saves and an allocation may leave a value in: 0 to 15 less the
// pinned registers and the scratch `r11`.
MachExitGpr(reg: u8): bool {
    if reg > 15 {
        return false
    }
    g := Cast[Gpr](reg)
    return !PinnedRegs().HasGpr(g) && g != Gpr.R11
}

// The slot recipe of a representation.
MachSlotTag(rep: Rep): ?RecipeTag {
    return match rep {
        .Tagged { some(RecipeTag.Slot) }
        .Int32 { some(RecipeTag.SlotI32) }
        .Uint32 { some(RecipeTag.SlotU32) }
        .Float64 { some(RecipeTag.SlotF64) }
        .Bit { some(RecipeTag.SlotBit) }
        .Index32 { some(RecipeTag.SlotIdx) }
        _ { none }
    }
}

// The general-register recipe of a representation (doubles cannot live in general registers).
MachRegTag(rep: Rep): ?RecipeTag {
    return match rep {
        .Tagged { some(RecipeTag.Reg) }
        .Int32 { some(RecipeTag.RegI32) }
        .Uint32 { some(RecipeTag.RegU32) }
        .Bit { some(RecipeTag.RegBit) }
        .Index32 { some(RecipeTag.RegIdx) }
        _ { none }
    }
}

/// True when the recipe reads machine state (a slot, a register), so the exit's location must hold the value.
export Recipe.ReadsLocation(self): bool {
    return match self.tag {
        .Slot | .SlotI32 | .SlotU32 | .SlotF64 | .SlotBit | .SlotIdx | .Reg | .RegI32 | .RegU32 | .RegBit | .RegIdx | .Xmm { true }
        _ { false }
    }
}

/// The location a recipe reads (`ReadsLocation`), or none.
export Recipe.Location(self): Location {
    return match self.tag {
        .Slot | .SlotI32 | .SlotU32 | .SlotF64 | .SlotBit | .SlotIdx { Location.InSlot(self.at) }
        .Reg | .RegI32 | .RegU32 | .RegBit | .RegIdx { Location.InGpr(Cast[Gpr](self.reg & 15)) }
        .Xmm { Location.InXmm(self.reg) }
        _ { Location.None() }
    }
}

/// One scalar-replaced object in an exit's object table: its shape id and its fields' recipes, a run of the
/// allocation result's recipe list (`MachAlloc.RematFields`); a field recipe may be `Remat` of another object.
export struct RematObj {
    /// The shape id the shim allocates the object with.
    export shape: u32
    /// The first field recipe's index in the allocation result's recipe list.
    export fields_at: u32
    /// The field count.
    export nfields: u32
}
