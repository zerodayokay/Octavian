// Why: Defines relocation record kinds and fixed-width patchable instruction forms (`ShimSlot`, `SharedStub`, `CodeRel32`, `Abs64*`, `Imm32*`).
// What: `RelocKind`, `Reloc`, `RelocKind.IsRel32`, `RelocKind.IsImm32`, `RelocKind.Width`, `Enc.JmpStub`, `Asm.CallStub`, `Asm.CallShim`, `Asm.CallCode`, `Enc.PushImm32`, `Enc.MovImm32`, `Enc.AluRImm32`, `Enc.AluMImm32`, `Enc.MovMImm32`, and `Enc.AluMSite`.
// How: Emits fixed-width 4-byte fields (`disp32`/`rel32`/`imm32`) that `Finish` adjusts for relaxation growth and `Relocate` fills prior to publication.

import layout

/// The kinds of patchable relocation site.
export enum RelocKind: u8 {
    /// `call [rip + disp32]` through slot `arg` of the region's shim table; the disp32 is filled at install.
    ShimSlot
    /// `call` or `jmp rel32` to the cluster's copy, in the region, of shared stub `arg`; filled at install.
    SharedStub
    /// An 8-byte pool entry holding the address of table `arg` of the code's own code record; filled at install.
    Abs64Record
    /// An 8-byte pool entry holding the address of cluster-wide trusted-space table `arg`; filled at install.
    Abs64Cluster
    /// `call rel32` to entry `aux` of code object `arg`; filled at install after the reach check.
    CodeRel32
    /// An imm32 or disp32 field holding a shape id; filled at compile with `arg`, recorded for saved code.
    Imm32Shape
    /// The same, holding an atom index.
    Imm32Atom
    /// The same, holding a public cage index.
    Imm32PublicRef
    /// The same, holding a function entry's code-table index.
    Imm32Function
    /// The same, holding a code-object entry's code-table index (the descriptor word, the dependency test); its
    /// record's `arg` is the index alone, bits 27..0, and the field's bits 31..28 (a descriptor's kind) stay.
    Imm32CodeObject
}

/// One patchable site: its kind, the offset of its field in the code object, and its argument (a
/// shim, stub or table id, a code-object index, or an Imm32 site's value as compiled); `aux` is a `CodeRel32`'s
/// entry and 0 otherwise. A rel32 or disp32 field ends its instruction, so its displacement is measured from
/// `at + 4`.
export struct Reloc {
    /// The kind of site.
    export kind: RelocKind
    /// The offset of the field in the code object, final after `Finish`.
    export at: u32
    /// The site's argument.
    export arg: u32
    /// A `CodeRel32`'s entry; 0 for the other kinds.
    export aux: u32
}

/// True for the kinds whose field is a rel32 displacement to an address: `ShimSlot`, `SharedStub`, `CodeRel32`.
export RelocKind.IsRel32(self): bool {
    return self == RelocKind.ShimSlot || self == RelocKind.SharedStub || self == RelocKind.CodeRel32
}

/// True for the Imm32 kinds, filled at compile.
export RelocKind.IsImm32(self): bool {
    return u8(self) >= u8(RelocKind.Imm32Shape)
}

/// The width of the kind's field in bytes: 8 for the Abs64 kinds, 4 for the others.
export RelocKind.Width(self): int {
    return if self == RelocKind.Abs64Record || self == RelocKind.Abs64Cluster { 8 } else { 4 }
}

// Enc.AddReloc records a site of kind k whose field starts `back` bytes before the end of the form just emitted,
// unless a failure is recorded (the form then emitted nothing). An `Imm32CodeObject` record keeps the index alone
// (bits 27..0), the value `Relocate` takes for it, so a fresh install passes every record's `arg` as it is.
Enc.AddReloc(mut self, k: RelocKind, back: int, arg: u32, aux: u32) {
    if self.fault != Fault.None {
        return
    }
    v := if k == RelocKind.Imm32CodeObject { arg & layout.DescriptorIndexMask } else { arg }
    r := Reloc(kind: k, at: Trunc[u32](self.len - back), arg: v, aux: aux)
    self.sites.relocs.Push(r) else {
        self.fault = Fault.OutOfMemory
        return
    }
    self.sites.reloc_items.Push(Trunc[i32](self.sites.items.Len())) else {
        self.fault = Fault.OutOfMemory
    }
}

// Enc.SiteRel32 emits `op rel32` (or `FF 15 disp32` when op is 0xFF) with a zero field and records a site of kind k.
Enc.SiteRel32(mut self, k: RelocKind, op: u8, arg: u32, aux: u32) {
    var ins := NewIns()
    ins.Byte(op)
    if op == 0xFF {
        // ModRM mod 00, reg 2 (call), rm 101: [rip + disp32].
        ins.Byte(ModNoDisp | (2 << 3) | RmRip)
    }
    ins.Le(0, 4)
    self.Put(&ins)
    self.AddReloc(k, 4, arg, aux)
}

/// `jmp rel32` to the cluster's copy of shared stub id (e.g., a template's jump to `IcMiss`), filled at
/// install. Stub mode has it: a `jmp` leaves no return address behind.
export Enc.JmpStub(mut self, id: u32) {
    self.SiteRel32(RelocKind.SharedStub, OpJmp32, id, 0)
}

/// `call rel32` to the cluster's copy of shared stub id, filled at install.
export Asm.CallStub(mut self, id: u32) {
    if self.CallOk() {
        self.enc.SiteRel32(RelocKind.SharedStub, OpCall32, id, 0)
    }
}

/// `call [rip + disp32]` through slot id of the region's shim table, filled at install.
export Asm.CallShim(mut self, id: u32) {
    if self.CallOk() {
        self.enc.SiteRel32(RelocKind.ShimSlot, 0xFF, id, 0)
    }
}

/// `call rel32` to entry `entry` of code object `index`, filled at install once the
/// reach check passes; out of reach, the caller takes the code-table path instead.
export Asm.CallCode(mut self, index: u32, entry: u32) {
    if self.CallOk() {
        self.enc.SiteRel32(RelocKind.CodeRel32, OpCall32, index, entry)
    }
}

// Enc.Imm32Ok refuses a kind that is not an Imm32 kind, or a width whose immediate is not 4 bytes (W8, W16).
Enc.Imm32Ok(mut self, k: RelocKind, w: Width): bool {
    if !k.IsImm32() || u8(w) < u8(Width.W32) {
        self.Fail(Fault.BadForm)
        return false
    }
    return true
}

/// `push imm32` (68 id), always 5 bytes, its immediate an Imm32 site of kind k: e.g. the frame descriptor
/// (`Imm32CodeObject`), which `PushI` would shorten for a small value.
export Enc.PushImm32(mut self, k: RelocKind, v: i32) {
    if !self.Imm32Ok(k, Width.W32) {
        return
    }
    var ins := NewIns()
    ins.Byte(0x68)
    ins.Le(i64(v), 4)
    self.Put(&ins)
    self.AddReloc(k, 4, Trunc[u32](v), 0)
}

/// `mov dst32, imm32` (B8+r id), zero-extending, its immediate an Imm32 site of kind k (a function index, an atom).
export Enc.MovImm32(mut self, k: RelocKind, dst: Gpr, v: u32) {
    if !self.Imm32Ok(k, Width.W32) || !self.Writes(dst) {
        return
    }
    self.OpReg(Width.W32, 0xB8, dst, false, i64(v), 4)
    self.AddReloc(k, 4, v, 0)
}

/// `op dst, imm32` at W32 or W64, never the imm8 form (the rax short form row+5, else `81 /op id`), its immediate an
/// Imm32 site of kind k (`cmp eax, shape`).
export Enc.AluRImm32(mut self, k: RelocKind, op: AluOp, w: Width, dst: Gpr, v: i32) {
    if !self.Imm32Ok(k, w) || (op != AluOp.Cmp && !self.Writes(dst)) {
        return
    }
    if dst == Gpr.Rax {
        var ins := NewIns()
        ins.Prefix(w, 0, 0, 0, false)
        ins.Opcode(AluRow(op) + 5)
        ins.Le(i64(v), 4)
        self.Put(&ins)
    } else {
        self.RR(w, 0x81, u8(op), u8(dst), false, i64(v), 4)
    }
    self.AddReloc(k, 4, Trunc[u32](v), 0)
}

/// `op [m], imm32` at W32 or W64, never the imm8 form (`81 /op id`), its immediate an Imm32 site of kind k (`cmp
/// dword [obj + shape], id` in an IC guard). The immediate ends the instruction, after any RIP-relative disp32.
export Enc.AluMImm32(mut self, k: RelocKind, op: AluOp, w: Width, m: Mem, v: i32) {
    if !self.Imm32Ok(k, w) {
        return
    }
    self.RM(w, 0x81, u8(op), &m, false, i64(v), 4)
    self.AddReloc(k, 4, Trunc[u32](v), 0)
}

/// `mov [m], imm32` at W32 or W64 (`C7 /0 id`; W64 sign-extends), its immediate an Imm32 site of kind k (storing a
/// shape id).
export Enc.MovMImm32(mut self, k: RelocKind, w: Width, m: Mem, v: i32) {
    if !self.Imm32Ok(k, w) {
        return
    }
    self.RM(w, 0xC7, 0, &m, false, i64(v), 4)
    self.AddReloc(k, 4, Trunc[u32](v), 0)
}

/// `op [base + v], imm` at width w with v always a disp32 and that disp32 the Imm32 site of kind k: e.g. the
/// dependency test `cmp byte [rax + code_index], VALID`, with `code_index` an `Imm32CodeObject`. The site is not at
/// the instruction's end: the immediate follows it (the imm8 form when imm is -128..127 as the width sees it, as
/// `AluMI` picks). An immediate that does not fit w is `BadForm`.
export Enc.AluMSite(mut self, k: RelocKind, op: AluOp, w: Width, base: Gpr, v: i32, imm: i32) {
    if !k.IsImm32() || !FitsImm(w, imm) {
        self.Fail(Fault.BadForm)
        return
    }
    short := ShortImm(w, imm)
    imm_len := if short { 1 } else { ImmLen(w) }
    var ins := NewIns()
    ins.Prefix(w, 0, 0, u8(base), false)
    ins.Opcode(if short { 0x83 } else { Op8(w, 0x80) })
    low := u8(base) & 7
    // rm = low; rsp and r12 (low 100) name a SIB byte, with no index here.
    ins.Byte(ModDisp32 | (u8(op) << 3) | low)
    if low == RmSib {
        ins.Byte(SibNoIndex | low)
    }
    ins.Le(i64(v), 4)
    ins.Le(i64(imm), imm_len)
    self.Put(&ins)
    self.AddReloc(k, 4 + imm_len, Trunc[u32](v), 0)
}
