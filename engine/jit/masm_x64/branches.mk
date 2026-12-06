// Why: Provides relative `jmp`, `jcc`, and `call` emission methods in one-pass, proven-short, and relaxable forms.
// What: `Enc.Jmp`, `Enc.Jcc`, `Enc.JmpShort`, `Enc.JccShort`, `Enc.JmpRelax`, `Enc.JccRelax`, and `Asm.CallL`.
// How: Defers displacement patching to `Finish` by recording `Fixup` and relaxable `Item` entries measured from instruction end so code movement never leaves stale offsets.

const ShortLen: int = 2
const JmpLongLen: int = 5
const JccLongLen: int = 6

// The opcodes: `EB rel8`, `E9 rel32`, `70+cc rel8`, `0F 80+cc rel32`, `E8 rel32`.
const OpJmp8: u8 = 0xEB
const OpJmp32: u8 = 0xE9
const OpJcc8: u8 = 0x70
const OpJcc32: u8 = 0x80
const OpCall32: u8 = 0xE8

/// `jmp l`: rel8 when l is bound and in reach now, else rel32 (Glint's one-pass form).
export Enc.Jmp(mut self, l: Label) {
    if !self.IsCode(l) {
        return
    }
    if self.ShortBack(l) {
        self.ShortItem(ItemKind.Jmp, OpJmp8, 0, l)
    } else {
        self.Rel32(l, OpJmp32, false)
    }
}

/// `j<cc> l`: rel8 when l is bound and in reach now, else rel32 (Glint's one-pass form).
export Enc.Jcc(mut self, cc: Cond, l: Label) {
    if !self.IsCode(l) {
        return
    }
    if self.ShortBack(l) {
        self.ShortItem(ItemKind.Jcc, OpJcc8 + u8(cc), u8(cc), l)
    } else {
        self.Rel32(l, OpJcc32 + u8(cc), true)
    }
}

/// `jmp l` in rel8, where the emitter proves the bound; `Finish` fails when it does not hold.
export Enc.JmpShort(mut self, l: Label) {
    self.Rel8(l, OpJmp8)
}

/// `j<cc> l` in rel8, where the emitter proves the bound; `Finish` fails when it does not hold.
export Enc.JccShort(mut self, cc: Cond, l: Label) {
    self.Rel8(l, OpJcc8 + u8(cc))
}

/// `jmp l`, relaxable: rel8 unless `Finish` finds the final displacement out of rel8 reach.
export Enc.JmpRelax(mut self, l: Label) {
    if self.IsCode(l) {
        self.ShortItem(ItemKind.Jmp, OpJmp8, 0, l)
    }
}

/// `j<cc> l`, relaxable: rel8 unless `Finish` finds the final displacement out of rel8 reach.
export Enc.JccRelax(mut self, cc: Cond, l: Label) {
    if self.IsCode(l) {
        self.ShortItem(ItemKind.Jcc, OpJcc8 + u8(cc), u8(cc), l)
    }
}

/// `call l`, rel32 to a code label of the same code object.
export Asm.CallL(mut self, l: Label) {
    if self.CallOk() && self.enc.IsCode(l) {
        self.enc.Rel32(l, OpCall32, false)
    }
}

// Enc.ShortBack is true when code label l, which the caller checked (Enc.IsCode), is bound and a short branch from
// here reaches it at the current offsets.
Enc.ShortBack(&self, l: Label): bool {
    off := self.sites.labels.Items()[Cast[int](l.id)].off
    return off != Unbound && Cast[int](off) - (self.len + ShortLen) >= -128
}

// Enc.ShortItem emits the short branch `op rel8` to code label l as a relaxable item; `Finish` writes its
// displacement and makes it long if it must.
Enc.ShortItem(mut self, kind: ItemKind, op: u8, cc: u8, l: Label) {
    at := self.len
    var ins := NewIns()
    ins.Byte(op)
    ins.Byte(0)
    self.Put(&ins)
    self.AddItem(Item(at: Trunc[i32](at), label: l.id, kind: kind, arg: cc, raw: Trunc[u8](ShortLen), long: false))
}

// Enc.Rel8 emits `op rel8` to code label l with a fixup of one byte.
Enc.Rel8(mut self, l: Label, op: u8) {
    if !self.IsCode(l) {
        return
    }
    var ins := NewIns()
    ins.Byte(op)
    ins.Byte(0)
    self.Put(&ins)
    self.AddFixup(l, 1, 0, 0)
}

// Enc.Rel32 emits `[0F] op rel32` to code label l, which the caller checked (Enc.IsCode), with a fixup of four bytes,
// which end the instruction; `escape` adds the 0F of a long jcc.
Enc.Rel32(mut self, l: Label, op: u8, escape: bool) {
    var ins := NewIns()
    if escape {
        ins.Byte(0x0F)
    }
    ins.Byte(op)
    ins.Le(0, 4)
    self.Put(&ins)
    self.AddFixup(l, 4, 0, 0)
}
