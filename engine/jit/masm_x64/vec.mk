// Why: Implements XMM operand definitions, CPU feature-set assertions, and legacy-SSE vs VEX prefix encoders.
// What: `Xmm`, `VecLen`, `Enc.NewFor`, `Asm.NewFor`, and `Enc.Features` plus internal `Legacy*`/`Vex*` helpers.
// How: Selects 2-byte `C5` vs 3-byte `C4` VEX encodings automatically when map `0F`, `W=0`, and `X=B=1` hold, and records sticky `Fault.NoFeature` if an instruction exceeds the configured `cpu.FeatureSet`.

import oct_platform.cpu

/// An XMM register, or the YMM register of the same number in a 256-bit form; the tag is its hardware number.
export enum Xmm: u8 {
    X0
    X1
    X2
    X3
    X4
    X5
    X6
    X7
    X8
    X9
    X10
    X11
    X12
    X13
    X14
    X15
}

/// A VEX form's vector length, VEX.L: 128 bits (XMM) or 256 bits (YMM). Only VEX.256 forms dirty the upper halves
/// of the YMM registers; a VEX.128 form zeroes them (Intel SDM vol. 1 14.1.2).
export enum VecLen: u8 {
    L128
    L256
}

// The mandatory prefix of a form, numbered as VEX.pp numbers it (Intel SDM vol. 2 2.3.5.5).
const PpNone: u8 = 0
const Pp66: u8 = 1
const PpF3: u8 = 2
const PpF2: u8 = 3

// The legacy byte of each VEX.pp value.
const PpBytes: [4]u8 = [0, 0x66, 0xF3, 0xF2]

// The opcode map, numbered as VEX.mmmmm numbers it: 0F, 0F 38 and 0F 3A.
const Map0F: u8 = 1
const Map0F38: u8 = 2
const Map0F3A: u8 = 3

// The VEX prefixes' first bytes.
const Vex2: u8 = 0xC5
const Vex3: u8 = 0xC4

// VEX.vvvv of a form that names no register there (1111b once inverted).
const NoVvvv: u8 = 0

// One form's opcode: its mandatory prefix, map and opcode byte.
struct Code {
    pp: u8
    map: u8
    op: u8
}

// C builds a Code.
C(pp: u8, map: u8, op: u8): Code {
    return Code(pp: pp, map: map, op: op)
}

// Ins.Legacy appends a legacy SSE form's prefixes and opcode: 0x66 for a 16-bit integer operand (popcnt ax), the
// mandatory prefix, then REX (the mandatory prefix must precede REX, Intel SDM vol. 2 2.2.1), the escape and the
// opcode. REX.W for W64; REX.R, REX.X and REX.B for the high halves of reg, index and base.
Ins.Legacy(mut self, c: Code, w: Width, reg: u8, index: u8, base: u8) {
    if w == Width.W16 {
        self.Byte(OpSize16)
    }
    if c.pp != PpNone {
        self.Byte(PpBytes[Cast[int](c.pp)])
    }
    self.Prefix(if w == Width.W64 { Width.W64 } else { Width.W32 }, reg, index, base, false)
    self.Byte(0x0F)
    if c.map == Map0F38 {
        self.Byte(0x38)
    } else if c.map == Map0F3A {
        self.Byte(0x3A)
    }
    self.Byte(c.op)
}

// Ins.Vex appends a VEX prefix and the opcode (Intel SDM vol. 2 2.3.5): the two-byte C5 form when the map is 0F,
// VEX.W is 0 and neither REX.X nor REX.B is needed, which is the only case it can say; else the three-byte C4 form.
// R, X, B and vvvv are stored inverted. `w` is VEX.W; WIG and LIG forms pass 0, which keeps the two-byte form open.
Ins.Vex(mut self, c: Code, w: bool, l: VecLen, reg: u8, vvvv: u8, index: u8, base: u8) {
    r := ((reg >> 3) & 1) ^ 1
    x := ((index >> 3) & 1) ^ 1
    b := ((base >> 3) & 1) ^ 1
    tail := (((~vvvv) & 15) << 3) | (u8(l) << 2) | c.pp
    if c.map == Map0F && !w && x == 1 && b == 1 {
        self.Byte(Vex2)
        self.Byte((r << 7) | tail)
    } else {
        self.Byte(Vex3)
        self.Byte((r << 7) | (x << 6) | (b << 5) | c.map)
        self.Byte((if w { u8(0x80) } else { 0 }) | tail)
    }
    self.Byte(c.op)
}

// Enc.LegacyRegs emits a legacy form with a register-direct ModRM(reg, rm) and `imm_len` (0 or 1) bytes of imm.
Enc.LegacyRegs(mut self, c: Code, w: Width, reg: u8, rm: u8, imm: u8, imm_len: int) {
    var ins := NewIns()
    ins.Legacy(c, w, reg, 0, rm)
    ins.ModRR(reg, rm)
    ins.Le(i64(imm), imm_len)
    self.Put(&ins)
}

// Enc.LegacyMem emits a legacy form with a memory ModRM(reg, m) and `imm_len` bytes of imm.
Enc.LegacyMem(mut self, c: Code, w: Width, reg: u8, m: &Mem, imm: u8, imm_len: int) {
    n := self.MemOf(m)
    if !n.ok {
        return
    }
    var ins := NewIns()
    ins.Legacy(c, w, reg, n.index, n.base)
    self.PutMem(mut ins, reg, m, &n, i64(imm), imm_len)
}

// Enc.VexRegs emits a VEX form with a register-direct ModRM(reg, rm), VEX.vvvv and `imm_len` bytes of imm.
Enc.VexRegs(mut self, c: Code, w: bool, l: VecLen, reg: u8, vvvv: u8, rm: u8, imm: u8, imm_len: int) {
    var ins := NewIns()
    ins.Vex(c, w, l, reg, vvvv, 0, rm)
    ins.ModRR(reg, rm)
    ins.Le(i64(imm), imm_len)
    self.Put(&ins)
}

// Enc.VexMem emits a VEX form with a memory ModRM(reg, m), VEX.vvvv and `imm_len` bytes of imm.
Enc.VexMem(mut self, c: Code, w: bool, l: VecLen, reg: u8, vvvv: u8, m: &Mem, imm: u8, imm_len: int) {
    n := self.MemOf(m)
    if !n.ok {
        return
    }
    var ins := NewIns()
    ins.Vex(c, w, l, reg, vvvv, n.index, n.base)
    self.PutMem(mut ins, reg, m, &n, i64(imm), imm_len)
}

/// An encoder for general code that assumes feature set `set`: the code object's set, which a
/// compile takes from its cluster's record (`octavian.Cluster.Features`). `Enc.New` assumes the SSE2 baseline.
export Enc.NewFor(a: &Arena, set: cpu.FeatureSet): Enc {
    var e := Enc.New(a)
    e.features = set
    return e
}

/// `Enc.NewFor` with the call forms.
export Asm.NewFor(a: &Arena, set: cpu.FeatureSet): Asm {
    return Asm(enc: Enc.NewFor(a, set))
}

/// The feature set this encoder's code assumes, which the code object records. O(1).
export Enc.Features(&self): cpu.FeatureSet {
    return self.features
}

// Enc.Needs asserts feature f against the code object's set: false, with `NoFeature` recorded, when the set
// lacks it, so the form is refused and never emitted.
Enc.Needs(mut self, f: cpu.Feature): bool {
    if !self.features.Has(f) {
        self.Fail(Fault.NoFeature)
        return false
    }
    return true
}

// Enc.NeedsVex asserts what a VEX form of length l needs: AVX, and AVX2 for a 256-bit integer form.
Enc.NeedsVex(mut self, l: VecLen, integer: bool): bool {
    return self.Needs(if l == VecLen.L256 && integer { cpu.Feature.Avx2 } else { cpu.Feature.Avx })
}

// X is the hardware number of x.
X(x: Xmm): u8 {
    return u8(x)
}
