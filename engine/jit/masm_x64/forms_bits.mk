// Why: Provides x86-64 bit-count (`popcnt`, `tzcnt`, `lzcnt`) and BMI1/BMI2 (`andn`, `shlx`, `sarx`, `shrx`) forms.
// What: `BitCount`, `ShiftX`, `Enc.BitCountRR`, `Enc.BitCountRM`, `Enc.AndnRRR`, `Enc.AndnRRM`, `Enc.ShiftXRRR`, and `Enc.ShiftXRMR`.
// How: Asserts the corresponding CPU feature bit on the encoder before emitting (`lzcnt`/`tzcnt` otherwise decode as `bsr`/`bsf`) and checks destination write permissions.

import oct_platform.cpu

/// A bit count; the tag is the opcode's low byte (F3 0F xx /r).
export enum BitCount: u8 {
    /// The number of set bits (POPCNT).
    Popcnt = 0xB8
    /// The number of trailing zero bits, the width for zero (BMI1).
    Tzcnt = 0xBC
    /// The number of leading zero bits, the width for zero (LZCNT).
    Lzcnt = 0xBD
}

// BitCount.Feature is the feature op needs.
BitCount.Feature(self): cpu.Feature {
    return match self {
        .Popcnt { cpu.Feature.Popcnt }
        .Tzcnt { cpu.Feature.Bmi1 }
        .Lzcnt { cpu.Feature.Lzcnt }
    }
}

// Enc.BitCountOk asserts op's feature, that w is 16, 32 or 64 bits and that dst may be written.
Enc.BitCountOk(mut self, op: BitCount, w: Width, dst: Gpr): bool {
    return self.Needs(op.Feature()) && self.Wide(w) && self.Writes(dst)
}

/// `op dst, src` at width w (W16, W32 or W64).
export Enc.BitCountRR(mut self, op: BitCount, w: Width, dst: Gpr, src: Gpr) {
    if self.BitCountOk(op, w, dst) {
        self.LegacyRegs(C(PpF3, Map0F, u8(op)), w, u8(dst), u8(src), 0, 0)
    }
}

/// `op dst, [m]` at width w.
export Enc.BitCountRM(mut self, op: BitCount, w: Width, dst: Gpr, m: Mem) {
    if self.BitCountOk(op, w, dst) {
        self.LegacyMem(C(PpF3, Map0F, u8(op)), w, u8(dst), &m, 0, 0)
    }
}

// The opcode of `andn` (VEX.LZ.0F38.W0/W1 F2 /r).
const AndnCode: Code = Code(pp: PpNone, map: Map0F38, op: 0xF2)

// Enc.BmiOk asserts feature f, that w is W32 or W64 and that dst may be written.
Enc.BmiOk(mut self, f: cpu.Feature, w: Width, dst: Gpr): bool {
    return self.Needs(f) && self.Dword(w) && self.Writes(dst)
}

/// `andn dst, a, b`: dst = !a & b at width w (W32 or W64; BMI1). a is VEX.vvvv.
export Enc.AndnRRR(mut self, w: Width, dst: Gpr, a: Gpr, b: Gpr) {
    if self.BmiOk(cpu.Feature.Bmi1, w, dst) {
        self.VexRegs(AndnCode, w == Width.W64, VecLen.L128, u8(dst), u8(a), u8(b), 0, 0)
    }
}

/// `andn dst, a, [m]`.
export Enc.AndnRRM(mut self, w: Width, dst: Gpr, a: Gpr, m: Mem) {
    if self.BmiOk(cpu.Feature.Bmi1, w, dst) {
        self.VexMem(AndnCode, w == Width.W64, VecLen.L128, u8(dst), u8(a), &m, 0, 0)
    }
}

/// A shift by a register count that leaves the flags alone (BMI2); the tag is its VEX.pp (66, F3, F2 0F38 F7 /r).
export enum ShiftX: u8 {
    Shlx = 1
    Sarx = 2
    Shrx = 3
}

/// `op dst, src, count`: dst = src shifted by count masked to the width (W32 or W64; BMI2). count is VEX.vvvv.
export Enc.ShiftXRRR(mut self, op: ShiftX, w: Width, dst: Gpr, src: Gpr, count: Gpr) {
    if self.BmiOk(cpu.Feature.Bmi2, w, dst) {
        self.VexRegs(C(u8(op), Map0F38, 0xF7), w == Width.W64, VecLen.L128, u8(dst), u8(count), u8(src), 0, 0)
    }
}

/// `op dst, [m], count`.
export Enc.ShiftXRMR(mut self, op: ShiftX, w: Width, dst: Gpr, m: Mem, count: Gpr) {
    if self.BmiOk(cpu.Feature.Bmi2, w, dst) {
        self.VexMem(C(u8(op), Map0F38, 0xF7), w == Width.W64, VecLen.L128, u8(dst), u8(count), &m, 0, 0)
    }
}
