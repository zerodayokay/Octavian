// Why: Provides indirect jumps, `ret`, traps (`int3`, `ud2`), fences (`mfence`, `lfence`), `pause`, `endbr64`, and multi-byte `nop` padding.
// What: `Enc.JmpR`, `Enc.JmpM`, `Enc.Ret`, `Enc.Int3`, `Enc.Ud2`, `Enc.Pause`, `Enc.Mfence`, `Enc.Lfence`, `Enc.Endbr64`, and `Enc.Nop`.
// How: Pads arbitrary non-negative byte counts using Intel's recommended 1-to-9-byte `nop` sequences.

const NopSeqs: [9][9]u8 = [
    [0x90, 0, 0, 0, 0, 0, 0, 0, 0],
    [0x66, 0x90, 0, 0, 0, 0, 0, 0, 0],
    [0x0F, 0x1F, 0x00, 0, 0, 0, 0, 0, 0],
    [0x0F, 0x1F, 0x40, 0x00, 0, 0, 0, 0, 0],
    [0x0F, 0x1F, 0x44, 0x00, 0x00, 0, 0, 0, 0],
    [0x66, 0x0F, 0x1F, 0x44, 0x00, 0x00, 0, 0, 0],
    [0x0F, 0x1F, 0x80, 0x00, 0x00, 0x00, 0x00, 0, 0],
    [0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0],
    [0x66, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00],
]

// The longest nop in NopSeqs.
const MaxNop: int = 9

/// `jmp r`, indirect (FF /4).
export Enc.JmpR(mut self, r: Gpr) {
    self.RR(Width.W32, 0xFF, 4, u8(r), false, 0, 0)
}

/// `jmp qword [m]`, indirect (FF /4).
export Enc.JmpM(mut self, m: Mem) {
    self.RM(Width.W32, 0xFF, 4, &m, false, 0, 0)
}

/// `ret` (C3).
export Enc.Ret(mut self) {
    self.Raw(b"\xC3")
}

/// `int3` (CC).
export Enc.Int3(mut self) {
    self.Raw(b"\xCC")
}

/// `ud2` (0F 0B).
export Enc.Ud2(mut self) {
    self.Raw(b"\x0F\x0B")
}

/// `pause` (F3 90).
export Enc.Pause(mut self) {
    self.Raw(b"\xF3\x90")
}

/// `mfence` (0F AE F0).
export Enc.Mfence(mut self) {
    self.Raw(b"\x0F\xAE\xF0")
}

/// `lfence` (0F AE E8).
export Enc.Lfence(mut self) {
    self.Raw(b"\x0F\xAE\xE8")
}

/// `endbr64` (F3 0F 1E FA).
export Enc.Endbr64(mut self) {
    self.Raw(b"\xF3\x0F\x1E\xFA")
}

/// Pads n bytes with the fewest nops (9-byte nops, then one of the rest's length); n < 0 is `BadForm`.
/// O(n / 9) forms, and none once a failure is recorded.
export Enc.Nop(mut self, n: int) {
    if n < 0 {
        self.Fail(Fault.BadForm)
        return
    }
    var left := n
    for left > 0 && self.fault == Fault.None {
        k := if left > MaxNop { MaxNop } else { left }
        self.Raw(NopSeqs[k - 1][0..k])
        left -= k
    }
}
