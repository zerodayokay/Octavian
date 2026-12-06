// Why: Provides immediate bit-reset (`btr r, imm8`) used by call-sequence frame unwinding.
// What: `Enc.BtrRI`.
// How: Emits `0F BA /6 ib` at `W16`, `W32`, or `W64` after checking destination writability.

/// `btr r, n` at width W16, W32 or W64 (0F BA /6 ib): clears bit n of r (the processor masks n to the width), the
/// old bit to the carry flag.
export Enc.BtrRI(mut self, w: Width, r: Gpr, n: u8) {
    if self.Wide(w) && self.Writes(r) {
        self.RR(w, 0x0FBA, 6, u8(r), false, i64(n), 1)
    }
}
