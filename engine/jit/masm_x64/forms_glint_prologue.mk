// Why: Provides memory bit-reset, direction-flag clear, and repeated string-store primitives for Glint prologues.
// What: `Enc.BtrM64`, `Enc.Cld`, and `Enc.RepStosq`.
// How: Validates `bit < 64` for `BtrM64` and checks `rcx`/`rdi` write permissions before emitting `rep stosq`.

/// Clears a bit in a 64-bit memory word and sets CF to its old value (0F BA /6 ib).
export Enc.BtrM64(mut self, m: Mem, bit: u8) {
    if bit >= 64 {
        self.Refuse(Fault.BadForm)
        return
    }
    self.RM(Width.W64, 0x0FBA, 6, &m, false, i64(bit), 1)
}

/// Clears the direction flag so string instructions advance their addresses (FC).
export Enc.Cld(mut self) {
    self.Raw(b"\xFC")
}

/// Stores rax in rcx consecutive qwords starting at rdi (F3 48 AB).
/// The caller supplies DF clear, as required at ABI boundaries. Clobbers rcx and rdi.
export Enc.RepStosq(mut self) {
    if self.Writes(Gpr.Rcx) && self.Writes(Gpr.Rdi) {
        self.Raw(b"\xF3\x48\xAB")
    }
}
