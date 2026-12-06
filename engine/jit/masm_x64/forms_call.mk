// Why: Defines the `Asm` wrapper exposing general-code `call` instructions excluded from IC stub mode.
// What: `Asm` (`New`, `CallR`, `CallM`).
// How: Wraps `Enc` and refuses calls if backed by a stub-mode encoder so stub templates can never emit `call` instructions.

/// The encoder for general code: every form of `Enc` through `enc`, and the call forms.
export view struct Asm {
    /// The encoder every non-call form goes through.
    export enc: Enc
}

/// An encoder for general code, empty. O(1); allocates nothing until the first form.
export Asm.New(a: &Arena): Asm {
    return Asm(enc: Enc.New(a))
}

// Asm.CallOk refuses a call on an `Asm` built around a stub-mode `Enc`.
Asm.CallOk(mut self): bool {
    if self.enc.IsStub() {
        self.enc.Fail(Fault.BadForm)
        return false
    }
    return true
}

/// `call r`, indirect (FF /2).
export Asm.CallR(mut self, r: Gpr) {
    if self.CallOk() {
        self.enc.RR(Width.W32, 0xFF, 2, u8(r), false, 0, 0)
    }
}

/// `call qword [m]`, indirect (FF /2).
export Asm.CallM(mut self, m: Mem) {
    if self.CallOk() {
        self.enc.RM(Width.W32, 0xFF, 2, &m, false, 0, 0)
    }
}
