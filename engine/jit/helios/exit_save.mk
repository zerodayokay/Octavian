// Why: Defines the register save-area layout shared between machine exit stubs and the runtime deoptimization shim.
// What: `ExitSaveGprCount`, `ExitSaveXmmCount`, `ExitSaveAreaBytes`, `ExitSavedGprs`, `ExitSaveGprWord`, `ExitSaveXmmWord`, and `ExitSaveWordOf`.
// How: Maps the 12 non-pinned GPRs (`rax`..`r13` excluding `rsp`/`rbp`/`r14`/`r15`) and low 64 bits of `xmm0`..`xmm15` into a 16-byte-aligned 224-byte frame (`28 x 8` bytes), excluding scratch `r11`/`xmm15` from valid recipes.

import helios_ir

/// The number of general registers the save area holds (every one but `rsp`, `rbp`, `r14`, `r15`).
export const ExitSaveGprCount: int = 12

/// The number of XMM registers the save area holds (`xmm0` to `xmm15`).
export const ExitSaveXmmCount: int = 16

/// The save area's size in bytes: one 8-byte word per saved register.
export const ExitSaveAreaBytes: int = (ExitSaveGprCount + ExitSaveXmmCount) * 8

/// The general registers in save-area order (word k holds `ExitSavedGprs[k]`): what the stub stores, in order.
export const ExitSavedGprs: [12]helios_ir.Gpr = [
    helios_ir.Gpr.Rax, helios_ir.Gpr.Rcx, helios_ir.Gpr.Rdx, helios_ir.Gpr.Rbx,
    helios_ir.Gpr.Rsi, helios_ir.Gpr.Rdi, helios_ir.Gpr.R8, helios_ir.Gpr.R9,
    helios_ir.Gpr.R10, helios_ir.Gpr.R11, helios_ir.Gpr.R12, helios_ir.Gpr.R13,
]

// No save word: a pinned register.
const ExitNoWord: u8 = 0xFF

// The save word of each general register by hardware number (rsp, rbp, r14 and r15 have none).
const ExitGprWord: [16]u8 = [0, 1, 2, 3, ExitNoWord, ExitNoWord, 4, 5, 6, 7, 8, 9, 10, 11, ExitNoWord, ExitNoWord]

/// The save-area word index of general register number `r` (its hardware number, 0 to 15), or none for a pinned
/// register or a number past 15. O(1).
export ExitSaveGprWord(r: u8): ?int {
    if r >= 16 || ExitGprWord[int(r)] == ExitNoWord {
        return none
    }
    return some(int(ExitGprWord[int(r)]))
}

/// The save-area word index of `xmm<x>`, or none for `x` past 15.
export ExitSaveXmmWord(x: u8): ?int {
    if x >= 16 {
        return none
    }
    return some(ExitSaveGprCount + int(x))
}

/// The save-area word a recipe reads (`Reg`, `RegI32`, `RegU32`, `RegBit`, `RegIdx` from a general register's word,
/// `Xmm` from an XMM register's), or none for any other recipe or a register the area does not hold. The shim reads
/// `area[word]` and boxes it by the recipe's tag.
export ExitSaveWordOf(r: helios_ir.Recipe): ?int {
    if !r.IsWellFormed() {
        return none
    }
    return match r.tag {
        .Reg | .RegI32 | .RegU32 | .RegBit | .RegIdx { ExitSaveGprWord(r.reg) }
        .Xmm { ExitSaveXmmWord(r.reg) }
        _ { none }
    }
}
