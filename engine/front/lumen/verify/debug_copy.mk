// Why: quickened and debugger-patched bytecode copies must remain structurally identical to their
// verified base code outside permitted opcode bytes.
//
// What: BreakSite, VerifyCodeCopy, VerifyDebugCopy, and VerifyQuickenedCopy.
//
// How: walks base and copy bytecode in lockstep, validating that differences occur strictly after any
// width prefix and match either quickened opcodes or sorted 1-to-1 BreakSite entries.

import lumen
import spectrum.ops

/// One `Break` side-table site passed to LV16 verification (mirrors `runtime.DebugSideEntry`).
export struct BreakSite {
    /// Start byte offset of the instruction (prefix byte if Wide/ExtraWide, else opcode byte).
    export pc: u32
    /// Byte offset of the opcode byte itself (`pc + 1` after a width prefix, else `pc`).
    export opcode_off: u32
    /// Original opcode byte replaced by `Op.Break` (base opcode or quickened opcode).
    export orig_opcode: u8
}

/// LV16: verifies `copy_code` against verified `base` code bytes with optional `Break` side-table
/// entries `breaks` and `allow_quicken` flag. Rejects with `Rule.DebugCopy` on any length mismatch,
/// prefix/operand mutation, invalid opcode substitution, or missing/stray/duplicate `BreakSite`.
export VerifyCodeCopy(
    v: mut Verifier,
    base: &lumen.CodeRecord,
    copy_code: []u8,
    breaks: []BreakSite,
    allow_quicken: bool,
): VerifyError!void {
    base_code := base.code.Items()
    n := base_code.Len()
    if copy_code.Len() != n || n == 0 {
        try v.Reject(Rule.DebugCopy, 0)
        return
    }
    // Check `breaks` for duplicates or out-of-range offsets up front.
    for i in 0..breaks.Len() {
        b := breaks[i]
        if int(b.pc) >= n || int(b.opcode_off) >= n || b.opcode_off < b.pc || b.opcode_off - b.pc > 1 {
            try v.Reject(Rule.DebugCopy, b.pc)
            return
        }
        for j in (i + 1)..breaks.Len() {
            if breaks[j].pc == b.pc {
                try v.Reject(Rule.DebugCopy, b.pc)
                return
            }
        }
    }

    break_op := ops.OpCode(ops.Op.Break)
    var matched_breaks := 0
    var pc := 0
    for pc < n {
        ins := lumen.DecodeInstruction(base_code, Trunc[u32](pc)) else {
            try v.Reject(Rule.DebugCopy, Trunc[u32](pc))
            return
        }
        if ins.op == ops.Op.Break {
            // Base bytecode itself must never contain Break (LV2 / LV16).
            try v.Reject(Rule.DebugCopy, ins.pc)
            return
        }
        has_prefix := base_code[pc] == lumen.PrefixWide || base_code[pc] == lumen.PrefixExtraWide
        op_off := if has_prefix { pc + 1 } else { pc }
        next := pc + int(ins.len)
        if next > n || op_off >= next {
            try v.Reject(Rule.DebugCopy, ins.pc)
            return
        }
        // Prefix byte (if present) must match verbatim.
        if has_prefix && copy_code[pc] != base_code[pc] {
            try v.Reject(Rule.DebugCopy, ins.pc)
            return
        }
        // Every operand byte after the opcode byte must match verbatim.
        for k in (op_off + 1)..next {
            if copy_code[k] != base_code[k] {
                try v.Reject(Rule.DebugCopy, ins.pc)
                return
            }
        }
        base_b := base_code[op_off]
        copy_b := copy_code[op_off]
        site := FindBreakSite(breaks, ins.pc)
        if copy_b == break_op {
            s := site else {
                try v.Reject(Rule.DebugCopy, ins.pc)
                return
            }
            if int(s.opcode_off) != op_off {
                try v.Reject(Rule.DebugCopy, ins.pc)
                return
            }
            orig_ok := s.orig_opcode == base_b || (allow_quicken && IsQuickenedOp(s.orig_opcode))
            if !orig_ok {
                try v.Reject(Rule.DebugCopy, ins.pc)
                return
            }
            matched_breaks += 1
        } else {
            if site.IsSome() {
                // Side table claims a Break here, but copy_code does not hold Op.Break.
                try v.Reject(Rule.DebugCopy, ins.pc)
                return
            }
            if copy_b != base_b {
                if !(allow_quicken && IsQuickenedOp(copy_b)) {
                    try v.Reject(Rule.DebugCopy, ins.pc)
                    return
                }
            }
        }
        pc = next
    }
    if matched_breaks != breaks.Len() {
        // One or more BreakSites did not land on a base instruction start.
        try v.Reject(Rule.DebugCopy, 0)
    }
}

/// Convenience wrapper for LV16 debug copies (allowing `Break` over base or quickened opcodes).
export VerifyDebugCopy(v: mut Verifier, base: &lumen.CodeRecord, copy_code: []u8, breaks: []BreakSite): VerifyError!void {
    try VerifyCodeCopy(v, base, copy_code, breaks, true)
}

/// Convenience wrapper for LV16 quickened copies (no `Break` sites permitted).
export VerifyQuickenedCopy(v: mut Verifier, base: &lumen.CodeRecord, copy_code: []u8): VerifyError!void {
    empty: [0]BreakSite = []
    try VerifyCodeCopy(v, base, copy_code, empty[..], true)
}

// Finds the BreakSite at instruction start `pc`, if any.
FindBreakSite(breaks: []BreakSite, pc: u32): ?BreakSite {
    for b in breaks {
        if b.pc == pc {
            return some(b)
        }
    }
    return none
}

// Whether `b` lies in Lumen's quickened opcode range (0xC0..0xFD).
IsQuickenedOp(b: u8): bool {
    return b >= lumen.QuickenOpcodeMin && b <= lumen.QuickenOpcodeMax
}
