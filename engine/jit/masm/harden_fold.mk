// Why: Constant-folded JS scalars in compiled code must be blinded with a per-code-object entropy key so raw 4- or 8-byte attacker-controlled values never appear in executable bytes.
// What: `EmitBlindedHeliosFold` and `HasScriptConstant`.
// How: Validates that the key is non-zero and distinct from an admissible scalar value, emits two RIP-relative pool loads XORed into `rax`, and scans finalized relocated bytes for clear little-endian matches.

import oct_heap.word
import masm_x64

/// Emits a blinded script-derived scalar return value into rax. The XOR clobbers arithmetic flags.
/// The caller supplies the code object's exact derived key and records the script constant with its width.
/// A zero key, a key that would itself store the clear value, or an inadmissible return word records BadForm.
/// Before publication, scan the complete relocated object for each of its provenance-derived script constants.
export EmitBlindedHeliosFold(e: mut masm_x64.Enc, value: word.Value, key: u64) {
    if key == 0 || key == value || !(word.IsInt32(value) || word.IsValidBoxedDouble(value) || word.IsUndefinedOrNull(value) || word.IsBoolean(value)) {
        e.Refuse(Fault.BadForm)
        return
    }
    masked := e.Const64(value ^ key)
    mask := e.Const64(key)
    e.MovRM(Width.W64, Gpr.Rax, Mem.Rip(masked))
    e.AluRM(AluOp.Xor, Width.W64, Gpr.Rax, Mem.Rip(mask))
}

/// Searches the supplied bytes for an exact little-endian match at every offset. W32 uses the low 32 bits.
/// An unsupported width reports a match. The caller supplies all finalized bytes after relocation,
/// including padding and pools, and checks every script-derived constant at its recorded width.
export HasScriptConstant(bytes: []u8, bits: u64, width: Width): bool {
    n := match width {
        .W32 { 4 }
        .W64 { 8 }
        _ { return true }
    }
    if bytes.Len() < n {
        return false
    }
    var pattern: [8]u8 = [0; 8]
    for i in 0..n {
        pattern[i] = Trunc[u8](bits >> Trunc[u64](i * 8))
    }
    for at in 0..(bytes.Len() - n + 1) {
        var matched := 0
        for matched < n && bytes[at + matched] == pattern[matched] {
            matched += 1
        }
        if matched == n {
            return true
        }
    }
    return false
}
