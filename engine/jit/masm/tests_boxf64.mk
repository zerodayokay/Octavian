// Why: Verifies `BoxUnsafeDoubleXmm` canonicalizes every NaN bit pattern via the constant pool while preserving all finite, infinite, zero, and subnormal IEEE 754 doubles.
// What: `BarBoxModel` and tests validating `BoxUnsafeDoubleXmm` encodings, `llvm-objdump` disassembly, and NaN canonicalization for SSE2 and AVX (`V3`).
// How: Disassembles emitted bytes, checks the `cmovp` RIP-relative pool word against `word.CanonicalNaN`, and evaluates `BarBoxModel` across NaN and non-NaN bit patterns.

import layout
import oct_heap.word
import oct_platform.cpu
import masm_x64

// Interpret the three verified instructions for a supplied XMM word. The ucomisd self-compare sets PF exactly
// for an unordered operand, and cmovp reads its resolved RIP-relative operand. No native bytes are executed.
BarBoxModel(xmm: u64, pool: u64): u64 {
    x := f64.FromBits(xmm)
    return if x != x { pool } else { xmm }
}

test "masm J6 XMM box uses the canonical NaN pool operand and preserves other IEEE doubles" (sys: &System) {
    a := sys.arena
    var g := Glint.New(a)
    g.BoxUnsafeDoubleXmm(Gpr.Rax, Xmm.X1)
    try Fin(mut g)
    code := g.Bytes()
    end := g.CodeLen()
    // INVARIANT J6: the three fixed forms end at the RIP-based cmovp, whose disp32 is relative to its end.
    Assert(end == 17 && HasBytes(code, 0, b"\x66\x48\x0F\x7E\xC8\x66\x0F\x2E\xC9\x48\x0F\x4A\x05"))
    pool := end + Cast[int](Le32(code, end - 4))
    Assert(pool >= end && pool + 8 <= code.Len())
    var nan: u64 = 0
    for i in 0..8 {
        nan |= u64(code[pool + i]) << Cast[u64](i * 8)
    }
    Assert(nan == word.CanonicalNaN)
    want: [3]str = [
        "movq\trax, xmm1",
        "ucomisd\txmm1, xmm1",
        try a.Fmt("cmovp\trax, qword ptr [rip + {d}]", (d: try HexStr(a, i64(pool - end)))),
    ]
    Assert(try CallChecked(sys, code, 0, end, want[..]))
    for bits in NaNs {
        Assert(BarBoxModel(bits, nan) == word.CanonicalNaN)
    }
    for bits in NotNaNs {
        Assert(BarBoxModel(bits, nan) == bits)
    }

    f := Frame.New(layout.FrameKindHelios)
    for set in [cpu.FeatureSet.Baseline, cpu.FeatureSet.V3] {
        var asm_code := masm_x64.Asm.NewFor(a, set)
        f.BoxUnsafeDoubleXmm(mut asm_code, Gpr.R13, Xmm.X9)
        asm_code.enc.Finish() else { fail HarnessError(step: Step.Emitter) }
        final := asm_code.enc.CodeLen()
        Assert(final == 18)
        off := final + Cast[int](Le32(asm_code.enc.Bytes(), final - 4))
        vex := set == cpu.FeatureSet.V3
        high: [3]str = [
            if vex { "vmovq\tr13, xmm9" } else { "movq\tr13, xmm9" },
            if vex { "vucomisd\txmm9, xmm9" } else { "ucomisd\txmm9, xmm9" },
            try a.Fmt("cmovp\tr13, qword ptr [rip + {d}]", (d: try HexStr(a, i64(off - final)))),
        ]
        Assert(try CallChecked(sys, asm_code.enc.Bytes(), 0, final, high[..]))
    }

    g = Glint.New(a)
    g.BoxUnsafeDoubleXmm(Gpr.R15, Xmm.X0)
    Assert(g.Failure() == Fault.PinnedWrite && g.Offset() == 0)
}
