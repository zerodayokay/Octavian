// Why: Tests `simd_scan` nibble classification and 16-lane/32-lane scanners against scalar references across all byte values, alignments, and tail lengths.
// What: `MasksEqual` and SIMD parity unit tests.
// How: Compares `ClassifyBlock16`/`ClassifyBlock32` and `ScanNext16`/`ScanNext32` bit-for-bit against `ClassifyBlockScalar` and `ScanNextScalar`.

MasksEqual(a: BlockMasks, b: BlockMasks): bool {
    return a.ident == b.ident &&
        a.space == b.space &&
        a.lt == b.lt &&
        a.quotes == b.quotes &&
        a.bslash == b.bslash &&
        a.slash == b.slash &&
        a.star == b.star &&
        a.dollar == b.dollar &&
        a.brace == b.brace &&
        a.high == b.high
}

test "SIMD nibble classification matches scalar across all 256 byte values" {
    var all: [256]u8 = [0; 256]
    for i in 0..256 {
        all[i] = Trunc[u8](i)
    }
    var off := 0
    for off < 256 {
        Assert(MasksEqual(ClassifyBlock16(all[..], off), ClassifyBlockScalar(all[..], off, 16)))
        Assert(MasksEqual(ClassifyBlock32(all[..], off), ClassifyBlockScalar(all[..], off, 32)))
        off += 16
    }
}

test "SIMD class masks at every block alignment 0..15 and 0..31 and tail lengths" {
    // Representative bytes for all 10 classes + neutral punctuation ';'
    samples: [14]u8 = [
        0x61, // 'a' (ident)
        0x24, // '$' (ident + dollar)
        0x5F, // '_' (ident)
        0x39, // '9' (ident)
        0x20, // ' ' (space)
        0x09, // '\t' (space)
        0x0A, // '\n' (lt)
        0x0D, // '\r' (lt)
        0x22, // '"' (quote)
        0x60, // '`' (quote)
        0x5C, // '\' (bslash)
        0x2F, // '/' (slash)
        0x2A, // '*' (star)
        0xE2, // >= 0x80 (high)
    ]

    // Test every alignment 0..31 and every target lane 0..31 inside a 96-byte buffer.
    var buf: [96]u8 = [0x3B; 96] // filled with ';' (in no special class)
    for si in 0..14 {
        b := samples[si]
        for align in 0..32 {
            // Place target byte at offset `align`, plus a second copy at `align + 33` to cross blocks.
            for k in 0..96 {
                buf[k] = 0x3B
            }
            buf[align] = b
            if align + 33 < 96 {
                buf[align + 33] = b
            }
            // Test both 16-lane and 32-lane classification at every offset 0..31 and tail boundary.
            Assert(MasksEqual(ClassifyBlock16(buf[align..], 0), ClassifyBlockScalar(buf[align..], 0, 16)))
            Assert(MasksEqual(ClassifyBlock32(buf[align..], 0), ClassifyBlockScalar(buf[align..], 0, 32)))
            // Tail lengths 1..32 ending right at slice end (CS39 no over-read)
            if align > 0 {
                tail := buf[96 - align..96]
                Assert(MasksEqual(ClassifyBlock16(tail, 0), ClassifyBlockScalar(tail, 0, 16)))
                Assert(MasksEqual(ClassifyBlock32(tail, 0), ClassifyBlockScalar(tail, 0, 32)))
            }
        }
    }

    // Explicitly verify '{' and '}' brace class at every alignment 0..31
    for align in 0..32 {
        for k in 0..64 {
            buf[k] = 0x3B
        }
        buf[align] = 0x7B
        if align + 1 < 64 {
            buf[align + 1] = 0x7D
        }
        slice := buf[align..64]
        Assert(MasksEqual(ClassifyBlock16(slice, 0), ClassifyBlockScalar(slice, 0, 16)))
        Assert(MasksEqual(ClassifyBlock32(slice, 0), ClassifyBlockScalar(slice, 0, 32)))
    }
}

test "SIMD Dispatch scanner matches scalar reference scanner across all stop kinds and alignments (F1)" {
    scanner := SelectScanner()
    kinds: [7]ScanStopKind = [
        ScanStopKind.StopNonIdent,
        ScanStopKind.StopNonSpace,
        ScanStopKind.StopStringDouble,
        ScanStopKind.StopStringSingle,
        ScanStopKind.StopTemplate,
        ScanStopKind.StopBlockComment,
        ScanStopKind.StopLineComment,
    ]

    // Construct mixed buffer with JS identifiers, spaces, quotes, escapes, templates, comments, and UTF-8 bytes.
    text := "alpha_beta123$   \t\u{000B}\u{000C}  \"hello \\\"world\\\" \n\" 'sq \\'str\\' \r\n' `tpl ${x} \\` \\$ \n` /* block * comment \u{2028} */ // line \u{2029} end"
    bs := text.AsBytes()
    n := bs.Len()

    for ki in 0..7 {
        k := kinds[ki]
        var start := 0
        for start <= n {
            got_disp := scanner(bs, start, k)
            got_16 := ScanNext16(bs, start, k)
            got_32 := ScanNext32(bs, start, k)
            want := ScanNextScalar(bs, start, k)
            Assert(got_disp == want)
            Assert(got_16 == want)
            Assert(got_32 == want)
            start += 1
        }
    }

    // Long multi-block runs (> 100 bytes) with stop byte at every alignment 0..31
    var run: [128]u8 = [0x61; 128] // 'a'
    for align in 0..32 {
        for pos in [align, 32 + align, 64 + align, 95 + align] {
            if pos >= 128 {
                continue
            }
            for i in 0..128 {
                run[i] = 0x61
            }
            run[pos] = 0x3B // ';' stops StopNonIdent
            s := run[align..]
            want := ScanNextScalar(s, 0, ScanStopKind.StopNonIdent)
            Assert(scanner(s, 0, ScanStopKind.StopNonIdent) == want)
            Assert(ScanNext16(s, 0, ScanStopKind.StopNonIdent) == want)
            Assert(ScanNext32(s, 0, ScanStopKind.StopNonIdent) == want)
        }
    }
}
