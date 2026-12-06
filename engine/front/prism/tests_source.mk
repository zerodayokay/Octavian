// Why: Tests `Source` creation, 4 GiB length rejection, UTF-8 BOM stripping, UTF-16-to-WTF-8 conversion, and `LineTable` lookup.
// What: 6 unit tests for `Layer`, `ValidateSourceLen`, `Source`, and `LineTable`.
// How: Verifies surrogate preservation and `O(log L)` binary-search line/column resolution across ASCII, BMP, and astral code points.

test "prism layer witness" {
    Assert(Layer() >= 4)
}

test "source 4 GiB rejection returns SourceTooLarge without panicking" {
    Assert(ValidateSourceLen(0).Must() == 0)
    Assert(ValidateSourceLen(0xFFFF_FFFF).Must() == 0xFFFF_FFFF)

    var rejected_exact := false
    _ = ValidateSourceLen(0x1_0000_0000) else e {
        match e {
            SourceTooLarge { rejected_exact = true }
        }
        0
    }
    Assert(rejected_exact)

    var rejected_over := false
    _ = ValidateSourceLen(0x1_0000_1234) else e {
        match e {
            SourceTooLarge { rejected_over = true }
        }
        0
    }
    Assert(rejected_over)
}

test "source strips leading BOM and preserves positions (F3)" (sys: &System) {
    a := sys.arena
    raw: [10]u8 = [0xEF, 0xBB, 0xBF, 0x6C, 0x65, 0x74, 0x20, 0x78, 0x3B, 0x0A]
    src := try Source.New(a, "bom.js", raw[..], SourceKind.Script, ParseGoal.ScriptGoal)
    Assert(src.bom_len == 3)
    Assert(src.Len() == 7)
    Assert(src.bytes[0] == 0x6C) // 'l' at byte 0

    // Non-leading U+FEFF inside source is preserved as WhiteSpace, not stripped as BOM.
    mid_bom := "a\u{FEFF}b"
    src2 := try Source.FromStr(a, "mid.js", mid_bom, SourceKind.Script, ParseGoal.ScriptGoal)
    Assert(src2.bom_len == 0)
    Assert(src2.Len() == 5)
}

test "line table UTF-16 line and column lookup across ASCII, BMP, astral, and lone surrogates" (sys: &System) {
    a := sys.arena
    // Line 1 (ASCII, LF): "abc\n" (4 bytes: 0..4)
    // Line 2 (CRLF): "de\r\n" (4 bytes: 4..8)
    // Line 3 (CR): "fg\r" (3 bytes: 8..11)
    // Line 4 (BMP + astral + LS): "aé€😀b\u2028"
    //   'a' (1B, 1 UTF-16) @ 11
    //   'é' U+00E9 (2B, 1 UTF-16) @ 12
    //   '€' U+20AC (3B, 1 UTF-16) @ 14
    //   '😀' U+1F600 (4B, 2 UTF-16) @ 17
    //   'b' (1B, 1 UTF-16) @ 21
    //   U+2028 (3B, line terminator) @ 22 -> line 5 starts @ 25
    // Line 5 (PS + end): "x\u2029y"
    //   'x' @ 25, U+2029 @ 26..29, line 6 starts @ 29 ('y')
    text := "abc\nde\r\nfg\ra\u{00E9}\u{20AC}\u{1F600}b\u{2028}x\u{2029}y"
    src := try Source.FromStr(a, "pos.ts", text, SourceKind.TypeScript, ParseGoal.ScriptGoal)
    lt := try LineTable.FromBytes(a, src.bytes)
    Assert(lt.LineCount() == 6)

    // Line 1 ASCII
    p0 := lt.Lookup(src.bytes, 0)
    Assert(p0.line == 1 && p0.col == 1 && p0.line0 == 0 && p0.col0 == 0)
    p2 := lt.Lookup(src.bytes, 2)
    Assert(p2.line == 1 && p2.col == 3 && p2.col0 == 2)

    // Line 2 CRLF (offset 5 is 'e'; offset 7 inside \r\n is still line 2 col 4)
    p5 := lt.Lookup(src.bytes, 5)
    Assert(p5.line == 2 && p5.col == 2 && p5.line_start == 4)
    p8 := lt.Lookup(src.bytes, 8)
    Assert(p8.line == 3 && p8.col == 1 && p8.line_start == 8)

    // Line 4 non-ASCII UTF-16 columns
    l4_a := lt.Lookup(src.bytes, 11)
    Assert(l4_a.line == 4 && l4_a.col == 1 && l4_a.col0 == 0)
    l4_e := lt.Lookup(src.bytes, 12)
    Assert(l4_e.line == 4 && l4_e.col == 2 && l4_e.col0 == 1)
    l4_euro := lt.Lookup(src.bytes, 14)
    Assert(l4_euro.line == 4 && l4_euro.col == 3 && l4_euro.col0 == 2)
    l4_smile := lt.Lookup(src.bytes, 17)
    Assert(l4_smile.line == 4 && l4_smile.col == 4 && l4_smile.col0 == 3)
    l4_b := lt.Lookup(src.bytes, 21)
    // Astral '😀' counts as 2 UTF-16 code units, so 'b' is at col0 == 5 (col == 6)!
    Assert(l4_b.line == 4 && l4_b.col == 6 && l4_b.col0 == 5)

    // Line 5 and 6 (U+2028 / U+2029)
    l5_x := lt.Lookup(src.bytes, 25)
    Assert(l5_x.line == 5 && l5_x.col == 1)
    l6_y := lt.Lookup(src.bytes, 29)
    Assert(l6_y.line == 6 && l6_y.col == 1)

    // Out-of-bounds offset clamps safely without panic (G1)
    clamped := lt.Lookup(src.bytes, 99999)
    Assert(clamped.line == 6 && clamped.col == 2)
}

test "UTF-16 to WTF-8 conversion preserves unpaired surrogates and pairs valid surrogates" (sys: &System) {
    a := sys.arena
    // 'A', paired surrogate U+1F600 (D83D DE00), lone lead (D800), 'x', lone trail (DC00)
    units: [6]u16 = [0x0041, 0xD83D, 0xDE00, 0xD800, 0x0078, 0xDC00]
    src := try Source.FromUtf16(a, "utf16.js", units[..], SourceKind.Script, ParseGoal.ScriptGoal)
    // Bytes: 'A'(1) + 😀(4) + D800(3) + 'x'(1) + DC00(3) = 12 bytes
    Assert(src.Len() == 12)
    lt := try LineTable.FromBytes(a, src.bytes)
    // Mark line non-ASCII
    Assert(lt.Lookup(src.bytes, 0).col0 == 0)
    Assert(lt.Lookup(src.bytes, 1).col0 == 1)  // start of 😀
    Assert(lt.Lookup(src.bytes, 5).col0 == 3)  // lone D800 after 2-unit 😀
    Assert(lt.Lookup(src.bytes, 8).col0 == 4)  // 'x' after 1-unit lone D800
    Assert(lt.Lookup(src.bytes, 9).col0 == 5)  // lone DC00
    Assert(lt.Lookup(src.bytes, 12).col0 == 6) // end of 6 UTF-16 code units
}

test "line table binary search over many lines" (sys: &System) {
    a := sys.arena
    var buf := List[u8].New(a)
    for _ in 0..300 {
        try buf.Push(0x61)
        try buf.Push(0x62)
        try buf.Push(0x0A)
    }
    bytes := buf.Done()[..]
    lt := try LineTable.FromBytes(a, bytes)
    Assert(lt.LineCount() == 301)
    for line_idx in 0..300 {
        off := Trunc[u32](line_idx * 3 + 1)
        lc := lt.Lookup(bytes, off)
        Assert(lc.line0 == Trunc[u32](line_idx))
        Assert(lc.col0 == 1)
    }
}
