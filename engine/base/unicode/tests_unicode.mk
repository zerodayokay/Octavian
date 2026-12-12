// Why: Verifies exact boundary coverage of every UCD range/lookup table and ECMA-262 case-conversion rule in `oct_base.unicode`.
// What: Unit tests for `Layer`, `Version`, `IdStart`/`IdContinue`, `CCC`, `General_Category`, `Script`, `Script_Extensions`, binary properties, `Basic_Emoji`, case mappings/folding, `SpecialCasing`, and RegExp property aliases/strings.
// How: Checks `(lo - 1, lo, hi, hi + 1)` around every range entry and every entry/neighbor gap in the case-mapping tables.

// Helper to verify every (lo - 1, lo, hi, hi + 1) boundary of a range table via predicate `pred`.
CheckRangeBoundaries(rs: []u32, pred: fn(u32): bool): bool {
    if rs.Len() % 2 != 0 {
        return false
    }
    count := rs.Len() / 2
    var prev_hi: u32 = 0
    for i in 0..count {
        lo := rs[i * 2]
        hi := rs[i * 2 + 1]
        if lo > hi {
            return false
        }
        if i > 0 && lo <= prev_hi + 1 {
            return false
        }
        if lo > 0 && pred(lo - 1) {
            return false
        }
        if !pred(lo) || !pred(hi) {
            return false
        }
        if hi < 0x10FFFF && pred(hi + 1) {
            return false
        }
        prev_hi = hi
    }
    return true
}

// Helper to verify every (lo - 1, lo, hi, hi + 1) boundary of a pooled range table via id predicate.
CheckPooledRangeBoundaries(
    starts: []u32,
    lens: []u32,
    pool: []u32,
    pred: fn(u16, u32): bool,
): bool {
    if starts.Len() != lens.Len() {
        return false
    }
    for id_i in 0..starts.Len() {
        id := Trunc[u16](id_i)
        s := int(starts[id_i])
        l := int(lens[id_i])
        if l % 2 != 0 {
            return false
        }
        count := l / 2
        var prev_hi: u32 = 0
        for i in 0..count {
            lo := pool[s + i * 2]
            hi := pool[s + i * 2 + 1]
            if lo > hi {
                return false
            }
            if i > 0 && lo <= prev_hi + 1 {
                return false
            }
            if lo > 0 && pred(id, lo - 1) {
                return false
            }
            if !pred(id, lo) || !pred(id, hi) {
                return false
            }
            if hi < 0x10FFFF && pred(id, hi + 1) {
                return false
            }
            prev_hi = hi
        }
    }
    return true
}

test "unicode layer and version pin" {
    Assert(Layer() == 2)
    Assert(Version == "17.0.0")
}

test "ID_Start and ID_Continue boundaries include ZWNJ and ZWJ" {
    Assert(CheckRangeBoundaries(&IdStartRanges, IsIdStart))
    Assert(CheckRangeBoundaries(&IdContinueRanges, IsIdContinue))

    // ECMA-262 12.7: ZWNJ (U+200C) and ZWJ (U+200D) are in ID_Continue, not ID_Start.
    Assert(!IsIdStart(0x200C))
    Assert(!IsIdStart(0x200D))
    Assert(IsIdContinue(0x200C))
    Assert(IsIdContinue(0x200D))

    // U+200B and U+200E remain outside ID_Continue.
    Assert(!IsIdContinue(0x200B))
    Assert(!IsIdContinue(0x200E))

    // UCD 17.0.0 DerivedCoreProperties.txt also includes ZWNJ/ZWJ in ID_Continue.
    idc_id := LookupBinaryProperty("ID_Continue").Must()
    Assert(HasBinaryProperty(idc_id, 0x200C))
    Assert(HasBinaryProperty(idc_id, 0x200D))
    Assert(!HasBinaryProperty(idc_id, 0x200B))
    Assert(!HasBinaryProperty(idc_id, 0x200E))
}

test "CCC tables test every range boundary" {
    Assert(CheckRangeBoundaries(&CccNonZeroRanges, fn(cp: u32): bool {
        return !IsCombiningZero(cp)
    }))
    Assert(CheckRangeBoundaries(&Ccc230Ranges, IsCombiningAbove))
}

test "General_Category, Script, Script_Extensions, Binary, and Basic_Emoji test every range boundary" {
    Assert(CheckPooledRangeBoundaries(&GcRangeStarts, &GcRangeLens, &GcRangePool, InGeneralCategory))
    Assert(CheckPooledRangeBoundaries(&ScriptRangeStarts, &ScriptRangeLens, &ScriptRangePool, InScript))
    Assert(CheckPooledRangeBoundaries(&ScxRangeStarts, &ScxRangeLens, &ScxRangePool, InScriptExtension))
    Assert(CheckPooledRangeBoundaries(&BinPropRangeStarts, &BinPropRangeLens, &BinPropRangePool, HasBinaryProperty))
    Assert(CheckRangeBoundaries(&BasicEmojiRanges, fn(cp: u32): bool {
        return HasStringProperty(0, &[cp])
    }))
}

test "case mapping and folding key tables lookup every entry and neighboring gaps" {
    for i in 0..LowerMapKeys.Len() {
        cp := LowerMapKeys[i]
        Assert(LookupPackedMap(&LowerMapKeys, &LowerMapVals, cp) == LowerMapVals[i])
        if cp > 0 && (i == 0 || LowerMapKeys[i - 1] < cp - 1) {
            Assert(LookupPackedMap(&LowerMapKeys, &LowerMapVals, cp - 1) == 0)
        }
        if i + 1 == LowerMapKeys.Len() || LowerMapKeys[i + 1] > cp + 1 {
            Assert(LookupPackedMap(&LowerMapKeys, &LowerMapVals, cp + 1) == 0)
        }
    }
    for i in 0..UpperMapKeys.Len() {
        cp := UpperMapKeys[i]
        Assert(LookupPackedMap(&UpperMapKeys, &UpperMapVals, cp) == UpperMapVals[i])
        if cp > 0 && (i == 0 || UpperMapKeys[i - 1] < cp - 1) {
            Assert(LookupPackedMap(&UpperMapKeys, &UpperMapVals, cp - 1) == 0)
        }
        if i + 1 == UpperMapKeys.Len() || UpperMapKeys[i + 1] > cp + 1 {
            Assert(LookupPackedMap(&UpperMapKeys, &UpperMapVals, cp + 1) == 0)
        }
    }
    for i in 0..SimpleUpperKeys.Len() {
        cp := SimpleUpperKeys[i]
        Assert(SimpleUpper(cp) == SimpleUpperVals[i])
        if cp > 0 && (i == 0 || SimpleUpperKeys[i - 1] < cp - 1) {
            Assert(SimpleUpper(cp - 1) == cp - 1)
        }
        if i + 1 == SimpleUpperKeys.Len() || SimpleUpperKeys[i + 1] > cp + 1 {
            Assert(SimpleUpper(cp + 1) == cp + 1)
        }
    }
    for i in 0..CaseFoldKeys.Len() {
        cp := CaseFoldKeys[i]
        Assert(SimpleCaseFold(cp) == CaseFoldVals[i])
        if cp > 0 && (i == 0 || CaseFoldKeys[i - 1] < cp - 1) {
            Assert(SimpleCaseFold(cp - 1) == cp - 1)
        }
        if i + 1 == CaseFoldKeys.Len() || CaseFoldKeys[i + 1] > cp + 1 {
            Assert(SimpleCaseFold(cp + 1) == cp + 1)
        }
    }
}

test "full case mappings, SpecialCasing, Final_Sigma, Turkish, Lithuanian, and WTF-8 surrogates" (sys: &System) {
    a := sys.arena

    // Unconditional multi-scalar expansions.
    Assert(ToUpperFull(a, "ß").Must() == "SS")
    Assert(ToUpperFull(a, "ﬁﬂﬃ").Must() == "FIFLFFI")
    Assert(ToUpperFull(a, "\u{0390}").Must() == "\u{0399}\u{0308}\u{0301}")
    Assert(ToLowerFull(a, "\u{0130}").Must() == "i\u{0307}")

    // Greek Final_Sigma (ECMA-262 / Unicode SpecialCasing).
    Assert(ToLowerFull(a, "Σ").Must() == "σ")
    Assert(ToLowerFull(a, "ΟΣ").Must() == "ος")
    Assert(ToLowerFull(a, "ΟΣΑ").Must() == "οσα")
    Assert(ToLowerFull(a, "Α.Σ").Must() == "α.ς")
    Assert(ToLowerFull(a, "Α.Σ.Α").Must() == "α.σ.α")

    Assert(ToLowerFull(a, "\u{0345}Σ").Must() == "\u{0345}σ")
    Assert(ToLowerFull(a, "A\u{0345}Σ").Must() == "a\u{0345}ς")
    Assert(ToLowerFull(a, "AΣ\u{0345}").Must() == "aς\u{0345}")
    Assert(ToLowerFull(a, "AΣ\u{0345}A").Must() == "aσ\u{0345}a")

    // Turkish / Azeri locale rules.
    Assert(ToLowerLocale(a, "I", "tr").Must() == "\u{0131}")
    Assert(ToLowerLocale(a, "I\u{0307}", "tr-TR").Must() == "i")
    Assert(ToLowerLocale(a, "\u{0130}", "az").Must() == "i")
    Assert(ToUpperLocale(a, "i", "tr").Must() == "\u{0130}")
    Assert(ToUpperLocale(a, "i", "az-Latn").Must() == "\u{0130}")

    // Lithuanian locale rules.
    Assert(ToLowerLocale(a, "I\u{0300}", "lt").Must() == "i\u{0307}\u{0300}")
    Assert(ToLowerLocale(a, "\u{00CC}", "lt-LT").Must() == "i\u{0307}\u{0300}")
    Assert(ToUpperLocale(a, "i\u{0307}", "lt").Must() == "I")
    Assert(ToUpperLocale(a, "i\u{0307}a", "lt").Must() == "IA")

    // Lone surrogate in WTF-8 bytes is preserved verbatim.
    wtf := b"\xED\xA0\x80abc\xED\xBF\xBF"
    up_wtf := ToUpperWtf8Bytes(a, wtf[..], "").Must()
    Assert(up_wtf.Len() == 9)
    Assert(up_wtf[0] == 0xED && up_wtf[1] == 0xA0 && up_wtf[2] == 0x80)
    Assert(up_wtf[3] == 65 && up_wtf[4] == 66 && up_wtf[5] == 67)
    Assert(up_wtf[6] == 0xED && up_wtf[7] == 0xBF && up_wtf[8] == 0xBF)
}

test "RegExp Unicode property aliases and properties of strings" {
    // General_Category aliases (exact matching).
    p_lu := LookupProperty("General_Category", "Lu").Must()
    p_lu2 := LookupProperty("gc", "Uppercase_Letter").Must()
    p_lu3 := LookupLoneProperty("Lu").Must()
    Assert(p_lu.id == p_lu2.id && p_lu.id == p_lu3.id)
    Assert(HasPropertyCodePoint(p_lu, 0x0041))
    Assert(!HasPropertyCodePoint(p_lu, 0x0061))

    // Grouped General_Category aliases.
    p_l := LookupLoneProperty("Letter").Must()
    p_l2 := LookupLoneProperty("L").Must()
    Assert(p_l.id == p_l2.id)
    Assert(HasPropertyCodePoint(p_l, 0x0041) && HasPropertyCodePoint(p_l, 0x0061))
    p_cntrl := LookupLoneProperty("cntrl").Must()
    Assert(HasPropertyCodePoint(p_cntrl, 0x0000) && HasPropertyCodePoint(p_cntrl, 0x007F))

    // Case sensitivity (ECMA-262 forbids loose matching).
    Assert(LookupLoneProperty("lu").IsNone())
    Assert(LookupLoneProperty("white_space").IsNone())

    // Script & Script_Extensions.
    p_sc_latn := LookupProperty("sc", "Latn").Must()
    p_sc_latn2 := LookupProperty("Script", "Latin").Must()
    Assert(p_sc_latn.id == p_sc_latn2.id)
    Assert(HasPropertyCodePoint(p_sc_latn, 0x0041))
    p_scx_latn := LookupProperty("scx", "Latin").Must()
    Assert(HasPropertyCodePoint(p_scx_latn, 0x00B7)) // U+00B7 MIDDLE DOT has scx=Latn (among others), sc=Common
    Assert(!HasPropertyCodePoint(p_sc_latn, 0x00B7))
    p_scx_common := LookupProperty("Script_Extensions", "Zyyy").Must()
    Assert(!HasPropertyCodePoint(p_scx_common, 0x00B7))

    // Binary properties including ASCII, Any, Assigned, CWKCF, White_Space/space.
    Assert(LookupLoneProperty("ASCII").IsSome())
    Assert(LookupLoneProperty("Any").IsSome())
    Assert(LookupLoneProperty("Assigned").IsSome())
    Assert(LookupLoneProperty("WSpace").Must().id == LookupLoneProperty("space").Must().id)
    p_cwkcf := LookupLoneProperty("CWKCF").Must()
    Assert(HasPropertyCodePoint(p_cwkcf, 0xA7F1))  // Unicode 16/17 addition
    Assert(HasPropertyCodePoint(p_cwkcf, 0x1CCD6)) // Unicode 17 addition

    // Non-ECMA-262 UCD properties are rejected.
    Assert(LookupLoneProperty("Grapheme_Link").IsNone())
    Assert(LookupLoneProperty("Hyphen").IsNone())

    // Properties of strings (Table 67).
    p_be := LookupLoneProperty("Basic_Emoji").Must()
    Assert(IsStringProperty(p_be))
    Assert(HasPropertyCodePoint(p_be, 0x231A))
    Assert(HasStringProperty(p_be.id, &[u32(0x00A9), u32(0xFE0F)]))
    p_keycap := LookupLoneProperty("Emoji_Keycap_Sequence").Must()
    Assert(HasStringProperty(p_keycap.id, &[u32(0x0023), u32(0xFE0F), u32(0x20E3)]))
    p_rgi := LookupLoneProperty("RGI_Emoji").Must()
    Assert(HasStringProperty(p_rgi.id, &[u32(0x00A9), u32(0xFE0F)]))
    Assert(HasStringProperty(p_rgi.id, &[u32(0x0023), u32(0xFE0F), u32(0x20E3)]))
    Assert(HasStringProperty(p_rgi.id, &[u32(0x1F1FA), u32(0x1F1F8)])) // US flag
    Assert(StringPropertySeqCount(p_rgi.id) > 2000)
    Assert(StringPropertySeqAt(p_rgi.id, 0).Len() >= 2)
}
