// Why: Emits deterministic `engine/base/unicode/tables.mk` tables from Unicode 17.0.0 data files.
// What: `GenerateUcdTables`, assembling case mappings, General_Category, Scripts, ScriptExtensions, binary properties, and emoji property-of-strings pools.
// How: Parses UCD text files into arena-backed per-codepoint arrays, coalesces ranges, sorts aliases/sequences deterministically, and writes pure-LF Mk constants.

import std.fs
import std.text

// GenerateUcdTables parses UCD files in data_dir and returns deterministic tables.mk source.
GenerateUcdTables(a: &Arena, io: Io, data_dir: str): UcdError!str from a {
    // 1. Per-codepoint arrays in Arena.
    var gc := try a.Slice[u8](NumCodePoints)
    for i in 0..NumCodePoints {
        gc[i] = 29 // Cn
    }
    var ccc := try a.Slice[u8](NumCodePoints)
    var has_decomp := try a.Slice[bool](NumCodePoints)
    var mirrored := try a.Slice[bool](NumCodePoints)
    var simple_upper := try a.Slice[u32](NumCodePoints)
    var simple_lower := try a.Slice[u32](NumCodePoints)

    // 2. Parse UnicodeData.txt.
    ud_text := try ReadUcdFile(a, io, try JoinPath(a, data_dir, "UnicodeData.txt"))
    ud_lines := try SplitLines(a, ud_text)
    var range_first: i32 = -1
    for raw in ud_lines.Items() {
        line := TrimAll(raw)
        if line.Len() == 0 {
            continue
        }
        cols := try SplitSemi(a, line)
        if cols.Len() < 15 {
            fail BadUcdData
        }
        cp := ParseCp(cols[0]) else { fail BadUcdData }
        cname := cols[1]
        g_idx := FindGcLeafIndex(cols[2])
        if g_idx < 0 {
            fail BadUcdData
        }
        ccc_val := ParseDecInt(cols[3]) else { fail BadUcdData }
        if ccc_val < 0 || ccc_val > 255 {
            fail BadUcdData
        }
        is_mir := cols[9] == "Y"
        has_d := cols[5].Len() > 0
        su := if cols[12].Len() > 0 { ParseCp(cols[12]) else { fail BadUcdData } } else { 0 }
        sl := if cols[13].Len() > 0 { ParseCp(cols[13]) else { fail BadUcdData } } else { 0 }

        if HasSuffix(cname, ", First>") {
            range_first = Trunc[i32](cp)
            continue
        }
        if HasSuffix(cname, ", Last>") {
            if range_first < 0 {
                fail BadUcdData
            }
            lo_idx := int(range_first)
            hi_idx := int(cp)
            for k in lo_idx..hi_idx + 1 {
                gc[k] = Trunc[u8](g_idx)
                ccc[k] = Trunc[u8](ccc_val)
                has_decomp[k] = has_d
                mirrored[k] = is_mir
                simple_upper[k] = su
                simple_lower[k] = sl
            }
            range_first = -1
            continue
        }
        k := int(cp)
        gc[k] = Trunc[u8](g_idx)
        ccc[k] = Trunc[u8](ccc_val)
        has_decomp[k] = has_d
        mirrored[k] = is_mir
        simple_upper[k] = su
        simple_lower[k] = sl
    }

    // 3. Parse PropertyAliases.txt & PropertyValueAliases.txt.
    pa_text := try ReadUcdFile(a, io, try JoinPath(a, data_dir, "PropertyAliases.txt"))
    pva_text := try ReadUcdFile(a, io, try JoinPath(a, data_dir, "PropertyValueAliases.txt"))

    var bin_aliases := List[AliasPair].New(a)
    try AddAliasUnique(a, mut bin_aliases, "ASCII", Trunc[u16](BinPropAscii))
    try AddAliasUnique(a, mut bin_aliases, "Any", Trunc[u16](BinPropAny))
    try AddAliasUnique(a, mut bin_aliases, "Assigned", Trunc[u16](BinPropAssigned))

    pa_lines := try SplitLines(a, pa_text)
    for raw in pa_lines.Items() {
        line := StripUcdComment(raw)
        if line.Len() == 0 {
            continue
        }
        cols := try SplitSemi(a, line)
        if cols.Len() < 2 {
            continue
        }
        b_idx := FindBinPropIndex(cols[1])
        if b_idx >= 0 {
            for fi in 0..cols.Len() {
                try AddAliasUnique(a, mut bin_aliases, cols[fi], Trunc[u16](b_idx))
            }
        }
    }
    try SortAliases(a, mut bin_aliases)

    var gc_aliases := List[AliasPair].New(a)
    var script_list := List[ScriptInfo].New(a)
    pva_lines := try SplitLines(a, pva_text)
    for raw in pva_lines.Items() {
        line := StripUcdComment(raw)
        if line.Len() == 0 {
            continue
        }
        cols := try SplitSemi(a, line)
        if cols.Len() < 3 {
            continue
        }
        prop := cols[0]
        if prop == "gc" {
            g_idx := FindGcAllIndex(cols[1])
            if g_idx >= 0 {
                for fi in 1..cols.Len() {
                    try AddAliasUnique(a, mut gc_aliases, cols[fi], Trunc[u16](g_idx))
                }
            }
        } else if prop == "sc" {
            extra := if cols.Len() > 3 { try DupStr(a, cols[3]) } else { "" }
            try script_list.Push(ScriptInfo(
                long_name: try DupStr(a, cols[2]),
                short_name: try DupStr(a, cols[1]),
                extra: extra,
            ))
        }
    }
    try SortAliases(a, mut gc_aliases)

    try script_list.SortStable(a.Alloc(), fn(x: &ScriptInfo, y: &ScriptInfo): bool {
        return x.long_name < y.long_name
    })
    num_scripts := script_list.Len()
    if num_scripts == 0 {
        fail BadUcdData
    }
    var unknown_script: u16 = 0
    var found_unknown := false
    var sc_aliases := List[AliasPair].New(a)
    for si in 0..num_scripts {
        sinfo := script_list[si]
        if sinfo.long_name == "Unknown" {
            unknown_script = Trunc[u16](si)
            found_unknown = true
        }
        sid := Trunc[u16](si)
        try AddAliasUnique(a, mut sc_aliases, sinfo.long_name, sid)
        try AddAliasUnique(a, mut sc_aliases, sinfo.short_name, sid)
        if sinfo.extra.Len() > 0 {
            try AddAliasUnique(a, mut sc_aliases, sinfo.extra, sid)
        }
    }
    if !found_unknown {
        fail BadUcdData
    }
    try SortAliases(a, mut sc_aliases)

    // Helper closure-free lookup for script index by alias.
    var sc := try a.Slice[u16](NumCodePoints)
    for i in 0..NumCodePoints {
        sc[i] = unknown_script
    }

    // 4. Parse Scripts.txt.
    sc_text := try ReadUcdFile(a, io, try JoinPath(a, data_dir, "Scripts.txt"))
    sc_lines := try SplitLines(a, sc_text)
    for raw in sc_lines.Items() {
        line := StripUcdComment(raw)
        if line.Len() == 0 {
            continue
        }
        cols := try SplitSemi(a, line)
        if cols.Len() != 2 {
            continue
        }
        rng := ParseCpRange(cols[0]) else { fail BadUcdData }
        var sid: u16 = 0
        var ok_sc := false
        for si in 0..num_scripts {
            if script_list[si].long_name == cols[1] {
                sid = Trunc[u16](si)
                ok_sc = true
                break
            }
        }
        if !ok_sc {
            fail BadUcdData
        }
        for k in int(rng.lo)..int(rng.hi) + 1 {
            sc[k] = sid
        }
    }

    // 5. Parse ScriptExtensions.txt.
    scx_text := try ReadUcdFile(a, io, try JoinPath(a, data_dir, "ScriptExtensions.txt"))
    scx_lines := try SplitLines(a, scx_text)
    var scx_rules := List[ScxRule].New(a)
    var scx_of := try a.Slice[i32](NumCodePoints)
    for i in 0..NumCodePoints {
        scx_of[i] = -1
    }
    for raw in scx_lines.Items() {
        line := StripUcdComment(raw)
        if line.Len() == 0 {
            continue
        }
        cols := try SplitSemi(a, line)
        if cols.Len() != 2 {
            continue
        }
        rng := ParseCpRange(cols[0]) else { fail BadUcdData }
        toks := try SplitWs(a, cols[1])
        var sids := List[u16].New(a)
        for tok in toks.Items() {
            var sid: u16 = 0
            var ok_sc := false
            for si in 0..num_scripts {
                if script_list[si].short_name == tok {
                    sid = Trunc[u16](si)
                    ok_sc = true
                    break
                }
            }
            if !ok_sc {
                fail BadUcdData
            }
            try sids.Push(sid)
        }
        rule_idx := Trunc[i32](scx_rules.Len())
        try scx_rules.Push(ScxRule(lo: rng.lo, hi: rng.hi, scripts: sids))
        for k in int(rng.lo)..int(rng.hi) + 1 {
            scx_of[k] = rule_idx
        }
    }

    // 6. Parse PropList.txt, DerivedCoreProperties.txt, emoji-data.txt (+ optional DerivedNormalizationProps.txt).
    var props := try a.Slice[u64](NumCodePoints)
    prop_files := [
        try JoinPath(a, data_dir, "PropList.txt"),
        try JoinPath(a, data_dir, "DerivedCoreProperties.txt"),
        try JoinPath(a, data_dir, "emoji-data.txt"),
    ]
    for pf in prop_files {
        ptext := try ReadUcdFile(a, io, pf)
        plines := try SplitLines(a, ptext)
        for raw in plines.Items() {
            line := StripUcdComment(raw)
            if line.Len() == 0 {
                continue
            }
            cols := try SplitSemi(a, line)
            if cols.Len() != 2 {
                continue
            }
            b_idx := FindBinPropIndex(cols[1])
            if b_idx < 0 {
                continue
            }
            rng := ParseCpRange(cols[0]) else { fail BadUcdData }
            bit := u64(1) << Trunc[u64](b_idx)
            for k in int(rng.lo)..int(rng.hi) + 1 {
                props[k] = props[k] | bit
            }
        }
    }

    // Derived binary properties: Any, ASCII, Assigned, Bidi_Mirrored.
    bit_any := u64(1) << u64(BinPropAny)
    bit_ascii := u64(1) << u64(BinPropAscii)
    bit_assigned := u64(1) << u64(BinPropAssigned)
    bit_mir := u64(1) << u64(BinPropBidiMirrored)
    for cp in 0..NumCodePoints {
        var m := props[cp] | bit_any
        if cp < 0x80 {
            m = m | bit_ascii
        }
        if gc[cp] != 29 {
            m = m | bit_assigned
        }
        if mirrored[cp] {
            m = m | bit_mir
        }
        props[cp] = m
    }

    // 7. Parse CaseFolding.txt (both C+S for RegExp Canonicalize and C+F for CWKCF).
    cf_text := try ReadUcdFile(a, io, try JoinPath(a, data_dir, "CaseFolding.txt"))
    cf_lines := try SplitLines(a, cf_text)
    var cf_simple := List[SimpleEntry].New(a)
    var cf_full_has := try a.Slice[bool](NumCodePoints)
    var cf_full_val := try a.Slice[u64](NumCodePoints)
    for raw in cf_lines.Items() {
        line := StripUcdComment(raw)
        if line.Len() == 0 {
            continue
        }
        cols := try SplitSemi(a, line)
        if cols.Len() < 3 {
            fail BadUcdData
        }
        cp := ParseCp(cols[0]) else { fail BadUcdData }
        st := cols[1]
        if st == "C" || st == "S" {
            dst := ParseCp(cols[2]) else { fail BadUcdData }
            try cf_simple.Push(SimpleEntry(cp: cp, dst: dst))
        }
        if st == "C" || st == "F" {
            packed := try ParsePackedCps(a, cols[2])
            cf_full_has[int(cp)] = true
            cf_full_val[int(cp)] = packed
        }
    }
    try cf_simple.SortStable(a.Alloc(), fn(x: &SimpleEntry, y: &SimpleEntry): bool {
        return x.cp < y.cp
    })

    // Populate Changes_When_NFKC_Casefolded: from DerivedNormalizationProps.txt if present,
    // otherwise computed via text.Normalize(Nfkc) + CaseFolding(C+F) + Default_Ignorable.
    dnp_path := try JoinPath(a, data_dir, "DerivedNormalizationProps.txt")
    var has_dnp := true
    _ = fs.Stat(io, dnp_path) else { has_dnp = false }
    bit_cwkcf := u64(1) << u64(BinPropCwkcf)
    if has_dnp {
        dnp_text := try ReadUcdFile(a, io, dnp_path)
        dnp_lines := try SplitLines(a, dnp_text)
        for raw in dnp_lines.Items() {
            line := StripUcdComment(raw)
            if line.Len() == 0 {
                continue
            }
            cols := try SplitSemi(a, line)
            if cols.Len() == 2 && cols[1] == "Changes_When_NFKC_Casefolded" {
                rng := ParseCpRange(cols[0]) else { fail BadUcdData }
                for k in int(rng.lo)..int(rng.hi) + 1 {
                    props[k] = props[k] | bit_cwkcf
                }
            }
        }
    } else {
        bit_di := u64(1) << u64(BinPropDefaultIgnorable)
        for cp in 0..NumCodePoints {
            if cp >= 0xD800 && cp <= 0xDFFF {
                continue
            }
            is_di := (props[cp] & bit_di) != 0
            if !has_decomp[cp] && !cf_full_has[cp] && !is_di {
                continue
            }
            var orig_buf: [4]u8 = [0; 4]
            orig_len := EncodeUtf8Cp(Trunc[u32](cp), mut orig_buf)
            orig_s := str.From(orig_buf[0..orig_len]) else { continue }
            n1 := try text.Normalize(a, orig_s, text.Form.Nfkc)
            var folded := Text.New(a)
            n1_bytes := n1.AsBytes()
            var pos := 0
            for pos < n1_bytes.Len() {
                dec := DecodeUtf8At(n1_bytes, pos)
                pos = pos + dec.n
                c_int := int(dec.cp)
                if (props[c_int] & bit_di) != 0 {
                    continue
                }
                if cf_full_has[c_int] {
                    pk := cf_full_val[c_int]
                    c0 := Trunc[u32](pk & 0x1FFFFF)
                    c1 := Trunc[u32]((pk >> 21) & 0x1FFFFF)
                    c2 := Trunc[u32]((pk >> 42) & 0x1FFFFF)
                    if c0 != 0 && (props[int(c0)] & bit_di) == 0 {
                        try AppendUtf8Cp(mut folded, c0)
                    }
                    if c1 != 0 && (props[int(c1)] & bit_di) == 0 {
                        try AppendUtf8Cp(mut folded, c1)
                    }
                    if c2 != 0 && (props[int(c2)] & bit_di) == 0 {
                        try AppendUtf8Cp(mut folded, c2)
                    }
                } else {
                    try AppendUtf8Cp(mut folded, dec.cp)
                }
            }
            folded_s := folded.Done()
            n2 := try text.Normalize(a, folded_s, text.Form.Nfkc)
            if n2 != orig_s {
                props[cp] = props[cp] | bit_cwkcf
            }
        }
    }

    // 8. Build full LowerMap and UpperMap from UnicodeData.txt + unconditional SpecialCasing.txt.
    var lower_full := try a.Slice[u64](NumCodePoints)
    var upper_full := try a.Slice[u64](NumCodePoints)
    for cp in 0..NumCodePoints {
        if simple_lower[cp] != 0 {
            lower_full[cp] = u64(simple_lower[cp])
        }
        if simple_upper[cp] != 0 {
            upper_full[cp] = u64(simple_upper[cp])
        }
    }
    scasing_text := try ReadUcdFile(a, io, try JoinPath(a, data_dir, "SpecialCasing.txt"))
    scasing_lines := try SplitLines(a, scasing_text)
    for raw in scasing_lines.Items() {
        line := StripUcdComment(raw)
        if line.Len() == 0 {
            continue
        }
        cols := try SplitSemi(a, line)
        if cols.Len() < 4 {
            fail BadUcdData
        }
        // Unconditional rows have either 4 fields or an empty 5th condition field.
        cond := if cols.Len() >= 5 { cols[4] } else { "" }
        if cond.Len() > 0 {
            continue
        }
        cp := ParseCp(cols[0]) else { fail BadUcdData }
        lp := try ParsePackedCps(a, cols[1])
        up := try ParsePackedCps(a, cols[3])
        lower_full[int(cp)] = if lp == u64(cp) { 0 } else { lp }
        upper_full[int(cp)] = if up == u64(cp) { 0 } else { up }
    }

    var lower_entries := List[CaseEntry].New(a)
    var upper_entries := List[CaseEntry].New(a)
    var simple_upper_entries := List[SimpleEntry].New(a)
    for cp in 0..NumCodePoints {
        cp_u := Trunc[u32](cp)
        if lower_full[cp] != 0 {
            try lower_entries.Push(CaseEntry(cp: cp_u, packed: lower_full[cp]))
        }
        if upper_full[cp] != 0 {
            try upper_entries.Push(CaseEntry(cp: cp_u, packed: upper_full[cp]))
        }
        if simple_upper[cp] != 0 {
            try simple_upper_entries.Push(SimpleEntry(cp: cp_u, dst: simple_upper[cp]))
        }
    }

    // 9. Parse emoji-sequences.txt & emoji-zwj-sequences.txt.
    var basic_emoji_singles := List[CpRange].New(a)
    var emoji_seqs: [6]List[EmojiSeq] = [
        List[EmojiSeq].New(a),
        List[EmojiSeq].New(a),
        List[EmojiSeq].New(a),
        List[EmojiSeq].New(a),
        List[EmojiSeq].New(a),
        List[EmojiSeq].New(a),
    ]
    emoji_files := [
        try JoinPath(a, data_dir, "emoji-sequences.txt"),
        try JoinPath(a, data_dir, "emoji-zwj-sequences.txt"),
    ]
    for ef in emoji_files {
        etext := try ReadUcdFile(a, io, ef)
        elines := try SplitLines(a, etext)
        for raw in elines.Items() {
            line := StripUcdComment(raw)
            if line.Len() == 0 {
                continue
            }
            cols := try SplitSemi(a, line)
            if cols.Len() < 2 {
                continue
            }
            pidx := FindStringPropIndex(cols[1])
            if pidx < 0 || pidx >= 6 {
                continue
            }
            if FindSub(cols[0], "..", 0) >= 0 {
                rng := ParseCpRange(cols[0]) else { fail BadUcdData }
                if pidx != 0 {
                    fail BadUcdData
                }
                try basic_emoji_singles.Push(rng)
                continue
            }
            toks := try SplitWs(a, cols[0])
            if toks.Len() == 1 && pidx == 0 {
                cp := ParseCp(toks[0]) else { fail BadUcdData }
                try basic_emoji_singles.Push(CpRange(lo: cp, hi: cp))
                continue
            }
            var seq_cps := List[u32].New(a)
            for tok in toks.Items() {
                cp := ParseCp(tok) else { fail BadUcdData }
                try seq_cps.Push(cp)
            }
            try emoji_seqs[pidx].Push(EmojiSeq(cps: seq_cps))
        }
    }
    basic_emoji_coalesced := try CoalesceRanges(a, basic_emoji_singles.Items())

    // Sort and deduplicate each emoji property's sequences, and pack into a flat pool.
    var emoji_pool := List[u32].New(a)
    var emoji_starts := List[u32].New(a)
    var emoji_prop_first := List[u32].New(a)
    var emoji_prop_count := List[u32].New(a)
    var seq_total: u32 = 0
    for pidx in 0..6 {
        try emoji_prop_first.Push(seq_total)
        try emoji_seqs[pidx].SortStable(a.Alloc(), fn(x: &EmojiSeq, y: &EmojiSeq): bool {
            return CompareSeqs(x, y)
        })
        var prop_count: u32 = 0
        var prev_idx: int = -1
        items := emoji_seqs[pidx].Items()
        for si in 0..items.Len() {
            if prev_idx >= 0 && SeqsEqual(&items[prev_idx], &items[si]) {
                continue
            }
            prev_idx = si
            try emoji_starts.Push(Trunc[u32](emoji_pool.Len()))
            for cp in items[si].cps.Items() {
                try emoji_pool.Push(cp)
            }
            prop_count = prop_count + 1
            seq_total = seq_total + 1
        }
        try emoji_prop_count.Push(prop_count)
    }
    try emoji_starts.Push(Trunc[u32](emoji_pool.Len()))

    // 10. Build coalesced range tables for ID_Start, ID_Continue (with ZWNJ/ZWJ), ccc, gc, sc, scx, bin_props.
    id_start_rs := try BuildMaskRanges(a, props[..], BinPropIdStart)

    var id_cont_raw := try BuildMaskRanges(a, props[..], BinPropIdContinue)
    try id_cont_raw.Push(CpRange(lo: 0x200C, hi: 0x200D))
    id_cont_rs := try CoalesceRanges(a, id_cont_raw.Items())

    var ccc_nz_raw := List[CpRange].New(a)
    var ccc_230_raw := List[CpRange].New(a)
    var nz_on := false
    var nz_lo: u32 = 0
    var a230_on := false
    var a230_lo: u32 = 0
    for cp in 0..NumCodePoints {
        cv := ccc[cp]
        if cv != 0 {
            if !nz_on {
                nz_on = true
                nz_lo = Trunc[u32](cp)
            }
        } else if nz_on {
            try ccc_nz_raw.Push(CpRange(lo: nz_lo, hi: Trunc[u32](cp - 1)))
            nz_on = false
        }
        if cv == 230 {
            if !a230_on {
                a230_on = true
                a230_lo = Trunc[u32](cp)
            }
        } else if a230_on {
            try ccc_230_raw.Push(CpRange(lo: a230_lo, hi: Trunc[u32](cp - 1)))
            a230_on = false
        }
    }
    if nz_on { try ccc_nz_raw.Push(CpRange(lo: nz_lo, hi: 0x10FFFF)) }
    if a230_on { try ccc_230_raw.Push(CpRange(lo: a230_lo, hi: 0x10FFFF)) }

    // General_Category (38 entries: 0..29 leaf, 30..37 grouped).
    var gc_lists := List[List[CpRange]].New(a)
    for _ in 0..NumGcTotal {
        try gc_lists.Push(List[CpRange].New(a))
    }
    var cur_gc := gc[0]
    var gc_lo: u32 = 0
    for cp in 1..NumCodePoints {
        if gc[cp] != cur_gc {
            try gc_lists[int(cur_gc)].Push(CpRange(lo: gc_lo, hi: Trunc[u32](cp - 1)))
            cur_gc = gc[cp]
            gc_lo = Trunc[u32](cp)
        }
    }
    try gc_lists[int(cur_gc)].Push(CpRange(lo: gc_lo, hi: 0x10FFFF))

    // Grouped General_Category entries:
    // 30: LC (0..2), 31: L (0..4), 32: M (5..7), 33: N (8..10), 34: P (11..17), 35: S (18..21), 36: Z (22..24), 37: C (25..29)
    grp_lo := [0, 0, 5, 8, 11, 18, 22, 25]
    grp_hi := [3, 5, 8, 11, 18, 22, 25, 30]
    for gi in 0..8 {
        var raw_grp := List[CpRange].New(a)
        for leaf in grp_lo[gi]..grp_hi[gi] {
            for r in gc_lists[leaf].Items() {
                try raw_grp.Push(r)
            }
        }
        gc_lists[30 + gi] = try CoalesceRanges(a, raw_grp.Items())
    }

    var gc_pool := List[u32].New(a)
    var gc_starts := List[u32].New(a)
    var gc_lens := List[u32].New(a)
    for gi in 0..NumGcTotal {
        try gc_starts.Push(Trunc[u32](gc_pool.Len()))
        rs := gc_lists[gi].Items()
        for r in rs {
            try gc_pool.Push(r.lo)
            try gc_pool.Push(r.hi)
        }
        try gc_lens.Push(Trunc[u32](rs.Len() * 2))
    }

    // Scripts & Script_Extensions.
    var sc_lists := List[List[CpRange]].New(a)
    var scx_lists := List[List[CpRange]].New(a)
    for _ in 0..num_scripts {
        try sc_lists.Push(List[CpRange].New(a))
        try scx_lists.Push(List[CpRange].New(a))
    }
    var cur_sc := sc[0]
    var sc_lo: u32 = 0
    for cp in 1..NumCodePoints {
        if sc[cp] != cur_sc {
            try sc_lists[int(cur_sc)].Push(CpRange(lo: sc_lo, hi: Trunc[u32](cp - 1)))
            cur_sc = sc[cp]
            sc_lo = Trunc[u32](cp)
        }
    }
    try sc_lists[int(cur_sc)].Push(CpRange(lo: sc_lo, hi: 0x10FFFF))

    // For Scx: iterate codepoints, if scx_of[cp] < 0 add to sc[cp], else add to each script in scx_rules[scx_of[cp]].
    // Coalesce each script's Scx list afterwards for compact storage.
    var scx_raw_lists := List[List[CpRange]].New(a)
    for _ in 0..num_scripts {
        try scx_raw_lists.Push(List[CpRange].New(a))
    }
    var cp_iter := 0
    for cp_iter < NumCodePoints {
        if scx_of[cp_iter] >= 0 {
            r_idx := scx_of[cp_iter]
            var run_end := cp_iter
            for run_end + 1 < NumCodePoints && scx_of[run_end + 1] == r_idx {
                run_end = run_end + 1
            }
            rng := CpRange(lo: Trunc[u32](cp_iter), hi: Trunc[u32](run_end))
            for sid in scx_rules[int(r_idx)].scripts.Items() {
                try scx_raw_lists[int(sid)].Push(rng)
            }
            cp_iter = run_end + 1
        } else {
            s_id := sc[cp_iter]
            var run_end := cp_iter
            for run_end + 1 < NumCodePoints && scx_of[run_end + 1] < 0 && sc[run_end + 1] == s_id {
                run_end = run_end + 1
            }
            try scx_raw_lists[int(s_id)].Push(CpRange(lo: Trunc[u32](cp_iter), hi: Trunc[u32](run_end)))
            cp_iter = run_end + 1
        }
    }
    for si in 0..num_scripts {
        scx_lists[si] = try CoalesceRanges(a, scx_raw_lists[si].Items())
    }

    var sc_pool := List[u32].New(a)
    var sc_starts := List[u32].New(a)
    var sc_lens := List[u32].New(a)
    var scx_pool := List[u32].New(a)
    var scx_starts := List[u32].New(a)
    var scx_lens := List[u32].New(a)
    for si in 0..num_scripts {
        try sc_starts.Push(Trunc[u32](sc_pool.Len()))
        rs1 := sc_lists[si].Items()
        for r in rs1 {
            try sc_pool.Push(r.lo)
            try sc_pool.Push(r.hi)
        }
        try sc_lens.Push(Trunc[u32](rs1.Len() * 2))

        try scx_starts.Push(Trunc[u32](scx_pool.Len()))
        rs2 := scx_lists[si].Items()
        for r in rs2 {
            try scx_pool.Push(r.lo)
            try scx_pool.Push(r.hi)
        }
        try scx_lens.Push(Trunc[u32](rs2.Len() * 2))
    }

    // Binary properties pool.
    var bin_pool := List[u32].New(a)
    var bin_starts := List[u32].New(a)
    var bin_lens := List[u32].New(a)
    for bi in 0..NumBinProps {
        try bin_starts.Push(Trunc[u32](bin_pool.Len()))
        rs := try BuildMaskRanges(a, props[..], bi)
        for r in rs.Items() {
            try bin_pool.Push(r.lo)
            try bin_pool.Push(r.hi)
        }
        try bin_lens.Push(Trunc[u32](rs.Len() * 2))
    }

    // 11. Emit deterministic pure-LF mk fmt-clean tables.mk.
    var out := Text.New(a)
    var w := out.Writer()
    w.Str("// Why: Stores generated Unicode Character Database (UCD 17.0.0) range, case-mapping, alias, and emoji-sequence tables for `oct_base.unicode`.\n") else { fail OutOfMemory }
    w.Str("// What: Internal constant tables (`UnicodeVersion`, `IdStartRanges`, `IdContinueRanges`, `Ccc*`, `LowerMap*`, `UpperMap*`, `SimpleUpper*`, `CaseFold*`, `Gc*`, `Script*`, `Scx*`, `BinProp*`, `StringPropNames`, `BasicEmojiRanges`, `Emoji*`).\n") else { fail OutOfMemory }
    w.Str("// How: Sorted flat `[lo, hi]` code-point range arrays, key/value lookup arrays, and packed multi-codepoint tables consumed via binary search in `unicode.mk`.\n\n") else { fail OutOfMemory }
    w.Str("// Code generated by `oct_ci ucd` from engine/base/data/ucd/. DO NOT EDIT.\n") else { fail OutOfMemory }
    w.Str("// UCD version: 17.0.0 (matching test262@2e58f87d).\n\n") else { fail OutOfMemory }
    w.Str("const UnicodeVersion: str = \"17.0.0\"\n\n") else { fail OutOfMemory }

    WriteRanges(a, mut w, "IdStartRanges", id_start_rs.Items()) else { fail OutOfMemory }
    w.Str("\n") else { fail OutOfMemory }
    WriteRanges(a, mut w, "IdContinueRanges", id_cont_rs.Items()) else { fail OutOfMemory }
    w.Str("\n") else { fail OutOfMemory }
    WriteRanges(a, mut w, "CccNonZeroRanges", ccc_nz_raw.Items()) else { fail OutOfMemory }
    w.Str("\n") else { fail OutOfMemory }
    WriteRanges(a, mut w, "Ccc230Ranges", ccc_230_raw.Items()) else { fail OutOfMemory }
    w.Str("\n") else { fail OutOfMemory }

    // Case mapping tables.
    var l_keys := List[u32].New(a)
    var l_vals := List[u64].New(a)
    for e in lower_entries.Items() {
        try l_keys.Push(e.cp)
        try l_vals.Push(e.packed)
    }
    WriteU32List(mut w, "LowerMapKeys", l_keys.Items()) else { fail OutOfMemory }
    w.Str("\n") else { fail OutOfMemory }
    WriteU64List(mut w, "LowerMapVals", l_vals.Items()) else { fail OutOfMemory }
    w.Str("\n") else { fail OutOfMemory }

    var u_keys := List[u32].New(a)
    var u_vals := List[u64].New(a)
    for e in upper_entries.Items() {
        try u_keys.Push(e.cp)
        try u_vals.Push(e.packed)
    }
    WriteU32List(mut w, "UpperMapKeys", u_keys.Items()) else { fail OutOfMemory }
    w.Str("\n") else { fail OutOfMemory }
    WriteU64List(mut w, "UpperMapVals", u_vals.Items()) else { fail OutOfMemory }
    w.Str("\n") else { fail OutOfMemory }

    var su_keys := List[u32].New(a)
    var su_vals := List[u32].New(a)
    for e in simple_upper_entries.Items() {
        try su_keys.Push(e.cp)
        try su_vals.Push(e.dst)
    }
    WriteU32List(mut w, "SimpleUpperKeys", su_keys.Items()) else { fail OutOfMemory }
    w.Str("\n") else { fail OutOfMemory }
    WriteU32List(mut w, "SimpleUpperVals", su_vals.Items()) else { fail OutOfMemory }
    w.Str("\n") else { fail OutOfMemory }

    var cf_keys := List[u32].New(a)
    var cf_vals := List[u32].New(a)
    for e in cf_simple.Items() {
        try cf_keys.Push(e.cp)
        try cf_vals.Push(e.dst)
    }
    WriteU32List(mut w, "CaseFoldKeys", cf_keys.Items()) else { fail OutOfMemory }
    w.Str("\n") else { fail OutOfMemory }
    WriteU32List(mut w, "CaseFoldVals", cf_vals.Items()) else { fail OutOfMemory }
    w.Str("\n") else { fail OutOfMemory }

    // General_Category alias and range tables.
    var gc_anames := List[str].New(a)
    var gc_aids := List[u16].New(a)
    for ap in gc_aliases.Items() {
        try gc_anames.Push(ap.name)
        try gc_aids.Push(ap.id)
    }
    WriteStrList(mut w, "GcAliasNames", gc_anames.Items()) else { fail OutOfMemory }
    w.Str("\n") else { fail OutOfMemory }
    WriteU16List(mut w, "GcAliasIds", gc_aids.Items()) else { fail OutOfMemory }
    w.Str("\n") else { fail OutOfMemory }
    WriteU32List(mut w, "GcRangeStarts", gc_starts.Items()) else { fail OutOfMemory }
    w.Str("\n") else { fail OutOfMemory }
    WriteU32List(mut w, "GcRangeLens", gc_lens.Items()) else { fail OutOfMemory }
    w.Str("\n") else { fail OutOfMemory }
    WriteU32List(mut w, "GcRangePool", gc_pool.Items()) else { fail OutOfMemory }
    w.Str("\n") else { fail OutOfMemory }

    // Script & Script_Extensions alias and range tables.
    var sc_anames := List[str].New(a)
    var sc_aids := List[u16].New(a)
    for ap in sc_aliases.Items() {
        try sc_anames.Push(ap.name)
        try sc_aids.Push(ap.id)
    }
    WriteStrList(mut w, "ScriptAliasNames", sc_anames.Items()) else { fail OutOfMemory }
    w.Str("\n") else { fail OutOfMemory }
    WriteU16List(mut w, "ScriptAliasIds", sc_aids.Items()) else { fail OutOfMemory }
    w.Str("\n") else { fail OutOfMemory }
    WriteU32List(mut w, "ScriptRangeStarts", sc_starts.Items()) else { fail OutOfMemory }
    w.Str("\n") else { fail OutOfMemory }
    WriteU32List(mut w, "ScriptRangeLens", sc_lens.Items()) else { fail OutOfMemory }
    w.Str("\n") else { fail OutOfMemory }
    WriteU32List(mut w, "ScriptRangePool", sc_pool.Items()) else { fail OutOfMemory }
    w.Str("\n") else { fail OutOfMemory }
    WriteU32List(mut w, "ScxRangeStarts", scx_starts.Items()) else { fail OutOfMemory }
    w.Str("\n") else { fail OutOfMemory }
    WriteU32List(mut w, "ScxRangeLens", scx_lens.Items()) else { fail OutOfMemory }
    w.Str("\n") else { fail OutOfMemory }
    WriteU32List(mut w, "ScxRangePool", scx_pool.Items()) else { fail OutOfMemory }
    w.Str("\n") else { fail OutOfMemory }

    // Binary property alias and range tables.
    var bp_anames := List[str].New(a)
    var bp_aids := List[u16].New(a)
    for ap in bin_aliases.Items() {
        try bp_anames.Push(ap.name)
        try bp_aids.Push(ap.id)
    }
    WriteStrList(mut w, "BinPropAliasNames", bp_anames.Items()) else { fail OutOfMemory }
    w.Str("\n") else { fail OutOfMemory }
    WriteU16List(mut w, "BinPropAliasIds", bp_aids.Items()) else { fail OutOfMemory }
    w.Str("\n") else { fail OutOfMemory }
    WriteU32List(mut w, "BinPropRangeStarts", bin_starts.Items()) else { fail OutOfMemory }
    w.Str("\n") else { fail OutOfMemory }
    WriteU32List(mut w, "BinPropRangeLens", bin_lens.Items()) else { fail OutOfMemory }
    w.Str("\n") else { fail OutOfMemory }
    WriteU32List(mut w, "BinPropRangePool", bin_pool.Items()) else { fail OutOfMemory }
    w.Str("\n") else { fail OutOfMemory }

    // Properties of Strings (ECMA-262 Table 67).
    var sp_names := List[str].New(a)
    for spn in StringPropOrder {
        try sp_names.Push(spn)
    }
    WriteStrList(mut w, "StringPropNames", sp_names.Items()) else { fail OutOfMemory }
    w.Str("\n") else { fail OutOfMemory }
    WriteRanges(a, mut w, "BasicEmojiRanges", basic_emoji_coalesced.Items()) else { fail OutOfMemory }
    w.Str("\n") else { fail OutOfMemory }
    WriteU32List(mut w, "EmojiPropSeqFirst", emoji_prop_first.Items()) else { fail OutOfMemory }
    w.Str("\n") else { fail OutOfMemory }
    WriteU32List(mut w, "EmojiPropSeqCount", emoji_prop_count.Items()) else { fail OutOfMemory }
    w.Str("\n") else { fail OutOfMemory }
    WriteU32List(mut w, "EmojiSeqStarts", emoji_starts.Items()) else { fail OutOfMemory }
    w.Str("\n") else { fail OutOfMemory }
    WriteU32List(mut w, "EmojiSeqPool", emoji_pool.Items()) else { fail OutOfMemory }

    return out.Done()
}
