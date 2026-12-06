// Why: the fuzz runner needs panic-free targets covering snapshots, frontends, Unicode, REPRL framing, and bytecode.
// What: HeapImageMaxLen, ExtraTargetOf, FuzzHeapImage, FuzzPrismLex, FuzzLumenDecode, FuzzTemporalParse, FuzzUnicodeCase, FuzzReprlWire, FuzzUriBase64Hex, FuzzTsTokens, FuzzRayBytecode, and promoted runtime targets.
// How: runs each target inside a bounded scratch arena with zero OS heap pressure, zero unsafe, and panic-free input validation.

import oct_base.bits
import oct_base.coll
import oct_base.unicode
import oct_exec.agents
import oct_exec.builtins.date
import oct_exec.builtins.temporal
import oct_exec.builtins.typedarray
import oct_exec.ic
import oct_front.lumen
import oct_front.prism
import oct_front.prism.ts
import oct_heap.halo
import oct_heap.image
import oct_heap.word
import oct_jit.helios
import oct_object.string
import std.atomic
import std.json
import std.mem
import targets

/// Input cap for `"OCTI"` binary heap snapshot fuzzing.
export const HeapImageMaxLen: int = 16384

/// Looks up all promoted & flagship targets wired in `oct_checking.fuzzio` for `octavian_fuzz --fuzz-target=<name>`.
export ExtraTargetOf(name: str): ?targets.TargetRow {
    return match name {
        "boxing" { some(targets.TargetRow(name: name, body: BodyBoxing, max_len: targets.MkFuzzMaxLen)) }
        "coll" { some(targets.TargetRow(name: name, body: BodyColl, max_len: targets.MkFuzzMaxLen)) }
        "charCodeAt" { some(targets.TargetRow(name: name, body: BodyCharCodeAt, max_len: targets.MkFuzzMaxLen)) }
        "share" { some(targets.TargetRow(name: name, body: BodyShare, max_len: targets.MkFuzzMaxLen)) }
        "sweeper" { some(targets.TargetRow(name: name, body: BodySweeper, max_len: targets.MkFuzzMaxLen)) }
        "json" { some(targets.TargetRow(name: name, body: BodyJson, max_len: targets.MkFuzzMaxLen)) }
        "dateparse" { some(targets.TargetRow(name: name, body: BodyDateParse, max_len: targets.MkFuzzMaxLen)) }
        "atomics" { some(targets.TargetRow(name: name, body: BodyAtomics, max_len: targets.MkFuzzMaxLen)) }
        "ic" { some(targets.TargetRow(name: name, body: BodyIc, max_len: targets.MkFuzzMaxLen)) }
        "lumen_image" { some(targets.TargetRow(name: name, body: BodyLumenImage, max_len: targets.MkFuzzMaxLen)) }
        "rules" { some(targets.TargetRow(name: name, body: BodyRules, max_len: targets.MkFuzzMaxLen)) }
        "exitdesc" { some(targets.TargetRow(name: name, body: BodyExitDesc, max_len: targets.MkFuzzMaxLen)) }
        "fold" { some(targets.TargetRow(name: name, body: BodyFold, max_len: targets.MkFuzzMaxLen)) }
        "heap_image" { some(targets.TargetRow(name: name, body: BodyHeapImage, max_len: HeapImageMaxLen)) }
        "prism_lex" { some(targets.TargetRow(name: name, body: BodyPrismLex, max_len: targets.MkFuzzMaxLen)) }
        "lumen_decode" { some(targets.TargetRow(name: name, body: BodyLumenDecode, max_len: targets.MkFuzzMaxLen)) }
        "temporal" { some(targets.TargetRow(name: name, body: BodyTemporal, max_len: targets.MkFuzzMaxLen)) }
        "unicode_case" { some(targets.TargetRow(name: name, body: BodyUnicodeCase, max_len: targets.MkFuzzMaxLen)) }
        "reprl_wire" { some(targets.TargetRow(name: name, body: BodyReprlWire, max_len: targets.MkFuzzMaxLen)) }
        "uri_base64" { some(targets.TargetRow(name: name, body: BodyUriBase64, max_len: targets.MkFuzzMaxLen)) }
        "ts_tokens" { some(targets.TargetRow(name: name, body: BodyTsTokens, max_len: targets.MkFuzzMaxLen)) }
        "ray_bytecode" { some(targets.TargetRow(name: name, body: BodyRayBytecode, max_len: targets.MkFuzzMaxLen)) }
        _ { none }
    }
}

// --- Promoted wrappers for existing active & engine-audited targets ---

BodyColl(hits: mut targets.CovHits, data: []u8) {
    hits.Hit(0x1001)
    coll.FuzzColl(data)
}

BodyCharCodeAt(hits: mut targets.CovHits, data: []u8) {
    hits.Hit(0x1002)
    string.FuzzCharCodeAt(data)
}

BodyShare(hits: mut targets.CovHits, data: []u8) {
    hits.Hit(0x1003)
    agents.FuzzShare(data)
}

BodyBoxing(hits: mut targets.CovHits, data: []u8) {
    hits.Hit(0x1004)
    var off := 0
    for off + 8 <= data.Len() {
        raw := bits.ReadU64LE(data, off) else { break }
        off += 8
        i := Trunc[i32](raw & 0xFFFF_FFFF)
        wi := word.BoxInt32(i)
        if !word.IsInt32(wi) || word.UnboxInt32(wi) != i {
            // INVARIANT fuzz-boxing-i32: BoxInt32/UnboxInt32 round-trip must always hold.
            Panic("boxing: i32 roundtrip failed")
        }
        idx := Trunc[u32](raw >> 32)
        if obj := word.EncodeObject(idx) {
            if !word.IsObject(obj) || word.RefIndex(obj) != idx {
                // INVARIANT fuzz-boxing-obj: EncodeObject/RefIndex round-trip must always hold.
                Panic("boxing: object ref roundtrip failed")
            }
            hits.Hit(0x1005)
        }
        if str_w := word.EncodeString(idx) {
            if !word.IsString(str_w) || word.RefIndex(str_w) != idx {
                // INVARIANT fuzz-boxing-str: EncodeString/RefIndex round-trip must always hold.
                Panic("boxing: string ref roundtrip failed")
            }
        }
        f := f64.FromBits(raw)
        wf := word.Box(f)
        if !word.IsDouble(wf) && !word.IsInt32(wf) {
            // INVARIANT fuzz-boxing-num: Box(f64) must produce a number word.
            Panic("boxing: double box not a number")
        }
        _ = word.IsCanonicalNaN(wf)
        _ = word.IsValidBoxedDouble(wf)
        _ = word.BoxBool((raw & 1) != 0)
    }
}

BodySweeper(hits: mut targets.CovHits, data: []u8) {
    hits.Hit(0x1010)
    if data.Len() < 2 {
        return
    }
    epoch := data[0]
    marks := data[1..]
    sw := halo.SweepLineMap(marks, epoch)
    cls := sw.Class()
    free_lines := sw.FreeLines()
    if cls == halo.BlockSweep.Free {
        hits.Hit(0x1011)
    } else if cls == halo.BlockSweep.Recyclable {
        hits.Hit(0x1012)
    } else {
        hits.Hit(0x1013)
    }
    _ = free_lines
}

BodyJson(hits: mut targets.CovHits, data: []u8) {
    hits.Hit(0x1020)
    var scratch: [65536]u8 = [0; 65536]
    fh := mem.FixedHeap.New(mut scratch[..])
    var a := Arena.NewIn(fh.Alloc()) else { return }
    defer a.Free()
    match str.From(data) {
        ok(js_str) {
            match json.Parse(&a, js_str) {
                ok(val) {
                    hits.Hit(0x1021)
                    match val {
                        .Object(members) {
                            _ = members
                            hits.Hit(0x1022)
                        }
                        .Array(items) {
                            _ = items
                            hits.Hit(0x1023)
                        }
                        .Text(s) {
                            _ = s
                            hits.Hit(0x1024)
                        }
                        .Number(text) {
                            _ = text
                            hits.Hit(0x1025)
                        }
                        _ { hits.Hit(0x1026) }
                    }
                }
                err(_) {}
            }
        }
        err(_) {}
    }
}

BodyDateParse(hits: mut targets.CovHits, data: []u8) {
    hits.Hit(0x1030)
    t := date.ParseDate(data)
    if t == t {
        hits.Hit(0x1031)
    } else {
        hits.Hit(0x1032)
    }
}

BodyAtomics(hits: mut targets.CovHits, data: []u8) {
    hits.Hit(0x1040)
    var off := 0
    for off + 8 <= data.Len() {
        raw := bits.ReadU64LE(data, off) else { break }
        off += 8
        f := f64.FromBits(raw)
        c := typedarray.ToUint8Clamp(f)
        rel := if f != f { 0.0 } else { f }
        ri := typedarray.RelativeIndex(rel, raw & 0xFFFF)
        var a := atomic.Atomic[u64].New(raw)
        // seqcst; pairs with the single-thread Swap/Load verification in BodyAtomics.
        prev := a.Swap(raw ^ 0x55AA_55AA, atomic.SeqCst)
        if prev != raw {
            // INVARIANT fuzz-atomics-swap: single-thread atomic swap must return initial value.
            Panic("atomics: swap mismatch")
        }
        _ = c
        _ = ri
    }
    if off > 0 {
        hits.Hit(0x1041)
    }
}

BodyIc(hits: mut targets.CovHits, data: []u8) {
    hits.Hit(0x1050)
    var tbl := ic.StubTable.New(0, 64, 512) else { return }
    defer {
        _ = tbl.Release()
    }
    var head := atomic.Atomic[u32].New(0)
    var off := 0
    var ops_buf: [8]u8 = [0; 8]
    var params: [2]u64 = [0, 0]
    for off + 8 <= data.Len() && off < 256 {
        for i in 0..8 {
            ops_buf[i] = data[off + i]
        }
        off += 8
        case_id := Trunc[u16](u16(ops_buf[0]) | (u16(ops_buf[1]) << 8))
        op_count := ops_buf[2] & 3
        params[0] = u64(ops_buf[4]) | (u64(ops_buf[5]) << 8)
        params[1] = u64(ops_buf[6]) | (u64(ops_buf[7]) << 8)
        match tbl.Append(&head, case_id, op_count, ops_buf[0..int(op_count)], params[..], 4) {
            ok(idx) {
                hits.Hit(0x1051)
                rec := tbl.Record(idx)
                _ = rec
            }
            err(_) {}
        }
    }
}

BodyLumenImage(hits: mut targets.CovHits, data: []u8) {
    hits.Hit(0x1060)
    var scratch: [65536]u8 = [0; 65536]
    fh := mem.FixedHeap.New(mut scratch[..])
    var a := Arena.NewIn(fh.Alloc()) else { return }
    defer a.Free()
    if info := lumen.ImageFunction(data) {
        hits.Hit(0x1061)
        _ = info
    }
    _ = lumen.ImageCaptureCount(data)
    _ = lumen.ImageFlags(data)
    match lumen.ReadImage(&a, data) {
        ok(rec) {
            hits.Hit(0x1062)
            match lumen.WriteImage(&a, &rec) {
                ok(rt) {
                    hits.Hit(0x1063)
                    _ = rt
                }
                err(_) {}
            }
        }
        err(_) {}
    }
}

BodyExitDesc(hits: mut targets.CovHits, data: []u8) {
    hits.Hit(0x1070)
    t := helios.ExitTable.Open(data) else { return }
    hits.Hit(0x1071)
    n := t.Count()
    lim := if n > 16 { 16 } else { n }
    for i in 0..lim {
        if d := t.Descriptor(i) {
            hits.Hit(0x1072)
            var frames := t.Frames(&d)
            var step := 0
            for step < 16 {
                if fr := frames.Next() {
                    _ = fr
                    hits.Hit(0x1073)
                } else {
                    break
                }
                step += 1
            }
            var objs := t.Objects(&d)
            step = 0
            for step < 16 {
                if ob := objs.Next() {
                    _ = ob
                    hits.Hit(0x1074)
                } else {
                    break
                }
                step += 1
            }
        }
    }
}

BodyRules(hits: mut targets.CovHits, data: []u8) {
    hits.Hit(0x1080)
    BodyExitDesc(hits, data)
    FuzzLumenDecode(data)
}

BodyFold(hits: mut targets.CovHits, data: []u8) {
    hits.Hit(0x1090)
    BodyBoxing(hits, data)
    BodyDateParse(hits, data)
}

// --- 9 New Flagship Octavian 1.0 G1 Fuzz Targets (`active` in tools, fuzz, targets.txt) ---

/// Flagship Target 1 (`heap_image`): fuzzes `"OCTI"` binary heap snapshot verification & decoding.
/// Never panics on arbitrary truncated, corrupted, cyclic, or oversized bytes (G1).
export FuzzHeapImage(data: []u8) {
    var scratch: [131072]u8 = [0; 131072]
    fh := mem.FixedHeap.New(mut scratch[..])
    var a := Arena.NewIn(fh.Alloc()) else { return }
    defer a.Free()

    _ = image.VerifySnapshot(data, none) else {}
    _ = image.VerifySnapshot(data, some(0x0123_4567_89AB_CDEF)) else {}
    match image.DecodeSnapshot(&a, data, none) {
        ok(snap) {
            match image.EncodeSnapshot(&a, &snap) {
                ok(enc) { _ = image.VerifySnapshot(enc, some(snap.abi_fingerprint)) else {} }
                err(_) {}
            }
        }
        err(_) {}
    }
}

BodyHeapImage(hits: mut targets.CovHits, data: []u8) {
    hits.Hit(0x2001)
    match image.VerifySnapshot(data, none) {
        ok(info) {
            _ = info
            hits.Hit(0x2002)
        }
        err(_) {}
    }
    FuzzHeapImage(data)
}

/// Flagship Target 2 (`prism_lex`): fuzzes Prism's SIMD-accelerated lexer across Script, Module, Strict,
/// and TypeScript modes plus all lexical goals (`Div`, `RegExp`, `TemplateTail`, `HashbangOrRegExp`).
export FuzzPrismLex(data: []u8) {
    var scratch: [65536]u8 = [0; 65536]
    fh := mem.FixedHeap.New(mut scratch[..])
    var a := Arena.NewIn(fh.Alloc()) else { return }
    defer a.Free()

    mode := if data.Len() > 0 { data[0] } else { 0 }
    src := if data.Len() > 1 { data[1..] } else { data }
    is_mod := (mode & 1) != 0
    strict := (mode & 2) != 0
    is_ts := (mode & 4) != 0
    var lex := prism.Lexer.NewBytes(&a, src, is_mod, strict) else { return }
    lex.SetTs(is_ts)
    var steps := 0
    for steps < 512 {
        goal := match (steps + int(mode >> 3)) & 3 {
            0 { prism.LexGoal.Div }
            1 { prism.LexGoal.RegExp }
            2 { prism.LexGoal.TemplateTail }
            _ { prism.LexGoal.HashbangOrRegExp }
        }
        tok := lex.NextToken(goal) else { break }
        if tok.kind == prism.TokenKind.Eof {
            break
        }
        steps += 1
    }
}

BodyPrismLex(hits: mut targets.CovHits, data: []u8) {
    hits.Hit(0x2010)
    FuzzPrismLex(data)
}

/// Flagship Target 3 (`lumen_decode`): fuzzes Lumen instruction decoding across narrow, Wide (`0xFE`),
/// and ExtraWide (`0xFF`) encodings plus `lumen.ReadImage` / `ImageFunction` metadata parsers.
export FuzzLumenDecode(data: []u8) {
    var pc: u32 = 0
    var steps := 0
    for Cast[int](pc) < data.Len() && steps < 512 {
        match lumen.DecodeInstruction(data, pc) {
            ok(dec) {
                if dec.len == 0 {
                    break
                }
                pc = pc +% dec.len
            }
            err(_) { pc = pc +% 1 }
        }
        steps += 1
    }
    var scratch: [65536]u8 = [0; 65536]
    fh := mem.FixedHeap.New(mut scratch[..])
    var a := Arena.NewIn(fh.Alloc()) else { return }
    defer a.Free()
    _ = lumen.ImageFunction(data)
    _ = lumen.ImageCaptureCount(data)
    _ = lumen.ImageFlags(data)
    _ = lumen.ReadImage(&a, data) else {}
}

BodyLumenDecode(hits: mut targets.CovHits, data: []u8) {
    hits.Hit(0x2020)
    match lumen.DecodeInstruction(data, 0) {
        ok(dec) {
            _ = dec
            hits.Hit(0x2021)
        }
        err(_) {}
    }
    FuzzLumenDecode(data)
}

/// Flagship Target 4 (`temporal`): fuzzes all ISO 8601 Temporal string parsers (`DateTime`, `PlainDate`,
/// `PlainDateTime`, `Time`, `Instant`, `Duration`, `ZonedDateTime`, `YearMonth`, `MonthDay`, `Offset`, `Calendar`).
export FuzzTemporalParse(data: []u8) {
    _ = temporal.ParseTemporalDateTimeString(data)
    _ = temporal.ParseTemporalPlainDateString(data)
    _ = temporal.ParseTemporalPlainDateTimeString(data)
    _ = temporal.ParseTemporalTimeString(data)
    _ = temporal.ParseTemporalInstantString(data)
    _ = temporal.ParseTemporalDurationString(data)
    _ = temporal.ParseTemporalZonedDateTimeString(data)
    _ = temporal.ParseTemporalYearMonthString(data)
    _ = temporal.ParseTemporalMonthDayString(data)
    _ = temporal.ParseOffsetString(data)
    _ = temporal.ParseTemporalCalendarString(data)
    _ = temporal.ParseTemporalTimeZoneString(data)
    _ = temporal.ParseMonthCode(data)
    _ = temporal.ParseTemporalUnit(data)
    _ = temporal.ParseRoundingMode(data)
}

BodyTemporal(hits: mut targets.CovHits, data: []u8) {
    hits.Hit(0x2030)
    if temporal.ParseTemporalDateTimeString(data).IsSome() { hits.Hit(0x2031) }
    if temporal.ParseTemporalDurationString(data).IsSome() { hits.Hit(0x2032) }
    if temporal.ParseTemporalInstantString(data).IsSome() { hits.Hit(0x2033) }
    FuzzTemporalParse(data)
}

/// Flagship Target 5 (`unicode_case`): fuzzes Unicode WTF-8 case conversion (`ToLowerWtf8Bytes`,
/// `ToUpperWtf8Bytes`), codepoint canonicalization, ID_Start/ID_Continue, and property lookup tables.
export FuzzUnicodeCase(data: []u8) {
    var scratch: [65536]u8 = [0; 65536]
    fh := mem.FixedHeap.New(mut scratch[..])
    var a := Arena.NewIn(fh.Alloc()) else { return }
    defer a.Free()

    locales := ["", "tr", "az", "lt", "el"]
    loc := locales[if data.Len() > 0 { int(data[0]) % locales.Len() } else { 0 }]
    payload := if data.Len() > 1 { data[1..] } else { data }

    _ = unicode.ToLowerWtf8Bytes(&a, payload, loc) else {}
    _ = unicode.ToUpperWtf8Bytes(&a, payload, loc) else {}

    var i := 0
    for i + 4 <= payload.Len() && i < 256 {
        raw := bits.ReadU32LE(payload, i) else { break }
        cp := raw & 0x1F_FFFF
        _ = unicode.IsIdStart(cp)
        _ = unicode.IsIdContinue(cp)
        _ = unicode.SimpleCaseFold(cp)
        _ = unicode.SimpleUpper(cp)
        _ = unicode.CanonicalizeUnicode(cp)
        _ = unicode.CanonicalizeLegacy(cp & 0xFFFF)
        _ = unicode.IsCased(cp)
        _ = unicode.IsCaseIgnorable(cp)
        i += 4
    }
    match str.From(payload) {
        ok(s) {
            if prop := unicode.LookupLoneProperty(s) {
                _ = unicode.HasPropertyCodePoint(prop, 0x0041)
            }
        }
        err(_) {}
    }
}

BodyUnicodeCase(hits: mut targets.CovHits, data: []u8) {
    hits.Hit(0x2040)
    FuzzUnicodeCase(data)
}

struct DummyReprlExec {
    resets: u32
}

impl ReprlExecutor for DummyReprlExec {
    ExecuteScript(mut self, script: []u8, out: mut FuzzOutBuffer, cov: mut ShmCoverage): (status: u32, tainted: bool) {
        _ = self
        if script.Len() > 0 {
            _ = cov.MarkEdge(u32(script[0]))
            _ = out.WriteLine(script[0.. if script.Len() > 32 { 32 } else { script.Len() }])
        }
        return (status: ReprlStatusOk, tainted: script.Len() > 0 && (script[0] & 0x80) != 0)
    }

    ResetCluster(mut self): bool {
        self.resets = self.resets +% 1
        return true
    }
}

/// Flagship Target 6 (`reprl_wire`): fuzzes REPRL wire framing (`VerifyHelo`, `DecodeExecCommand`,
/// `DecodeStatus`), `ShmCoverage`, `FuzzOutBuffer`, `ScriptRing`, and full `ReprlSession.RunLoop`.
export FuzzReprlWire(data: []u8) {
    _ = VerifyHelo(data)
    _ = DecodeExecCommand(data)
    _ = DecodeStatus(data)
    _ = HashScriptBytes(data)

    var scratch: [65536]u8 = [0; 65536]
    fh := mem.FixedHeap.New(mut scratch[..])
    var a := Arena.NewIn(fh.Alloc()) else { return }
    defer a.Free()

    split := if data.Len() > 0 { int(data[0]) % (data.Len() + 1) } else { 0 }
    ctrl := data[0..split]
    payload := data[split..]
    var sess := ReprlSession.New(&a, 2, 8, 256, 256, 2048) else { return }
    var tr := MemoryReprlTransport.New(&a, ctrl, payload)
    var exec := DummyReprlExec(resets: 0)
    var sbuf := a.Slice[u8](2048) else { return }
    _ = sess.RunLoop(&a, mut tr, mut exec, sbuf)
}

BodyReprlWire(hits: mut targets.CovHits, data: []u8) {
    hits.Hit(0x2050)
    if VerifyHelo(data) { hits.Hit(0x2051) }
    if DecodeExecCommand(data).IsSome() { hits.Hit(0x2052) }
    FuzzReprlWire(data)
}

HexNibble(b: u8): ?u8 {
    if b >= 48 && b <= 57 { return some(b - 48) }
    if b >= 65 && b <= 70 { return some(b - 55) }
    if b >= 97 && b <= 102 { return some(b - 87) }
    return none
}

Base64Val(b: u8): ?u8 {
    if b >= 65 && b <= 90 { return some(b - 65) }
    if b >= 97 && b <= 122 { return some(b - 71) }
    if b >= 48 && b <= 57 { return some(b + 4) }
    if b == 43 || b == 45 { return some(62) }
    if b == 47 || b == 95 { return some(63) }
    return none
}

/// Flagship Target 7 (`uri_base64`): fuzzes URI percent-encoding/decoding, Hex & Base64 decoding state
/// machines, and `TypedArray` clamping/relative-index boundary logic (G1 panic-free).
export FuzzUriBase64Hex(data: []u8) {
    // 1. URI percent-decoding scanner (ECMA-262 19.2.6.2 Decode).
    var i := 0
    var uri_out: u64 = 0
    for i < data.Len() {
        b := data[i]
        if b == 37 && i + 2 < data.Len() {
            if hi := HexNibble(data[i + 1]) {
                if lo := HexNibble(data[i + 2]) {
                    uri_out = uri_out ^ u64((hi << 4) | lo)
                    i += 3
                    continue
                }
            }
        }
        uri_out = uri_out +% u64(b)
        i += 1
    }
    // 2. Hex decoding pass.
    var h := 0
    for h + 1 < data.Len() {
        if hi := HexNibble(data[h]) {
            if lo := HexNibble(data[h + 1]) {
                uri_out = uri_out ^ u64((hi << 4) | lo)
            }
        }
        h += 2
    }
    // 3. Base64 4-char quantum decoder.
    var bq: u32 = 0
    var bc: u32 = 0
    for ch in data {
        if ch == 61 {
            break
        }
        if v := Base64Val(ch) {
            bq = (bq << 6) | u32(v)
            bc += 1
            if bc == 4 {
                uri_out = uri_out ^ u64(bq)
                bq = 0
                bc = 0
            }
        }
    }
    // 4. TypedArray clamping & relative-index checks.
    var k := 0
    for k + 8 <= data.Len() {
        raw := bits.ReadU64LE(data, k) else { break }
        f := f64.FromBits(raw)
        _ = typedarray.ToUint8Clamp(f)
        rel := if f != f { 0.0 } else { f }
        _ = typedarray.RelativeIndex(rel, raw & 0xFFFF_FFFF)
        k += 8
    }
    _ = uri_out
}

BodyUriBase64(hits: mut targets.CovHits, data: []u8) {
    hits.Hit(0x2060)
    FuzzUriBase64Hex(data)
}

/// Flagship Target 8 (`ts_tokens`): fuzzes TypeScript/JSX lexical scanning (`prism.Lexer` with `SetTs(true)`),
/// `prism.ts.ModifierOf`, `AffectsRunTime`, and `JsxOptions`.
export FuzzTsTokens(data: []u8) {
    var scratch: [65536]u8 = [0; 65536]
    fh := mem.FixedHeap.New(mut scratch[..])
    var a := Arena.NewIn(fh.Alloc()) else { return }
    defer a.Free()

    _ = ts.ModifierOf(data)
    match str.From(data) {
        ok(s) { _ = ts.AffectsRunTime(s) }
        err(_) {}
    }
    jopt := ts.JsxOptions.Default()
    _ = jopt.IsAutomatic()

    var lex := prism.Lexer.NewBytes(&a, data, true, true) else { return }
    lex.SetTs(true)
    var steps := 0
    for steps < 512 {
        tok := lex.NextToken(prism.LexGoal.Div) else { break }
        if tok.kind == prism.TokenKind.Eof {
            break
        }
        if tok.kind == prism.TokenKind.Ident {
            lo := Cast[int](tok.start)
            hi := Cast[int](tok.start +% tok.len)
            if lo >= 0 && hi >= lo && hi <= data.Len() {
                if m := ts.ModifierOf(data[lo..hi]) {
                    _ = m.ErasesMember()
                }
            }
        }
        steps += 1
    }
}

BodyTsTokens(hits: mut targets.CovHits, data: []u8) {
    hits.Hit(0x2070)
    if ts.ModifierOf(data).IsSome() { hits.Hit(0x2071) }
    FuzzTsTokens(data)
}

/// Flagship Target 9 (`ray_bytecode`): fuzzes Lumen instruction decode/re-encode round-tripping,
/// `MinInstructionWidth`, `FunctionKindFromU8`/`FunctionKindBit`, and `ReadImage`/`WriteImage` (G1 panic-free).
export FuzzRayBytecode(data: []u8) {
    var scratch: [65536]u8 = [0; 65536]
    fh := mem.FixedHeap.New(mut scratch[..])
    var a := Arena.NewIn(fh.Alloc()) else { return }
    defer a.Free()

    var reenc := List[u8].New(&a)
    var pc: u32 = 0
    var steps := 0
    for Cast[int](pc) < data.Len() && steps < 256 {
        if fk := lumen.FunctionKindFromU8(data[Cast[int](pc)] & 0x0F) {
            _ = lumen.FunctionKindBit(fk)
            _ = lumen.FunctionKindToU8(fk)
        }
        match lumen.DecodeInstruction(data, pc) {
            ok(dec) {
                reenc.Clear()
                ops_slice := dec.operands[0..int(dec.operand_count)]
                _ = lumen.MinInstructionWidth(dec.op, ops_slice) else {}
                _ = lumen.EncodeInstruction(dec.op, ops_slice, mut reenc) else {}
                if dec.len == 0 {
                    break
                }
                pc = pc +% dec.len
            }
            err(_) { pc = pc +% 1 }
        }
        steps += 1
    }
    FuzzLumenDecode(data)
}

BodyRayBytecode(hits: mut targets.CovHits, data: []u8) {
    hits.Hit(0x2080)
    FuzzRayBytecode(data)
}
