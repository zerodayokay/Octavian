// Why: Parses `engine/capi/capi/api*.mk` into an `ApiModel` and validates C-form ABI types and widths.
// What: `HeaderError`, `ConstDecl`, `ParamDecl`, `ExportDecl`, `ApiModel`, `CProto`, `CliOpts`, `IsCFormType`, `MkTypeToC`, `MkTypeWidth`, `CTypeWidth`, `ReadApiSources`, and `ParseApiMk`.
// How: Reads `api.mk` and its modular sibling files in deterministic order, extracting `/// c:`, `/// c-inline:`, `/// c-sig:`, `export const`, and `export extern` declarations.

import std.fs

error BadArgs
error IoError
error ParseError
error HeaderStale
error CheckFailed
error ClangNotFound

type HeaderError = BadArgs | IoError | ParseError | HeaderStale | CheckFailed | ClangNotFound | OutOfMemory

const ByteTab: u8 = 9
const ByteLf: u8 = 10
const ByteCr: u8 = 13
const ByteSpace: u8 = 32
const ByteLParen: u8 = 40
const ByteRParen: u8 = 41
const ByteComma: u8 = 44
const ByteColon: u8 = 58
const ByteSemicolon: u8 = 59
const ByteEq: u8 = 61
const ByteStar: u8 = 42

struct ConstDecl {
    name: str
    c_type: str
    value: str
}

struct ParamDecl {
    name: str
    mk_type: str
    mk_c_type: str
    c_type: str
    width: int
}

struct ExportDecl {
    name: str
    ret_mk: str
    ret_c: str
    ret_width: int
    params: List[ParamDecl]
}

struct ApiModel {
    consts: List[ConstDecl]
    c_lines: List[str]
    c_inline_lines: List[str]
    exports: List[ExportDecl]
}

struct CProto {
    name: str
    ret_width: int
    param_widths: List[int]
}

struct CliOpts {
    mode: str
    api_path: str
    out_path: str
    mk_header_path: str
    clang_path: str
    show_help: bool
}

IsSpace(b: u8): bool {
    return b == ByteSpace || b == ByteTab || b == ByteCr
}

Trim(s: str): str from s {
    bs := s.AsBytes()
    var lo := 0
    var hi := bs.Len()
    for lo < hi && IsSpace(bs[lo]) {
        lo = lo + 1
    }
    for hi > lo && IsSpace(bs[hi - 1]) {
        hi = hi - 1
    }
    return s[lo..hi]
}

HasPrefix(s: str, prefix: str): bool {
    sb := s.AsBytes()
    pb := prefix.AsBytes()
    if sb.Len() < pb.Len() {
        return false
    }
    for i in 0..pb.Len() {
        if sb[i] != pb[i] {
            return false
        }
    }
    return true
}

HasSuffix(s: str, suffix: str): bool {
    sb := s.AsBytes()
    pb := suffix.AsBytes()
    if sb.Len() < pb.Len() {
        return false
    }
    off := sb.Len() - pb.Len()
    for i in 0..pb.Len() {
        if sb[off + i] != pb[i] {
            return false
        }
    }
    return true
}

Contains(haystack: str, needle: str): bool {
    hb := haystack.AsBytes()
    nb := needle.AsBytes()
    if nb.Len() == 0 {
        return true
    }
    if hb.Len() < nb.Len() {
        return false
    }
    limit := hb.Len() - nb.Len()
    for i in 0..(limit + 1) {
        var matched := true
        for j in 0..nb.Len() {
            if hb[i + j] != nb[j] {
                matched = false
                break
            }
        }
        if matched {
            return true
        }
    }
    return false
}

FindByte(s: str, target: u8): int {
    bs := s.AsBytes()
    for i in 0..bs.Len() {
        if bs[i] == target {
            return i
        }
    }
    return -1
}

FindLastByte(s: str, target: u8): int {
    bs := s.AsBytes()
    var i := bs.Len() - 1
    for i >= 0 {
        if bs[i] == target {
            return i
        }
        i = i - 1
    }
    return -1
}

/// Returns `true` iff Mk type spelling `ty` belongs to the C-form ABI type set.
IsCFormType(ty: str): bool {
    t := Trim(ty)
    if t == "" || t == "void" || t == "bool" {
        return true
    }
    if t == "u8" || t == "u16" || t == "u32" || t == "u64" || t == "uint" || t == "usize" {
        return true
    }
    if t == "i8" || t == "i16" || t == "i32" || t == "i64" || t == "int" {
        return true
    }
    if t == "f32" || t == "f64" {
        return true
    }
    if HasPrefix(t, "*") {
        var inner := Trim(t[1..t.AsBytes().Len()])
        if HasPrefix(inner, "mut ") {
            inner = Trim(inner[4..inner.AsBytes().Len()])
        }
        return inner.AsBytes().Len() > 0 && IsCFormType(inner)
    }
    return false
}

// Maps an Mk C-ABI type name to its C type spelling.
MkTypeToC(ty: str): str {
    t := Trim(ty)
    if t == "" || t == "void" {
        return "void"
    }
    if t == "u8" { return "uint8_t" }
    if t == "u16" { return "uint16_t" }
    if t == "u32" { return "uint32_t" }
    if t == "u64" { return "uint64_t" }
    if t == "i8" { return "int8_t" }
    if t == "i16" { return "int16_t" }
    if t == "i32" { return "int32_t" }
    if t == "i64" || t == "int" { return "int64_t" }
    if t == "uint" || t == "usize" { return "size_t" }
    if t == "f32" { return "float" }
    if t == "f64" { return "double" }
    if t == "bool" { return "bool" }
    if t == "*u8" || t == "*mut u8" { return "void *" }
    if HasPrefix(t, "*") || HasPrefix(t, "&") || HasPrefix(t, "mut ") {
        return "void *"
    }
    return "uint64_t"
}

// Returns the byte width on x86-64 for an Mk C-ABI type (0 for void).
MkTypeWidth(ty: str): int {
    t := Trim(ty)
    if t == "" || t == "void" { return 0 }
    if t == "u8" || t == "i8" || t == "bool" { return 1 }
    if t == "u16" || t == "i16" { return 2 }
    if t == "u32" || t == "i32" || t == "f32" { return 4 }
    if t == "u64" || t == "i64" || t == "int" || t == "uint" || t == "usize" || t == "f64" { return 8 }
    if HasPrefix(t, "*") || HasPrefix(t, "&") || HasPrefix(t, "mut ") { return 8 }
    return 8
}

IsIdentByte(b: u8): bool {
    return (b >= 48 && b <= 57) || (b >= 65 && b <= 90) || (b >= 97 && b <= 122) || b == 95
}

HasTypeToken(haystack: str, tok: str): bool {
    hb := haystack.AsBytes()
    tb := tok.AsBytes()
    if tb.Len() == 0 || hb.Len() < tb.Len() {
        return false
    }
    limit := hb.Len() - tb.Len()
    for i in 0..(limit + 1) {
        if i > 0 && IsIdentByte(hb[i - 1]) {
            continue
        }
        after := i + tb.Len()
        if after < hb.Len() && IsIdentByte(hb[after]) {
            continue
        }
        var matched := true
        for j in 0..tb.Len() {
            if hb[i + j] != tb[j] {
                matched = false
                break
            }
        }
        if matched {
            return true
        }
    }
    return false
}

// Replaces Windows backslashes with forward slashes for C #include paths.
SlashPath(a: &Arena, p: str): OutOfMemory!str from a {
    var out := Text.New(a)
    bs := p.AsBytes()
    for i in 0..bs.Len() {
        if bs[i] == 92 {
            try out.PushChar('/')
        } else {
            try out.PushChar(char(bs[i]))
        }
    }
    return out.Done()
}

// Returns the byte width on x86-64 for a C type spelling from octavianjs.h (0 for void, -1 if unknown).
CTypeWidth(ty: str): int {
    t := Trim(ty)
    if t == "" || t == "void" { return 0 }
    if Contains(t, "*") { return 8 }
    if HasTypeToken(t, "uint8_t") || HasTypeToken(t, "int8_t") || HasTypeToken(t, "bool") || HasTypeToken(t, "_Bool") || HasTypeToken(t, "char") { return 1 }
    if HasTypeToken(t, "uint16_t") || HasTypeToken(t, "int16_t") || HasTypeToken(t, "short") { return 2 }
    if HasTypeToken(t, "uint32_t") || HasTypeToken(t, "int32_t") || HasTypeToken(t, "float") || HasTypeToken(t, "int") { return 4 }
    if HasTypeToken(t, "uint64_t") || HasTypeToken(t, "int64_t") || HasTypeToken(t, "size_t") || HasTypeToken(t, "uintptr_t") || HasTypeToken(t, "intptr_t") || HasTypeToken(t, "double") { return 8 }
    return -1
}

// Returns true for internal runtime exports excluded from public octavian.h.
IsInternalExport(name: str): bool {
    return name == "MkPanicHook" || name == "oct_engine_main"
}

// Returns true for hosted Mk runtime start/stop exports emitted by Mk itself.
IsHostedRuntimeExport(name: str): bool {
    return name == "octavianjs_mk_start" || name == "octavianjs_mk_stop" || name == "octavianjs_static_mk_start" || name == "octavianjs_static_mk_stop"
}

// Returns true for GDB JIT debug interface symbols.
IsJitDebugExport(name: str): bool {
    return name == "__jit_debug_descriptor" || name == "__jit_debug_register_code"
}

// Converts a PascalCase Mk constant name (e.g. OctOutOfMemory) to C SCREAMING_SNAKE_CASE (OCT_OUT_OF_MEMORY).
PascalToScreamingSnake(a: &Arena, name: str): OutOfMemory!str from a {
    var out := Text.New(a)
    bs := name.AsBytes()
    for i in 0..bs.Len() {
        b := bs[i]
        if b >= 65 && b <= 90 {
            if i > 0 {
                try out.PushChar(char(95))
            }
            try out.PushChar(char(b))
        } else if b >= 97 && b <= 122 {
            try out.PushChar(char(b - 32))
        } else {
            try out.PushChar(char(b))
        }
    }
    return out.Done()
}

// Splits a C parameter like "const oct_engine_options *options" into (c_type, c_name).
SplitCParam(cp: str): (c_type: str, c_name: str) from cp {
    t := Trim(cp)
    sp := FindLastByte(t, ByteSpace)
    st := FindLastByte(t, ByteStar)
    var split := sp
    if st > split {
        split = st
    }
    if split < 0 || split + 1 >= t.AsBytes().Len() {
        return (c_type: t, c_name: "")
    }
    return (c_type: Trim(t[0..(split + 1)]), c_name: Trim(t[(split + 1)..t.AsBytes().Len()]))
}

// Reads `api_path` plus optional modular sibling files (`api_objects.mk`, `api_host.mk`) in deterministic order.
ReadApiSources(a: &Arena, io: Io, api_path: str): HeaderError!str from a {
    primary := fs.ReadText(a, io, api_path) else {
        fail IoError
    }
    if !HasSuffix(api_path, "api.mk") {
        return primary
    }
    dir_end := api_path.AsBytes().Len() - 6
    prefix := api_path[0..dir_end]
    var out := Text.New(a)
    try out.Push(primary)
    siblings: [2]str = ["api_objects.mk", "api_host.mk"]
    for sib in siblings {
        sib_path := try a.Fmt("{d}{s}", (d: prefix, s: sib))
        match fs.ReadText(a, io, sib_path) {
            ok(src) {
                try out.Push("\n")
                try out.Push(src)
            }
            err(_) {}
        }
    }
    return out.Done()
}

// Parses `engine/capi/capi/api*.mk` into `ApiModel`.
ParseApiMk(a: &Arena, src: str into a): HeaderError!ApiModel from a, src {
    var consts := List[ConstDecl].New(a)
    var c_lines := List[str].New(a)
    var c_inline_lines := List[str].New(a)
    var exports := List[ExportDecl].New(a)
    var pending_csig := ""

    bs := src.AsBytes()
    var pos := 0
    for pos < bs.Len() {
        var end := pos
        for end < bs.Len() && bs[end] != ByteLf {
            end = end + 1
        }
        line := Trim(src[pos..end])
        pos = end + 1

        if HasPrefix(line, "/// c-inline:") {
            try c_inline_lines.Push(Trim(line[13..line.AsBytes().Len()]))
            continue
        }
        if HasPrefix(line, "/// c-sig:") {
            pending_csig = Trim(line[10..line.AsBytes().Len()])
            continue
        }
        if HasPrefix(line, "/// c:") {
            try c_lines.Push(Trim(line[6..line.AsBytes().Len()]))
            continue
        }
        if HasPrefix(line, "export const Oct") {
            pending_csig = ""
            rest := line[13..line.AsBytes().Len()]
            colon := FindByte(rest, ByteColon)
            eq := FindByte(rest, ByteEq)
            if colon <= 0 || eq <= colon {
                fail ParseError
            }
            raw_name := Trim(rest[0..colon])
            c_name := try PascalToScreamingSnake(a, raw_name)
            mk_ty := Trim(rest[(colon + 1)..eq])
            val := Trim(rest[(eq + 1)..rest.AsBytes().Len()])
            try consts.Push(ConstDecl(name: c_name, c_type: MkTypeToC(mk_ty), value: val))
            continue
        }
        if HasPrefix(line, "export extern ") {
            var full := Text.New(a)
            first_part := line[14..line.AsBytes().Len()]
            try full.Push(first_part)
            var has_brace := Contains(first_part, "{")
            for !has_brace && pos < bs.Len() {
                var end2 := pos
                for end2 < bs.Len() && bs[end2] != ByteLf {
                    end2 = end2 + 1
                }
                next_line := Trim(src[pos..end2])
                pos = end2 + 1
                try full.Push(" ")
                try full.Push(next_line)
                if Contains(next_line, "{") {
                    has_brace = true
                }
            }
            rest := Trim(full.Done())
            lp := FindByte(rest, ByteLParen)
            rp := FindByte(rest, ByteRParen)
            if lp <= 0 || rp <= lp {
                fail ParseError
            }
            name := Trim(rest[0..lp])
            sig_for_export := pending_csig
            pending_csig = ""
            if IsInternalExport(name) {
                continue
            }
            params_str := Trim(rest[(lp + 1)..rp])
            after := Trim(rest[(rp + 1)..rest.AsBytes().Len()])
            var ret_mk := "void"
            if HasPrefix(after, ":") {
                after_colon := Trim(after[1..after.AsBytes().Len()])
                var r_end := after_colon.AsBytes().Len()
                for idx in 0..r_end {
                    if after_colon.AsBytes()[idx] == 123 {
                        r_end = idx
                        break
                    }
                }
                ret_mk = Trim(after_colon[0..r_end])
            }
            var params := List[ParamDecl].New(a)
            if params_str.AsBytes().Len() > 0 {
                pb := params_str.AsBytes()
                var ppos := 0
                for ppos < pb.Len() {
                    var pend := ppos
                    for pend < pb.Len() && pb[pend] != ByteComma {
                        pend = pend + 1
                    }
                    part := Trim(params_str[ppos..pend])
                    ppos = pend + 1
                    if part.AsBytes().Len() == 0 {
                        continue
                    }
                    pcol := FindByte(part, ByteColon)
                    if pcol <= 0 {
                        fail ParseError
                    }
                    pname := Trim(part[0..pcol])
                    pty := Trim(part[(pcol + 1)..part.AsBytes().Len()])
                    mk_c := MkTypeToC(pty)
                    try params.Push(ParamDecl(
                        name: pname,
                        mk_type: pty,
                        mk_c_type: mk_c,
                        c_type: mk_c,
                        width: MkTypeWidth(pty),
                    ))
                }
            }
            var ret_c := MkTypeToC(ret_mk)
            if sig_for_export.AsBytes().Len() > 0 {
                clp := FindByte(sig_for_export, ByteLParen)
                crp := FindLastByte(sig_for_export, ByteRParen)
                if clp <= 0 || crp <= clp {
                    fail ParseError
                }
                ret_c = Trim(sig_for_export[0..clp])
                c_pstr := Trim(sig_for_export[(clp + 1)..crp])
                if c_pstr == "void" || c_pstr.AsBytes().Len() == 0 {
                    if params.Len() != 0 {
                        fail ParseError
                    }
                } else {
                    var cp_idx := 0
                    cpb := c_pstr.AsBytes()
                    var cpos := 0
                    for cpos < cpb.Len() {
                        var cend := cpos
                        for cend < cpb.Len() && cpb[cend] != ByteComma {
                            cend = cend + 1
                        }
                        cpart := Trim(c_pstr[cpos..cend])
                        cpos = cend + 1
                        if cp_idx >= params.Len() {
                            fail ParseError
                        }
                        sp := SplitCParam(cpart)
                        if sp.c_name.AsBytes().Len() > 0 {
                            params[cp_idx].name = sp.c_name
                        }
                        params[cp_idx].c_type = sp.c_type
                        cp_idx += 1
                    }
                    if cp_idx != params.Len() {
                        fail ParseError
                    }
                }
            }
            try exports.Push(ExportDecl(
                name: name,
                ret_mk: ret_mk,
                ret_c: ret_c,
                ret_width: MkTypeWidth(ret_mk),
                params: params,
            ))
        }
    }

    return ApiModel(
        consts: consts,
        c_lines: c_lines,
        c_inline_lines: c_inline_lines,
        exports: exports,
    )
}
