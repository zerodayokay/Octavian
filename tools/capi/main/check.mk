// Why: Verifies that `engine/capi/octavian.h`, Mk's generated `octavianjs.h`, `mk query sig`, and `octavianjs.dll` exports agree in C11.
// What: `ResolveClang`, `FindPinnedMkBinIn`, `FindPinnedMkBin`, `VerifyQuerySigEntry`, `VerifyMkQuerySigJson`, `CheckMkQuerySig`, `CheckDllExports`, and `CheckHeaders`.
// How: Runs `clang -std=c11 -Wall -Werror -Wextra -fsyntax-only` with `_Static_assert` width/layout checks, validates `mk query sig --json` signatures, and inspects DLL COFF exports via `llvm-readobj`.

import std.fs
import std.json
import std.proc

// Resolves the pinned clang executable via explicit override, MK_LLVM, or PATH.
ResolveClang(sys: &System, explicit: str): HeaderError!str from sys.arena, explicit {
    if explicit.AsBytes().Len() > 0 {
        return explicit
    }
    if llvm_dir := sys.Env("MK_LLVM") {
        if llvm_dir.AsBytes().Len() > 0 {
            cands: [4]str = [
                try sys.arena.Fmt("{d}/clang.exe", (d: llvm_dir)),
                try sys.arena.Fmt("{d}/clang", (d: llvm_dir)),
                try sys.arena.Fmt("{d}/bin/clang.exe", (d: llvm_dir)),
                try sys.arena.Fmt("{d}/bin/clang", (d: llvm_dir)),
            ]
            for cand in cands {
                match fs.Stat(sys.io, cand) {
                    ok(_) { return cand }
                    err(_) {}
                }
            }
        }
    }
    probe_args: [2]str = ["clang", "--version"]
    match proc.Run(sys.arena, sys.io, probe_args[0..2], "".AsBytes(), 4096) {
        ok(out) {
            if out.code == 0 { return "clang" }
        }
        err(_) {}
    }
    fail ClangNotFound
}

RunClangSyntaxCheck(a: &Arena, io: Io, clang_path: str, c_file: str, extra_flag: str): HeaderError!void {
    if extra_flag.AsBytes().Len() > 0 {
        args: [8]str = [clang_path, "-std=c11", "-Wall", "-Werror", "-Wextra", "-fsyntax-only", extra_flag, c_file]
        out := proc.Run(a, io, args[0..8], "".AsBytes(), 65536) else { fail CheckFailed }
        if out.code != 0 { fail CheckFailed }
        return
    }
    args: [7]str = [clang_path, "-std=c11", "-Wall", "-Werror", "-Wextra", "-fsyntax-only", c_file]
    out := proc.Run(a, io, args[0..7], "".AsBytes(), 65536) else { fail CheckFailed }
    if out.code != 0 { fail CheckFailed }
}

// Resolves pinned `.toolchain/mk-<short>/bin/mk.exe` from `<prefix>MK_VERSION` (`path:`, `commit:`, or `rev=`).
FindPinnedMkBinIn(a: &Arena, io: Io, prefix: str): ?str from a {
    ver_path := a.Fmt("{p}MK_VERSION", (p: prefix)) else { return none }
    raw := fs.ReadText(a, io, ver_path) else { return none }
    bs := raw.AsBytes()
    var pos := 0
    for pos < bs.Len() {
        var end := pos
        for end < bs.Len() && bs[end] != ByteLf { end += 1 }
        line := Trim(raw[pos..end])
        pos = end + 1
        if HasPrefix(line, "path:") {
            p := Trim(line[5..line.AsBytes().Len()])
            if p.AsBytes().Len() > 0 {
                full := a.Fmt("{pre}{rel}", (pre: prefix, rel: p)) else { return none }
                match fs.Stat(io, full) {
                    ok(_) { return some(full) }
                    err(_) {}
                }
            }
        }
        var rev := ""
        if HasPrefix(line, "commit:") {
            rev = Trim(line[7..line.AsBytes().Len()])
        } else if HasPrefix(line, "rev=") {
            rev = Trim(line[4..line.AsBytes().Len()])
        }
        if rev.AsBytes().Len() >= 8 {
            short := rev[0..8]
            cand := a.Fmt("{pre}.toolchain/mk-{s}/bin/mk.exe", (pre: prefix, s: short)) else { return none }
            match fs.Stat(io, cand) {
                ok(_) { return some(cand) }
                err(_) {}
            }
            cand_unix := a.Fmt("{pre}.toolchain/mk-{s}/bin/mk", (pre: prefix, s: short)) else { return none }
            match fs.Stat(io, cand_unix) {
                ok(_) { return some(cand_unix) }
                err(_) {}
            }
        }
    }
    return none
}

// Resolves pinned `.toolchain/mk-<short>/bin/mk.exe` from `MK_VERSION` (`path:`, `commit:`, or `rev=`).
FindPinnedMkBin(a: &Arena, io: Io): ?str from a {
    return FindPinnedMkBinIn(a, io, "")
}

// Parses `(param_types..., ret_type)` from `mk query sig`'s `"sig"` string (`"export extern f(a: *u8, b: u64): i32"`).
VerifyQuerySigEntry(sig: str, ex: &ExportDecl): bool {
    lp := FindByte(sig, ByteLParen)
    rp := FindByte(sig, ByteRParen)
    if lp <= 0 || rp <= lp { return false }
    pstr := Trim(sig[(lp + 1)..rp])
    after := Trim(sig[(rp + 1)..sig.AsBytes().Len()])
    var ret_ty := "void"
    if HasPrefix(after, ":") {
        ret_ty = Trim(after[1..after.AsBytes().Len()])
    }
    if !IsCFormType(ret_ty) { return false }
    if MkTypeWidth(ret_ty) != ex.ret_width { return false }

    var pcount := 0
    if pstr.AsBytes().Len() > 0 {
        pb := pstr.AsBytes()
        var ppos := 0
        for ppos < pb.Len() {
            var pend := ppos
            for pend < pb.Len() && pb[pend] != ByteComma { pend += 1 }
            part := Trim(pstr[ppos..pend])
            ppos = pend + 1
            if part.AsBytes().Len() == 0 { continue }
            pcol := FindByte(part, ByteColon)
            if pcol <= 0 { return false }
            pty := Trim(part[(pcol + 1)..part.AsBytes().Len()])
            if !IsCFormType(pty) { return false }
            if pcount >= ex.params.Len() || MkTypeWidth(pty) != ex.params[pcount].width {
                return false
            }
            pcount += 1
        }
    }
    return pcount == ex.params.Len()
}

// Verifies parsed JSON output of `mk query sig --member oct_capi --json` against `model`.
VerifyMkQuerySigJson(a: &Arena, model: &ApiModel, json_text: str): bool {
    root := json.Parse(a, json_text) else { return false }
    fns_v := root.Get("functions") else { return false }
    fns := match fns_v {
        json.Value.Array(items: arr) { arr }
        _ { return false }
    }
    var matched_count := 0
    for i in 0..fns.Len() {
        entry := &fns[i]
        sig_v := entry.Get("sig") else { continue }
        sig := sig_v.Str() else { continue }
        if !HasPrefix(sig, "export extern ") { continue }
        name_v := entry.Get("name") else { return false }
        name := name_v.Str() else { return false }
        if IsInternalExport(name) || IsHostedRuntimeExport(name) || IsJitDebugExport(name) {
            continue
        }
        var found := false
        for j in 0..model.exports.Len() {
            if model.exports[j].name == name {
                found = true
                if !VerifyQuerySigEntry(sig, &model.exports[j]) { return false }
                matched_count += 1
                break
            }
        }
        if !found { return false }
    }
    return matched_count == model.exports.Len()
}

// Runs `mk query sig --member=oct_capi --json` whenever `MK_VERSION` is present and enforces 1-to-1 C-form export parity.
CheckMkQuerySig(a: &Arena, io: Io, model: &ApiModel): HeaderError!void {
    match fs.Stat(io, "MK_VERSION") {
        ok(_) {}
        err(_) { return }
    }
    mk_bin := FindPinnedMkBin(a, io) else { fail CheckFailed }
    args: [5]str = [mk_bin, "query", "sig", "--member=oct_capi", "--json"]
    out := proc.Run(a, io, args[0..5], "".AsBytes(), 4194304) else { fail CheckFailed }
    if out.code != 0 { fail CheckFailed }
    json_s := str.From(out.stdout) else { fail CheckFailed }
    if !VerifyMkQuerySigJson(a, model, json_s) { fail CheckFailed }
}

// Verifies `octavianjs.dll`'s COFF export table via `llvm-readobj --coff-exports` when built.
CheckDllExports(a: &Arena, io: Io, model: &ApiModel, mk_header_path: str, clang_path: str): HeaderError!void {
    if !HasSuffix(mk_header_path, "octavianjs.h") { return }
    dir_end := mk_header_path.AsBytes().Len() - 12
    dll_path := try a.Fmt("{p}octavianjs.dll", (p: mk_header_path[0..dir_end]))
    match fs.Stat(io, dll_path) {
        ok(_) {}
        err(_) { return }
    }
    var readobj := "llvm-readobj"
    if HasSuffix(clang_path, "clang.exe") {
        cand := try a.Fmt("{p}llvm-readobj.exe", (p: clang_path[0..(clang_path.AsBytes().Len() - 9)]))
        match fs.Stat(io, cand) {
            ok(_) { readobj = cand }
            err(_) {}
        }
    } else if HasSuffix(clang_path, "clang") {
        cand := try a.Fmt("{p}llvm-readobj", (p: clang_path[0..(clang_path.AsBytes().Len() - 5)]))
        match fs.Stat(io, cand) {
            ok(_) { readobj = cand }
            err(_) {}
        }
    }
    args: [3]str = [readobj, "--coff-exports", dll_path]
    out := proc.Run(a, io, args[0..3], "".AsBytes(), 524288) else { fail CheckFailed }
    if out.code != 0 { fail CheckFailed }
    txt := str.From(out.stdout) else { fail CheckFailed }
    var dll_names := List[str].New(a)
    bs := txt.AsBytes()
    var pos := 0
    for pos < bs.Len() {
        var end := pos
        for end < bs.Len() && bs[end] != ByteLf { end += 1 }
        line := Trim(txt[pos..end])
        pos = end + 1
        if HasPrefix(line, "Name: ") {
            nm := Trim(line[6..line.AsBytes().Len()])
            if nm.AsBytes().Len() > 0 && nm != "octavianjs.dll" {
                try dll_names.Push(nm)
            }
        }
    }
    if dll_names.Len() == 0 { fail CheckFailed }
    for i in 0..model.exports.Len() {
        ex_name := model.exports[i].name
        var found := false
        for nm in dll_names.Items() {
            if nm == ex_name {
                found = true
                break
            }
        }
        if !found { fail CheckFailed }
    }
    for nm in dll_names.Items() {
        if IsInternalExport(nm) || IsHostedRuntimeExport(nm) || IsJitDebugExport(nm) { continue }
        var found := false
        for i in 0..model.exports.Len() {
            if model.exports[i].name == nm {
                found = true
                break
            }
        }
        if !found { fail CheckFailed }
    }
}

// Runs full header, signature, export-table, and C11 layout verification.
CheckHeaders(a: &Arena, io: Io, api_path: str, oct_h_path: str, mk_header_path: str, clang_path: str): HeaderError!void {
    api_src := try ReadApiSources(a, io, api_path)
    mk_hdr := fs.ReadText(a, io, mk_header_path) else { fail IoError }
    existing_oct_h := fs.ReadText(a, io, oct_h_path) else { fail IoError }

    model := try ParseApiMk(a, api_src)
    has_start := HasMkStartDecl(mk_hdr)
    expected := try GenerateOctavianH(a, &model, has_start)
    if existing_oct_h != expected { fail HeaderStale }

    mk_protos := try ParseMkHeaderProtos(a, mk_hdr)
    if !ComparePrototypes(&model, &mk_protos) { fail CheckFailed }

    // Also verify octavianjs_static.h when built beside octavianjs.h.
    if HasSuffix(mk_header_path, "octavianjs.h") {
        st_path := try a.Fmt("{p}octavianjs_static.h", (p: mk_header_path[0..(mk_header_path.AsBytes().Len() - 12)]))
        match fs.ReadText(a, io, st_path) {
            ok(st_hdr) {
                st_protos := try ParseMkHeaderProtos(a, st_hdr)
                if !ComparePrototypes(&model, &st_protos) { fail CheckFailed }
            }
            err(_) {}
        }
    }

    // Verify `mk query sig --member oct_capi --json` & `octavianjs.dll` exports when checking repo api.mk.
    if api_path == "engine/capi/capi/api.mk" {
        try CheckMkQuerySig(a, io, &model)
        try CheckDllExports(a, io, &model, mk_header_path, clang_path)
    }

    tmp_root := fs.TempDir(a, io) else { fail IoError }
    scratch := try a.Fmt("{t}/oct_header_check", (t: tmp_root))
    fs.RemoveAll(io, scratch) else {}
    fs.MakeDirAll(io, scratch) else { fail IoError }
    defer { fs.RemoveAll(io, scratch) else {} }

    abs_oct_raw := fs.Absolute(a, io, oct_h_path) else { fail IoError }
    abs_mk_raw := fs.Absolute(a, io, mk_header_path) else { fail IoError }
    abs_oct := try SlashPath(a, abs_oct_raw)
    abs_mk := try SlashPath(a, abs_mk_raw)

    // TU 1: compile octavian.h alone (both dynamic and -DOCT_STATIC) with -Wall -Werror -Wextra.
    tu1_path := try a.Fmt("{d}/check_oct.c", (d: scratch))
    var tu1 := Text.New(a)
    try tu1.Push(try a.Fmt("#include \"{p}\"\n", (p: abs_oct)))
    try tu1.Push("_Static_assert(sizeof(oct_value) == 8, \"oct_value must be 8 bytes\");\n")
    try tu1.Push("_Static_assert(sizeof(oct_status) == 4, \"oct_status must be 4 bytes\");\n")
    try tu1.Push("_Static_assert(OCT_ABI_VERSION == 1, \"OCT_ABI_VERSION\");\n")
    try tu1.Push("_Static_assert(OCT_OK == 0, \"OCT_OK\");\n")
    try EmitExportWidthAsserts(a, mut tu1, &model, false)
    try EmitStructLayoutAsserts(mut tu1, expected)
    if has_start {
        try tu1.Push("_Static_assert(sizeof(oct_mk_options) == 16, \"oct_mk_options size\");\n")
        try tu1.Push("_Static_assert(offsetof(oct_mk_options, carriers) == 0, \"carriers offset\");\n")
        try tu1.Push("_Static_assert(sizeof(((oct_mk_options *)0)->carriers) == 4, \"carriers width\");\n")
        try tu1.Push("_Static_assert(offsetof(oct_mk_options, stack_reserve) == 8, \"stack_reserve offset\");\n")
        try tu1.Push("_Static_assert(sizeof(((oct_mk_options *)0)->stack_reserve) == 8, \"stack_reserve width\");\n")
        try tu1.Push("_Static_assert(sizeof(oct_mk_start((const oct_mk_options *)0)) == 4, \"oct_mk_start width\");\n")
        try tu1.Push("_Static_assert(sizeof(oct_mk_stop()) == 4, \"oct_mk_stop width\");\n")
    }
    try tu1.Push("int oct_tu1_ok(void) { return OCT_OK; }\n")
    tu1_str := tu1.Done()
    fs.WriteAll(io, tu1_path, tu1_str.AsBytes()) else { fail IoError }
    try RunClangSyntaxCheck(a, io, clang_path, tu1_path, "")
    try RunClangSyntaxCheck(a, io, clang_path, tu1_path, "-DOCT_STATIC")

    // TU 2: compile Mk's octavianjs.h alone with -Wall -Werror -Wextra and verify matching sizes & offsets.
    tu2_path := try a.Fmt("{d}/check_mk.c", (d: scratch))
    var tu2 := Text.New(a)
    try tu2.Push(try a.Fmt("#include \"{p}\"\n", (p: abs_mk)))
    try EmitExportWidthAsserts(a, mut tu2, &model, true)
    if has_start {
        try tu2.Push("_Static_assert(sizeof(OctavianjsMkOptions) == 16, \"OctavianjsMkOptions size\");\n")
        try tu2.Push("_Static_assert(offsetof(OctavianjsMkOptions, carriers) == 0, \"carriers offset\");\n")
        try tu2.Push("_Static_assert(sizeof(((OctavianjsMkOptions *)0)->carriers) == 4, \"carriers width\");\n")
        try tu2.Push("_Static_assert(offsetof(OctavianjsMkOptions, stack_reserve) == 8, \"stack_reserve offset\");\n")
        try tu2.Push("_Static_assert(sizeof(((OctavianjsMkOptions *)0)->stack_reserve) == 8, \"stack_reserve width\");\n")
        try tu2.Push("_Static_assert(sizeof(octavianjs_mk_start((const OctavianjsMkOptions *)0)) == 4, \"octavianjs_mk_start width\");\n")
        try tu2.Push("_Static_assert(sizeof(octavianjs_mk_stop()) == 4, \"octavianjs_mk_stop width\");\n")
    }
    try tu2.Push("int oct_tu2_ok(void) { return 0; }\n")
    tu2_str := tu2.Done()
    fs.WriteAll(io, tu2_path, tu2_str.AsBytes()) else { fail IoError }
    try RunClangSyntaxCheck(a, io, clang_path, tu2_path, "")
}
