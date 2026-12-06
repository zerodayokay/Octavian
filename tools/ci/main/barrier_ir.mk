// Why: Verifies write-barrier LLVM IR optimization invariants via `mk build --release --emit-ll`.
// What: `BarrierIrReport`, `ExtractLlvmFnDef`, `AnalyzeBarrierIr`, `RunBarrierIrCheck`, and `RunBarrierIrCommand`.
// How: Builds a temporary probe package in `$TEMP`, extracts emitted `.ll` function bodies, and enforces zero slow-path barrier calls on initializing stores while reporting whether fast-path `barrier_state == 0` checks inline.

import std.fs

struct BarrierIrReport {
    found_br4_fn: bool
    found_br1_fn: bool
    br4_calls_barrier: bool
    br4_calls_init_helper: bool
    br4_init_helper_clean: bool
    br1_inlined: bool
    br1_has_alwaysinline_attr: bool
    br1_calls_slow_cold: bool
    detail: str
}

// ForwardSlashes converts Windows backslashes to '/' for generated pkg.mk paths.
ForwardSlashes(a: &Arena, p: str): OutOfMemory!str from a {
    b := p.AsBytes()
    var out := List[u8].New(a)
    for i in 0..b.Len() {
        c := b[i]
        if c == 92 {
            try out.Push(47)
        } else {
            try out.Push(c)
        }
    }
    res := str.From(out.Items()) else {
        return try DupStr(a, p)
    }
    return try DupStr(a, res)
}

SplitSlashSegments(a: &Arena, p: str): OutOfMemory!mut []str from a {
    fwd := try ForwardSlashes(a, p)
    bytes := fwd.AsBytes()
    var parts := List[str].New(a)
    var i := 0
    for i < bytes.Len() {
        for i < bytes.Len() && bytes[i] == 47 {
            i = i + 1
        }
        if i >= bytes.Len() {
            break
        }
        start := i
        for i < bytes.Len() && bytes[i] != 47 {
            i = i + 1
        }
        seg := fwd[start..i]
        if seg != "." {
            try parts.Push(seg)
        }
    }
    return parts.Done()
}

AsciiFoldByte(b: u8): u8 {
    if b >= 65 && b <= 90 {
        return b + 32
    }
    return b
}

SameSeg(a: str, b: str): bool {
    ab := a.AsBytes()
    bb := b.AsBytes()
    if ab.Len() != bb.Len() {
        return false
    }
    for i in 0..ab.Len() {
        if AsciiFoldByte(ab[i]) != AsciiFoldByte(bb[i]) {
            return false
        }
    }
    return true
}

// RelPath computes a relative '/' path from `from_dir` to `to_dir`, or `none` if on different Windows drives.
RelPath(a: &Arena, from_dir: str, to_dir: str): OutOfMemory!?str from a {
    fp := try SplitSlashSegments(a, from_dir)
    tp := try SplitSlashSegments(a, to_dir)
    if fp.Len() == 0 || tp.Len() == 0 || !SameSeg(fp[0], tp[0]) {
        return none
    }
    var k := 0
    for k < fp.Len() && k < tp.Len() && SameSeg(fp[k], tp[k]) {
        k = k + 1
    }
    var segs := List[str].New(a)
    var up := k
    for up < fp.Len() {
        try segs.Push("..")
        up = up + 1
    }
    var down := k
    for down < tp.Len() {
        try segs.Push(tp[down])
        down = down + 1
    }
    if segs.Items().Len() == 0 {
        return some(".")
    }
    var out := try DupStr(a, segs.Items()[0])
    var idx := 1
    for idx < segs.Items().Len() {
        out = try a.Fmt("{o}/{s}", (o: out, s: segs.Items()[idx]))
        idx = idx + 1
    }
    return some(out)
}

CopyTree(a: &Arena, io: Io, src_dir: str, dst_dir: str): OutOfMemory!bool {
    fs.MakeDirAll(io, dst_dir) else {
        return false
    }
    var d := fs.Dir.Open(io, src_dir) else {
        return false
    }
    defer d.Close()
    for true {
        maybe_entry := d.Next(a, io) else {
            return false
        }
        entry := maybe_entry else {
            break
        }
        name := entry.name.Str() else {
            continue
        }
        s_child := try JoinPath(a, src_dir, name)
        d_child := try JoinPath(a, dst_dir, name)
        if entry.is_dir {
            if !(try CopyTree(a, io, s_child, d_child)) {
                return false
            }
        } else {
            bytes := fs.ReadBytes(a, io, s_child) else {
                return false
            }
            fs.WriteAll(io, d_child, bytes) else {
                return false
            }
        }
    }
    return true
}

// ExtractLlvmFnDef extracts the full `define ... <fn_substr>(...) { ... }` text for a function name match.
ExtractLlvmFnDef(ll: str, fn_substr: str): ?str from ll {
    bytes := ll.AsBytes()
    n := bytes.Len()
    var pos := 0
    for pos < n {
        def_pos := FindSub(ll, "define ", pos)
        if def_pos < 0 {
            return none
        }
        // Scan until '{' opening the function body on this define header.
        var brace_open := def_pos
        for brace_open < n && bytes[brace_open] != 123 && bytes[brace_open] != 10 {
            brace_open = brace_open + 1
        }
        // Some headers wrap attributes across lines before '{'; check first line for '@' symbol name.
        header_slice := ll[def_pos..brace_open]
        if brace_open < n && bytes[brace_open] == 123 && FindSub(header_slice, fn_substr, 0) >= 0 {
            // Find matching closing '}' at column 0 (newline followed by '}').
            var end_pos := brace_open + 1
            for end_pos < n {
                if bytes[end_pos] == 125 && (end_pos == 0 || bytes[end_pos - 1] == 10) {
                    return some(ll[def_pos..end_pos + 1])
                }
                end_pos = end_pos + 1
            }
            return some(ll[def_pos..n])
        }
        pos = def_pos + 7
    }
    return none
}

ContainsAnyCall(fn_body: str, patterns: []str): bool {
    var pos := 0
    for true {
        call_pos := FindSub(fn_body, "call ", pos)
        if call_pos < 0 {
            return false
        }
        var line_end := call_pos
        bytes := fn_body.AsBytes()
        for line_end < bytes.Len() && bytes[line_end] != 10 {
            line_end = line_end + 1
        }
        line := fn_body[call_pos..line_end]
        for pat in patterns {
            if FindSub(line, pat, 0) >= 0 {
                return true
            }
        }
        pos = call_pos + 5
    }
    return false
}

// AnalyzeBarrierIr inspects pre-ThinLTO LLVM IR text blobs produced by `--emit-ll`.
AnalyzeBarrierIr(a: &Arena, ir_files: []str): OutOfMemory!BarrierIrReport from a {
    var br4_def: ?str = none
    var br1_def: ?str = none
    var init_def: ?str = none
    var wb_def: ?str = none

    for ll in ir_files {
        if br4_def.IsNone() {
            br4_def = ExtractLlvmFnDef(ll, "CallerBR4")
        }
        if br1_def.IsNone() {
            br1_def = ExtractLlvmFnDef(ll, "CallerBR1")
        }
        if init_def.IsNone() {
            init_def = ExtractLlvmFnDef(ll, "InitValueNoBarrier")
        }
        if wb_def.IsNone() {
            wb_def = ExtractLlvmFnDef(ll, "WriteBarrierValue")
        }
    }

    barrier_calls := [
        "BarrierSlow",
        "BarrierLogOldValue",
        "BarrierLogOldRef32",
        "WriteBarrierValue",
        "WriteBarrierRef32",
    ]
    slow_calls := ["BarrierSlow", "BarrierLogOldValue"]

    var found_br4 := false
    var br4_calls_barrier := false
    var br4_calls_init := false
    var br4_init_clean := true
    if body := br4_def {
        found_br4 = true
        br4_calls_barrier = ContainsAnyCall(body, barrier_calls[..])
        init_names := ["InitValueNoBarrier"]
        br4_calls_init = ContainsAnyCall(body, init_names[..])
        if br4_calls_init {
            if id := init_def {
                if ContainsAnyCall(id, barrier_calls[..]) {
                    br4_init_clean = false
                }
            }
        }
    }

    var found_br1 := false
    var br1_inlined := false
    var br1_has_alwaysinline := false
    var br1_calls_slow := false
    if body := br1_def {
        found_br1 = true
        wb_names := ["WriteBarrierValue"]
        if !ContainsAnyCall(body, wb_names[..]) {
            br1_inlined = true
            br1_calls_slow = ContainsAnyCall(body, slow_calls[..])
        } else {
            if wbd := wb_def {
                if FindSub(wbd, "alwaysinline", 0) >= 0 {
                    br1_has_alwaysinline = true
                }
            }
        }
    }

    detail := try a.Fmt(
        "br4_found={b4} br4_barrier_calls={bc} br4_init_clean={ic} br1_found={b1} br1_inlined={inl} wb_alwaysinline={ai} br1_slow_cold={sc}",
        (
            b4: found_br4,
            bc: br4_calls_barrier,
            ic: br4_init_clean,
            b1: found_br1,
            inl: br1_inlined,
            ai: br1_has_alwaysinline,
            sc: br1_calls_slow,
        ),
    )

    return BarrierIrReport(
        found_br4_fn: found_br4,
        found_br1_fn: found_br1,
        br4_calls_barrier: br4_calls_barrier,
        br4_calls_init_helper: br4_calls_init,
        br4_init_helper_clean: br4_init_clean,
        br1_inlined: br1_inlined,
        br1_has_alwaysinline_attr: br1_has_alwaysinline,
        br1_calls_slow_cold: br1_calls_slow,
        detail: detail,
    )
}

CollectLlFiles(a: &Arena into out, io: Io, dir_path: str, out: mut List[str]): OutOfMemory!void {
    var d := fs.Dir.Open(io, dir_path) else {
        return
    }
    defer d.Close()
    for true {
        maybe_entry := d.Next(a, io) else {
            break
        }
        entry := maybe_entry else {
            break
        }
        name := entry.name.Str() else {
            continue
        }
        child := try JoinPath(a, dir_path, name)
        if entry.is_dir {
            try CollectLlFiles(a, io, child, mut *out)
        } else if HasSuffix(name, ".ll") {
            text := fs.ReadText(a, io, child) else {
                continue
            }
            try out.Push(text)
        }
    }
}

WriteBarrierProbeFiles(sys: &System, scratch: str, pkg_dir: str, abs_root: str): OutOfMemory!bool {
    abs_heap := try JoinPath(sys.arena, abs_root, "engine/heap")
    abs_plat := try JoinPath(sys.arena, abs_root, "engine/platform")
    abs_base := try JoinPath(sys.arena, abs_root, "engine/base")

    var rel_heap := ""
    var rel_plat := ""
    if rh := try RelPath(sys.arena, pkg_dir, abs_heap) {
        if rp := try RelPath(sys.arena, pkg_dir, abs_plat) {
            rel_heap = rh
            rel_plat = rp
        }
    }
    if rel_heap.Len() == 0 {
        // Cross-drive $TEMP fallback: copy engine/{base,platform,heap} into scratch so relative dep paths resolve.
        dst_base := try JoinPath(sys.arena, scratch, "engine/base")
        dst_plat := try JoinPath(sys.arena, scratch, "engine/platform")
        dst_heap := try JoinPath(sys.arena, scratch, "engine/heap")
        if !(try CopyTree(sys.arena, sys.io, abs_base, dst_base)) { return false }
        if !(try CopyTree(sys.arena, sys.io, abs_plat, dst_plat)) { return false }
        if !(try CopyTree(sys.arena, sys.io, abs_heap, dst_heap)) { return false }
        rel_heap = "../engine/heap"
        rel_plat = "../engine/platform"
    }

    pkg_mk := try sys.arena.Fmt(
        "const Package = pkg.Package(\n    name: \"barrier_ir_probe\",\n    deps: [\n        pkg.Dep(name: \"oct_heap\", path: \"{h}\"),\n        pkg.Dep(name: \"oct_platform\", path: \"{p}\"),\n    ],\n    bins: [\n        pkg.Bin(name: \"probe\", root: \"probe\", subsystem: \"console\"),\n    ],\n    mk: \"0.6\",\n)\n",
        (h: rel_heap, p: rel_plat),
    )
    main_mk := "import oct_heap.barrier\nimport oct_heap.cage\nimport oct_heap.cx\nimport oct_heap.trusted\nimport oct_heap.word\nimport oct_platform.vm\n\nexport CallerBR4(c: &cage.Cage, bounds: cage.NurseryBounds, idx: u32, v: word.Value): bool {\n    return barrier.InitValueNoBarrier(c, bounds, idx, 32, 16, v)\n}\n\nexport CallerBR1(\n    c: &cage.Cage,\n    bt: mut trusted.BlockTable,\n    bctx: mut barrier.BarrierContext,\n    agent_cx: mut cx.Cx,\n    idx: u32,\n    v: word.Value,\n): bool {\n    return barrier.WriteBarrierValue(c, mut *bt, mut *bctx, mut *agent_cx, idx, 32, 16, v)\n}\n\nRunProbeHarness(sys: &System): bool {\n    var tbl := vm.ReservationTable.New(sys.arena)\n    defer tbl.Close()\n    var c := cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0) else {\n        return false\n    }\n    defer c.Release(mut tbl)\n    var ts := trusted.TrustedSpace.New(sys.arena, mut tbl, 1, 2_097_152) else {\n        return false\n    }\n    var pool := trusted.TrustedPool.New(mut ts, &tbl)\n    var bt := trusted.BlockTable.New(1024, 128) else {\n        pool.Close()\n        _ = ts.Teardown(mut tbl)\n        return false\n    }\n    var agent_cx := cx.NewCx()\n    var bctx := barrier.BarrierContext.New(sys.arena, &pool, mut agent_cx) else {\n        bt.Release(&pool)\n        pool.Close()\n        _ = ts.Teardown(mut tbl)\n        return false\n    }\n    idx: u32 = 128 *% 4096\n    bounds := cage.NurseryBounds(start_index: idx, top_index: idx +% 8, limit_index: idx +% 4096)\n    ok1 := CallerBR4(&c, bounds, idx, word.BoxInt32(7))\n    ok2 := CallerBR1(&c, mut bt, mut bctx, mut agent_cx, idx, word.BoxInt32(9))\n    bctx.Release()\n    bt.Release(&pool)\n    pool.Close()\n    _ = ts.Teardown(mut tbl)\n    return ok1 && ok2\n}\n\nexport Main(sys: &System) {\n    if sys.args.Len() == 99999 {\n        _ = RunProbeHarness(sys)\n    }\n}\n"

    probe_bin_dir := try JoinPath(sys.arena, pkg_dir, "probe")
    fs.MakeDirAll(sys.io, probe_bin_dir) else {
        return false
    }
    pkg_path := try JoinPath(sys.arena, pkg_dir, "pkg.mk")
    main_path := try JoinPath(sys.arena, probe_bin_dir, "main.mk")
    fs.WriteAll(sys.io, pkg_path, pkg_mk.AsBytes()) else {
        return false
    }
    fs.WriteAll(sys.io, main_path, main_mk.AsBytes()) else {
        return false
    }
    return true
}

// RunBarrierIrCheck runs `mk build --release --emit-ll` on a temporary barrier caller package in $TEMP
// and checks initializing-store barrier elision (hard gate) and barrier fast-path inlining (informational if not inlined).
RunBarrierIrCheck(sys: &System, abs_mk: str, abs_root: str): OutOfMemory!bool {
    tmp_root := fs.TempDir(sys.arena, sys.io) else {
        sys.PrintErr("oct_ci barrier-ir: cannot resolve temp directory\n") else {}
        return false
    }
    scratch := try sys.arena.Fmt("{t}/oct_ci_barrier_ir", (t: tmp_root))
    fs.RemoveAll(sys.io, scratch) else {}
    defer {
        fs.RemoveAll(sys.io, scratch) else {}
    }

    pkg_dir := try JoinPath(sys.arena, scratch, "probe_pkg")
    ir_dir := try JoinPath(sys.arena, scratch, "ir")
    out_dir := try JoinPath(sys.arena, scratch, "out")
    fs.MakeDirAll(sys.io, ir_dir) else {
        sys.PrintErr("oct_ci barrier-ir: cannot create ir scratch dir\n") else {}
        return false
    }
    fs.MakeDirAll(sys.io, out_dir) else {
        sys.PrintErr("oct_ci barrier-ir: cannot create out scratch dir\n") else {}
        return false
    }

    if !(try WriteBarrierProbeFiles(sys, scratch, pkg_dir, abs_root)) {
        sys.PrintErr("oct_ci barrier-ir: cannot write temporary probe package\n") else {}
        return false
    }

    out_exe := try JoinPath(sys.arena, out_dir, "barrier_ir_probe.exe")
    cmd := [abs_mk, "build", "--release", "--emit-ll", ir_dir, "-o", out_exe, pkg_dir]
    if !(try RunStepInDir(sys, "barrier-ir: mk build --release --emit-ll", out_dir, cmd[..])) {
        return false
    }

    var ll_texts := List[str].New(sys.arena)
    try CollectLlFiles(sys.arena, sys.io, ir_dir, mut ll_texts)
    if ll_texts.Items().Len() == 0 {
        sys.PrintErr("oct_ci barrier-ir: FAIL — no .ll IR files emitted\n") else {}
        return false
    }

    report := try AnalyzeBarrierIr(sys.arena, ll_texts.Items())
    sys.Print("[ci] barrier-ir: {d}\n", (d: report.detail)) else {}

    if !report.found_br4_fn {
        sys.PrintErr("oct_ci barrier-ir: FAIL — CallerBR4 missing in --emit-ll IR\n") else {}
        return false
    }
    if report.br4_calls_barrier || !report.br4_init_helper_clean {
        sys.PrintErr("oct_ci barrier-ir: FAIL — BR4 initializing store emitted a barrier call!\n") else {}
        return false
    }
    if !report.found_br1_fn {
        sys.PrintErr("oct_ci barrier-ir: FAIL — CallerBR1 missing in --emit-ll IR\n") else {}
        return false
    }
    if !report.br1_inlined {
        sys.Print(
            "[ci] barrier-ir: MKH-12 info — Mk 0.6 did not inline WriteBarrierValue into CallerBR1 pre-ThinLTO (alwaysinline={ai}); BR4 elision verified; PASS per L1-12.\n",
            (ai: report.br1_has_alwaysinline_attr),
        ) else {}
    } else {
        sys.Print("[ci] barrier-ir: PASS — BR4 zero-barrier elision and BR1 fast-path inline verified.\n") else {}
    }
    return true
}

// RunBarrierIrCommand executes `oct_ci barrier-ir` using GateArgs (--root).
RunBarrierIrCommand(sys: &System, opts: GateArgs): OutOfMemory!bool {
    mk_exe := (try ResolvePinnedMk(sys, opts.root)) else {
        return false
    }
    abs_mk := fs.Absolute(sys.arena, sys.io, mk_exe) else {
        sys.PrintErr("oct_ci barrier-ir: cannot resolve absolute path for mk\n") else {}
        return false
    }
    abs_root := fs.Absolute(sys.arena, sys.io, opts.root) else {
        sys.PrintErr("oct_ci barrier-ir: cannot resolve absolute path for root\n") else {}
        return false
    }
    return try RunBarrierIrCheck(sys, abs_mk, abs_root)
}
