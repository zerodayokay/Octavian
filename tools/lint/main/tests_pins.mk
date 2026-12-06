// Why: Tests the `custom-alloc`, `no-timing-asserts`, and `data-pins` lint rules.
// What: `AllocFindings`, `TimingFindings`, `TimingAllowedSample`, and eight `test` blocks.
// How: Verifies `std.mem.Custom`/`MakeAlloc` confinement, test clock prohibitions, and live workspace `VERSIONS.txt`/`spec.version` parsing.

import std.fs

// Runs `custom-alloc` over `text` as a file of `member`'s module `mod_dir`.
AllocFindings(sys: &System, member: str into sys, is_test: bool, text: str into sys): int {
    var f := List[Finding].New(sys.arena)
    sf := MakeSrc(member, "string", "engine/object/string/rope.mk", "rope.mk", is_test, false, text)
    CheckCustomAllocFile(sys.arena, &sf, mut f).Must()
    for x in f.Items() {
        Assert(x.rule == "custom-alloc")
    }
    return f.Items().Len()
}

test "custom-alloc: mem.Custom, an AllocTable or MakeAlloc outside oct_heap fails, tests included" (sys: &System) {
    custom := "F(t: &Table): Alloc {\n    unsafe \"x\" {\n        return mem.Custom(raw.Null[u8](), &Tbl)\n    }\n}\n"
    Assert(AllocFindings(sys, "oct_object", false, custom) == 1)
    Assert(AllocFindings(sys, "oct_object", true, custom) == 1)
    Assert(AllocFindings(sys, "oct_object", false, "const Tbl = mem.AllocTable(alloc: A, resize: R, free: F)\n") == 1)
    Assert(AllocFindings(sys, "oct_exec", false, "F(t: &core.AllocTable): Alloc {\n    return core.MakeAlloc(raw.Null[u8](), t)\n}\n") == 2)
    Assert(AllocFindings(sys, "oct_tool_ci", false, "F(): Alloc {\n    return std.mem.Custom(p, &Tbl)\n}\n") == 1)
    // std.mem and std.core bound to other names (`import x = path`, as the tree binds std.runtime to `stdrt`).
    Assert(AllocFindings(sys, "oct_object", false, "import stdmem = std.mem // alias\n\nF(): Alloc {\n    return stdmem.Custom(p, &Tbl)\n}\n") == 1)
    Assert(AllocFindings(sys, "oct_exec", false, "import c = std.core\nF(t: &c.AllocTable): Alloc {\n    return c.MakeAlloc(p, t)\n}\n") == 2)
}

test "custom-alloc: oct_heap, std's ready-made allocators, comments, strings and other names pass" (sys: &System) {
    Assert(AllocFindings(sys, "oct_heap", false, "F(): Alloc {\n    return mem.Custom(p, &Tbl)\n}\n") == 0)
    ok := "// Built by oct_heap with mem.Custom (CS16).\nF(fh: &mem.FixedHeap) {\n    var a := Arena.NewIn(fh.Alloc()) else { return }\n    _ = \"mem.Custom\"\n    _ = shape.mem.CustomKind\n    _ = layout.Custom(1)\n}\n"
    Assert(AllocFindings(sys, "oct_object", false, ok) == 0)
    // With std.mem bound to `stdmem`, another module's `Custom` is not std.mem's.
    Assert(AllocFindings(sys, "oct_object", false, "import stdmem = std.mem\nF() {\n    _ = shape.Custom(1)\n    _ = stdmem.FixedHeap.New()\n}\n") == 0)
}

// Runs `no-timing-asserts` over `text` as a file of `member`'s module `mod_dir`, with `allowed` as the list.
TimingFindings(sys: &System, member: str into sys, mod_dir: str into sys, allowed: str into sys, text: str into sys): int {
    var lf := List[Finding].New(sys.arena)
    list := ParseTimingAllowed(sys.arena, allowed, mut lf).Must()
    Assert(lf.Items().Len() == 0)
    var f := List[Finding].New(sys.arena)
    sf := MakeSrc(member, mod_dir, "engine/exec/rt/tests_rt.mk", "tests_rt.mk", true, false, text)
    CheckNoTimingFile(sys.arena, &sf, list.Items(), mut f).Must()
    for x in f.Items() {
        Assert(x.rule == "no-timing-asserts")
    }
    return f.Items().Len()
}

const TimingAllowedSample: str = "# Format: <member>.<module> | <reason>\noct_platform.native | the clock's own tests\noct_exec.agents | timers fire, not when\n"

test "no-timing-asserts: a test reading std.time's or native's clock fails unless its module is listed" (sys: &System) {
    std_now := "import std.time\n\ntest \"fast\" (sys: &System) {\n    t0 := time.Now(sys.io)\n    Run()\n    Assert(time.Now(sys.io).Since(t0) < time.Millis(5))\n}\n"
    Assert(TimingFindings(sys, "oct_exec", "rt", TimingAllowedSample, std_now) == 2)
    Assert(TimingFindings(sys, "oct_exec", "rt", TimingAllowedSample, "import std.time\ntest \"wall\" (sys: &System) {\n    _ = time.Wall(sys.io)\n}\n") == 1)
    Assert(TimingFindings(sys, "oct_exec", "rt", TimingAllowedSample, "test \"mono\" (sys: &System) {\n    if true {\n        _ = native.MonotonicNowNs()\n    }\n}\n") == 1)
    Assert(TimingFindings(sys, "oct_object", "string", TimingAllowedSample, "test \"m\" (sys: &System) {\n    _ = native.MonotonicNanos()\n}\n") == 1)
    // std.time bound to another name, and a test header whose parameter list spans lines.
    Assert(TimingFindings(sys, "oct_exec", "rt", TimingAllowedSample, "import t = std.time\ntest \"alias\" (sys: &System) {\n    _ = t.Now(sys.io)\n}\n") == 1)
    Assert(TimingFindings(sys, "oct_exec", "rt", TimingAllowedSample, "import std.time\ntest \"long\" (\n    sys: &System,\n) {\n    _ = time.Now(sys.io)\n}\n") == 1)
    // A `"""` string's stray parenthesis does not hide the test after it.
    Assert(TimingFindings(sys, "oct_exec", "rt", TimingAllowedSample, "import std.time\nconst E = \"\"\"\n    (\n\"\"\"\ntest \"t\" (sys: &System) {\n    _ = time.Now(sys.io)\n}\n") == 1)
    // A listed module, oct_platform's windows and linux directories being `native`; the same test elsewhere fails.
    mono := "test \"m\" (sys: &System) {\n    _ = MonotonicNowNs()\n}\n"
    Assert(TimingFindings(sys, "oct_exec", "rt", TimingAllowedSample, mono) == 1)
    Assert(TimingFindings(sys, "oct_platform", "windows", TimingAllowedSample, mono) == 0)
    Assert(TimingFindings(sys, "oct_platform", "linux", TimingAllowedSample, mono) == 0)
    Assert(TimingFindings(sys, "oct_exec", "agents", TimingAllowedSample, mono) == 0)
}

test "no-timing-asserts: a clock read outside a test, in a comment or through another module's Now passes" (sys: &System) {
    after := "import std.time\ntest \"t\" (sys: &System) {\n    Run()\n}\nHelper(io: Io): u64 {\n    _ = time.Now(io)\n    return native.MonotonicNowNs()\n}\n"
    Assert(TimingFindings(sys, "oct_exec", "rt", TimingAllowedSample, after) == 0)
    Assert(TimingFindings(sys, "oct_exec", "rt", TimingAllowedSample, "import std.time\ntest \"c\" (sys: &System) {\n    // time.Now(io) in a comment\n    _ = loop.Now()\n    _ = \"time.Wall\"\n}\n") == 0)
}

test "no-timing-asserts: an entry without a reason or not naming a module is a finding and allows nothing" (sys: &System) {
    var f := List[Finding].New(sys.arena)
    list := ParseTimingAllowed(sys.arena, "oct_exec.rt\noct_exec.agents |  \noct_exec.ray | timers\noct_exec agents | r\nagents | r\n.agents | r\noct_exec. | r\noct_exec.builtins/math | r\n", mut f).Must()
    Assert(f.Items().Len() == 6 && list.Items().Len() == 2 && list.Items()[0] == "oct_exec.ray" && list.Items()[1] == "oct_exec.builtins/math")
    Assert(IsModuleEntry("oct_exec.ray", "oct_exec", "ray") && !IsModuleEntry("oct_exec.ray", "oct_exec", "ra") && !IsModuleEntry("oct_execxray", "oct_exec", "ray"))
}

// PinFindings runs CheckPinFile over `text` with the spec pins required when `spec`.
PinFindings(sys: &System, text: str into sys, spec: bool): int {
    var f := List[Finding].New(sys.arena)
    if spec {
        CheckPinFile(sys.arena, "tools/x.version", text, SpecPinKeys[..], mut f).Must()
    } else {
        CheckPinFile(sys.arena, "tools/x.version", text, SpecPinKeys[0..0], mut f).Must()
    }
    for x in f.Items() {
        Assert(x.rule == "data-pins")
    }
    return f.Items().Len()
}

const SpecPinSample: str = "# pins\n\necma262_commit: 828d35d00f8584c4a0fbcac7742b57c7b959c3f3\necma262_files: spec.html (git blob f43b08596743405cc960d39cceca4b41c19711e7)\necma402_commit: 3691634ebc1794f2af74cb26e59824b21090c3ad\ntest262_commit: 2e58f87d8350ad51224617a041c6e041d52f8444\ntest262_checkout_default: ..\\test262\n"

test "data-pins: the spec, test262 and tool pins must exist and parse" (sys: &System) {
    Assert(PinFindings(sys, SpecPinSample, true) == 0)
    Assert(PinFindings(sys, "pinned_on: 2026-11-24\nllvm_version: 21.1.8\nllvm_bin_dir: C:\\Program Files\\LLVM\\bin\nllvm-objdump: LLVM version 21.1.8 (Optimized build)\n", false) == 0)
    // The test262 pin missing; a short commit; a line that is not `key: value`; no version or commit.
    Assert(PinFindings(sys, "ecma262_commit: 828d35d00f8584c4a0fbcac7742b57c7b959c3f3\necma402_commit: 3691634ebc1794f2af74cb26e59824b21090c3ad\n", true) == 1)
    Assert(PinFindings(sys, "llvm_commit: 828d35d0\n", false) == 1)
    Assert(PinFindings(sys, "commit: 828d35d0\n", false) == 1)
    Assert(PinFindings(sys, "llvm_version: 21\nthis line is prose\n", false) == 1)
    Assert(PinFindings(sys, "pinned_on: 2026-11-24\nllvm_bin_dir: C:\\LLVM\n", false) == 1)
    Assert(PinFindings(sys, "llvm_version:\n", false) == 2)
}

// DataFindings runs CheckDataPinsMember over `files` with VERSIONS.txt text `versions`.
DataFindings(sys: &System, files: []str, versions: ?str): int {
    m := MemberSpec(dir: "engine/base", name: "oct_base", layer: "0 base", deps: List[str].New(sys.arena), unsafe_modules: List[str].New(sys.arena), asm_sources: List[str].New(sys.arena), c_sources: List[str].New(sys.arena), bins: List[str].New(sys.arena))
    var f := List[Finding].New(sys.arena)
    CheckDataPinsMember(sys.arena, &m, files, versions, mut f).Must()
    for x in f.Items() {
        Assert(x.rule == "data-pins" && x.file == "engine/base/data/VERSIONS.txt")
    }
    return f.Items().Len()
}

const VersionsSample: str = "# UCD pins\nucd_version: 17.0.0\n\nucd/UnicodeData.txt | 2e1efc1d | https://www.unicode.org/Public/17.0.0/ucd/UnicodeData.txt\nucd/Scripts.txt | 9f5e50d3 | https://www.unicode.org/Public/17.0.0/ucd/Scripts.txt\n"

test "data-pins: every data file is listed in data/VERSIONS.txt, which names a version or commit" (sys: &System) {
    listed := ["ucd/UnicodeData.txt", "ucd/Scripts.txt"]
    Assert(DataFindings(sys, listed[..], some(VersionsSample)) == 0)
    Assert(DataFindings(sys, listed[0..0], none) == 0)
    unlisted := ["ucd/UnicodeData.txt", "ucd/Blocks.txt"]
    Assert(DataFindings(sys, unlisted[..], some(VersionsSample)) == 1)
    Assert(DataFindings(sys, listed[..], none) == 1)
    Assert(DataFindings(sys, listed[..], some("ucd/UnicodeData.txt | 2e1efc1d\nucd/Scripts.txt | 9f5e50d3\n")) == 1)
}

test "data-pins: the walk collects data files and VERSIONS.txt, and a data module's .mk files are not data" (sys: &System) {
    a := sys.arena
    tmp := fs.TempDir(a, sys.io).Must()
    root := JoinPath(a, tmp, "oct_lint_data_pins_test").Must()
    fs.RemoveAll(sys.io, root) else {}
    defer {
        fs.RemoveAll(sys.io, root) else {}
    }
    fs.MakeDirAll(sys.io, JoinPath(a, root, "m/data/ucd").Must()).Must()
    fs.MakeDirAll(sys.io, JoinPath(a, root, "h/data").Must()).Must()
    fs.MakeDirAll(sys.io, JoinPath(a, root, "tools").Must()).Must()
    fs.WriteAll(sys.io, JoinPath(a, root, "m/data/VERSIONS.txt").Must(), "ucd_version: 17.0.0\n".AsBytes()).Must()
    fs.WriteAll(sys.io, JoinPath(a, root, "m/data/ucd/A.txt").Must(), "a".AsBytes()).Must()
    fs.WriteAll(sys.io, JoinPath(a, root, "h/data/data.mk").Must(), "F() {\n}\n".AsBytes()).Must()
    for dir in ["m", "h"] {
        m := MemberSpec(dir: dir, name: "oct_x", layer: "0 base", deps: List[str].New(a), unsafe_modules: List[str].New(a), asm_sources: List[str].New(a), c_sources: List[str].New(a), bins: List[str].New(a))
        var scan := MemberScan(sources: List[SourceFile].New(a), asm_globals: List[str].New(a), data_files: List[str].New(a), versions: none)
        CollectMemberFiles(a, sys.io, root, &m, "", mut scan).Must()
        if dir == "m" {
            Assert(scan.data_files.Items().Len() == 1 && scan.data_files.Items()[0] == "ucd/A.txt" && scan.versions.IsSome())
            Assert(scan.sources.Items().Len() == 0)
            var f := List[Finding].New(a)
            CheckDataPinsMember(a, &m, scan.data_files.Items(), scan.versions, mut f).Must()
            Assert(f.Items().Len() == 1)
        } else {
            Assert(scan.data_files.Items().Len() == 0 && scan.versions.IsNone() && scan.sources.Items().Len() == 1)
        }
    }
    // The tool pins: spec.version missing, then empty (no version and none of its three pins), then a
    // tools/<name>.version that does not parse.
    var f0 := List[Finding].New(a)
    CheckToolPins(a, sys.io, root, mut f0).Must()
    Assert(f0.Items().Len() == 1 && f0.Items()[0].file == SpecVersionPath)
    spec_pin := JoinPath(a, root, SpecVersionPath).Must()
    fs.WriteAll(sys.io, spec_pin, "".AsBytes()).Must()
    var f_empty := List[Finding].New(a)
    CheckToolPins(a, sys.io, root, mut f_empty).Must()
    Assert(f_empty.Items().Len() == 4)
    for x in f_empty.Items() {
        Assert(x.file == SpecVersionPath)
    }
    fs.WriteAll(sys.io, spec_pin, SpecPinSample.AsBytes()).Must()
    fs.WriteAll(sys.io, JoinPath(a, root, "tools/llvm.version").Must(), "llvm 21\n".AsBytes()).Must()
    var f1 := List[Finding].New(a)
    CheckToolPins(a, sys.io, root, mut f1).Must()
    Assert(f1.Items().Len() == 2 && f1.Items()[0].file == "tools/llvm.version")
}
