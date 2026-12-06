// Why: Tests the `frame-forms` rule confining privileged frame-manipulation calls to `oct_jit.masm`.
// What: `HrdFrameFormFindings` and two `test` blocks.
// How: Checks multi-line method calls, `masm` vs non-`masm` modules, declarations, comments, strings, and `test` blocks.

HrdFrameFormFindings(sys: &System, member: str into sys, dir: str into sys, file: str into sys, text: str into sys): mut []Finding from sys {
    a := sys.arena
    sf := MakeSrc(member, dir, "fixture.mk", file, HasPrefix(file, "tests_"), false, text)
    var findings := List[Finding].New(a)
    CheckFrameFormsFile(a, &sf, mut findings).Must()
    return findings.Done()
}

test "frame-forms: only masm can reference the privileged encoder forms" (sys: &System) {
    for name in HrdFrameForms {
        src := try sys.arena.Fmt("F(e: mut Enc) {{\n    e\n        .{n}\n        ()\n}}\n", (n: name))
        fs := HrdFrameFormFindings(sys, "oct_jit", "helios_x64", "emit.mk", src)
        Assert(fs.Len() == 1 && fs[0].rule == "frame-forms" && fs[0].line == 3)
        Assert(HrdFrameFormFindings(sys, "oct_jit", "masm", "frame.mk", src).Len() == 0)
        Assert(HrdFrameFormFindings(sys, "oct_jit", "masm_x64", "other.mk", src).Len() == 1)
        Assert(HrdFrameFormFindings(sys, "another_member", "masm", "frame.mk", src).Len() == 1)
    }
    decl := "export Enc.FramePopBase(mut self) {}\nF(e: mut Enc) { e.FramePopBase() }"
    fs := HrdFrameFormFindings(sys, "oct_jit", "masm_x64", "guard.mk", decl)
    Assert(fs.Len() == 1 && fs[0].line == 2)
    ref := "F() { f := masm_x64.Enc.FramePopBase; f() }"
    Assert(HrdFrameFormFindings(sys, "oct_jit", "helios_x64", "emit.mk", ref).Len() == 1)
}

test "frame-forms: skips comments, strings, test blocks and unrelated names" (sys: &System) {
    src := "// e.FrameSetBase()\ntest \"sample\" { e.FrameAdjustSp() }\nF(e: mut Enc) { _ = \"e.FrameRestoreSp()\"; e.OtherFramePopBase(); e.FramePopBaseExtra() }\n"
    Assert(HrdFrameFormFindings(sys, "oct_jit", "helios_x64", "tests_sample.mk", src).Len() == 0)
    helper := "test \"sample\" { e.FrameAdjustSp() }\nF(e: mut Enc) { e.FrameAdjustSp() }"
    Assert(HrdFrameFormFindings(sys, "oct_jit", "helios_x64", "tests_sample.mk", helper).Len() == 1)
}
