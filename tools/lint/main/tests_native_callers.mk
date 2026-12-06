// Why: Tests the `native-callers` lint rule restricting CFG and unwind registration to `oct_jit.rt`.
// What: `NativeCallerFixture`, `NativeCallerFindings`, and four `test` blocks.
// How: Exercises direct, aliased, relative, BOM-prefixed, and test-block references plus policy-row validation.

const NativeCallerFixture: str = "SetValidCallTargets oct_jit.rt\nInstallUnwindCallback oct_jit.rt\nDeleteUnwindTable oct_jit.rt\nRegisterFirstGlintUnwind oct_jit.rt\n"

NativeCallerFindings(sys: &System, member: str, mod: str, text: str): int {
    a := sys.arena
    layout := MakeTestLayout(a).Must()
    var findings := List[Finding].New(a)
    allowed := ParseNativeCallers(a, NativeCallerFixture, mut findings).Must()
    sf := MakeSrc(member, mod, "tests_fixture.mk", "tests_fixture.mk", true, false, text)
    CheckNativeCallersFile(a, &layout, &sf, allowed.Items(), mut findings).Must()
    for f in findings.Items() {
        Assert(f.rule == NativeCallersRule && f.file == sf.rel_path)
    }
    return findings.Items().Len()
}

test "native-callers: imports, aliases and function values are restricted to oct_jit.rt" (sys: &System) {
    direct := "import oct_platform.native\nF() { native.SetValidCallTargets() }\n"
    aliased := "import os = oct_platform.\n    native\nF() { _ = os . InstallUnwindCallback }\n"
    relative := "import native\nF() { _ = native.\n    DeleteUnwindTable }\n"
    bom := "\u{FEFF}import\r\n    os = oct_platform . // keep reading the path\r\n    native\r\nF() { _ = os.DeleteUnwindTable }\r\n"
    Assert(NativeCallerFindings(sys, "oct_jit", "glint", direct) == 1)
    Assert(NativeCallerFindings(sys, "oct_jit", "glint", aliased) == 1)
    Assert(NativeCallerFindings(sys, "oct_platform", "vm", relative) == 1)
    Assert(NativeCallerFindings(sys, "oct_jit", "glint", bom) == 1)
    Assert(NativeCallerFindings(sys, "oct_jit", "rt", direct) == 0)
    Assert(NativeCallerFindings(sys, "oct_jit", "rt", aliased) == 0)
    Assert(NativeCallerFindings(sys, "oct_exec", "rt", direct) == 1)
    fixed := "import platform_os = oct_platform.native\nF() { _ = platform_os.RegisterFirstGlintUnwind }\n"
    Assert(NativeCallerFindings(sys, "oct_jit", "glint", fixed) == 1)
    Assert(NativeCallerFindings(sys, "oct_jit", "rt", fixed) == 0)
}

test "native-callers: only genuine test blocks exempt references, including in target-native source" (sys: &System) {
    text := "export DeleteUnwindTable() {}\n  test\t\"qualified calls are allowed here\" { _ = DeleteUnwindTable }\nF() { DeleteUnwindTable() }\n"
    Assert(NativeCallerFindings(sys, "oct_platform", "windows", text) == 1)
    Assert(NativeCallerFindings(sys, "oct_platform", "linux", text) == 1)
    imported := "import oct_platform.native\ntest \"unit test\" (\n    sys: &System,\n) { native.InstallUnwindCallback() }\nF() { _ = native.InstallUnwindCallback }\n"
    Assert(NativeCallerFindings(sys, "oct_jit", "glint", imported) == 1)
    separate_test_name := "\u{FEFF}test// comment after the keyword\n    r\"unit test name\" { _ = DeleteUnwindTable }\nF() { _ = DeleteUnwindTable }\n"
    Assert(NativeCallerFindings(sys, "oct_platform", "windows", separate_test_name) == 1)
    declaration := "struct Fixture {\n    DeleteUnwindTable: int\n}\nexport fn DeleteUnwindTable() { _ = DeleteUnwindTable }\n"
    Assert(NativeCallerFindings(sys, "oct_platform", "windows", declaration) == 1)
    raw_literal := "import oct_platform.native\nF() { Hold(r\"\\\", native.DeleteUnwindTable) }\n"
    Assert(NativeCallerFindings(sys, "oct_jit", "glint", raw_literal) == 1)
}

test "native-callers: similar names, other modules, comments and literals pass" (sys: &System) {
    similar := "import oct_platform.native\nF() { // native.DeleteUnwindTable()\n    _ = \"native.InstallUnwindCallback\"\n    _ = \"\"\"\n        native.SetValidCallTargets\n        \"\"\"\n    _ = native.DeleteUnwindTableCopy\n    _ = xenon_native.DeleteUnwindTable\n    _ = thing.native.DeleteUnwindTable\n}\n"
    Assert(NativeCallerFindings(sys, "oct_jit", "glint", similar) == 0)
    other := "import native = oct_platform.vm\nF() { _ = native.DeleteUnwindTable }\n"
    Assert(NativeCallerFindings(sys, "oct_jit", "glint", other) == 0)
    fake_import := "const Text: str = \"\"\"\nimport other = oct_platform.native\n\"\"\"\nF(other: Other) { _ = other.DeleteUnwindTable }\n"
    Assert(NativeCallerFindings(sys, "oct_jit", "glint", fake_import) == 0)
    Assert(NativeCallerFindings(sys, "oct_jit", "glint", "F() { _ = DeleteUnwindTable }\n") == 0)
}

test "native-callers: missing, incorrect, duplicate and unknown policy rows fail" (sys: &System) {
    a := sys.arena
    var empty := List[Finding].New(a)
    absent := ParseNativeCallers(a, "", mut empty).Must()
    Assert(absent.Items().Len() == 0 && empty.Items().Len() == 4)

    var bad := List[Finding].New(a)
    partial := "  # policy\r\nSetValidCallTargets oct_jit.glint\r\nInstallUnwindCallback\toct_jit.rt\r\nInstallUnwindCallback oct_jit.rt\r\nDeleteUnwindTableCopy oct_jit.rt\r\nDeleteUnwindTable oct_jit.rt oct_jit.glint"
    allowed := ParseNativeCallers(a, partial, mut bad).Must()
    Assert(allowed.Items().Len() == 1 && allowed.Items()[0] == "InstallUnwindCallback" && bad.Items().Len() == 7)
    for f in bad.Items() {
        Assert(f.rule == NativeCallersRule && f.file == NativeCallersPath)
    }

    layout := MakeTestLayout(a).Must()
    text := "import oct_platform.native\nF() { _ = native.DeleteUnwindTable }\n"
    sf := MakeSrc("oct_jit", "rt", "engine/jit/rt/install.mk", "install.mk", false, false, text)
    CheckNativeCallersFile(a, &layout, &sf, allowed.Items(), mut bad).Must()
    Assert(bad.Items().Len() == 8 && bad.Items()[7].file == sf.rel_path && bad.Items()[7].line == 2)
}
