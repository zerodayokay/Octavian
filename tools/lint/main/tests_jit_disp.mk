// Why: Tests the `jit-disp` rule against `Mem` constructors, struct literals, field assignments, and non-code exclusions.
// What: `MasmDecls`, `DispFindings`, `JitSrc`, `Glint`, and five `test` blocks.
// How: Feeds synthetic `oct_jit` source snippets alongside `masm_x64` declarations to verify literal displacements are caught while layout constants, comments, strings, and `test` blocks pass.

// Sample `masm_x64` fixture defining `Mem` constructors and multi-line `Enc` methods.
const MasmDecls: str = "/// doc\nexport struct Mem {\n    export base: ?Gpr\n    export disp: i32\n    pad: [2]i32\n}\n\nexport Mem.Plus(base: Gpr, disp: i32): Mem {\n    return Mem(base: some(base), index: none, scale: Scale.S1, disp: disp)\n}\n\nexport Mem.Indexed(base: Gpr, index: Gpr, scale: Scale, disp: i32): Mem {\n    return Mem(base: some(base), index: some(index), scale: scale, disp: disp)\n}\n\nexport Enc.LoadCell(\n    mut self,\n    dst: Gpr,\n    disp: i32,\n) {\n}\n\nexport Enc.AluRI(mut self, op: AluOp, w: Width, dst: Gpr, imm: i32) {\n}\n"

// DispFindings runs jit-disp over `text` as file `name` of oct_jit's module `mod_dir`, beside MasmDecls.
DispFindings(sys: &System, mod_dir: str into sys, name: str into sys, text: str into sys): int {
    a := sys.arena
    var files := List[SourceFile].New(a)
    files.Push(JitSrc("masm_x64", "masm_x64.mk", MasmDecls)).Must()
    files.Push(JitSrc(mod_dir, name, text)).Must()
    var f := List[Finding].New(a)
    CheckJitDispWorkspace(a, files.Items(), mut f).Must()
    for x in f.Items() {
        Assert(x.rule == "jit-disp" && x.file == "engine/jit/x/x.mk")
    }
    return f.Items().Len()
}

// JitSrc is a oct_jit source file; a name starting `tests_` is a test file.
JitSrc(mod_dir: str, name: str, text: str): SourceFile from mod_dir, name, text {
    sf := MakeSrc("oct_jit", mod_dir, "engine/jit/x/x.mk", name, HasPrefix(name, "tests_"), false, text)
    return sf
}

// Glint is DispFindings over a body in a function of oct_jit.glint.
Glint(sys: &System, body: str into sys): int {
    text := sys.arena.Fmt("import masm_x64\n\nF(e: mut Enc) {{\n{b}\n}}\n", (b: body)) else { "" }
    return DispFindings(sys, "glint", "glint.mk", text)
}

test "jit-disp: a literal displacement of a Mem constructor, 0 included, is reported" (sys: &System) {
    Assert(Glint(sys, "    m := Mem.Plus(Gpr.Rbx, 8)") == 1)
    Assert(Glint(sys, "    m := masm_x64.Mem.Plus(Gpr.Rbx, 0)") == 1)
    Assert(Glint(sys, "    m := Mem.Indexed(Gpr.R14, Gpr.Rcx, Scale.S8, -16)") == 1)
    Assert(Glint(sys, "    m := Mem.Plus(Gpr.Rbx, layout.CxRealm + 8)") == 1)
    Assert(Glint(sys, "    m := Mem.Plus(Gpr.Rbx, layout.CxRealm)") == 0)
    Assert(Glint(sys, "    m := Mem.Indexed(Gpr.R14, Gpr.Rcx, Scale.S8, layout.CxCode)") == 0)
    // A literal in another argument is not a displacement.
    Assert(Glint(sys, "    m := Mem.Plus(RegAt(3), layout.CxRealm)") == 0)
    // A call that spans lines.
    Assert(Glint(sys, "    m := Mem.Indexed(\n        Gpr.R14,\n        Gpr.Rcx,\n        Scale.S8,\n        16,\n    )") == 1)
    // A static method of another type is not Mem's.
    Assert(Glint(sys, "    m := Other.Plus(Gpr.Rbx, 8)") == 0)
}

test "jit-disp: the disp field of a Mem built as a struct, and a method's disp parameter" (sys: &System) {
    Assert(Glint(sys, "    m := Mem(base: some(Gpr.Rbx), index: none, scale: Scale.S1, disp: 24)") == 1)
    Assert(Glint(sys, "    m := Mem(\n        base: some(Gpr.Rbx),\n        index: none,\n        scale: Scale.S1,\n        disp: 0,\n    )") == 1)
    Assert(Glint(sys, "    m := Mem(base: some(Gpr.Rbx), index: none, scale: Scale.S1, disp: layout.CxVmSp)") == 0)
    // A method that takes self: any receiver calls it; the argument index skips self.
    Assert(Glint(sys, "    e.LoadCell(Gpr.Rax, 24)") == 1)
    Assert(Glint(sys, "    e.LoadCell(Gpr.R9, layout.CxRealm)") == 0)
    // An immediate is not a displacement.
    Assert(Glint(sys, "    e.AluRI(AluOp.Add, Width.W64, Gpr.Rax, 8)") == 0)
}

test "jit-disp: a literal assigned to a Mem's disp field is reported; a comparison is not" (sys: &System) {
    Assert(Glint(sys, "    m.disp = 8") == 1)
    Assert(Glint(sys, "    m.disp += 8") == 1)
    Assert(Glint(sys, "    m.disp -= layout.CxRealm + 16") == 1)
    Assert(Glint(sys, "    m.disp = -0") == 1)
    Assert(Glint(sys, "    m.disp = layout.CxRealm") == 0)
    Assert(Glint(sys, "    z := m.disp >= 8 && m.disp <= 127 && m.disp != 0") == 0)
    // Every assignment operator sets the field; a comparison, shift, or sum
    // reads it.
    for op in ["=", "+=", "-=", "*=", "/=", "%=", "+%=", "-%=", "*%=", "<<=", ">>=", "&=", "|=", "^="] {
        Assert(Glint(sys, try sys.arena.Fmt("    m.disp {o} 8", (o: op))) == 1)
    }
    for op in ["==", "!=", "<=", ">=", "<", ">", "<<", ">>", "+"] {
        Assert(Glint(sys, try sys.arena.Fmt("    z := m.disp {o} 8", (o: op))) == 0)
    }
}

test "jit-disp: comments, strings, field reads, declarations and test code are not read" (sys: &System) {
    Assert(Glint(sys, "    // m := Mem.Plus(Gpr.Rbx, 8)") == 0)
    Assert(Glint(sys, "    s := \"Mem.Plus(Gpr.Rbx, 8) disp: 8\"") == 0)
    Assert(Glint(sys, "    z := m.disp == 0") == 0)
    // The masm's own declarations, a field typed `[2]i32` among them, report nothing.
    Assert(DispFindings(sys, "masm", "masm.mk", MasmDecls) == 0)
    test_block := "test \"t\" {\n    m := Mem.Plus(Gpr.Rbx, 8)\n}\n"
    Assert(DispFindings(sys, "glint", "glint.mk", test_block) == 0)
    Assert(DispFindings(sys, "glint", "tests_glint.mk", "T() {\n    m := Mem.Plus(Gpr.Rbx, 8)\n}\n") == 0)
    // A `"""` string is blanked to its closing quotes: its lines are not code, and a brace in it ends no `test` block
    // early or late.
    brace_in_test := "test \"t\" {\n    s := \"\"\"\n        {\n        \"\"\"\n}\n\nF() {\n    m := Mem.Plus(Gpr.Rbx, 8)\n}\n"
    Assert(DispFindings(sys, "glint", "glint.mk", brace_in_test) == 1)
    Assert(Glint(sys, "    s := \"\"\"\n        Mem.Plus(Gpr.Rbx, 8)\n        \"\"\"") == 0)
    Assert(Glint(sys, "    s := \"\"\"\n        \\\"\"\" Mem.Plus(Gpr.Rbx, 8)\n        \"\"\"") == 0)
    // oct_jit.layout is where the offsets are written.
    Assert(DispFindings(sys, "layout", "layout.mk", "F() {\n    m := Mem.Plus(Gpr.Rbx, 8)\n}\n") == 0)
}

test "jit-disp: other members are not read, and the finding names the literal's line" (sys: &System) {
    a := sys.arena
    var files := List[SourceFile].New(a)
    files.Push(JitSrc("masm_x64", "masm_x64.mk", MasmDecls)).Must()
    files.Push(MakeSrc("oct_exec", "ray", "engine/exec/ray/x.mk", "x.mk", false, false, "F() {\n    m := Mem.Plus(Gpr.Rbx, 8)\n}\n")).Must()
    files.Push(JitSrc("helios_x64", "x.mk", "F() {\n\n    m := Mem.Plus(\n        Gpr.Rbx,\n        8,\n    )\n}\n")).Must()
    var f := List[Finding].New(a)
    CheckJitDispWorkspace(a, files.Items(), mut f).Must()
    Assert(f.Items().Len() == 1 && f.Items()[0].line == 5)
}
