// Why: Enforces the `frame-forms` rule confining privileged Helios frame-base instructions to `oct_jit.masm`.
// What: `HrdFrameForms`, `CheckFrameFormsFile`, `HrdCheckFrameForms`, and `HrdFrameFormDeclaration`.
// How: Scans non-`masm` files (excluding `test` blocks) for references to `FrameSetBase`, `FrameAdjustSp`, `FrameRestoreSp`, or `FramePopBase`.

const HrdFrameForms: [4]str = ["FrameSetBase", "FrameAdjustSp", "FrameRestoreSp", "FramePopBase"]

CheckFrameFormsFile(a: &Arena into findings, sf: &SourceFile, findings: mut List[Finding]): OutOfMemory!void {
    if sf.member == "oct_jit" && sf.mod_dir == "masm" {
        return
    }
    for name in HrdFrameForms {
        if Contains(sf.text, name) {
            code := try CodeOnly(a, sf.text)
            try HrdCheckFrameForms(a, sf, code, findings)
            return
        }
    }
}

HrdCheckFrameForms(a: &Arena into findings, sf: &SourceFile, code: str, findings: mut List[Finding]): OutOfMemory!void {
    bs := code.AsBytes()
    for name in HrdFrameForms {
        var at := FindSub(code, name, 0)
        for at >= 0 {
            // Reserve these method names, including method references that can be called through another name.
            if IsWordAt(bs, at, name.Len(), true) {
                prev := PrevNativeTokenEnd(bs, at)
                if prev > 0 && bs[prev - 1] == ByteDot && !HrdFrameFormDeclaration(sf, code, prev - 1) {
                    msg := try a.Fmt("L-420 R3: only oct_jit.masm may use {n}", (n: name))
                    try AddFinding(a, findings, "frame-forms", sf.rel_path, LineOf(bs, at), msg)
                }
            }
            at = FindSub(code, name, at + name.Len())
        }
    }
}

// The method definitions name their owning type. Their uses still need the same check as any other reference.
HrdFrameFormDeclaration(sf: &SourceFile, code: str, dot: int): bool {
    if sf.member != "oct_jit" || sf.mod_dir != "masm_x64" || sf.file_name != "guard.mk" {
        return false
    }
    bs := code.AsBytes()
    var row := dot
    for row > 0 && bs[row - 1] != ByteLf {
        row -= 1
    }
    return TrimSpace(code[row..dot]) == "export Enc"
}
