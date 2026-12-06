// Why: Enforces the `native-callers` rule restricting CFG and unwind-table registration calls to `oct_jit.rt`.
// What: `NativeCallersPath`, `NativeCallersRule`, `NativeCallerModule`, `NativeRegistrationFns`, `ParseNativeCallers`, and `CheckNativeCallersFile`.
// How: Validates `tools/lint/native-callers.txt` policy rows and flags non-test references to `SetValidCallTargets`, `InstallUnwindCallback`, `DeleteUnwindTable`, or `RegisterFirstGlintUnwind` outside `oct_jit.rt`.

const NativeCallersPath: str = "tools/lint/native-callers.txt"
const NativeCallersRule: str = "native-callers"
const NativeCallerModule: str = "oct_jit.rt"
const NativeRegistrationFns: [4]str = ["SetValidCallTargets", "InstallUnwindCallback", "DeleteUnwindTable", "RegisterFirstGlintUnwind"]

// Every required registration function must have exactly one policy row naming its allowed caller.
ParseNativeCallers(a: &Arena into findings, text: str into a, findings: mut List[Finding]): OutOfMemory!List[str] from a, text {
    var allowed := List[str].New(a)
    var pos := 0
    var ln := 0
    for pos < text.Len() {
        end := LineEnd(text, pos)
        line := TrimSpace(LineAt(text, pos, end))
        pos = end + 1
        ln += 1
        if line.Len() == 0 || line.AsBytes()[0] == ByteHash {
            continue
        }
        name := FirstField(line)
        caller := TrimSpace(line[name.Len()..line.Len()])
        if !ListHas(NativeRegistrationFns[..], name) || caller != NativeCallerModule || ListHas(allowed.Items(), name) {
            try AddFinding(a, findings, NativeCallersRule, NativeCallersPath, ln, "L-401: expected one `<registration function> oct_jit.rt` row per function")
            continue
        }
        try allowed.Push(name)
    }
    for name in NativeRegistrationFns {
        if !ListHas(allowed.Items(), name) {
            msg := try a.Fmt("L-401: missing `{n} oct_jit.rt`", (n: name))
            try AddFinding(a, findings, NativeCallersRule, NativeCallersPath, 1, msg)
        }
    }
    return allowed
}

// Ignore comments, literals and real test blocks. A helper in a tests_*.mk file still belongs to its module.
CheckNativeCallersFile(a: &Arena into findings, layout: &WorkspaceLayout, sf: &SourceFile, allowed: []str, findings: mut List[Finding]): OutOfMemory!void {
    var mentions_registration := false
    for name in NativeRegistrationFns {
        if Contains(sf.text, name) {
            mentions_registration = true
            break
        }
    }
    if !mentions_registration {
        return
    }
    in_native := sf.member == "oct_platform" && NormalizeModDir(sf.member, sf.mod_dir) == "native"
    in_rt := IsModuleEntry(NativeCallerModule, sf.member, sf.mod_dir)
    code := try CodeOnly(a, sf.text)
    imports := try ParseResolvedImports(a, layout, sf.member, code)
    bs := code.AsBytes()
    for name in NativeRegistrationFns {
        if in_rt && ListHas(allowed, name) {
            continue
        }
        var at := FindSub(code, name, 0)
        for at >= 0 {
            if IsWordAt(bs, at, name.Len(), true) && IsNativeRegistrationRef(code, at, name.Len(), in_native, imports.Items()) {
                msg := try a.Fmt("L-401: only oct_jit.rt may reference oct_platform.native.{n} outside a test block", (n: name))
                try AddFinding(a, findings, NativeCallersRule, sf.rel_path, LineOf(bs, at), msg)
            }
            at = FindSub(code, name, at + name.Len())
        }
    }
}

// End of the previous token, skipping whitespace in the masked source.
PrevNativeTokenEnd(bs: []u8, at: int): int {
    var end := at
    for end > 0 && (IsSpace(bs[end - 1]) || bs[end - 1] == ByteLf) {
        end -= 1
    }
    return end
}

IsNativeRegistrationRef(code: str, at: int, name_len: int, in_native: bool, imports: []FileImport): bool {
    bs := code.AsBytes()
    prev := PrevNativeTokenEnd(bs, at)
    if prev == 0 || bs[prev - 1] != ByteDot {
        if !in_native {
            return false
        }
        // Declaration and field names do not refer to the wrapper.
        var before := IdentEndingAt(code, prev)
        if before == "fn" {
            before = IdentEndingAt(code, PrevNativeTokenEnd(bs, prev - before.Len()))
        }
        next := SkipSpaces(bs, at + name_len)
        return before != "export" && (next >= bs.Len() || bs[next] != ByteColon)
    }
    alias_end := PrevNativeTokenEnd(bs, prev - 1)
    alias := IdentEndingAt(code, alias_end)
    before_alias := PrevNativeTokenEnd(bs, alias_end - alias.Len())
    if before_alias > 0 && bs[before_alias - 1] == ByteDot {
        return false
    }
    for imp in imports {
        if imp.member == "oct_platform" && imp.norm_mod == "native" && imp.alias == alias {
            return true
        }
    }
    return false
}
