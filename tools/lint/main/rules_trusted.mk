// Why: Enforces the `trusted-get` rule ensuring all `TrustedTable` accesses outside `oct_platform.vm` go through `TrustedTable` methods.
// What: `TrustedTableMethods`, `TrustedField`, `IsTrustedGetExempt`, `CollectTrustedFields`, `TrackTrustedLocals`, `CheckTrustedUses`, `CheckTrustedGetFile`, and `CheckTrustedGetWorkspace`.
// How: Discovers every `TrustedTable[...]` struct field across the workspace and verifies reads/writes on fields, parameters, and local aliases use approved masked-index methods.

// `TrustedTable` methods (`engine/platform/vm/trusted_table.mk`): reads go through `Get`, `EntryAddr`, or
// `ExactEntryAddr`, which mask the index; the remaining methods write under the owner's lock with bounds
// checks or read table sizes. `GrowZeroed` grows with an all-zero free entry.
const TrustedTableMethods: [10]str = ["Get", "EntryAddr", "ExactEntryAddr", "Set", "Grow", "GrowZeroed", "CommittedLen", "MaxLen", "Release", "QueryPage"]

// One TrustedTable struct field: a table of its module.
struct TrustedField {
    member: str
    mod_dir: str
    field: str
}

// IsTrustedGetExempt returns true for test files and for oct_platform.vm, which implements TrustedTable.
IsTrustedGetExempt(sf: &SourceFile): bool {
    return sf.is_test || (sf.member == "oct_platform" && sf.mod_dir == "vm")
}

// CollectTrustedFields adds every struct field `sf` declares with a `TrustedTable[...]` type.
CollectTrustedFields(sf: &SourceFile, out: mut List[TrustedField]): OutOfMemory!void *sf into out {
    if IsTrustedGetExempt(sf) || FindSub(sf.text, "TrustedTable[", 0) < 0 {
        return
    }
    text := sf.text
    var pos := 0
    var depth := 0
    var in_struct := false
    for pos < text.Len() {
        end := LineEnd(text, pos)
        code := TrimSpace(StripLineComment(LineAt(text, pos, end)))
        pos = end + 1
        if depth == 0 {
            in_struct = FindCodeWord(code, "struct", 0) >= 0
        } else if depth == 1 && in_struct && FindCodeSub(code, "TrustedTable[", 0) >= 0 {
            colon := FindByteFrom(code, ByteColon, 0)
            field := if colon > 0 { IdentEndingAt(code, colon) } else { "" }
            if field.Len() > 0 {
                try out.Push(TrustedField(member: sf.member, mod_dir: sf.mod_dir, field: field))
            }
        }
        depth += CountBraces(code)
        if depth < 0 {
            depth = 0
        }
    }
}

// TrustedUseProblem returns the `trusted-get` violation for tracked table `name` at `hit` in `code`, or "".
TrustedUseProblem(code: str, hit: int, name: str): str from code, name {
    bs := code.AsBytes()
    end := hit + name.Len()
    if end < bs.Len() && bs[end] == ByteLBracket {
        return "SX8: indexing a TrustedTable directly; read it through `TrustedTable.Get`"
    }
    if end + 1 < bs.Len() && bs[end] == ByteDot {
        member := IdentStartingAt(code, end + 1)
        if member.Len() > 0 && !ListHas(TrustedTableMethods[..], member) {
            return "SX8: access to a TrustedTable outside its methods; read it through `TrustedTable.Get`"
        }
    }
    return ""
}

// RefersToTable returns true if `rhs` names tracked table `n` other than as a method call's receiver
// (`&self.descs`, `mut *raw.Of(&t)`), so the value it binds is the table itself: a field after a `.`, a local as
// a whole word not after one.
RefersToTable(rhs: str, n: str, is_field: bool): bool {
    bs := rhs.AsBytes()
    var pos := 0
    for {
        h := if is_field { FindCodeWord(rhs, n, pos) } else { FindLocalWord(rhs, n, pos) }
        if h < 0 {
            return false
        }
        pos = h + 1
        end := h + n.Len()
        if is_field && (h == 0 || bs[h - 1] != ByteDot) {
            continue
        }
        if end >= bs.Len() || bs[end] != ByteDot {
            return true
        }
    }
}

// TrackTrustedLocals adds the locals a line binds to a TrustedTable: each parameter or local annotated with a
// `TrustedTable` type, a local made by `TrustedTable[...].New`, and an alias of a tracked table.
TrackTrustedLocals(code: str into locals, tables: []str, locals: mut List[str]): OutOfMemory!void {
    var tt := FindCodeSub(code, "TrustedTable", 0)
    for tt > 0 {
        var c := tt - 1
        for c >= 0 && code.AsBytes()[c] != ByteColon {
            c -= 1
        }
        name := if c > 0 { IdentEndingAt(code, c) } else { "" }
        if name.Len() > 0 && !ListHas(locals.Items(), name) {
            try locals.Push(name)
        }
        tt = FindCodeSub(code, "TrustedTable", tt + 1)
    }
    asg := SplitAssign(code)
    if !asg.declares || asg.target.Len() == 0 || ListHas(locals.Items(), asg.target) {
        return
    }
    var aliases := FindCodeSub(asg.rhs, "TrustedTable", 0) >= 0
    for n in locals.Items() {
        aliases = aliases || RefersToTable(asg.rhs, n, false)
    }
    for n in tables {
        aliases = aliases || RefersToTable(asg.rhs, n, true)
    }
    if aliases {
        try locals.Push(asg.target)
    }
}

// CheckTrustedUses reports every use of a tracked table on `code` that bypasses TrustedTable's methods: a field
// is matched after a `.` (`self.table`), a local as a whole word not after a `.`.
CheckTrustedUses(
    a: &Arena into findings,
    sf: &SourceFile,
    ln: int,
    code: str,
    names: []str,
    is_field: bool,
    findings: mut List[Finding],
): OutOfMemory!void {
    bs := code.AsBytes()
    for n in names {
        var pos := 0
        for {
            hit := FindCodeWord(code, n, pos)
            if hit < 0 {
                break
            }
            pos = hit + 1
            if (hit > 0 && bs[hit - 1] == ByteDot) != is_field {
                continue
            }
            problem := TrustedUseProblem(code, hit, n)
            if problem.Len() > 0 {
                try AddFinding(a, findings, "trusted-get", sf.rel_path, ln, problem)
                break
            }
        }
    }
}

// CheckTrustedGetFile checks one file's uses of its module's TrustedTable fields (`table_fields` holds every module's)
// and of the parameters, locals and aliases that hold a table.
CheckTrustedGetFile(
    a: &Arena into findings,
    sf: &SourceFile,
    table_fields: []TrustedField,
    findings: mut List[Finding],
): OutOfMemory!void *sf into a, *table_fields into a {
    if IsTrustedGetExempt(sf) {
        return
    }
    var tables := List[str].New(a)
    for f in table_fields {
        if f.member == sf.member && f.mod_dir == sf.mod_dir && !ListHas(tables.Items(), f.field) {
            try tables.Push(f.field)
        }
    }
    text := sf.text
    if tables.Len() == 0 && FindSub(text, "TrustedTable", 0) < 0 {
        return
    }
    var locals := List[str].New(a)
    var pos := 0
    var ln := 0
    var depth := 0
    var in_struct := false
    for pos < text.Len() {
        end := LineEnd(text, pos)
        code := TrimSpace(StripLineComment(LineAt(text, pos, end)))
        pos = end + 1
        ln += 1
        if depth == 0 {
            in_struct = FindCodeWord(code, "struct", 0) >= 0
            // A declaration's locals start empty; a multi-line signature's parameter lines are at depth 0 too.
            if DeclName(code).name.Len() > 0 {
                locals.Clear()
            }
        }
        // A struct's field lines declare its tables; they do not use them.
        if !in_struct {
            try TrackTrustedLocals(code, tables.Items(), mut locals)
            try CheckTrustedUses(a, sf, ln, code, tables.Items(), true, findings)
            try CheckTrustedUses(a, sf, ln, code, locals.Items(), false, findings)
        }
        depth += CountBraces(code)
        if depth <= 0 {
            depth = 0
        }
    }
}

// Checks `trusted-get` over the workspace: collects `TrustedTable` fields first, then checks every file's uses.
CheckTrustedGetWorkspace(
    a: &Arena into findings,
    files: []SourceFile,
    findings: mut List[Finding],
): OutOfMemory!void *files into a, *files into findings {
    var table_fields := List[TrustedField].New(a)
    for sf in files {
        try CollectTrustedFields(&sf, mut table_fields)
    }
    for sf in files {
        try CheckTrustedGetFile(a, &sf, table_fields.Items(), findings)
    }
}
