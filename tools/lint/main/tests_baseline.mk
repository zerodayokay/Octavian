// Why: Tests `oct_lint --baseline` parsing, carried-count matching, excess/unlisted failure reporting, and malformed line rejection.
// What: `AddTestFindings`, `TestBaseline`, and five `test` blocks covering `ParseBaseline` and `ApplyBaseline`.
// How: Constructs synthetic `Finding` lists to verify under-count, exact-count, over-count, unlisted-rule, and syntax-error cases.

// Findings of `rule` in `file`, `n` of them, appended to `out`.
AddTestFindings(a: &Arena into out, out: mut List[Finding], rule: str, file: str, n: int): OutOfMemory!void {
    for i in 0..n {
        try AddFinding(a, out, rule, file, i + 1, "planted")
    }
}

const TestBaseline: str = "# carried\n\ngen-leaf tools/x/a.mk 3\nraw-across-collect engine/y/b.mk 2\n"

test "baseline: a run under its counts carries every finding and fails on none" (sys: &System) {
    a := sys.arena
    var b := ParseBaseline(a, TestBaseline).Must()
    Assert(b.errors.Items().Len() == 0 && b.rows.Items().Len() == 2)
    var f := List[Finding].New(a)
    AddTestFindings(a, mut f, "gen-leaf", "tools/x/a.mk", 2).Must()
    v := ApplyBaseline(a, mut b.rows, f.Items()).Must()
    Assert(v.new_count == 0 && v.carried == 2 && v.reported.Items().Len() == 0)
    Assert(b.rows.Items()[0].seen == 2 && b.rows.Items()[1].seen == 0)
}

test "baseline: a run at its counts carries every finding" (sys: &System) {
    a := sys.arena
    var b := ParseBaseline(a, TestBaseline).Must()
    var f := List[Finding].New(a)
    AddTestFindings(a, mut f, "gen-leaf", "tools/x/a.mk", 3).Must()
    AddTestFindings(a, mut f, "raw-across-collect", "engine/y/b.mk", 2).Must()
    v := ApplyBaseline(a, mut b.rows, f.Items()).Must()
    Assert(v.new_count == 0 && v.carried == 5 && v.reported.Items().Len() == 0)
}

test "baseline: a rule and file over its count reports all its findings and counts the excess as new" (sys: &System) {
    a := sys.arena
    var b := ParseBaseline(a, TestBaseline).Must()
    var f := List[Finding].New(a)
    AddTestFindings(a, mut f, "gen-leaf", "tools/x/a.mk", 1).Must()
    AddTestFindings(a, mut f, "raw-across-collect", "engine/y/b.mk", 3).Must()
    v := ApplyBaseline(a, mut b.rows, f.Items()).Must()
    Assert(v.new_count == 1 && v.carried == 3)
    r := v.reported.Items()
    Assert(r.Len() == 3 && r[0] == 1 && r[1] == 2 && r[2] == 3)
}

test "baseline: an unlisted finding is new, whether its rule or its file is not listed" (sys: &System) {
    a := sys.arena
    var b := ParseBaseline(a, TestBaseline).Must()
    var f := List[Finding].New(a)
    AddTestFindings(a, mut f, "gen-leaf", "tools/x/a.mk", 1).Must()
    AddTestFindings(a, mut f, "spec-header", "tools/x/a.mk", 1).Must()
    AddTestFindings(a, mut f, "gen-leaf", "engine/y/b.mk", 1).Must()
    v := ApplyBaseline(a, mut b.rows, f.Items()).Must()
    Assert(v.new_count == 2 && v.carried == 1)
    r := v.reported.Items()
    Assert(r.Len() == 2 && r[0] == 1 && r[1] == 2)
}

test "baseline: malformed lines are errors and are not rows" (sys: &System) {
    a := sys.arena
    bad := "gen-leaf tools/x/a.mk\ngen-leaf tools/x/a.mk 0\ngen-leaf tools/x/a.mk two\ngen-leaf tools/x/a.mk 1 extra\ngen-leaf tools/x/a.mk 4\ngen-leaf tools/x/a.mk 5\n"
    b := ParseBaseline(a, bad).Must()
    // Lines 1 to 4 lack a count of at least 1 or hold an extra field; line 6 repeats line 5's rule and file.
    e := b.errors.Items()
    Assert(e.Len() == 5 && HasPrefix(e[0], "1:") && HasPrefix(e[3], "4:") && HasPrefix(e[4], "6:"))
    Assert(b.rows.Items().Len() == 1 && b.rows.Items()[0].count == 4)
}
