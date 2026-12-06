// Why: Tests `oct_lint marks` defect-comment scanning, multi-hole counting, and loan-checker kind classification.
// What: `KindIndex`, `HoleMarks`, and four `test` blocks exercising `CountMarksText` and `MarkVerdict`.
// How: Verifies comment-only matching, deduplicated numeric sorting of hole IDs, loan-checker bucket priority, and the major-threshold verdict.

// KindIndex returns LoanKinds' index of the kind named `name`.
KindIndex(name: str): int {
    for k in 0..LoanKinds.Len() {
        if LoanKinds[k].name == name {
            return k
        }
    }
    return -1
}

// HoleMarks returns how many marks the report counts for hole `id` (0 when none).
HoleMarks(r: &MarkReport, id: str): int {
    for h in r.holes.Items() {
        if h.id == id {
            return h.n
        }
    }
    return 0
}

test "marks: only line comments count; string literals and doc comments do not" (sys: &System) {
    a := sys.arena
    var r := NewMarkReport(a)
    text := "x := \"// DEFECT MKH-01: in a string\"\n/// DEFECT MKH-02: doc comment\n// DEFECT MKH-92: std has no exact sum\ny := 1 // DEFECT MKH-92: trailing\n// DEFECTS MKH-03: not the word\n"
    CountMarksText(a, text, mut r).Must()
    Assert(r.marks == 2)
    Assert(r.holes.Items().Len() == 1)
    Assert(HoleMarks(&r, "MKH-92") == 2)
    Assert(HoleMarks(&r, "MKH-01") == 0 && HoleMarks(&r, "MKH-02") == 0 && HoleMarks(&r, "MKH-03") == 0)
}

test "marks: a mark citing several holes counts once per hole, ids after the colon are text" (sys: &System) {
    a := sys.arena
    var r := NewMarkReport(a)
    CountMarksText(a, "// DEFECT MKH-41, MKH-140: stack bounds; see MKH-7\n// DEFECT MKH-140: again\n", mut r).Must()
    Assert(r.marks == 2)
    Assert(HoleMarks(&r, "MKH-41") == 1 && HoleMarks(&r, "MKH-140") == 2 && HoleMarks(&r, "MKH-7") == 0)
    // Ascending by numeric hole ID, not lexicographic text order.
    hs := r.holes.Items()
    Assert(hs.Len() == 2 && hs[0].id == "MKH-41" && hs[1].id == "MKH-140")
    // A digit run too long for a hole id is skipped, not summed into an overflow.
    CountMarksText(a, "// DEFECT MKH-99999999999999999999999: no hole\n", mut r).Must()
    Assert(r.marks == 3 && r.holes.Items().Len() == 2)
}

test "marks: each loan-checker kind, MKH-119, and MKH-16's unclassified bucket" (sys: &System) {
    a := sys.arena
    var r := NewMarkReport(a)
    text := "// DEFECT MKH-16: the writable Walk takes the loan as deep\n// DEFECT MKH-16: the split of p is lost across mut Touch\n// DEFECT MKH-16: one channel passed into the scope twice, pushed by Sub\n// DEFECT MKH-16: h pushed twice into l\n// DEFECT MKH-119: cx behind mut keeps one loan set\n// DEFECT MKH-16: something else\n// DEFECT MKH-160: not a loan hole, mentions a walk\n"
    CountMarksText(a, text, mut r).Must()
    Assert(r.kinds[KindIndex("a writable walk taken as deep")] == 1)
    Assert(r.kinds[KindIndex("a struct split lost across a mut call")] == 1)
    // `channel` is matched before `push`.
    Assert(r.kinds[KindIndex("one channel passed into a scope twice")] == 1)
    Assert(r.kinds[KindIndex("one value pushed twice")] == 1)
    Assert(r.kinds[KindIndex("a struct behind &, mut or mut self keeping one loan set")] == 1)
    Assert(r.unclassified[0] == 1 && r.unclassified[1] == 0)
    Assert(HoleMarks(&r, "MKH-16") == 5 && HoleMarks(&r, "MKH-119") == 1 && HoleMarks(&r, "MKH-160") == 1)
}

test "marks: nine marks of one kind confirm closure, ten are major, and the report says so" (sys: &System) {
    a := sys.arena
    var r := NewMarkReport(a)
    for _ in 0..9 {
        CountMarksText(a, "// DEFECT MKH-119: Env behind mut self keeps one loan set\n", mut r).Must()
    }
    Assert(MarkVerdict(&r) == "closure confirmed")
    text9 := FormatMarkReport(a, &r).Must()
    Assert(Contains(text9, "E-L1-3: closure confirmed\n"))
    CountMarksText(a, "// DEFECT MKH-119: one more\n", mut r).Must()
    Assert(MarkVerdict(&r) == "major")
    text10 := FormatMarkReport(a, &r).Must()
    Assert(Contains(text10, "oct_lint marks: 10 DEFECT mark(s)\n"))
    Assert(Contains(text10, "  MKH-119\t10\n"))
    Assert(Contains(text10, "  MKH-119\t10\ta struct behind &, mut or mut self keeping one loan set\n"))
    Assert(Contains(text10, "E-L1-3: major\n"))
    // Ten unclassified marks of a hole are major too.
    var u := NewMarkReport(a)
    for _ in 0..10 {
        CountMarksText(a, "// DEFECT MKH-16: names no kind\n", mut u).Must()
    }
    Assert(u.unclassified[0] == 10 && MarkVerdict(&u) == "major")
}
