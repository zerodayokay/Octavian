// Why: Implements `oct_lint marks` to summarize `// DEFECT` markers and loan-checker false-rejection counts.
// What: `LoanKind`, `LoanKinds`, `LoanHoles`, `MajorMarks`, `HoleCount`, `MarkReport`, `CountMarksText`, `MarkVerdict`, `FormatMarkReport`, and `RunMarksReport`.
// How: Scans non-test workspace sources for `// DEFECT` comments, buckets citations by hole ID and loan-checker pattern keyword, and reports totals without failing the build.

struct LoanKind {
    hole: str
    name: str
    word: str
}

// Loan-checker workaround kinds for and . `channel` comes before `push`
// so a channel passed into a scope twice is not taken for a push.
const LoanKinds: [5]LoanKind = [
    LoanKind(hole: "MKH-16", name: "a writable walk taken as deep", word: "walk"),
    LoanKind(hole: "MKH-16", name: "a struct split lost across a mut call", word: "split"),
    LoanKind(hole: "MKH-16", name: "one channel passed into a scope twice", word: "channel"),
    LoanKind(hole: "MKH-16", name: "one value pushed twice", word: "push"),
    LoanKind(hole: "MKH-119", name: "a struct behind &, mut or mut self keeping one loan set", word: ""),
]

// The holes LoanKinds names, in the order of MarkReport.unclassified.
const LoanHoles: [2]str = ["MKH-16", "MKH-119"]

// E-'s rule: ten or more marks of one kind reopen the hole as major.
const MajorMarks: int = 10

// How many marks cite one hole.
struct HoleCount {
    id: str
    num: int
    n: int
}

// The counts of one scan: marks by cited hole (ascending by number), loan-checker marks by kind (LoanKinds' order)
// and unclassified (LoanHoles' order), and the number of mark lines.
struct MarkReport {
    holes: List[HoleCount]
    kinds: [5]int
    unclassified: [2]int
    marks: int
}

NewMarkReport(a: &Arena): MarkReport from a {
    return MarkReport(holes: List[HoleCount].New(a), kinds: [0; 5], unclassified: [0; 2], marks: 0)
}

// DefectMarkRest returns the text after `DEFECT` when `raw`'s line comment is a `// DEFECT` mark (CS24), else none.
// Doc comments (`///`) and text in string literals are not marks.
DefectMarkRest(raw: str): ?str from raw {
    cmt := TrimSpace(LineComment(raw))
    if !(HasPrefix(cmt, "DEFECT") && (cmt.Len() == 6 || !IsIdentByte(cmt.AsBytes()[6]))) {
        return none
    }
    return some(TrimSpace(cmt[6..cmt.Len()]))
}

// MkhIdEnd returns the end of the digits of an `MKH-` that starts a word at `i` of `bs` (equal to i + 4 when no digit
// follows), or -1 when none starts there.
MkhIdEnd(bs: []u8, i: int): int {
    if !BytesMatchAt(bs, i, b"MKH-") || (i > 0 && IsIdentByte(bs[i - 1])) {
        return -1
    }
    var end := i + 4
    for end < bs.Len() && IsDigit(bs[end]) {
        end += 1
    }
    return end
}

// The most digits a counted hole id has; a longer run is no hole id, and IdNumber's sum stays far from overflow.
const MaxIdDigits: int = 9

// IdNumber returns the number of a well-formed `MKH-<digits>` id of at most MaxIdDigits digits.
IdNumber(id: str): int {
    var n := 0
    for b in id.AsBytes()[4..id.Len()] {
        n = n * 10 + int(b - ByteZero)
    }
    return n
}

// CountHole adds one mark to hole `id`, keeping the list ascending by number; the id is copied into `a` only the
// first time it is seen.
CountHole(a: &Arena into report, id: str, report: mut MarkReport): OutOfMemory!void {
    num := IdNumber(id)
    hs := report.holes.ItemsMut()
    var at := 0
    for at < hs.Len() && hs[at].num < num {
        at += 1
    }
    if at < hs.Len() && hs[at].num == num {
        hs[at].n += 1
        return
    }
    try report.holes.Insert(at, HoleCount(id: try DupStr(a, id), num: num, n: 1))
}

// CountLoanKind files a mark of loan-checker hole `hole` (LoanHoles' index) under its kind, from the mark's text.
CountLoanKind(hole: int, text: str, report: mut MarkReport) {
    for k in 0..LoanKinds.Len() {
        kind := LoanKinds[k]
        if kind.hole == LoanHoles[hole] && ContainsLower(text, kind.word) {
            report.kinds[k] += 1
            return
        }
    }
    report.unclassified[hole] += 1
}

// CountMarksText counts the `// DEFECT` marks of one file's text into `report`: a mark citing several holes
// counts once for each, the ids being those before the mark's first colon.
CountMarksText(a: &Arena into report, text: str, report: mut MarkReport): OutOfMemory!void {
    if FindSub(text, "DEFECT", 0) < 0 {
        return
    }
    var pos := 0
    for pos < text.Len() {
        end := LineEnd(text, pos)
        line := LineAt(text, pos, end)
        pos = end + 1
        rest := DefectMarkRest(line) else { continue }
        report.marks += 1
        bs := rest.AsBytes()
        var i := 0
        for i < bs.Len() && bs[i] != ByteColon {
            id_end := MkhIdEnd(bs, i)
            if id_end <= i + 4 {
                i += 1
                continue
            }
            if id_end - i - 4 > MaxIdDigits {
                i = id_end
                continue
            }
            id := rest[i..id_end]
            try CountHole(a, id, report)
            for h in 0..LoanHoles.Len() {
                if id == LoanHoles[h] {
                    CountLoanKind(h, rest, report)
                }
            }
            i = id_end
        }
    }
}

// MarkVerdict returns E-'s verdict on `r`: "major" when a kind (or a hole's unclassified marks) reaches
// MajorMarks, else "closure confirmed".
MarkVerdict(r: &MarkReport): str {
    for n in r.kinds {
        if n >= MajorMarks {
            return "major"
        }
    }
    for n in r.unclassified {
        if n >= MajorMarks {
            return "major"
        }
    }
    return "closure confirmed"
}

// FormatMarkReport returns the report's text: the marks by hole, then the loan-checker kinds with E-'s verdict.
FormatMarkReport(a: &Arena, r: &MarkReport): OutOfMemory!str from a {
    var out := Text.New(a)
    try out.Push(try a.Fmt("oct_lint marks: {n} DEFECT mark(s)\n", (n: r.marks)))
    for h in r.holes.Items() {
        try out.Push(try a.Fmt("  {id}\t{n}\n", (id: h.id, n: h.n)))
    }
    try out.Push("loan-checker marks by kind (E-L1-3; ten or more of one kind: major):\n")
    for k in 0..LoanKinds.Len() {
        kind := LoanKinds[k]
        try out.Push(try a.Fmt("  {h}\t{n}\t{k}\n", (h: kind.hole, n: r.kinds[k], k: kind.name)))
    }
    for h in 0..LoanHoles.Len() {
        try out.Push(try a.Fmt("  {h}\t{n}\tunclassified\n", (h: LoanHoles[h], n: r.unclassified[h])))
    }
    try out.Push(try a.Fmt("E-L1-3: {v}\n", (v: MarkVerdict(r))))
    return out.Done()
}

// RunMarkReport is `oct_lint marks`: counts the marks of every member's `.mk` files (as oct_lint's rules read them)
// under `root` and prints the report; false when tools/workspace/layout.py cannot be read.
RunMarkReport(sys: &System, root: str): OutOfMemory!bool {
    a := sys.arena
    mw_text := try ReadRootText(a, sys.io, root, "tools/workspace/layout.py")
    if mw_text.Len() == 0 {
        sys.PrintErr("oct_lint marks: cannot read tools/workspace/layout.py under `{r}`\n", (r: root)) else {}
        return false
    }
    layout := try ParseMakeWorkspace(a, mw_text)
    var report := NewMarkReport(a)
    ms := layout.members.Items()
    for mi in 0..ms.Len() {
        var m_scan := MemberScan(sources: List[SourceFile].New(a), asm_globals: List[str].New(a), data_files: List[str].New(a), versions: none)
        try CollectMemberFiles(a, sys.io, root, &ms[mi], "", mut m_scan)
        for sf in m_scan.sources.Items() {
            try CountMarksText(a, sf.text, mut report)
        }
    }
    sys.Print("{r}", (r: try FormatMarkReport(a, &report))) else {}
    return true
}
