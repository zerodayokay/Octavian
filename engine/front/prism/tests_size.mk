// Why: Parses a configured benchmark corpus directory and verifies skim-vs-parser body parity at scale.
// What: `SizeFile`, `SizeReadCorpus`, `SizeParsePass`, and the corpus-scale parity test.
// How: When `OCT_PRISM_SUITES` is set and corpus files are present, parses each file as a script and checks `RowsMatch`; otherwise passes cleanly without reading disk.

import std.fs

// One pinned corpus file.
struct SizeFile {
    name: str
    text: str
}

// The `parse` rows of suites.txt `text`, read from their pinned paths; none when a file is missing or not of its
// pinned size (the corpus is not on this machine), or the list cannot grow.
SizeReadCorpus(sys: &System, text: str into sys): ?List[SizeFile] from sys, text {
    a := sys.arena
    var files := List[SizeFile].New(a)
    for line in text.Lines() {
        if !line.StartsWith("parse |") {
            continue
        }
        path := T262Field(line, 4)
        want := T262Field(line, 5).ParseInt() else { return none }
        src := fs.ReadText(a, sys.io, path) else { return none }
        if i64(src.Len()) != want {
            return none
        }
        files.Push(SizeFile(name: T262Field(line, 1), text: src)) else { return none }
    }
    return some(files)
}

// Parses every file once in a fresh arena: how many parsed with no early error, so the caller asserts all did.
SizeParsePass(sys: &System, files: []SizeFile): int {
    var parsed := 0
    for f in files {
        var fa := Arena.New(sys.heap) else { return parsed }
        defer fa.Free()
        unit := ParseScript(&fa, f.name, f.text, ParseOptions.Default()) else { return parsed }
        if unit.canonical_error.IsSome() {
            return parsed
        }
        parsed += 1
    }
    return parsed
}

test "parse at size: the pinned corpus parses and keeps skim parity (L1-114, 16 5.5)" (sys: &System) {
    dir := SuitesReportDir(sys) else { return }
    a := sys.arena
    suites := fs.ReadText(a, sys.io, a.Fmt("{r}/tools/bench/suites.txt", (r: SuitesRoot(sys))).Must()).Must()
    files := SizeReadCorpus(sys, suites) else {
        Assert(SuitesWriteReport(sys, dir, "parse-size.txt", "parse-at-size: the pinned corpus is not on this machine\n"))
        return
    }
    var bytes: i64 = 0
    for f in files.Items() {
        bytes += i64(f.text.Len())
        var fa := Arena.New(sys.heap).Must()
        // Skim parity at size: the skim's bodies match the parse's in order, extent, kind, and strictness.
        if !SkimParityHolds(&fa, f.text, false) {
            Assert(SuitesWriteReport(sys, dir, "parse-size.txt", a.Fmt("parse-at-size: {n}: does not parse or the skim disagrees\n", (n: f.name)).Must()))
            Assert(false)
        }
        fa.Free()
    }
    Assert(SizeParsePass(sys, files.Items()) == files.Len())
    Assert(SuitesWriteReport(sys, dir, "parse-size.txt", a.Fmt("parse-at-size: {f} files, {b} bytes parsed with skim parity\n", (f: files.Len(), b: bytes)).Must()))
}
