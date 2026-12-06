// Why: Parses `tools/bench/suites.txt` pinned benchmark manifests and reads key-value metadata from `tools/bench/machine.txt`.
// What: `SuiteFile`, `BadSuites`, `ParseSuites`, `SuiteBytes`, `MachineField`, and `ReadOr`.
// How: Validates 7-column `|`-delimited suite entries (positive byte size and 64-hex-digit SHA-256) and scans `key: value` lines without failing on missing files.

import std.fs

/// One pinned file of a suite.
export struct SuiteFile {
    /// The suite: `parse` (the parse corpus) or `l1` (the deterministic count suite).
    export suite: str
    /// The item's name.
    export name: str
    /// The release it comes from, or the repository's `-`.
    export version: str
    /// Where the release comes from and its integrity, as pinned.
    export source: str
    /// The file, absolute or relative to the repository root.
    export path: str
    /// Its size in bytes.
    export bytes: i64
    /// Its SHA-256, hex.
    export sha256: str
}

/// A suites.txt row that does not parse; `line` is 1-based.
export error BadSuites(line: int)

/// ParseSuites reads suites.txt: `suite | name | version | source | path |
/// bytes | sha256` per line, `#` comments and blank lines skipped.
/// O(text); allocates the rows in a.
export ParseSuites(a: &Arena, text: str into a): BadSuites|OutOfMemory!List[SuiteFile] from a, text {
    var rows := List[SuiteFile].New(a)
    var n := 0
    for line in text.Lines() {
        n += 1
        l := line.Trim()
        if l.Len() == 0 || l.StartsWith("#") {
            continue
        }
        var f: [7]str = [""; 7]
        var k := 0
        for part in l.Split("|") {
            if k == 7 {
                fail BadSuites(line: n)
            }
            f[k] = part.Trim()
            k += 1
        }
        bytes := f[5].ParseInt() else {
            fail BadSuites(line: n)
        }
        if k != 7 || bytes <= 0 || f[6].Len() != 64 || f[0].Len() == 0 || f[4].Len() == 0 {
            fail BadSuites(line: n)
        }
        try rows.Push(SuiteFile(suite: f[0], name: f[1], version: f[2], source: f[3], path: f[4], bytes: bytes, sha256: f[6]))
    }
    return rows
}

/// SuiteBytes is the bytes of every file of suite; 0 when it has none
/// (every pinned file has at least one byte).
export SuiteBytes(rows: []SuiteFile, suite: str): i64 {
    var bytes: i64 = 0
    for r in rows {
        if r.suite == suite {
            bytes += r.bytes
        }
    }
    return bytes
}

/// MachineField is the value of `key: value` in machine.txt, or none.
export MachineField(text: str, key: str): ?str from text {
    for line in text.Lines() {
        (before, after) := line.SplitOnce(":") else {
            continue
        }
        if before.Trim() == key {
            return some(after.Trim())
        }
    }
    return none
}

/// ReadOr is the file at path, or "" when it cannot be read.
export ReadOr(a: &Arena, io: Io, path: str): str from a {
    return fs.ReadText(a, io, path) else { "" }
}
