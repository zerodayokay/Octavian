// Why: Enforces the `data-pins` rule checking `data/VERSIONS.txt`, `tools/spec.version`, and `tools/*.version` pins.
// What: `DataDirName`, `VersionsFileName`, `SpecPinKeys`, `PinLine`, `ParsePinLine`, `CheckPinFile`, `CheckToolPins`, and `CheckDataPinsMember`.
// How: Verifies every member `data/` file is recorded in `data/VERSIONS.txt` with a version or 40-hex commit and every tool/spec version file parses its required keys.

import std.fs

const DataDirName: str = "data"
const VersionsFileName: str = "VERSIONS.txt"
const ToolsDir: str = "tools"
const VersionSuffix: str = ".version"
// The required keys in `tools/spec.version` pinning ECMA-262, ECMA-402, and test262.
const SpecPinKeys: [3]str = ["ecma262_commit", "ecma402_commit", "test262_commit"]
const CommitHexLen: int = 40
const SpecPinsMissing: str = "CS37: tools/spec.version (the ECMA-262, ECMA-402 and test262 pins) is missing"

// One `key: value` line of a pin file; `ok` is false when the line is not in that form.
struct PinLine {
    ok: bool
    key: str
    value: str
}

// IsPinKeyByte accepts the bytes of a pin key: letters, digits, `_`, `-` and `.`.
IsPinKeyByte(b: u8): bool {
    return IsIdentByte(b) || b == ByteMinus || b == ByteDot
}

// ParsePinLine splits `key: value`; the key is pin-key bytes and the value is not empty.
ParsePinLine(line: str): PinLine from line {
    bad := PinLine(ok: false, key: "", value: "")
    colon := FindByteFrom(line, ByteColon, 0)
    if colon <= 0 {
        return bad
    }
    key := line[0..colon]
    for b in key.AsBytes() {
        if !IsPinKeyByte(b) {
            return bad
        }
    }
    value := TrimSpace(line[colon + 1..line.Len()])
    return PinLine(ok: value.Len() > 0, key: key, value: value)
}

// IsCommitHex returns true for a full 40-digit lower-case hex commit.
IsCommitHex(s: str): bool {
    if s.Len() != CommitHexLen {
        return false
    }
    for b in s.AsBytes() {
        if !IsDigit(b) && !(b >= ByteLowerA && b <= ByteLowerA + 5) {
            return false
        }
    }
    return true
}

// IsCommitKey returns true for a key that pins a commit (`commit`, `test262_commit`), whose value must be a full one.
IsCommitKey(key: str): bool {
    return key == "commit" || HasSuffix(key, "_commit")
}

// NamesVersionOrCommit returns true for a key that pins a version or a commit (`ucd_version`, `test262_commit`).
NamesVersionOrCommit(key: str): bool {
    return IsCommitKey(key) || key == "version" || HasSuffix(key, "_version")
}

// PinValueOf returns the value of `key` in pin file `text`, or "".
PinValueOf(text: str, key: str): str from text {
    var pos := 0
    for pos < text.Len() {
        end := LineEnd(text, pos)
        p := ParsePinLine(TrimSpace(LineAt(text, pos, end)))
        pos = end + 1
        if p.ok && p.key == key {
            return p.value
        }
    }
    return ""
}

// CheckPinFile checks a pin file's text (`rel_path`): every line other than a comment or a blank is `key: value`,
// every commit key holds a full commit, one key names a version or commit, and every key of `required` is present.
CheckPinFile(
    a: &Arena into findings,
    rel_path: str,
    text: str,
    required: []str,
    findings: mut List[Finding],
): OutOfMemory!void {
    var pinned := false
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
        p := ParsePinLine(line)
        if !p.ok {
            try AddFinding(a, findings, "data-pins", rel_path, ln, "CS37: a pin file's line is not `key: value`")
            continue
        }
        if IsCommitKey(p.key) && !IsCommitHex(p.value) {
            msg := try a.Fmt("CS37: `{k}` is not a full 40-digit commit", (k: p.key))
            try AddFinding(a, findings, "data-pins", rel_path, ln, msg)
        }
        pinned = pinned || NamesVersionOrCommit(p.key)
    }
    if !pinned {
        try AddFinding(a, findings, "data-pins", rel_path, 1, "CS37: the pin file names no version or commit (`<name>_version:` or `<name>_commit:`)")
    }
    for key in required {
        if PinValueOf(text, key).Len() == 0 {
            msg := try a.Fmt("CS37: the pin file lacks `{k}:`", (k: key))
            try AddFinding(a, findings, "data-pins", rel_path, 1, msg)
        }
    }
}

// CheckToolPins checks every tools/<name>.version, tools/spec.version (the spec and test262 pins) among them, and
// that tools/spec.version exists: an empty one parses but pins nothing, so it fails on its missing keys.
CheckToolPins(a: &Arena into findings, io: Io, root: str, findings: mut List[Finding]): OutOfMemory!void {
    var spec_seen := false
    var d := fs.Dir.Open(io, try JoinPath(a, root, ToolsDir)) else {
        try AddFinding(a, findings, "data-pins", SpecVersionPath, 1, SpecPinsMissing)
        return
    }
    defer d.Close()
    for {
        ent_opt := d.Next(a, io) else { break }
        ent := ent_opt else { break }
        name := ent.name.Str() else { continue }
        if ent.is_dir || !HasSuffix(name, VersionSuffix) {
            continue
        }
        rel := try JoinPath(a, ToolsDir, name)
        is_spec := rel == SpecVersionPath
        spec_seen = spec_seen || is_spec
        text := fs.ReadText(a, io, try JoinPath(a, root, rel)) else {
            try AddFinding(a, findings, "data-pins", rel, 1, "CS37: cannot read the pin file")
            continue
        }
        // tools/spec.version must hold the three pins; any other pin file only parses.
        keys := SpecPinKeys
        required := if is_spec { keys.Len() } else { 0 }
        try CheckPinFile(a, rel, text, keys[0..required], findings)
    }
    if !spec_seen {
        try AddFinding(a, findings, "data-pins", SpecVersionPath, 1, SpecPinsMissing)
    }
}

// InDataDir returns true if directory `sub_rel` (relative to a member) is the member's `data/` or below it.
InDataDir(sub_rel: str): bool {
    n := DataDirName.Len()
    return sub_rel == DataDirName || (HasPrefix(sub_rel, DataDirName) && sub_rel.AsBytes()[n] == ByteSlash)
}

// CheckDataPinsMember checks member `m`'s data files (relative to its `data/`) against its VERSIONS.txt text
// (none when the file is absent), in one pass over the text: a `<file> | ...` line lists a data file, and a
// `key: value` line may name the version or commit.
CheckDataPinsMember(
    a: &Arena into findings,
    m: &MemberSpec,
    data_files: []str,
    versions: ?str,
    findings: mut List[Finding],
): OutOfMemory!void {
    if data_files.Len() == 0 {
        return
    }
    vpath := try a.Fmt("{d}/{n}/{v}", (d: m.dir, n: DataDirName, v: VersionsFileName))
    text := versions else {
        try AddFinding(a, findings, "data-pins", vpath, 1, "CS26: the member has data files but no data/VERSIONS.txt")
        return
    }
    var listed := List[bool].New(a)
    for _ in data_files {
        try listed.Push(false)
    }
    var pinned := false
    var pos := 0
    for pos < text.Len() {
        end := LineEnd(text, pos)
        line := TrimSpace(LineAt(text, pos, end))
        pos = end + 1
        if line.Len() == 0 || line.AsBytes()[0] == ByteHash {
            continue
        }
        pipe := FindByteFrom(line, BytePipe, 0)
        if pipe < 0 {
            p := ParsePinLine(line)
            pinned = pinned || (p.ok && NamesVersionOrCommit(p.key))
            continue
        }
        file := TrimSpace(line[0..pipe])
        for i in 0..data_files.Len() {
            if data_files[i] == file {
                listed[i] = true
            }
        }
    }
    if !pinned {
        try AddFinding(a, findings, "data-pins", vpath, 1, "CS37: data/VERSIONS.txt names no version or commit (`<name>_version:` or `<name>_commit:`)")
    }
    for i in 0..data_files.Len() {
        if !listed[i] {
            msg := try a.Fmt("CS26: data file `{f}` is not listed in data/VERSIONS.txt (`{f} | <hash> | <source>`)", (f: data_files[i]))
            try AddFinding(a, findings, "data-pins", vpath, 1, msg)
        }
    }
}
