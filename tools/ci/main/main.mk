// Why: Provides the CLI entry point for `oct_ci` and implements `oct_ci stamp` to stamp `MK_VERSION` metadata into `cmd/octavian/version/version.mk`.
// What: `PinInfo`, `StampArgs`, `ParseMkVersion`, `RenderVersionMk`, `StampFile`, `ParseStampArgs`, `PrintUsage`, and `Main`.
// How: Strictly validates 40-hex commit and 16-hex build ids from `MK_VERSION`, writes `version.mk` cleanly, and routes `t0`, `t1`, `t2`, `l1`, `gates`, `g4`–`g8`, `verify`, `barrier-ir`, and `ucd` subcommands.

import linux
import soak
import std.fs
import std.proc

// Parsed pin metadata from MK_VERSION.
struct PinInfo {
    commit: str
    build: str
    build_linux: str
    build_macos: str
}

PinInfo.NativeBuild(&self): str from self {
    return if Target.os == Os.Linux {
        self.build_linux
    } else if Target.os == Os.Macos && self.build_macos.Len() > 0 {
        self.build_macos
    } else {
        self.build
    }
}

// CLI options for `oct_ci stamp`.
struct StampArgs {
    pin_path: str
    out_path: str
    show_help: bool
}

error MissingCommit
error MissingBuild
error DuplicateCommit
error DuplicateBuild
error InvalidCommit
error InvalidBuild
error MalformedLine
error BadArgs
error IoError

type StampError = MissingCommit | MissingBuild | DuplicateCommit | DuplicateBuild | InvalidCommit | InvalidBuild | MalformedLine
type StampRunError = StampError | IoError | OutOfMemory

const ByteTab: u8 = 9
const ByteLf: u8 = 10
const ByteCr: u8 = 13
const ByteSpace: u8 = 32
const ByteHash: u8 = 35
const ByteDash: u8 = 45
const ByteZero: u8 = 48
const ByteNine: u8 = 57
const ByteColon: u8 = 58
const ByteUpperA: u8 = 65
const ByteUpperF: u8 = 70
const ByteUpperZ: u8 = 90
const ByteUnderscore: u8 = 95
const ByteLowerA: u8 = 97
const ByteLowerF: u8 = 102
const ByteLowerZ: u8 = 122
const ByteDel: u8 = 127

// IsSpace returns true for ASCII horizontal whitespace (space or tab).
IsSpace(b: u8): bool {
    return b == ByteSpace || b == ByteTab
}

// HasControlByte returns true when s contains an ASCII control byte other than tab.
HasControlByte(s: str): bool {
    for b in s.AsBytes() {
        if (b < ByteSpace && b != ByteTab) || b == ByteDel {
            return true
        }
    }
    return false
}

// IsHexByte returns true for ASCII hexadecimal digits.
IsHexByte(b: u8): bool {
    return (b >= ByteZero && b <= ByteNine) || (b >= ByteLowerA && b <= ByteLowerF) || (b >= ByteUpperA && b <= ByteUpperF)
}

// IsHex returns true when s is non-empty and every byte is an ASCII hex digit.
IsHex(s: str): bool {
    bs := s.AsBytes()
    if bs.Len() == 0 {
        return false
    }
    for b in bs {
        if !IsHexByte(b) {
            return false
        }
    }
    return true
}

// IsKeyByte returns true for valid ASCII key identifier bytes ([A-Za-z0-9_-]).
IsKeyByte(b: u8): bool {
    return (b >= ByteZero && b <= ByteNine) || (b >= ByteLowerA && b <= ByteLowerZ) || (b >= ByteUpperA && b <= ByteUpperZ) || b == ByteUnderscore || b == ByteDash
}

// IsValidKey returns true when s is non-empty and every byte is a valid key byte.
IsValidKey(s: str): bool {
    bs := s.AsBytes()
    if bs.Len() == 0 {
        return false
    }
    for b in bs {
        if !IsKeyByte(b) {
            return false
        }
    }
    return true
}

// TrimSpace returns s without leading or trailing ASCII spaces or tabs.
TrimSpace(s: str): str from s {
    bs := s.AsBytes()
    var lo := 0
    var hi := bs.Len()
    for lo < hi && IsSpace(bs[lo]) {
        lo = lo + 1
    }
    for hi > lo && IsSpace(bs[hi - 1]) {
        hi = hi - 1
    }
    return s[lo..hi]
}

// FindByte returns the first index of target in s, or -1 if absent.
FindByte(s: str, target: u8): int {
    bs := s.AsBytes()
    var i := 0
    for i < bs.Len() {
        if bs[i] == target {
            return i
        }
        i = i + 1
    }
    return -1
}

// HasPrefix returns true when s starts with prefix.
HasPrefix(s: str, prefix: str): bool {
    sb := s.AsBytes()
    pb := prefix.AsBytes()
    if sb.Len() < pb.Len() {
        return false
    }
    var i := 0
    for i < pb.Len() {
        if sb[i] != pb[i] {
            return false
        }
        i = i + 1
    }
    return true
}

// ParseMkVersion strictly extracts and validates commit (40 hex) and build IDs (16 hex) from MK_VERSION.
ParseMkVersion(text: str): StampError!PinInfo from text {
    var commit := ""
    var build := ""
    var build_linux := ""
    var build_macos := ""
    var has_commit := false
    var has_build := false

    bs := text.AsBytes()
    var pos := 0
    for pos < bs.Len() {
        var end := pos
        for end < bs.Len() && bs[end] != ByteLf {
            end = end + 1
        }
        line_end := if end < bs.Len() && end > pos && bs[end - 1] == ByteCr { end - 1 } else { end }
        raw_line := text[pos..line_end]
        pos = if end < bs.Len() { end + 1 } else { end }

        if HasControlByte(raw_line) {
            fail MalformedLine
        }
        line := TrimSpace(raw_line)
        if line.Len() == 0 {
            continue
        }
        if line.AsBytes()[0] == ByteHash {
            continue
        }
        colon := FindByte(line, ByteColon)
        if colon < 0 {
            fail MalformedLine
        }
        key := TrimSpace(line[0..colon])
        val := TrimSpace(line[colon + 1..line.Len()])
        if !IsValidKey(key) {
            fail MalformedLine
        }
        if key == "commit" {
            if has_commit {
                fail DuplicateCommit
            }
            if val.Len() != 40 || !IsHex(val) {
                fail InvalidCommit
            }
            commit = val
            has_commit = true
        } else if key == "build" {
            if has_build {
                fail DuplicateBuild
            }
            if val.Len() != 16 || !IsHex(val) {
                fail InvalidBuild
            }
            build = val
            has_build = true
        } else if key == "build_linux" {
            if build_linux.Len() != 0 { fail DuplicateBuild }
            if val.Len() != 16 || !IsHex(val) { fail InvalidBuild }
            build_linux = val
        } else if key == "build_macos" {
            if build_macos.Len() != 0 { fail DuplicateBuild }
            if val.Len() != 16 || !IsHex(val) { fail InvalidBuild }
            build_macos = val
        }
    }

    if !has_commit {
        fail MissingCommit
    }
    if !has_build || build_linux.Len() == 0 {
        fail MissingBuild
    }
    return PinInfo(commit: commit, build: build, build_linux: build_linux, build_macos: build_macos)
}

// RenderVersionMk renders cmd/octavian/version/version.mk for supported host toolchains.
RenderVersionMk(a: &Arena, pin: PinInfo): OutOfMemory!str from a {
    if pin.build_macos.Len() > 0 {
        return try a.Fmt(
            "// Stamped from MK_VERSION by oct_ci stamp. Do not edit by hand.\n\n/// Pinned Mk compiler commit hash from MK_VERSION.\nexport const MkCommit: str = \"{commit}\"\n\n/// Pinned Mk executable IDs for native Windows, Linux, and macOS builds.\nexport const MkBuild: str = if Target.os == Os.Linux {{ \"{linux}\" }} else if Target.os == Os.Macos {{ \"{macos}\" }} else {{ \"{windows}\" }}\n",
            (commit: pin.commit, windows: pin.build, linux: pin.build_linux, macos: pin.build_macos),
        )
    }
    return try a.Fmt(
        "// Stamped from MK_VERSION by oct_ci stamp. Do not edit by hand.\n\n/// Pinned Mk compiler commit hash from MK_VERSION.\nexport const MkCommit: str = \"{commit}\"\n\n/// Pinned Mk executable IDs for native Windows and Linux builds.\nexport const MkBuild: str = if Target.os == Os.Linux {{ \"{linux}\" }} else {{ \"{windows}\" }}\n",
        (commit: pin.commit, windows: pin.build, linux: pin.build_linux),
    )
}

// StampFile reads pin_path, validates MK_VERSION, and writes the stamped module to out_path.
StampFile(a: &Arena, io: Io, pin_path: str, out_path: str): StampRunError!PinInfo from a {
    text := fs.ReadText(a, io, pin_path) else e {
        match e {
            OutOfMemory { fail OutOfMemory }
            _ { fail IoError }
        }
    }
    pin := try ParseMkVersion(text)
    rendered := try RenderVersionMk(a, pin)
    fs.WriteAll(io, out_path, rendered.AsBytes()) else {
        fail IoError
    }
    return pin
}

// ParseStampArgs parses arguments after `oct_ci stamp`.
ParseStampArgs(args: []str): BadArgs!StampArgs from args {
    var pin_path := "MK_VERSION"
    var out_path := "cmd/octavian/version/version.mk"
    var show_help := false
    var i := 0
    for i < args.Len() {
        arg := args[i]
        if arg == "-h" || arg == "--help" {
            show_help = true
            i = i + 1
        } else if arg == "--pin" {
            if i + 1 >= args.Len() {
                fail BadArgs
            }
            pin_path = args[i + 1]
            if pin_path.Len() == 0 {
                fail BadArgs
            }
            i = i + 2
        } else if HasPrefix(arg, "--pin=") {
            pin_path = arg[6..arg.Len()]
            if pin_path.Len() == 0 {
                fail BadArgs
            }
            i = i + 1
        } else if arg == "--out" {
            if i + 1 >= args.Len() {
                fail BadArgs
            }
            out_path = args[i + 1]
            if out_path.Len() == 0 {
                fail BadArgs
            }
            i = i + 2
        } else if HasPrefix(arg, "--out=") {
            out_path = arg[6..arg.Len()]
            if out_path.Len() == 0 {
                fail BadArgs
            }
            i = i + 1
        } else {
            fail BadArgs
        }
    }
    return StampArgs(pin_path: pin_path, out_path: out_path, show_help: show_help)
}

// PrintUsage writes oct_ci CLI help to stdout.
PrintUsage(sys: &System) {
    sys.Print(
        "usage: oct_ci <command> [options]\n\ncommands:\n  stamp [--pin <MK_VERSION>] [--out <version.mk>]\n      Write oct_shell.version (MkCommit, MkBuild) from MK_VERSION.\n  ucd [--root <dir>] [--data <dir>] [--out <tables.mk>] [--check]\n      Generate or check engine/base/unicode/tables.mk from UCD data.\n  t0 [--root <dir>]\n      Run the local pre-proposal T0 gate.\n  t1 [--root <dir>] [--milestone <L0>] [--today <YYYY-MM-DD>]\n      Run the full one-command T1 CI gate (L0-12); from --milestone L1 also L1's jobs (L1-108).\n  t2 [--root <dir>] [--milestone L1] [--today <YYYY-MM-DD>] [--jobs <n>] [--report <md>]\n      Build the bins and run L1's nightly T2 jobs; file a tests/bugs.txt line per failed job (L1-108).\n  l1 --tier T1|T2 --bins <dir> [--root <dir>] [--milestone L1] [--today <YYYY-MM-DD>] [--jobs <n>] [--report <md>]\n      Run one tier's L1 jobs over bins already built (L1-108).\n  g1 [--root <dir>]\n      Verify G1 fuzz targets, testing.Fuzz conventions, corpora, and mk query stack audit rows (L1-95).\n  g4|g5|g7|g8 [--root <dir>] [--bins <dir>] [--release]\n      Run live G4 (helios_rules/protosim/release), G5 (fuzzdrive check/replay), G7 (perimeter/lint), or G8 (all-targets/ABI/docs) gates (O15B).\n  g6 [--root <dir>] [--bins <dir>] [--tier T1|T2]\n      Run G6 Cage tests (oct_cagetest K1..K7 across 17 2.2 configurations + planted negative check, L8-31).\n  verify [--root <dir>] [--bins <dir>] [--tier T1|T2] [--gates all|G1,G2,...] [--release]\n      Run all wired G1..G8 CI gates end-to-end (O15B).\n  gates --log <file> [--tier T1|T2|T3] [--milestone L<n>] [--g6]\n      Check gates G2, G3, G9 (and G6 from L3 or --g6) over a gate log of one tier (L1-96, L8-31).\n  barrier-ir [--root <dir>]\n      Verify BR4 elision and BR1 fast-path inlining via mk build --release --emit-ll (L1-12).\n",
    ) else {}
}

// PrintStampError reports a stamp error to stderr.
PrintStampError(sys: &System, e: StampRunError, pin_path: str, out_path: str) {
    match e {
        MissingCommit {
            sys.PrintErr("oct_ci stamp: {p}: missing required 'commit:' field\n", (p: pin_path)) else {}
        }
        MissingBuild {
            sys.PrintErr("oct_ci stamp: {p}: missing required 'build:' field\n", (p: pin_path)) else {}
        }
        DuplicateCommit {
            sys.PrintErr("oct_ci stamp: {p}: duplicate 'commit:' field\n", (p: pin_path)) else {}
        }
        DuplicateBuild {
            sys.PrintErr("oct_ci stamp: {p}: duplicate 'build:' field\n", (p: pin_path)) else {}
        }
        InvalidCommit {
            sys.PrintErr("oct_ci stamp: {p}: 'commit:' must be a 40-character hex SHA\n", (p: pin_path)) else {}
        }
        InvalidBuild {
            sys.PrintErr("oct_ci stamp: {p}: 'build:' must be a 16-character hex build id\n", (p: pin_path)) else {}
        }
        MalformedLine {
            sys.PrintErr("oct_ci stamp: {p}: malformed line (expected 'key: value')\n", (p: pin_path)) else {}
        }
        IoError {
            sys.PrintErr("oct_ci stamp: I/O error reading {p} or writing {o}\n", (p: pin_path, o: out_path)) else {}
        }
        OutOfMemory {
            sys.PrintErr("oct_ci stamp: out of memory\n") else {}
        }
    }
}

/// Entry point for the `oct_ci` tool.
export Main(sys: &System) {
    _ = linux.Layer()
    _ = soak.Layer()
    if sys.args.Len() < 2 {
        PrintUsage(sys)
        proc.Exit(2)
    }
    cmd := sys.args[1]
    if cmd == "-h" || cmd == "--help" {
        PrintUsage(sys)
        return
    }
    if cmd == "stamp" {
        rest := sys.args[2..sys.args.Len()]
        parsed := ParseStampArgs(rest) else {
            sys.PrintErr("oct_ci stamp: invalid arguments\n") else {}
            PrintUsage(sys)
            proc.Exit(2)
        }
        if parsed.show_help {
            PrintUsage(sys)
            return
        }
        pin := StampFile(sys.arena, sys.io, parsed.pin_path, parsed.out_path) else e {
            PrintStampError(sys, e, parsed.pin_path, parsed.out_path)
            proc.Exit(1)
        }
        sys.Print(
            "oct_ci stamp: wrote {out} (commit={commit}, build={build})\n",
            (out: parsed.out_path, commit: pin.commit, build: pin.NativeBuild()),
        ) else {}
        return
    }
    if cmd == "ucd" {
        rest := sys.args[2..sys.args.Len()]
        opts := ParseUcdArgs(rest) else {
            sys.PrintErr("oct_ci ucd: invalid arguments\n") else {}
            PrintUsage(sys)
            proc.Exit(2)
        }
        if opts.show_help {
            PrintUsage(sys)
            return
        }
        ok := RunUcdCommand(sys, opts) else {
            sys.PrintErr("oct_ci ucd: out of memory\n") else {}
            proc.Exit(1)
        }
        if !ok {
            proc.Exit(1)
        }
        if opts.check {
            sys.Print("oct_ci ucd --check: ok\n") else {}
        } else {
            sys.Print("oct_ci ucd: wrote tables.mk\n") else {}
        }
        return
    }
    if cmd == "t0" || cmd == "t1" {
        rest := sys.args[2..sys.args.Len()]
        opts := ParseGateArgs(rest) else {
            sys.PrintErr("oct_ci {c}: invalid arguments\n", (c: cmd)) else {}
            PrintUsage(sys)
            proc.Exit(2)
        }
        if opts.show_help {
            PrintUsage(sys)
            return
        }
        ok := if cmd == "t0" {
            RunT0(sys, opts) else {
                sys.PrintErr("oct_ci t0: out of memory\n") else {}
                proc.Exit(1)
            }
        } else {
            RunT1(sys, opts) else {
                sys.PrintErr("oct_ci t1: out of memory\n") else {}
                proc.Exit(1)
            }
        }
        if !ok {
            proc.Exit(1)
        }
        return
    }
    if cmd == "l1" || cmd == "t2" {
        ok := RunL1Command(sys, cmd, sys.args[2..sys.args.Len()]) else {
            sys.PrintErr("oct_ci {c}: out of memory\n", (c: cmd)) else {}
            proc.Exit(1)
        }
        if !ok {
            proc.Exit(1)
        }
        return
    }
    if cmd == "g1" {
        rest := sys.args[2..sys.args.Len()]
        opts := ParseGateArgs(rest) else {
            sys.PrintErr("oct_ci g1: invalid arguments\n") else {}
            PrintUsage(sys)
            proc.Exit(2)
        }
        if opts.show_help {
            PrintUsage(sys)
            return
        }
        mk_exe := (ResolvePinnedMk(sys, opts.root) else { proc.Exit(1) }) else { proc.Exit(1) }
        abs_mk := fs.Absolute(sys.arena, sys.io, mk_exe) else { proc.Exit(1) }
        abs_root := fs.Absolute(sys.arena, sys.io, opts.root) else { proc.Exit(1) }
        ok := RunG1Check(sys, abs_mk, abs_root) else {
            sys.PrintErr("oct_ci g1: out of memory\n") else {}
            proc.Exit(1)
        }
        if !ok {
            proc.Exit(1)
        }
        return
    }
    if cmd == "g6" {
        ok := RunG6Command(sys, sys.args[2..sys.args.Len()]) else {
            sys.PrintErr("oct_ci g6: out of memory\n") else {}
            proc.Exit(1)
        }
        if !ok {
            proc.Exit(1)
        }
        return
    }
    if cmd == "g4" || cmd == "g5" || cmd == "g7" || cmd == "g8" || cmd == "verify" {
        fixed := match cmd {
            "g4" { "G4" }
            "g5" { "G5" }
            "g7" { "G7" }
            "g8" { "G8" }
            _ { "" }
        }
        ok := RunVerifyGatesCommand(sys, fixed, sys.args[2..sys.args.Len()]) else {
            sys.PrintErr("oct_ci {c}: out of memory\n", (c: cmd)) else {}
            proc.Exit(1)
        }
        if !ok {
            proc.Exit(1)
        }
        return
    }
    if cmd == "gates" {
        ok := RunGatesLog(sys, sys.args[2..sys.args.Len()]) else {
            sys.PrintErr("oct_ci gates: out of memory\n") else {}
            proc.Exit(1)
        }
        if !ok {
            proc.Exit(1)
        }
        return
    }
    if cmd == "barrier-ir" {
        rest := sys.args[2..sys.args.Len()]
        opts := ParseGateArgs(rest) else {
            sys.PrintErr("oct_ci barrier-ir: invalid arguments\n") else {}
            PrintUsage(sys)
            proc.Exit(2)
        }
        if opts.show_help {
            PrintUsage(sys)
            return
        }
        ok := RunBarrierIrCommand(sys, opts) else {
            sys.PrintErr("oct_ci barrier-ir: out of memory\n") else {}
            proc.Exit(1)
        }
        if !ok {
            proc.Exit(1)
        }
        return
    }
    sys.PrintErr("oct_ci: unknown command '{cmd}'\n", (cmd: cmd)) else {}
    PrintUsage(sys)
    proc.Exit(2)
}
