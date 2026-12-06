// Why: Parses child-process exit status, stdout, stderr, and trailing hash lines into an `Observation`.
// What: `Exit`, `Observation`, `Observe`, `SplitErrorLine`, and `ExitName`.
// How: Normalizes `\r\n` to `\n` in byte slices without assuming UTF-8, extracts trailing `HashMarker` lines, splits `Name: message` error headers, and maps Octavian vs peer exit codes.

import std.simd

/// How a run ended, as the runner reads it.
export enum Exit {
    /// The program ran to the end.
    Normal
    /// An uncaught exception: Octavian's status 1, or 3 for a syntax error; a peer's 1.
    Uncaught
    /// The per-program budget passed, or Octavian's watchdog fired (status 4).
    Timeout
    /// Octavian's memory limit (status 5).
    Memory
    /// Any other end: a panic (101), a verifier exit (70), a claimed fault (71), a usage error (2).
    Crash
    /// The engine could not be started or waited for.
    NoStart
}

/// The observable result of one run.
export plain view struct Observation {
    /// How the run ended.
    export exit: Exit
    /// The exit code, or -1 when the runner killed it or it never ran.
    export code: int
    /// Standard output without the hash line, `\r\n` read as `\n`; empty
    /// for a run killed at the budget, whose streams are not read.
    export output: []u8
    /// The uncaught exception's constructor name: stderr's first line up
    /// to `: `, when that is an identifier; empty otherwise.
    export error_name: []u8
    /// The rest of stderr's first line: the message, or why the run crashed.
    export error_message: []u8
    /// The global-state hash the epilogue printed, empty when none was.
    export hash: []u8
}

/// Observe reads one finished run of a configuration of `kind`. O(output);
/// allocates a copy of stdout in a only when it holds a `\r`.
export Observe(a: &Arena, kind: Kind, ended: Ended, stdout: []u8, stderr: []u8): OutOfMemory!Observation from a, ended, stdout, stderr {
    out := try DropCr(a, stdout)
    (output, hash) := SplitHash(out)
    first := FirstLine(stderr)
    var exit := Exit.Crash
    var code := -1
    match ended {
        .Code(code: c) {
            code = c
            exit = ExitOf(kind, c)
        }
        .Killed {
            exit = Exit.Timeout
        }
        .Failed(why) {
            return Observation(exit: Exit.NoStart, code: -1, output: output, error_name: b"", error_message: why.AsBytes(), hash: hash)
        }
    }
    (name, message) := if exit == Exit.Uncaught { SplitErrorLine(first) } else { (name: b"", message: first) }
    return Observation(exit: exit, code: code, output: output, error_name: name, error_message: message, hash: hash)
}

// ExitOf maps an exit code to how the run ended, by the configuration's kind.
ExitOf(kind: Kind, code: int): Exit {
    if code == 0 {
        return Exit.Normal
    }
    if code == 1 {
        return Exit.Uncaught
    }
    if kind == Kind.Peer {
        return Exit.Crash
    }
    // Exit status 3 is a syntax error in the main script, reported
    // as an uncaught SyntaxError; 4 the watchdog; 5 the memory limit.
    return match code {
        3 { Exit.Uncaught }
        4 { Exit.Timeout }
        5 { Exit.Memory }
        _ { Exit.Crash }
    }
}

// DropCr is bs without the `\r` of each `\r\n`: bs itself when it holds
// no `\r`, as a Octavian bin's output does, else one copy in a.
DropCr(a: &Arena, bs: []u8): OutOfMemory![]u8 from a, bs {
    first := simd.IndexByte(bs, 0xD) else {
        return bs
    }
    out := try a.Slice[u8](bs.Len())
    (mut out[..first]).CopyFrom(bs[..first])
    var n := first
    for i in first..bs.Len() {
        b := bs[i]
        if b == 0xD && i + 1 < bs.Len() && bs[i + 1] == 0xA {
            continue
        }
        out[n] = b
        n += 1
    }
    return out[..n]
}

// SplitHash takes the epilogue's line off the end of out, when it is there.
SplitHash(out: []u8): (output: []u8, hash: []u8) from out {
    marker := HashMarker.AsBytes()
    var end := out.Len()
    if end > 0 && out[end - 1] == 0xA {
        end -= 1
    }
    var start := end
    for start > 0 && out[start - 1] != 0xA {
        start -= 1
    }
    line := out[start..end]
    if line.Len() < marker.Len() || !simd.Equal(line[..marker.Len()], marker) {
        return (output: out, hash: b"")
    }
    return (output: out[..start], hash: line[marker.Len()..])
}

// FirstLine is bs up to its first `\n`, without the `\r` of a `\r\n`.
FirstLine(bs: []u8): []u8 from bs {
    end := simd.IndexByte(bs, 0xA) else {
        return bs
    }
    if end > 0 && bs[end - 1] == 0xD {
        return bs[..end - 1]
    }
    return bs[..end]
}

/// SplitErrorLine splits an uncaught exception's report line `Name: message`
/// into the constructor name and the message. A line whose head is not an
/// identifier, such as a thrown primitive's `5`, has no name. O(line);
/// allocates nothing.
export SplitErrorLine(line: []u8): (name: []u8, message: []u8) from line {
    for i, b in line {
        if b == 0x3A {
            // 0x3A is `:`.
            if i > 0 && i + 1 < line.Len() && line[i + 1] == 0x20 && IsIdent(line[..i]) {
                return (name: line[..i], message: line[i + 2..])
            }
            break
        }
    }
    return (name: b"", message: line)
}

// IsIdent: an ASCII identifier, the form every constructor name the
// runner compares takes.
IsIdent(bs: []u8): bool {
    for i, b in bs {
        ok := match b {
            0x41..0x5B | 0x61..0x7B | 0x5F | 0x24 { true }
            0x30..0x3A { i > 0 }
            _ { false }
        }
        if !ok {
            return false
        }
    }
    return bs.Len() > 0
}

/// ExitName is how a run ended, as reports print it.
export ExitName(e: Exit): str {
    return match e {
        .Normal { "normal" }
        .Uncaught { "uncaught" }
        .Timeout { "timeout" }
        .Memory { "memory" }
        .Crash { "crash" }
        .NoStart { "no-start" }
    }
}
