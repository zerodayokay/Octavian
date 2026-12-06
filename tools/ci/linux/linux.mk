// Why: Validates the `build_linux` pin in `MK_VERSION` so Linux CI steps run only against the compiler built for the pinned commit.
// What: `LinuxMkNotBuilt`, `MissingLinuxBuild`, `DuplicateLinuxBuild`, `InvalidLinuxBuild`, `LinuxPinError`, `LinuxBuildId`, and `Layer`.
// How: Scans `MK_VERSION` line-by-line for a single `build_linux` key, accepting a 16-hex-digit build id and rejecting `none`, missing, duplicate, or malformed values.

/// MK_VERSION's `build_linux` is `none`: no Linux mk was built from the pinned commit,
/// so the Linux leg refuses to run rather than run another mk.
export error LinuxMkNotBuilt

/// MK_VERSION has no `build_linux` line.
export error MissingLinuxBuild

/// MK_VERSION has two `build_linux` lines.
export error DuplicateLinuxBuild

/// `build_linux` is neither `none` nor a 16-hex-digit build id, or its line is not a `key: value` line.
export error InvalidLinuxBuild

/// What reading the Linux leg's pin can fail with.
export type LinuxPinError = LinuxMkNotBuilt | MissingLinuxBuild | DuplicateLinuxBuild | InvalidLinuxBuild

/// The build id of the Linux mk the leg must run: the value of MK_VERSION's one `build_linux` line, 16 hex digits.
/// `none` fails with `LinuxMkNotBuilt`. Lines are LF- or CRLF-ended; blank lines and `#` comments are skipped, and
/// other keys are not read. O(pin.Len()); allocates nothing.
export LinuxBuildId(pin: str): LinuxPinError!str from pin {
    bs := pin.AsBytes()
    var found := false
    var id := ""
    var pos := 0
    for pos < bs.Len() {
        var end := pos
        for end < bs.Len() && bs[end] != 0x0A {
            end = end + 1
        }
        line := Trim(pin[pos..end])
        pos = if end < bs.Len() { end + 1 } else { end }
        if line.Len() == 0 || line.AsBytes()[0] == 0x23 {
            continue
        }
        colon := Colon(line)
        if colon < 0 || Trim(line[0..colon]) != "build_linux" {
            continue
        }
        if found {
            fail DuplicateLinuxBuild
        }
        found = true
        id = Trim(line[colon + 1..line.Len()])
    }
    if !found {
        fail MissingLinuxBuild
    }
    if id == "none" {
        fail LinuxMkNotBuilt
    }
    if id.Len() != 16 || !AllHex(id) {
        fail InvalidLinuxBuild
    }
    return id
}

// s without leading and trailing spaces, tabs and carriage returns.
Trim(s: str): str from s {
    bs := s.AsBytes()
    var lo := 0
    var hi := bs.Len()
    for lo < hi && IsBlank(bs[lo]) {
        lo = lo + 1
    }
    for hi > lo && IsBlank(bs[hi - 1]) {
        hi = hi - 1
    }
    return s[lo..hi]
}

IsBlank(b: u8): bool {
    return b == 0x20 || b == 0x09 || b == 0x0D
}

// The index of the first `:` in s, or -1.
Colon(s: str): int {
    bs := s.AsBytes()
    for i in 0..bs.Len() {
        if bs[i] == 0x3A {
            return i
        }
    }
    return -1
}

AllHex(s: str): bool {
    for b in s.AsBytes() {
        if !((b >= 0x30 && b <= 0x39) || (b >= 0x61 && b <= 0x66) || (b >= 0x41 && b <= 0x46)) {
            return false
        }
    }
    return true
}

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1
}
