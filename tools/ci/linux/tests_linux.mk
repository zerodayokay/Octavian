// Why: Verifies `LinuxBuildId` parsing of `build_linux` pins across valid hex ids, `none`, duplicates, and malformed values.
// What: `IsNotBuilt`, `IsKind`, `PinPath`, and three `test` blocks including a check against the workspace's own `MK_VERSION`.
// How: Feeds synthetic CRLF/LF pin fixtures to `LinuxBuildId` and locates the repository's `MK_VERSION` relative to the test CWD.

import std.fs

IsNotBuilt(pin: str): bool {
    _ = LinuxBuildId(pin) else e {
        return match e {
            LinuxMkNotBuilt { true }
            _ { false }
        }
    }
    return false
}

IsKind(pin: str, want: int): bool {
    _ = LinuxBuildId(pin) else e {
        got := match e {
            LinuxMkNotBuilt { 0 }
            MissingLinuxBuild { 1 }
            DuplicateLinuxBuild { 2 }
            InvalidLinuxBuild { 3 }
        }
        return got == want
    }
    return false
}

test "linux pin: a 16-hex build_linux is the Linux mk's build id, CRLF and comments included" {
    pin := "# pin\r\ncommit: a92c3663eed29a571b6b16122c6e32f2b76a34aa\r\nbuild: 6d852580caaeec1d\r\nbuild_linux: 8d62ee8462b69710\r\n"
    Assert(LinuxBuildId(pin).Must() == "8d62ee8462b69710")
    Assert(LinuxBuildId("build_linux:   0123456789ABCDEF  ").Must() == "0123456789ABCDEF")
}

test "linux pin: build_linux none refuses with LinuxMkNotBuilt, and a bad or missing pin refuses by its kind" {
    Assert(IsNotBuilt("commit: a92c3663eed29a571b6b16122c6e32f2b76a34aa\nbuild_linux: none\n"))
    Assert(IsKind("commit: a92c3663eed29a571b6b16122c6e32f2b76a34aa\nbuild: 6d852580caaeec1d\n", 1))
    Assert(IsKind("build_linux: 8d62ee8462b69710\nbuild_linux: 8d62ee8462b69710\n", 2))
    Assert(IsKind("build_linux: 8d62ee8462b6971\n", 3))
    Assert(IsKind("build_linux: 8d62ee8462b6971g\n", 3))
    Assert(IsKind("build_linux:\n", 3))
    // A key that only starts with build_linux is another key.
    Assert(IsKind("build_linux_old: 8d62ee8462b69710\n", 1))
}

// The workspace root holding MK_VERSION, from the test's working directory.
PinPath(sys: &System): ?str {
    for c in [".", "..", "../.."] {
        p := sys.arena.Fmt("{c}/MK_VERSION", (c)).Must()
        _ = fs.Stat(sys.io, p) else {
            continue
        }
        return some(p)
    }
    return none
}

test "linux pin: the workspace's own MK_VERSION names a Linux build id or says none, never a malformed pin" (sys: &System) {
    path := PinPath(sys) else {
        Assert(false)
        return
    }
    text := fs.ReadText(sys.arena, sys.io, path).Must()
    _ = LinuxBuildId(text) else {
        Assert(IsNotBuilt(text))
        return
    }
}
