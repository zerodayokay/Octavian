// Why: Verifies `MkPanicHook` formats and writes a crash record through `octavian.WriteCrashReport`.
// What: One `test` block invoking `MkPanicHook` against an open temporary crash-record file and checking the `OCTCRASH` header.
// How: Opens a temp crash record via `octavian.OpenCrashRecord`, calls `MkPanicHook` with synthetic `PanicInfo`, and closes cleanly.

import octavian
import std.fs
import std.runtime

test "hook MkPanicHook forwards PanicInfo to octavian.WriteCrashReport" (sys: &System) {
    Assert(Layer() > 0)
    (file: f, path: tmp_path) := fs.CreateTemp(sys.arena, sys.io, "", "oct_hook_") else {
        Assert(false)
        return
    }
    f.Close(sys.io) else {
        f.Abandon()
        Assert(false)
        return
    }
    defer fs.Remove(sys.io, tmp_path) else {}

    Assert(octavian.InitCrashRecord(tmp_path))
    info := runtime.PanicInfo(code: 1, message: "hook panic", file: "hook.mk", line: 15, column: 3)
    MkPanicHook(&info)
    Assert(octavian.CloseCrashRecord())

    bytes := fs.ReadBytes(sys.arena, sys.io, tmp_path) else {
        Assert(false)
        return
    }
    hdr := octavian.ReadCrashRecord(sys.arena, bytes) else {
        Assert(false)
        return
    }
    Assert(hdr.valid && hdr.panic_code == 1 && hdr.file == "hook.mk" && hdr.line == 15 && hdr.column == 3 && hdr.message == "hook panic")
}
