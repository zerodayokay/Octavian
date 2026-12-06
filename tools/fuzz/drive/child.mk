// Why: Executes fuzz inputs in a persistent `octavian_fuzz` child process over length-prefixed pipes.
// What: `ChildStartFailed`, `ChildError`, and `RunChild`.
// How: Verifies the `LXFZ` startup hello, feeds inputs from `Guide` within a per-input timeout, and turns crashes or hangs into deduplicated findings before respawning.

import std.proc
import std.time

/// A child that could not be started, or that did not send its hello.
export error ChildStartFailed

/// What the child runner fails with.
export type ChildError = ChildStartFailed | OutOfMemory

// The hello's bytes: `LXFZ` (oct_shell.fuzz's FuzzHello).
const Hello: [4]u8 = [0x4C, 0x58, 0x46, 0x5A]

// The most ids one reply may carry (oct_checking.targets' MaxHits, with room).
const MaxReplyIds: u32 = 4096

// The most stderr bytes read from an ended child for its signature.
const MaxStderr: int = 64 << 10

/// Runs `g` against the child `argv` until `g` has run `budget` inputs, starting the child again after each crash
/// or hang. Each input's run has `timeout` to answer.
export RunChild(a: &Arena, io: Io, argv: []str, g: mut Guide, budget: int, timeout: time.Duration): ChildError!void {
    // The stderr buffer of every session, taken once and before any child starts, so ending one cannot fail.
    var errbuf := try a.Slice[u8](MaxStderr)
    for g.execs < budget {
        try Session(a, io, argv, g, budget, timeout, errbuf)
    }
}

// How one exchange ended.
enum Reply {
    // The child answered: its ids are in the list.
    Answered
    // The child's stdout ended, or it sent no well-formed reply: it died.
    Died
    // No reply within the time limit.
    TimedOut
}

// One child: started, greeted, fed inputs until the budget or its end, then ended and waited for.
Session(a: &Arena, io: Io, argv: []str, g: mut Guide, budget: int, timeout: time.Duration, errbuf: mut []u8): ChildError!void {
    var c := proc.DefaultCommand
    c.args = argv
    c.stdin = proc.Stdio.Pipe
    c.stdout = proc.Stdio.Pipe
    c.stderr = proc.Stdio.Pipe
    (child, stdin, stdout, stderr) := proc.Spawn(a, io, &c) else {
        fail ChildStartFailed
    }
    w := stdin.Must()
    r := stdout.Must()
    e := stderr.Must()
    cap := ReadHello(io, &r, timeout)
    if cap <= 0 {
        _ = EndChild(io, child, w, r, e, true, errbuf)
        fail ChildStartFailed
    }
    g.CapInputs(cap)
    var kind := ExecKind.Ok
    // Out of memory part way: the child is still ended before the error is passed on.
    var oom := false
    var last := List[u8].New(a)
    // A crash or hang reports no ids.
    no_ids: [0]u32 = []
    for g.execs < budget && kind == ExecKind.Ok {
        var s := a.Sub() else {
            oom = true
            break
        }
        defer s.Free()
        input := g.Next(&s) else {
            oom = true
            break
        }
        var ids := List[u32].New(&s)
        reply := Exchange(io, &w, &r, input.Items(), mut ids, timeout) else {
            oom = true
            break
        }
        if reply == Reply.Answered {
            g.Record(input.Items(), ExecKind.Ok, "", ids.Items()) else {
                oom = true
                break
            }
        } else {
            kind = if reply == Reply.TimedOut { ExecKind.Hang } else { ExecKind.Crash }
            last = CopyCapped(a, input.Items(), input.Len()) else {
                oom = true
                break
            }
        }
    }
    ended := EndChild(io, child, w, r, e, kind == ExecKind.Hang, errbuf)
    if oom {
        fail OutOfMemory
    }
    if kind == ExecKind.Ok {
        return
    }
    sig := if kind == ExecKind.Hang {
        try a.Fmt("hang: no reply within the time limit")
    } else {
        try CrashSignature(a, str.From(errbuf[0..ended.stderr_len]) else { "" }, ended.code)
    }
    try g.Record(last.Items(), kind, sig, no_ids[..])
}
// Reads the hello and gives the target's input cap; 0 when the child sent none in time.
ReadHello(io: Io, r: &proc.PipeReader, timeout: time.Duration): int {
    var b: [8]u8 = [0; 8]
    if ReadTimed(io, r, mut b[..], timeout) != Reply.Answered {
        return 0
    }
    for i in 0..4 {
        if b[i] != Hello[i] {
            return 0
        }
    }
    return int(GetU32(b[4..8]))
}

// Sends `input` and reads its reply's ids into `ids`.
Exchange(io: Io, w: &proc.PipeWriter, r: &proc.PipeReader, input: []u8, ids: mut List[u32], timeout: time.Duration): OutOfMemory!Reply {
    var head: [4]u8 = [0; 4]
    PutU32(mut head[..], Trunc[u32](input.Len()))
    w.WriteAll(io, head[..]) else {
        return Reply.Died
    }
    w.WriteAll(io, input) else {
        return Reply.Died
    }
    st := ReadTimed(io, r, mut head[..], timeout)
    if st != Reply.Answered {
        return st
    }
    n := GetU32(head[..])
    if n > MaxReplyIds {
        return Reply.Died
    }
    for _ in 0..int(n) {
        if ReadTimed(io, r, mut head[..], timeout) != Reply.Answered {
            return Reply.Died
        }
        try ids.Push(GetU32(head[..]))
    }
    return Reply.Answered
}

// Fills `buf` from `r` within `timeout`.
ReadTimed(io: Io, r: &proc.PipeReader, buf: mut []u8, timeout: time.Duration): Reply {
    var got := 0
    var expired := false
    scope s := io.Scope() {
        s.CancelAfter(timeout)
        for got < buf.Len() {
            n := r.Read(io, mut buf[got..]) else {
                break
            }
            if n == 0 {
                break
            }
            got += n
        }
        expired = s.Expired()
    }
    if got == buf.Len() {
        return Reply.Answered
    }
    return if expired { Reply.TimedOut } else { Reply.Died }
}

// What an ended child left: its stderr's length in the buffer, and its exit status (-1 when unknown).
struct Ended {
    stderr_len: int
    code: int
}

// Ends a child: kills it when `kill`, closes its stdin and stdout, reads its stderr into `buf`, and waits for it.
// Never fails, so every handle is released on every path.
EndChild(io: Io, child: proc.Child, w: proc.PipeWriter, r: proc.PipeReader, e: proc.PipeReader, kill: bool, buf: mut []u8): Ended {
    if kill {
        child.Kill() else {}
    }
    w.Close()
    r.Close()
    var got := 0
    for got < buf.Len() {
        n := e.Read(io, mut buf[got..]) else {
            break
        }
        if n == 0 {
            break
        }
        got += n
    }
    e.Close()
    st := child.Wait(io) else {
        // A failed wait leaves the child ours: let the runtime collect it.
        child.Detach()
        return Ended(stderr_len: got, code: -1)
    }
    code := if c := st.code { int(c) } else { -1 }
    return Ended(stderr_len: got, code: code)
}
PutU32(out: mut []u8, v: u32) {
    out[0] = Trunc[u8](v)
    out[1] = Trunc[u8](v >> 8)
    out[2] = Trunc[u8](v >> 16)
    out[3] = Trunc[u8](v >> 24)
}

GetU32(b: []u8): u32 {
    return u32(b[0]) | (u32(b[1]) << 8) | (u32(b[2]) << 16) | (u32(b[3]) << 24)
}
