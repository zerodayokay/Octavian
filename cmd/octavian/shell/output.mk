// Why: an attached inspector runs on an HTTP task. Only the main task owns the standard streams.
// What: ScriptOutput for ordinary and inspected runs.
// How: write directly on the main task and relay bounded chunks over a channel from the HTTP task.

const OutputChunkBytes: int = 4096

struct OutputEvent {
    bytes: [OutputChunkBytes]u8
    len: int
    error_stream: bool
    finished: bool
    status: ExitStatus
}

struct ScriptOutput {
    arena: &Arena
    io: Io
    sys: ?&System
    events: ?&Chan[OutputEvent]
}

ScriptOutput.Error(&self, text: str) {
    self.Write(text, true)
}

ScriptOutput.Diagnostic[A: Fields[Format] + Plain](&self, const fmt: str, args: A) {
    if sys := self.sys {
        sys.PrintErr(fmt, args) else {}
        return
    }
    self.Error(self.arena.Fmt(fmt, args) else { "octavian: cannot format diagnostic\n" })
}

ScriptOutput.Write(&self, text: str, error_stream: bool) {
    if sys := self.sys {
        if error_stream {
            sys.PrintErr("{t}", (t: text)) else {}
        } else {
            sys.Print("{t}", (t: text)) else {}
        }
        return
    }
    events := self.events else { return }
    var event := OutputEvent(bytes: [0; OutputChunkBytes], len: 0, error_stream: error_stream, finished: false, status: ExitStatus.Ok)
    bs := text.AsBytes()
    var start := 0
    for start < bs.Len() {
        n := if bs.Len() - start < OutputChunkBytes { bs.Len() - start } else { OutputChunkBytes }
        (mut event.bytes[0..n]).CopyFrom(bs[start..start + n])
        event.len = n
        _ = events.Send(self.io, event) else { return }
        start += n
    }
}

ReceiveOutput(sys: &System, events: &Chan[OutputEvent]): ExitStatus {
    var stdout := sys.Stdout()
    var stderr := sys.Stderr()
    for {
        event := events.Recv(sys.io) else { return ExitStatus.Usage }
        if event.finished {
            return event.status
        }
        if event.error_stream {
            stderr.Bytes(event.bytes[0..event.len]) else {}
        } else {
            stdout.Bytes(event.bytes[0..event.len]) else {}
        }
    }
}
