// Why: REPRL fuzzing needs a complete session loop and transports for in-memory, stream, and Linux POSIX fd/shm I/O.
// What: ReprlMaxScriptBytes, status constants, ReprlStepResult, ReprlTransport, ReprlExecutor, ReprlSession, MemoryReprlTransport, StreamReprlTransport, PosixReprlUnavailable, PosixReprlTransport, and FormatReprlSummary.
// How: drives handshake and step loops over generic transports; PosixReprlTransport opens fd 100..103 and /dev/shm via std.fs when Target.os is Linux.

import oct_base.bits
import std.fs

/// Default cap on a single REPRL script payload (2 MiB, matching Fuzzilli's data buffer).
export const ReprlMaxScriptBytes: int = 2 * 1024 * 1024

/// Fuzzilli REPRL execution status word for normal completion.
export const ReprlStatusOk: u32 = 0
/// Fuzzilli REPRL execution status word for an uncaught JavaScript exception.
export const ReprlStatusException: u32 = 1 << 8
/// Fuzzilli REPRL execution status word for a syntax/parse error.
export const ReprlStatusParseError: u32 = 2 << 8
/// Fuzzilli REPRL execution status word for execution timeout/termination.
export const ReprlStatusTimeout: u32 = 3 << 8

/// Result of one `ReprlSession.StepOnce` exchange.
export enum ReprlStepResult {
    /// One script executed and its 4-byte status word was sent back.
    Executed
    /// Control input reached clean EOF.
    Eof
    /// Malformed command frame, oversized script, truncated payload, or transport I/O error.
    BadWire
}

/// Abstract wire transport for Fuzzilli REPRL (`fd 100..103` + SHM coverage).
export interface ReprlTransport {
    ReadCtrl(mut self, dst: mut []u8): int
    WriteCtrl(mut self, src: []u8): bool
    ReadScript(mut self, dst: mut []u8): int
    WriteFuzzOut(mut self, src: []u8): bool
    PublishShm(mut self, cov: &ShmCoverage): bool
}

/// Abstract script executor plugged into `ReprlSession`.
export interface ReprlExecutor {
    ExecuteScript(mut self, script: []u8, out: mut FuzzOutBuffer, cov: mut ShmCoverage): (status: u32, tainted: bool)
    ResetCluster(mut self): bool
}

/// Stateful REPRL child session owning handshake state, reset policy, crash-replay ring,
/// coverage bitmaps, and `FUZZILLI_PRINT` output buffer.
export view struct ReprlSession {
    export phase: ReprlPhase
    export policy: ReprlResetPolicy
    export ring: ScriptRing
    export seen_cov: ShmCoverage
    export run_cov: ShmCoverage
    export fuzz_out: FuzzOutBuffer
    export max_script_bytes: int
    export last_status: u32
}

/// Constructs a `ReprlSession` in `a` with cluster reset interval `reset_interval` and coverage size `shm_bytes`.
export ReprlSession.New(
    a: &Arena,
    reset_interval: u64,
    ring_cap: int,
    shm_bytes: int,
    fuzz_out_cap: int,
    max_script_bytes: int,
): OutOfMemory!ReprlSession from a {
    seen := try ShmCoverage.New(a, shm_bytes)
    run := try ShmCoverage.New(a, shm_bytes)
    fout := try FuzzOutBuffer.New(a, fuzz_out_cap)
    cap := if max_script_bytes < 64 { 64 } else if max_script_bytes > ReprlMaxScriptBytes { ReprlMaxScriptBytes } else { max_script_bytes }
    return ReprlSession(
        phase: ReprlPhase.Init,
        policy: ReprlResetPolicy.New(reset_interval),
        ring: ScriptRing.New(a, ring_cap),
        seen_cov: seen,
        run_cov: run,
        fuzz_out: fout,
        max_script_bytes: cap,
        last_status: ReprlStatusOk,
    )
}

/// Executes the Fuzzilli `"HELO"` handshake: writes `"HELO"` on ctrl-out (fd 101) and verifies
/// `"HELO"` echoed back on ctrl-in (fd 100).
export ReprlSession.Handshake[T: ReprlTransport](mut self, tr: mut T): bool {
    if self.phase != ReprlPhase.Init {
        return false
    }
    helo := EncodeHelo()
    if !tr.WriteCtrl(helo[..]) {
        self.phase = ReprlPhase.Closed
        return false
    }
    var ack: [4]u8 = [0; 4]
    got := tr.ReadCtrl(mut ack[..])
    if got != 4 || !VerifyHelo(ack[..]) {
        self.phase = ReprlPhase.Closed
        return false
    }
    self.phase = ReprlPhase.Ready
    return true
}

/// Processes one `"exec" + u64(len)` REPRL request and replies with its 4-byte status word.
export ReprlSession.StepOnce[T: ReprlTransport, E: ReprlExecutor](
    mut self,
    ring_arena: &Arena into self,
    tr: mut T,
    exec: mut E,
    script_buf: mut []u8,
): ReprlStepResult {
    if self.phase != ReprlPhase.Ready {
        return ReprlStepResult.BadWire
    }
    var hdr: [12]u8 = [0; 12]
    got := tr.ReadCtrl(mut hdr[..])
    if got == 0 {
        self.phase = ReprlPhase.Closed
        return ReprlStepResult.Eof
    }
    if got != 12 {
        self.phase = ReprlPhase.Closed
        return ReprlStepResult.BadWire
    }
    raw_len := DecodeExecCommand(hdr[..]) else {
        self.phase = ReprlPhase.Closed
        return ReprlStepResult.BadWire
    }
    if raw_len > Trunc[u64](self.max_script_bytes) || raw_len > Trunc[u64](script_buf.Len()) {
        self.phase = ReprlPhase.Closed
        return ReprlStepResult.BadWire
    }
    slen := Cast[int](raw_len)
    if slen > 0 {
        sgot := tr.ReadScript(mut script_buf[0..slen])
        if sgot != slen {
            self.phase = ReprlPhase.Closed
            return ReprlStepResult.BadWire
        }
    }
    script := script_buf[0..slen]
    _ = self.ring.Push(ring_arena, script) else {}

    self.run_cov.Reset()
    self.fuzz_out.Clear()
    res := exec.ExecuteScript(script, mut self.fuzz_out, mut self.run_cov)
    self.last_status = res.status & 0xFFFF

    out_bytes := self.fuzz_out.Bytes()
    if out_bytes.Len() > 0 {
        if !tr.WriteFuzzOut(out_bytes) {
            self.phase = ReprlPhase.Closed
            return ReprlStepResult.BadWire
        }
    }
    _ = self.seen_cov.MergeNewEdges(&self.run_cov)
    if !tr.PublishShm(&self.run_cov) {
        self.phase = ReprlPhase.Closed
        return ReprlStepResult.BadWire
    }

    if res.tainted {
        self.policy.MarkClusterTainted()
    }
    if self.policy.FinishExecution() {
        self.ring.Clear()
        if !exec.ResetCluster() {
            self.phase = ReprlPhase.Closed
            return ReprlStepResult.BadWire
        }
    }

    st_frame := EncodeStatus(self.last_status)
    if !tr.WriteCtrl(st_frame[..]) {
        self.phase = ReprlPhase.Closed
        return ReprlStepResult.BadWire
    }
    return ReprlStepResult.Executed
}

/// Runs `Handshake` followed by `StepOnce` until clean EOF (`true`) or wire error (`false`).
export ReprlSession.RunLoop[T: ReprlTransport, E: ReprlExecutor](
    mut self,
    ring_arena: &Arena into self,
    tr: mut T,
    exec: mut E,
    script_buf: mut []u8,
): bool {
    if !self.Handshake(tr) {
        return false
    }
    for {
        step := self.StepOnce(ring_arena, tr, exec, script_buf)
        match step {
            .Executed { continue }
            .Eof { return true }
            .BadWire { return false }
        }
    }
}

/// In-memory `ReprlTransport` with separate ctrl-in, ctrl-out, data, fuzzout, and SHM buffers
/// for deterministic testing and `FuzzReprlWire`.
export view struct MemoryReprlTransport {
    ctrl_in: []u8
    ctrl_pos: int
    data_in: []u8
    data_pos: int
    export ctrl_out: List[u8]
    export fuzz_out: List[u8]
    export last_shm_edges: u32
    export shm_publishes: u32
}

/// Creates a `MemoryReprlTransport` fed by `ctrl_in` and `data_in`.
export MemoryReprlTransport.New(a: &Arena, ctrl_in: []u8, data_in: []u8): MemoryReprlTransport from a, ctrl_in, data_in {
    return MemoryReprlTransport(
        ctrl_in: ctrl_in,
        ctrl_pos: 0,
        data_in: data_in,
        data_pos: 0,
        ctrl_out: List[u8].New(a),
        fuzz_out: List[u8].New(a),
        last_shm_edges: 0,
        shm_publishes: 0,
    )
}

impl ReprlTransport for MemoryReprlTransport {
    ReadCtrl(mut self, dst: mut []u8): int {
        avail := self.ctrl_in.Len() - self.ctrl_pos
        if avail <= 0 {
            return 0
        }
        n := if dst.Len() < avail { dst.Len() } else { avail }
        for i in 0..n {
            dst[i] = self.ctrl_in[self.ctrl_pos + i]
        }
        self.ctrl_pos += n
        return n
    }

    WriteCtrl(mut self, src: []u8): bool {
        for b in src {
            self.ctrl_out.Push(b) else { return false }
        }
        return true
    }

    ReadScript(mut self, dst: mut []u8): int {
        avail := self.data_in.Len() - self.data_pos
        if avail <= 0 {
            return 0
        }
        n := if dst.Len() < avail { dst.Len() } else { avail }
        for i in 0..n {
            dst[i] = self.data_in[self.data_pos + i]
        }
        self.data_pos += n
        return n
    }

    WriteFuzzOut(mut self, src: []u8): bool {
        for b in src {
            self.fuzz_out.Push(b) else { return false }
        }
        return true
    }

    PublishShm(mut self, cov: &ShmCoverage): bool {
        self.last_shm_edges = cov.EdgeCount()
        self.shm_publishes = self.shm_publishes +% 1
        return true
    }
}

/// Cross-platform stdio `ReprlTransport` (`--reprl-stdio`): carries ctrl frames and inline script payloads
/// on `r` and replies on `w`, working identically on Windows and Linux.
export view struct StreamReprlTransport {
    r: Reader
    w: Writer
    export last_shm_edges: u32
}

/// Constructs a `StreamReprlTransport` over `r` and `w`.
export StreamReprlTransport.New(r: Reader, w: Writer): StreamReprlTransport from r, w {
    return StreamReprlTransport(r: r, w: w, last_shm_edges: 0)
}

impl ReprlTransport for StreamReprlTransport {
    ReadCtrl(mut self, dst: mut []u8): int {
        got := self.r.ReadAll(dst) else { return -1 }
        return got
    }

    WriteCtrl(mut self, src: []u8): bool {
        self.w.Bytes(src) else { return false }
        self.w.Flush() else { return false }
        return true
    }

    ReadScript(mut self, dst: mut []u8): int {
        got := self.r.ReadAll(dst) else { return -1 }
        return got
    }

    WriteFuzzOut(mut self, src: []u8): bool {
        _ = src
        return true
    }

    PublishShm(mut self, cov: &ShmCoverage): bool {
        self.last_shm_edges = cov.EdgeCount()
        return true
    }
}

/// Error returned when opening POSIX REPRL file descriptors `100..103` fails or host is non-Linux.
export error PosixReprlUnavailable

/// Linux POSIX REPRL transport over `/proc/self/fd/100..103` and optional `/dev/shm/<SHM_ID>`.
/// Zero `unsafe`: opens inherited file descriptors via `std.fs.OpenWith` when `Target.os == Os.Linux`.
export linear view struct PosixReprlTransport {
    io: Io
    ctrl_in: fs.File
    ctrl_out: fs.File
    data_fd: fs.File
    fuzz_out: fs.File
    shm_file: ?fs.File
}

/// Opens Linux REPRL descriptors `100..103` (and optional, dev, shm, <shm_id>` when non-empty).
/// Fails with `PosixReprlUnavailable` on non-Linux hosts or when REPRL descriptors are not inherited.
export PosixReprlTransport.Open(a: &Arena, io: Io, shm_id: str): PosixReprlUnavailable!PosixReprlTransport from io {
    if Target.os != Os.Linux {
        fail PosixReprlUnavailable
    }
    var wo := fs.DefaultOptions
    wo.read = false
    wo.write = true

    c_in := fs.OpenWith(io, "/proc/self/fd/100", fs.ReadOnly) else { fail PosixReprlUnavailable }
    c_out := fs.OpenWith(io, "/proc/self/fd/101", wo) else {
        c_in.Abandon()
        fail PosixReprlUnavailable
    }
    d_fd := fs.OpenWith(io, "/proc/self/fd/102", fs.ReadOnly) else {
        c_in.Abandon()
        c_out.Abandon()
        fail PosixReprlUnavailable
    }
    f_out := fs.OpenWith(io, "/proc/self/fd/103", wo) else {
        c_in.Abandon()
        c_out.Abandon()
        d_fd.Abandon()
        fail PosixReprlUnavailable
    }
    shm_opt: ?fs.File = if shm_id.Len() > 0 {
        shm_path := a.Fmt("/dev/shm/{id}", (id: shm_id)) else { "" }
        if shm_path.Len() > 0 {
            match fs.OpenWith(io, shm_path, fs.ReadWrite) {
                ok(sf) { some(sf) }
                err(_) { none }
            }
        } else {
            none
        }
    } else {
        none
    }
    return PosixReprlTransport(
        io: io,
        ctrl_in: c_in,
        ctrl_out: c_out,
        data_fd: d_fd,
        fuzz_out: f_out,
        shm_file: shm_opt,
    )
}

/// Closes all opened POSIX REPRL handles cleanly.
export PosixReprlTransport.Close(self) {
    PosixReprlTransport(io, ctrl_in, ctrl_out, data_fd, fuzz_out, shm_file) := self
    ctrl_in.Close(io) else { ctrl_in.Abandon() }
    ctrl_out.Close(io) else { ctrl_out.Abandon() }
    data_fd.Close(io) else { data_fd.Abandon() }
    fuzz_out.Close(io) else { fuzz_out.Abandon() }
    match shm_file {
        some(sf) { sf.Close(io) else { sf.Abandon() } }
        none {}
    }
}

ReadExactFile(io: Io, f: mut fs.File, dst: mut []u8): int {
    var total := 0
    for total < dst.Len() {
        n := f.Read(io, mut dst[total..]) else { return -1 }
        if n == 0 {
            return total
        }
        total += n
    }
    return total
}

impl ReprlTransport for PosixReprlTransport {
    ReadCtrl(mut self, dst: mut []u8): int {
        return ReadExactFile(self.io, mut self.ctrl_in, dst)
    }

    WriteCtrl(mut self, src: []u8): bool {
        self.ctrl_out.WriteAll(self.io, src) else { return false }
        return true
    }

    ReadScript(mut self, dst: mut []u8): int {
        // Fuzzilli writes the script from offset 0 of REPRL_DRFD (fd 102) on each execution.
        var total := 0
        for total < dst.Len() {
            n := self.data_fd.ReadAt(self.io, i64(total), mut dst[total..]) else { return -1 }
            if n == 0 {
                return total
            }
            total += n
        }
        return total
    }

    WriteFuzzOut(mut self, src: []u8): bool {
        self.fuzz_out.WriteAll(self.io, src) else { return false }
        return true
    }

    PublishShm(mut self, cov: &ShmCoverage): bool {
        if sf := &self.shm_file {
            var hdr: [4]u8 = [0; 4]
            _ = bits.WriteU32LE(mut hdr[..], 0, cov.EdgeCount())
            _ = sf.WriteAt(self.io, 0, hdr[..]) else { return false }
        }
        return true
    }
}

/// Helper formatting a `ReprlSession` summary line for diagnostics and tests.
export FormatReprlSummary(a: &Arena, s: &ReprlSession): OutOfMemory!str from a {
    return try a.Fmt(
        "reprl | execs={e} | resets={r} | edges={g} | last_status={st}",
        (e: s.policy.total_execs, r: s.policy.cluster_resets, g: s.seen_cov.EdgeCount(), st: s.last_status),
    )
}
