// Why: Manages persistent Test262 worker processes, JSON-lines request/response framing, negative-phase checks, and crash recovery.
// What: `TestJob`, `WorkerConfig`, `JobResult`, `FormatWorkerRequest`, `EvaluateWorkerResponseLine`, `FormatExitCrashMessage`, and `RunWorkerPool`.
// How: Runs parallel worker tasks (`jobs`), enforces per-test timeouts and `max_worker_tests` restarts, and verifies negative error phase/type and async `$DONE` output.

import std.json
import std.proc
import std.time

/// Single executable test262 run unit (one mode of one test file).
export struct TestJob {
    /// Monotonic request identifier sent to the worker.
    export id: int
    /// Path relative to `test/`.
    export rel_path: str
    /// Filesystem path passed to the worker.
    export full_path: str
    /// Mode (`sloppy`, `strict`, `module`, or `raw`).
    export mode: RunMode
    /// Ordered harness includes (`assert.js`, `sta.js`, user includes, `doneprintHandle.js`).
    export includes: []str
    /// True if `async` flag is set.
    export is_async: bool
    /// True unless `CanBlockIsFalse` is set.
    export can_block: bool
    /// Expected negative failure, if any.
    export negative: ?NegativeSpec
    /// Comma-separated proposal flags enabled for this run, or empty.
    export proposals: str
}

/// Configuration for the test262 worker pool.
export struct WorkerConfig {
    /// Path to worker executable (`octavian`, `octavian_check`, or test harness mock).
    export worker_bin: str
    /// Arguments passed to the worker (typically `["--test262"]`).
    export worker_args: []str
    /// Configuration name passed in each request (e.g. `"ray"`).
    export configuration: str
    /// Synchronous per-run timeout in milliseconds.
    export timeout_ms: int
    /// Asynchronous per-run timeout in milliseconds.
    export async_timeout_ms: int
    /// Maximum runs executed per worker process before clean restart (default 1,000).
    export max_worker_tests: int
    /// Number of parallel worker slots.
    export jobs: int
}

/// Execution outcome for one `TestJob`.
export struct JobResult {
    /// Request identifier.
    export id: int
    /// Relative path under `test/`.
    export rel_path: str
    /// Mode that ran.
    export mode: RunMode
    /// Outcome (`pass`, `fail`, `timeout`, `crash`, `skip`, `runner-error`).
    export outcome: RunOutcome
    /// Diagnostic or failure message.
    export message: str
    /// Non-empty reason when `outcome == Skip`.
    export skip_reason: str
    /// Duration reported by worker in milliseconds.
    export ms: int
    /// 1-based worker process generation counter (increments on every spawn/restart).
    export worker_gen: int
}

const HexDigits: [16]u8 = [b'0', b'1', b'2', b'3', b'4', b'5', b'6', b'7', b'8', b'9', b'a', b'b', b'c', b'd', b'e', b'f']

PushJsonEscaped(buf: mut List[u8], s: str): OutOfMemory!void {
    try buf.Push(b'"')
    bs := s.AsBytes()
    for i in 0..bs.Len() {
        b := bs[i]
        if b == b'"' {
            try buf.Push(b'\\')
            try buf.Push(b'"')
        } else if b == b'\\' {
            try buf.Push(b'\\')
            try buf.Push(b'\\')
        } else if b == b'\n' {
            try buf.Push(b'\\')
            try buf.Push(b'n')
        } else if b == b'\r' {
            try buf.Push(b'\\')
            try buf.Push(b'r')
        } else if b == b'\t' {
            try buf.Push(b'\\')
            try buf.Push(b't')
        } else if b < 0x20 {
            try buf.Push(b'\\')
            try buf.Push(b'u')
            try buf.Push(b'0')
            try buf.Push(b'0')
            try buf.Push(HexDigits[int((b >> 4) & 0xF)])
            try buf.Push(HexDigits[int(b & 0xF)])
        } else {
            try buf.Push(b)
        }
    }
    try buf.Push(b'"')
}

PushStr(buf: mut List[u8], s: str): OutOfMemory!void {
    bs := s.AsBytes()
    for i in 0..bs.Len() {
        try buf.Push(bs[i])
    }
}

/// Formats one JSON-lines worker request.
export FormatWorkerRequest(a: &Arena, job: &TestJob, configuration: str, timeout_ms: int): OutOfMemory!str from a {
    var buf := List[u8].New(a)
    try PushStr(mut buf, "{\"id\":")
    id_s := try a.Fmt("{n}", (n: job.id))
    try PushStr(mut buf, id_s)
    try PushStr(mut buf, ",\"path\":")
    try PushJsonEscaped(mut buf, job.full_path)
    try PushStr(mut buf, ",\"mode\":")
    try PushJsonEscaped(mut buf, RunModeName(job.mode))
    try PushStr(mut buf, ",\"includes\":[")
    for i in 0..job.includes.Len() {
        if i > 0 {
            try PushStr(mut buf, ",")
        }
        try PushJsonEscaped(mut buf, job.includes[i])
    }
    try PushStr(mut buf, "],\"async\":")
    try PushStr(mut buf, if job.is_async { "true" } else { "false" })
    try PushStr(mut buf, ",\"canBlock\":")
    try PushStr(mut buf, if job.can_block { "true" } else { "false" })
    try PushStr(mut buf, ",\"configuration\":")
    try PushJsonEscaped(mut buf, configuration)
    if job.proposals.Len() > 0 {
        try PushStr(mut buf, ",\"proposals\":")
        try PushJsonEscaped(mut buf, job.proposals)
    }
    try PushStr(mut buf, ",\"timeout_ms\":")
    t_s := try a.Fmt("{t}", (t: timeout_ms))
    try PushStr(mut buf, t_s)
    try PushStr(mut buf, "}\n")
    return str.From(buf.Done()[..]) else { "" }
}

/// Evaluates a single JSON result line from a test262 worker against `job`.
export EvaluateWorkerResponseLine(a: &Arena, job: &TestJob, line: str): (outcome: RunOutcome, message: str, ms: int, protocol_ok: bool) from a {
    line_copy := a.Dup(line) else {
        return (outcome: RunOutcome.Crash, message: "out of memory", ms: 0, protocol_ok: false)
    }
    doc := json.Parse(a, line_copy) else e {
        _ = e
        return (outcome: RunOutcome.Crash, message: "malformed worker JSON response", ms: 0, protocol_ok: false)
    }
    id_val := doc.Get("id") else {
        return (outcome: RunOutcome.Crash, message: "worker response missing id", ms: 0, protocol_ok: false)
    }
    resp_id := id_val.Int() else {
        return (outcome: RunOutcome.Crash, message: "worker response non-integer id", ms: 0, protocol_ok: false)
    }
    if int(resp_id) != job.id {
        msg := a.Fmt("worker response id mismatch: expected {e}, got {g}", (e: job.id, g: resp_id)) else { "worker response id mismatch" }
        return (outcome: RunOutcome.Crash, message: msg, ms: 0, protocol_ok: false)
    }

    status_val := doc.Get("status") else {
        return (outcome: RunOutcome.Crash, message: "worker response missing status", ms: 0, protocol_ok: false)
    }
    status := status_val.Str() else {
        return (outcome: RunOutcome.Crash, message: "worker response status is not string", ms: 0, protocol_ok: false)
    }

    var ms := 0
    if ms_v := doc.Get("ms") {
        if m := ms_v.Int() {
            ms = int(m)
        }
    }

    var msg_str := ""
    if mv := doc.Get("message") {
        if ms_s := mv.Str() {
            msg_str = a.Dup(ms_s) else { "" }
        }
    }

    var err_type := ""
    if ev := doc.Get("error_type") {
        if es := ev.Str() {
            err_type = es
        }
    }

    var phase_str := ""
    if pv := doc.Get("phase") {
        if ps := pv.Str() {
            phase_str = ps
        }
    }

    var async_done := false
    if av := doc.Get("async_done") {
        async_done = match av {
            .Bool(b) { *b }
            _ { false }
        }
    }

    if status == "timeout" {
        return (outcome: RunOutcome.Timeout, message: msg_str, ms: ms, protocol_ok: true)
    }
    if status != "pass" && status != "fail" {
        msg := a.Fmt("invalid worker status `{s}`", (s: status)) else { "invalid worker status" }
        return (outcome: RunOutcome.Crash, message: msg, ms: ms, protocol_ok: false)
    }

    if neg := job.negative {
        if status != "fail" {
            return (outcome: RunOutcome.Fail, message: "VT4: negative test passed unexpectedly", ms: ms, protocol_ok: true)
        }
        got_phase := ParseNegPhase(phase_str) else {
            msg := a.Fmt("VT4: negative test expected phase {ep} ({et}), got missing/invalid phase `{gp}`", (ep: NegPhaseName(neg.phase), et: neg.err_type, gp: phase_str)) else { "VT4: missing/invalid phase" }
            return (outcome: RunOutcome.Fail, message: msg, ms: ms, protocol_ok: true)
        }
        if got_phase != neg.phase {
            msg := a.Fmt("VT4: negative phase mismatch: expected {ep}, got {gp}", (ep: NegPhaseName(neg.phase), gp: phase_str)) else { "VT4: negative phase mismatch" }
            return (outcome: RunOutcome.Fail, message: msg, ms: ms, protocol_ok: true)
        }
        if err_type != neg.err_type {
            msg := a.Fmt("VT4: negative error type mismatch: expected {et}, got {gt}", (et: neg.err_type, gt: err_type)) else { "VT4: negative error type mismatch" }
            return (outcome: RunOutcome.Fail, message: msg, ms: ms, protocol_ok: true)
        }
        return (outcome: RunOutcome.Pass, message: "", ms: ms, protocol_ok: true)
    }

    if status == "pass" {
        if job.is_async && !async_done {
            return (outcome: RunOutcome.Fail, message: "async test completed without $DONE", ms: ms, protocol_ok: true)
        }
        return (outcome: RunOutcome.Pass, message: "", ms: ms, protocol_ok: true)
    }

    full_msg := if err_type.Len() > 0 && msg_str.Len() > 0 {
        a.Fmt("{t}: {m}", (t: err_type, m: msg_str)) else { msg_str }
    } else if err_type.Len() > 0 {
        a.Dup(err_type) else { "" }
    } else {
        msg_str
    }
    return (outcome: RunOutcome.Fail, message: full_msg, ms: ms, protocol_ok: true)
}

/// Describes a crashed worker exit status cleanly.
export FormatExitCrashMessage(a: &Arena, st: proc.Status): str from a {
    if sig := st.signal {
        _ = sig
        return "worker killed by signal"
    }
    if code := st.code {
        if code == 70 {
            return "worker exited with verifier failure (exit 70)"
        }
        if code == 71 {
            return "worker exited with claimed security fault (exit 71)"
        }
        if code == 101 {
            return "worker panicked (exit 101)"
        }
        return a.Fmt("worker exited unexpectedly (exit {c})", (c: code)) else { "worker exited unexpectedly" }
    }
    return "worker terminated abnormally"
}

ReapKilledWorker(io: Io, child: proc.Child): str {
    child.Kill() else {
        child.Detach()
        return "worker killed"
    }
    q := io.NoCancel()
    scope s := q.Scope() {
        s.CancelAfter(time.Seconds(5))
        st := child.Wait(q) else {
            child.Detach()
            return "worker timed out during reap"
        }
        _ = st
        return "worker terminated"
    }
}

WaitWorkerClean(io: Io, child: proc.Child): ?proc.Status {
    q := io.NoCancel()
    scope s := q.Scope() {
        s.CancelAfter(time.Seconds(5))
        st := child.Wait(q) else {
            child.Kill() else {}
            child.Detach()
            return none
        }
        return some(st)
    }
}

ReadLineWithTimeout(a: &Arena, io: Io, r: &proc.PipeReader, pending: mut List[u8], timeout_ms: int): (line: str, timed_out: bool, eof: bool, err: bool) from a {
    var tmp: [4096]u8 = [0; 4096]
    scope s := io.Scope() {
        s.CancelAfter(time.Millis(Cast[i64](timeout_ms)))
        for {
            cur := pending.Items()
            var nl := -1
            for i in 0..cur.Len() {
                if cur[i] == b'\n' {
                    nl = i
                    break
                }
            }
            if nl >= 0 {
                var end := nl
                if end > 0 && cur[end - 1] == b'\r' {
                    end -= 1
                }
                var line_bytes := List[u8].New(a)
                for j in 0..end {
                    line_bytes.Push(cur[j]) else {
                        return (line: "", timed_out: false, eof: false, err: true)
                    }
                }
                var rem := List[u8].New(a)
                for j in nl + 1..cur.Len() {
                    rem.Push(cur[j]) else {
                        return (line: "", timed_out: false, eof: false, err: true)
                    }
                }
                pending.Clear()
                ritems := rem.Items()
                for j in 0..ritems.Len() {
                    pending.Push(ritems[j]) else {
                        return (line: "", timed_out: false, eof: false, err: true)
                    }
                }
                line_s := str.From(line_bytes.Done()[..]) else {
                    return (line: "", timed_out: false, eof: false, err: true)
                }
                return (line: line_s, timed_out: false, eof: false, err: false)
            }

            n := r.Read(io, mut tmp[..]) else e {
                _ = e
                if s.Expired() {
                    return (line: "", timed_out: true, eof: false, err: false)
                }
                return (line: "", timed_out: false, eof: false, err: true)
            }
            if n == 0 {
                if s.Expired() {
                    return (line: "", timed_out: true, eof: false, err: false)
                }
                return (line: "", timed_out: false, eof: true, err: false)
            }
            for k in 0..n {
                pending.Push(tmp[k]) else {
                    return (line: "", timed_out: false, eof: false, err: true)
                }
            }
        }
    }
}

CloseOptionalPipes(w: ?proc.PipeWriter, r: ?proc.PipeReader, e: ?proc.PipeReader) {
    if pw := w {
        pw.Close()
    }
    if pr := r {
        pr.Close()
    }
    if pe := e {
        pe.Close()
    }
}

SpawnWorker(a: &Arena, io: Io, cfg: &WorkerConfig, diag: mut Text): Test262Error!(child: proc.Child, stdin: proc.PipeWriter, stdout: proc.PipeReader) {
    var argv := List[str].New(a)
    wb := a.Dup(cfg.worker_bin) else { SetDiag(diag, "out of memory")
        fail Test262Error }
    argv.Push(wb) else { SetDiag(diag, "out of memory")
        fail Test262Error }
    for i in 0..cfg.worker_args.Len() {
        wa := a.Dup(cfg.worker_args[i]) else { SetDiag(diag, "out of memory")
            fail Test262Error }
        argv.Push(wa) else { SetDiag(diag, "out of memory")
            fail Test262Error }
    }
    var cmd := proc.DefaultCommand
    cmd.args = argv.Done()[..]
    cmd.stdin = proc.Stdio.Pipe
    cmd.stdout = proc.Stdio.Pipe
    cmd.stderr = proc.Stdio.Null
    cmd.group = true
    (child, stdin, stdout, stderr) := proc.Spawn(a, io, &cmd) else e {
        _ = e
        msg := a.Fmt("failed to spawn worker `{b}`", (b: cfg.worker_bin)) else { "failed to spawn worker" }
        SetDiag(diag, msg)
        fail Test262Error
    }
    CloseOptionalPipes(none, none, stderr)
    w := stdin else {
        CloseOptionalPipes(none, stdout, none)
        _ = ReapKilledWorker(io, child)
        SetDiag(diag, "worker spawn returned no stdin pipe")
        fail Test262Error
    }
    r := stdout else {
        w.Close()
        _ = ReapKilledWorker(io, child)
        SetDiag(diag, "worker spawn returned no stdout pipe")
        fail Test262Error
    }
    return (child: child, stdin: w, stdout: r)
}

RunOneWorkerSession(a: &Arena into out, io: Io, cfg: &WorkerConfig, jobs: []TestJob, start_idx: int, max_tests: int, cur_gen: int, out: mut List[JobResult], diag: mut Text): Test262Error!int {
    (child, stdin, stdout) := try SpawnWorker(a, io, cfg, diag)
    var pending := List[u8].New(a)
    var idx := start_idx
    var ran_in_proc := 0

    for idx < jobs.Len() && ran_in_proc < max_tests {
        job := jobs[idx]
        rel_dup := a.Dup(job.rel_path) else {
            stdin.Close()
            stdout.Close()
            _ = ReapKilledWorker(io, child)
            SetDiag(diag, "out of memory")
            fail Test262Error
        }
        eff_timeout := if job.is_async { cfg.async_timeout_ms } else { cfg.timeout_ms }
        req := FormatWorkerRequest(a, &job, cfg.configuration, eff_timeout) else {
            stdin.Close()
            stdout.Close()
            _ = ReapKilledWorker(io, child)
            SetDiag(diag, "out of memory formatting worker request")
            fail Test262Error
        }

        var write_ok := true
        stdin.WriteAll(io, req.AsBytes()) else e {
            _ = e
            write_ok = false
        }

        if !write_ok {
            stdin.Close()
            stdout.Close()
            st := WaitWorkerClean(io, child)
            cmsg := if s := st { FormatExitCrashMessage(a, s) } else { "worker stdin write failed" }
            out.Push(JobResult(
                id: job.id,
                rel_path: rel_dup,
                mode: job.mode,
                outcome: RunOutcome.Crash,
                message: cmsg,
                skip_reason: "",
                ms: 0,
                worker_gen: cur_gen,
            )) else {
                SetDiag(diag, "out of memory")
                fail Test262Error
            }
            return idx + 1
        }

        rd := ReadLineWithTimeout(a, io, &stdout, mut pending, eff_timeout)
        if rd.timed_out {
            stdin.Close()
            stdout.Close()
            _ = ReapKilledWorker(io, child)
            out.Push(JobResult(
                id: job.id,
                rel_path: rel_dup,
                mode: job.mode,
                outcome: RunOutcome.Timeout,
                message: "worker timed out",
                skip_reason: "",
                ms: eff_timeout,
                worker_gen: cur_gen,
            )) else {
                SetDiag(diag, "out of memory")
                fail Test262Error
            }
            return idx + 1
        }
        if rd.eof || rd.err {
            stdin.Close()
            stdout.Close()
            st := WaitWorkerClean(io, child)
            cmsg := if s := st { FormatExitCrashMessage(a, s) } else { "worker closed stdout unexpectedly" }
            out.Push(JobResult(
                id: job.id,
                rel_path: rel_dup,
                mode: job.mode,
                outcome: RunOutcome.Crash,
                message: cmsg,
                skip_reason: "",
                ms: 0,
                worker_gen: cur_gen,
            )) else {
                SetDiag(diag, "out of memory")
                fail Test262Error
            }
            return idx + 1
        }

        ev := EvaluateWorkerResponseLine(a, &job, rd.line)
        if !ev.protocol_ok {
            stdin.Close()
            stdout.Close()
            _ = ReapKilledWorker(io, child)
            out.Push(JobResult(
                id: job.id,
                rel_path: rel_dup,
                mode: job.mode,
                outcome: RunOutcome.Crash,
                message: ev.message,
                skip_reason: "",
                ms: ev.ms,
                worker_gen: cur_gen,
            )) else {
                SetDiag(diag, "out of memory")
                fail Test262Error
            }
            return idx + 1
        }

        out.Push(JobResult(
            id: job.id,
            rel_path: rel_dup,
            mode: job.mode,
            outcome: ev.outcome,
            message: ev.message,
            skip_reason: "",
            ms: ev.ms,
            worker_gen: cur_gen,
        )) else {
            stdin.Close()
            stdout.Close()
            _ = ReapKilledWorker(io, child)
            SetDiag(diag, "out of memory")
            fail Test262Error
        }
        ran_in_proc += 1
        idx += 1
    }

    stdin.Close()
    stdout.Close()
    _ = WaitWorkerClean(io, child)
    return idx
}

RunJobsOnOneSlot(a: &Arena into out, io: Io, cfg: &WorkerConfig, jobs: []TestJob, out: mut List[JobResult], gen_counter: &Mutex[int], diag: mut Text): Test262Error!void {
    max_tests := if cfg.max_worker_tests > 0 { cfg.max_worker_tests } else { 1000 }
    var idx := 0
    for idx < jobs.Len() {
        var g_guard := gen_counter.Lock(io) else {
            SetDiag(diag, "worker pool lock canceled")
            fail Test262Error
        }
        cur_gen := *g_guard.Ref() + 1
        g_guard.Store(cur_gen)
        g_guard.Unlock()

        idx = try RunOneWorkerSession(a, io, cfg, jobs, idx, max_tests, cur_gen, out, diag)
    }
}

linear struct HeapJobResult {
    id: int
    rel_path: HeapText
    mode: RunMode
    outcome: RunOutcome
    msg: HeapText
    ms: int
    worker_gen: int
}

StoreWorkerErr(io: Io, h: &Heap, err_mu: &Mutex[HeapText], msg: str) {
    var eg := err_mu.Lock(io) else { return }
    m := eg.Mut()
    if m.Len() == 0 {
        m.Push(h.Alloc(), msg) else {}
    }
    eg.Unlock()
}

RunWorkerBatchTask(h: &Heap, io: Io, cfg: WorkerConfig, batch: []TestJob, gen_counter: &Mutex[int], results_mu: &Mutex[HeapList[HeapJobResult]], err_mu: &Mutex[HeapText]) {
    var wa := Arena.New(h) else {
        StoreWorkerErr(io, h, err_mu, "out of memory creating worker arena")
        return
    }
    defer wa.Free()

    var local_out := List[JobResult].New(&wa)
    var slot_diag := Text.New(&wa)
    RunJobsOnOneSlot(&wa, io, &cfg, batch, mut local_out, gen_counter, mut slot_diag) else {
        s := slot_diag.Str()
        StoreWorkerErr(io, h, err_mu, if s.Len() > 0 { s } else { "worker slot error" })
        return
    }

    items := local_out.Items()
    for i in 0..items.Len() {
        r := items[i]
        var r_rel := HeapText.New(h.Alloc())
        r_rel.Push(h.Alloc(), r.rel_path) else {
            r_rel.Free(h.Alloc())
            StoreWorkerErr(io, h, err_mu, "out of memory copying result path")
            return
        }
        var r_msg := HeapText.New(h.Alloc())
        r_msg.Push(h.Alloc(), r.message) else {
            r_rel.Free(h.Alloc())
            r_msg.Free(h.Alloc())
            StoreWorkerErr(io, h, err_mu, "out of memory copying result message")
            return
        }
        var rg := results_mu.Lock(io) else {
            r_rel.Free(h.Alloc())
            r_msg.Free(h.Alloc())
            return
        }
        var hr := HeapJobResult(
            id: r.id,
            rel_path: r_rel,
            mode: r.mode,
            outcome: r.outcome,
            msg: r_msg,
            ms: r.ms,
            worker_gen: r.worker_gen,
        )
        rg.Mut().Push(h.Alloc(), hr) else {
            rg.Unlock()
            HeapJobResult(id: _, rel_path: f_rel, mode: _, outcome: _, msg: f_msg, ms: _, worker_gen: _) := hr
            f_rel.Free(h.Alloc())
            f_msg.Free(h.Alloc())
            StoreWorkerErr(io, h, err_mu, "out of memory storing worker result")
            return
        }
        rg.Unlock()
    }
}

/// Runs all `jobs` through the persistent JSON-lines worker pool, restarting workers on crash, timeout, or `max_worker_tests`.
export RunWorkerPool(a: &Arena, h: &Heap, io: Io, cfg: &WorkerConfig, jobs: []TestJob, diag: mut Text): Test262Error![]JobResult from a {
    var out := List[JobResult].New(a)
    if jobs.Len() == 0 {
        return out.Done()[..]
    }
    var gen_counter := Mutex[int].New(0)
    if cfg.jobs <= 1 || jobs.Len() == 1 {
        try RunJobsOnOneSlot(a, io, cfg, jobs, mut out, &gen_counter, diag)
        return out.Done()[..]
    }

    var batch_arena := Arena.New(h) else {
        SetDiag(diag, "out of memory")
        fail Test262Error
    }
    defer batch_arena.Free()

    nworkers := if cfg.jobs < jobs.Len() { cfg.jobs } else { jobs.Len() }
    var batches := List[List[TestJob]].New(&batch_arena)
    for w in 0..nworkers {
        _ = w
        b := List[TestJob].New(&batch_arena)
        batches.Push(b) else {
            SetDiag(diag, "out of memory")
            fail Test262Error
        }
    }
    bs := batches.ItemsMut()
    for i in 0..jobs.Len() {
        bs[i % nworkers].Push(jobs[i]) else {
            SetDiag(diag, "out of memory")
            fail Test262Error
        }
    }

    var results_mu := Mutex[HeapList[HeapJobResult]].New(HeapList[HeapJobResult].New(h.Alloc()))
    var err_mu := Mutex[HeapText].New(HeapText.New(h.Alloc()))
    var cfg_val := *cfg

    scope s := io.Scope() {
        for w in 0..nworkers {
            sub := bs[w].Items()
            s.go RunWorkerBatchTask(h, io, cfg_val, sub, &gen_counter, &results_mu, &err_mu)
        }
    }

    var err_txt := err_mu.Into()
    var ret_err := ""
    if err_txt.Len() > 0 {
        ret_err = a.Dup(err_txt.Str()) else { "worker pool error" }
    }
    err_txt.Free(h.Alloc())

    var hlist := results_mu.Into()
    var oom := false
    for {
        item_opt := hlist.Pop() else { break }
        HeapJobResult(
            id: rid,
            rel_path: r_rel,
            mode: rmode,
            outcome: routcome,
            msg: r_msg,
            ms: rms,
            worker_gen: rgen,
        ) := item_opt
        if !oom && ret_err.Len() == 0 {
            cloned_rel := a.Dup(r_rel.Str()) else { "" }
            cloned_msg := a.Dup(r_msg.Str()) else { "" }
            out.Push(JobResult(
                id: rid,
                rel_path: cloned_rel,
                mode: rmode,
                outcome: routcome,
                message: cloned_msg,
                skip_reason: "",
                ms: rms,
                worker_gen: rgen,
            )) else {
                oom = true
            }
        }
        r_rel.Free(h.Alloc())
        r_msg.Free(h.Alloc())
    }
    hlist.FreeEmpty(h.Alloc())

    if ret_err.Len() > 0 {
        SetDiag(diag, ret_err)
        fail Test262Error
    }
    if oom {
        SetDiag(diag, "out of memory")
        fail Test262Error
    }
    out.SortStable(a.Alloc(), fn(x: &JobResult, y: &JobResult): bool {
        return x.id < y.id
    }) else {
        SetDiag(diag, "out of memory")
        fail Test262Error
    }
    return out.Done()[..]
}
