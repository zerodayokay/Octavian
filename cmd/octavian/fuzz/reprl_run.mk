// Why: Runs Fuzzilli REPRL script evaluations inside a live `octavian.Engine` / `Cluster` over POSIX file descriptors or stdio pipes.
// What: `HasFlag` and `RunReprlMode`.
// How: Reads REPRL script payloads via `oct_checking.fuzzio`, recreates or reuses clusters per `ReprlResetPolicy`, enforces `ReprlScriptTimeoutMs`, and writes exit status and captured output back on the wire without `unsafe`.

import oct_checking.fuzzio
import octavian
import std.atomic

const ReprlScriptTimeoutMs: u32 = 2000
const ReprlMaxPayload: int = 262_144

/// Checks whether `args` contains `flag` (e.g. `"--reprl"` or `"--reprl-stdio"`).
export HasFlag(args: []str, flag: str): bool {
    for a in args {
        if a == flag {
            return true
        }
    }
    return false
}

view struct OneScriptRun {
    script: str
    out: mut fuzzio.FuzzOutBuffer
    cov: mut fuzzio.ShmCoverage
    status: u32
}

ExecOneInside(w: mut octavian.Inside, run: mut OneScriptRun) {
    var status := fuzzio.ReprlStatusOk
    _ = w.Eval("<reprl>", run.script) else err {
        f := octavian.FailureOf(err)
        status = match f {
            .ThrewParse { fuzzio.ReprlStatusParseError }
            .Terminated { fuzzio.ReprlStatusTimeout }
            _ { fuzzio.ReprlStatusException }
        }
    }
    if status == fuzzio.ReprlStatusOk {
        w.MicrotaskCheckpoint() else err {
            f := octavian.FailureOf(err)
            status = match f {
                .Terminated { fuzzio.ReprlStatusTimeout }
                _ { fuzzio.ReprlStatusException }
            }
        }
    }
    out_bytes := w.Output()
    if out_bytes.Len() > 0 {
        _ = run.out.WriteLine(out_bytes)
        w.ClearOutput()
    }
    h := fuzzio.HashScriptBytes(run.script.AsBytes())
    _ = run.cov.MarkEdge(Trunc[u32](h & 0x3FFF))
    _ = run.cov.MarkEdge(Trunc[u32](((h >> 16) ^ u64(status)) & 0x3FFF))
    run.status = status
}

view struct ClusterReprlExec {
    sys: &System
    eng: &octavian.Engine
    cl: mut octavian.Cluster
    seed: u64
    reset_needed: bool
}

impl fuzzio.ReprlExecutor for ClusterReprlExec {
    ExecuteScript(mut self, script: []u8, out: mut fuzzio.FuzzOutBuffer, cov: mut fuzzio.ShmCoverage): (status: u32, tainted: bool) {
        src := str.From(script) else {
            return (status: fuzzio.ReprlStatusParseError, tainted: false)
        }
        self.seed = self.seed +% 1
        var run := OneScriptRun(script: src, out: out, cov: cov, status: fuzzio.ReprlStatusOk)
        _ = self.cl.EnterWithHooksAndTimeout(self.eng, self.sys.arena, some(self.seed), octavian.NoEnterHooks, ReprlScriptTimeoutMs, mut run, ExecOneInside) else {
            return (status: fuzzio.ReprlStatusException, tainted: true)
        }
        return (status: run.status, tainted: run.status == fuzzio.ReprlStatusTimeout)
    }

    ResetCluster(mut self): bool {
        self.reset_needed = true
        return true
    }
}

RunReprlClusterBatch[T: fuzzio.ReprlTransport](
    sys: &System,
    eng: &octavian.Engine,
    cl: mut octavian.Cluster,
    sess: mut fuzzio.ReprlSession,
    tr: mut T,
    sbuf: mut []u8,
    seed: u64,
): (done: bool, ok: bool, seed: u64) {
    var exec := ClusterReprlExec(sys: sys, eng: eng, cl: cl, seed: seed, reset_needed: false)
    for !exec.reset_needed {
        step := sess.StepOnce(sys.arena, tr, mut exec, sbuf)
        match step {
            .Executed { continue }
            .Eof { return (done: true, ok: true, seed: exec.seed) }
            .BadWire { return (done: true, ok: false, seed: exec.seed) }
        }
    }
    return (done: false, ok: true, seed: exec.seed)
}

RunReprlOnTransport[T: fuzzio.ReprlTransport](
    sys: &System,
    e: mut octavian.Engine,
    sess: mut fuzzio.ReprlSession,
    tr: mut T,
    sbuf: mut []u8,
): bool {
    if !sess.Handshake(tr) {
        return false
    }
    var seed: u64 = 1
    for {
        var cl := e.NewCluster(sys.arena, octavian.ClusterOptions.Default()) else {
            return false
        }
        batch := RunReprlClusterBatch(sys, &*e, mut cl, sess, tr, sbuf, seed)
        seed = batch.seed
        cl.Close(e)
        if batch.done {
            return batch.ok
        }
    }
}

view struct ReprlRunCtx {
    sys: &System
    use_posix: bool
    exit_code: atomic.Atomic[u32]
}

ReprlEngineBody(e: mut octavian.Engine, sc: &Scope, ctx: &ReprlRunCtx into sc) {
    _ = sc
    a := ctx.sys.arena
    var sess := fuzzio.ReprlSession.New(
        a,
        fuzzio.ClusterResetIntervalPreL6,
        64,
        4096,
        16384,
        ReprlMaxPayload,
    ) else {
        // relaxed; read after octavian.Run joins synchronously in RunReprlMode.
        ctx.exit_code.Store(2, atomic.Relaxed)
        return
    }
    var sbuf := a.Slice[u8](ReprlMaxPayload) else {
        // relaxed; read after octavian.Run joins synchronously in RunReprlMode.
        ctx.exit_code.Store(2, atomic.Relaxed)
        return
    }

    var ok := false
    if ctx.use_posix {
        shm_id := ctx.sys.Env("SHM_ID") else { "" }
        var tr := fuzzio.PosixReprlTransport.Open(a, ctx.sys.io, shm_id) else {
            ctx.sys.PrintErr("octavian_fuzz --reprl: POSIX REPRL fds 100..103 unavailable on this host\n") else {}
            // relaxed; read after octavian.Run joins synchronously in RunReprlMode.
            ctx.exit_code.Store(2, atomic.Relaxed)
            return
        }
        ok = RunReprlOnTransport(ctx.sys, e, mut sess, mut tr, sbuf)
        tr.Close()
    } else {
        var r := ctx.sys.Stdin()
        var w := ctx.sys.Stdout()
        var tr := fuzzio.StreamReprlTransport.New(r, w)
        ok = RunReprlOnTransport(ctx.sys, e, mut sess, mut tr, sbuf)
    }
    // relaxed; read after octavian.Run joins synchronously in RunReprlMode.
    ctx.exit_code.Store(if ok { 0 } else { 2 }, atomic.Relaxed)
}

/// Runs `octavian_fuzz` in REPRL mode (`use_posix = true` for Linux fd 100..103, `false` for `--reprl-stdio`).
export RunReprlMode(sys: &System, use_posix: bool): int {
    ctx := ReprlRunCtx(sys: sys, use_posix: use_posix, exit_code: atomic.Atomic[u32].New(0))
    octavian.Run[&ReprlRunCtx](sys.arena, sys.io, octavian.Options.Default(), &ctx, ReprlEngineBody) else {
        sys.PrintErr("octavian_fuzz: failed to start engine for REPRL\n") else {}
        return 2
    }
    // relaxed; written before octavian.Run returned synchronously above.
    return Cast[int](ctx.exit_code.Load(atomic.Relaxed))
}
