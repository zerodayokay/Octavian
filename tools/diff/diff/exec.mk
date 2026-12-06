// Why: Spawns a single engine configuration on a program file under a time budget and captures its exit status and file-backed stdout/stderr.
// What: `EngineEnv`, `RunFiles`, `Ended`, `ExecError`, and `Exec`.
// How: Redirects stdout and stderr to files so large child output cannot block on pipes, enforces UTC and `en_US.UTF-8` environment variables, and kills/reaps timed-out children.

import std.fs
import std.proc
import std.time

/// The environment every engine runs with: the UTC time zone and
/// the `en-US` locale, applied over this process's own.
export const EngineEnv: [3]str = ["TZ=UTC", "LANG=en_US.UTF-8", "LC_ALL=en_US.UTF-8"]

/// The files of one run: the program, and where its two streams go.
export plain view struct RunFiles {
    /// The program file passed as the last argument.
    export program: str
    /// Where the child's standard output is written.
    export stdout: str
    /// Where the child's standard error is written.
    export stderr: str
}

/// How a child ended, before its streams are read.
export enum Ended {
    /// It exited with this code.
    Code(code: int)
    /// The budget passed and the runner killed it.
    Killed
    /// It could not be started, or could not be waited for; `why` says which.
    Failed(why: str)
}

/// The errors of Exec: the runner's own files, never the engine's run.
export type ExecError = fs.Error | OutOfMemory

/// Exec runs `cfg` on files.program within `budget` and reads what it
/// wrote, unless it was killed at the budget. An engine that cannot be
/// started, crashes or passes the budget is an Observation, never an
/// error; ExecError is the runner's own files failing. O(output);
/// allocates the argument list and both streams in a.
export Exec(a: &Arena, io: Io, cfg: &Config, files: &RunFiles, budget: time.Duration): ExecError!Observation from a {
    // The copies keep Exec's signature free of `*cfg into a` (E0604),
    // which every caller up to the worker would have to repeat: a few
    // short strings per process start.
    var argv := List[str].New(a)
    for s in cfg.argv {
        try argv.Push(try a.Dup(s))
    }
    try argv.Push(try a.Dup(files.program))
    out := try fs.Create(io, files.stdout)
    err := fs.Create(io, files.stderr) else e {
        out.Abandon()
        fail e
    }
    ended := Launch(a, io, argv.Items(), &out, &err, budget)
    out.Abandon()
    err.Abandon()
    // A run killed at the budget gives no result, so its streams,
    // which a printing loop fills for the whole budget, are not read.
    match ended {
        .Killed { return try Observe(a, cfg.kind, ended, b"", b"") }
        _ {}
    }
    stdout := try fs.ReadBytes(a, io, files.stdout)
    stderr := try fs.ReadBytes(a, io, files.stderr)
    return try Observe(a, cfg.kind, ended, stdout, stderr)
}

// Launch starts the child with its streams on out and err and waits for
// it within budget.
Launch(a: &Arena, io: Io, argv: []str, out: &fs.File, err: &fs.File, budget: time.Duration): Ended from a {
    var c := proc.DefaultCommand
    c.args = argv
    c.stdin = proc.Stdio.Null
    c.stdout = proc.Stdio.File(f: out)
    c.stderr = proc.Stdio.File(f: err)
    env := EngineEnv
    c.env = proc.Env.Extend(vars: env[..])
    (child, stdin, stdout, stderr) := proc.Spawn(a, io, &c) else e {
        return Ended.Failed(why: a.Fmt("cannot start {p}: {e}", (p: argv[0], e)) else { "cannot start" })
    }
    // None of the three streams is a pipe, so Spawn returned no end; the
    // matches only consume the optionals.
    if w := stdin {
        w.Close()
    }
    if r := stdout {
        r.Close()
    }
    if r := stderr {
        r.Close()
    }
    return WaitWithin(io, child, budget)
}

// WaitWithin waits for child for at most budget, then kills it.
WaitWithin(io: Io, child: proc.Child, budget: time.Duration): Ended {
    scope s := io.Scope() {
        s.CancelAfter(budget)
        st := child.Wait(io) else {
            // On any failure the child is still ours: the deadline, or a
            // wait the OS refused. Either way it is killed and reaped.
            expired := s.Expired()
            child.Kill() else {}
            _ = child.Wait(io.NoCancel()) else {
                child.Detach()
                return Ended.Failed(why: "cannot reap the killed engine")
            }
            return if expired { Ended.Killed } else { Ended.Failed(why: "cannot wait for the engine") }
        }
        code := st.code else {
            return Ended.Failed(why: "ended by a signal")
        }
        return Ended.Code(code: code)
    }
}
