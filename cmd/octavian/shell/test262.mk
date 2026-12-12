// Why: Implements the line-delimited JSON `--test262` worker protocol for running Test262 scripts, modules, harnesses, and async `$DONE` checks in warm clusters.
// What: `WorkerClusterResetTests`, `Request`, `Outcome`, `ParseRequest`, `EffectiveRequestProposals`, `EffectiveRequestClusterOptions`, `HarnessDir`, `ShouldResetWorkerCluster`, `WorkerSessionState`, `NewWorkerSessionState`, `CloseOptionalCluster`, `RunTest262`, `WriteResult`, and `FormatResult`.
// How: Reads one JSON request per line, runs harness includes and the test inside a fresh agent of a warm cluster (renewed every `reset_limit` tests or on option change), classifies error phases directly from `EvalError`, and writes one JSON result line.

import octavian
import std.atomic
import std.fs
import std.json
import std.time

/// Default test count after which the warm worker cluster is cleanly renewed.
export const WorkerClusterResetTests: u32 = 1000

/// One request's parsed fields.
export view struct Request {
    /// The request's id as its JSON text, echoed in the result.
    export id: str
    /// The test file's path; the harness is `harness/` beside the `test/` directory holding it.
    export path: str
    /// `strict`, `sloppy`, `module` or `raw`.
    export mode: str
    /// The harness files to run first, in order (`raw` runs none).
    export includes: List[str]
    /// Whether `print` carries the test262 async completion protocol.
    export is_async: bool
    /// Whether the spawned request agent has `[[CanBlock]]` true (`CanBlockIsFalse` => false, `CanBlockIsTrue` => true; default true).
    export can_block: bool
    /// Configuration name from the JSON request (e.g. `"flags-on"`), or empty.
    export configuration: str
    /// Validated comma-separated proposal flags from the JSON request, or empty.
    export proposals: str
}

/// A request's result: a pass, a throw classified by the engine, or a test or worker failure.
export struct Outcome {
    export pass: bool
    /// `parse`, `resolution`, `runtime`, or empty for a failure no step produced (a refused script, an unreadable file).
    export phase: str
    export error_type: str
    export message: str
    /// Whether the async print protocol signaled completion, successful or not.
    export async_done: bool
}

/// Parses a request line; none for a line that is no request.
export ParseRequest(a: &Arena, line: str): ?Request from a {
    var pa := a.Sub() else {
        return none
    }
    defer pa.Free()
    v := json.ParseDom(&pa, line) else {
        return none
    }
    idv := v.Get("id") else {
        return none
    }
    id := a.Fmt("{v}", (v: idv)) else {
        return none
    }
    pv := v.Get("path") else {
        return none
    }
    path_view := pv.Str() else {
        return none
    }
    path := a.Fmt("{p}", (p: path_view)) else {
        return none
    }
    var mode := "sloppy"
    if mv := v.Get("mode") {
        if m := mv.Str() {
            mode = if m == "strict" { "strict" } else if m == "module" { "module" } else if m == "raw" { "raw" } else { "sloppy" }
        }
    }
    var includes := List[str].New(a)
    if iv := v.Get("includes") {
        match iv {
            .Array(items) {
                for it in &items.Items() {
                    name := it.Str() else {
                        return none
                    }
                    kept := a.Fmt("{n}", (n: name)) else {
                        return none
                    }
                    includes.Push(kept) else {
                        return none
                    }
                }
            }
            _ {
                return none
            }
        }
    }
    var is_async := false
    if av := v.Get("async") {
        is_async = match av {
            .Bool(b) { *b }
            _ { return none }
        }
    }
    var has_can_block_field := false
    var can_block_field := true
    if cbv := v.Get("canBlock") {
        match cbv {
            .Null {}
            .Bool(b) {
                has_can_block_field = true
                can_block_field = *b
            }
            _ { return none }
        }
    }
    var flag_can_block_false := false
    var flag_can_block_true := false
    if fv := v.Get("flags") {
        match fv {
            .Null {}
            .Array(items) {
                for it in &items.Items() {
                    fl := it.Str() else {
                        return none
                    }
                    if fl == "CanBlockIsFalse" {
                        flag_can_block_false = true
                    } else if fl == "CanBlockIsTrue" {
                        flag_can_block_true = true
                    }
                }
            }
            _ { return none }
        }
    }
    if flag_can_block_false && flag_can_block_true {
        return none
    }
    var can_block := if has_can_block_field { can_block_field } else { true }
    if flag_can_block_false {
        if has_can_block_field && can_block_field {
            return none
        }
        can_block = false
    } else if flag_can_block_true {
        if has_can_block_field && !can_block_field {
            return none
        }
        can_block = true
    }
    var configuration := ""
    if cv := v.Get("configuration") {
        match cv {
            .Null {}
            _ {
                cfg_view := cv.Str() else {
                    return none
                }
                configuration = a.Fmt("{c}", (c: cfg_view)) else {
                    return none
                }
            }
        }
    }
    var proposals := ""
    if pv2 := v.Get("proposals") {
        proposals = ParseRequestProposals(a, pv2) else {
            return none
        }
    }
    return some(Request(id: id, path: path, mode: mode, includes: includes, is_async: is_async, can_block: can_block, configuration: configuration, proposals: proposals))
}

// Parses optional JSON `"proposals"` (null, comma-separated string, or string array) and validates every name
// against `FlagProposalNames` (`L8-30`).
ParseRequestProposals(a: &Arena, v: &json.DomValue): ?str from a {
    return match v {
        .Null { some("") }
        _ {
            if s := v.Str() {
                if s.Len() > 0 && !ValidProposals(s) {
                    return none
                }
                return some(a.Fmt("{p}", (p: s)) else {
                    return none
                })
            }
            match v {
                .Array(items) {
                    var res := ""
                    for it in &items.Items() {
                        item_name := it.Str() else {
                            return none
                        }
                        if !InStrTable(item_name, FlagProposalNames[..]) {
                            return none
                        }
                        res = if res.Len() == 0 {
                            a.Fmt("{n}", (n: item_name)) else {
                                return none
                            }
                        } else {
                            a.Fmt("{p},{n}", (p: res, n: item_name)) else {
                                return none
                            }
                        }
                    }
                    return some(res)
                }
                _ { none }
            }
        }
    }
}

/// Returns effective comma-separated proposals for a `--test262` request (`req.proposals`, else `AllFlagProposals`
/// when `req.configuration == "flags-on"`, else `run.proposals`).
export EffectiveRequestProposals(run: &RunArgs, req: &Request): str from run, req {
    if req.proposals.Len() > 0 {
        return req.proposals
    }
    if req.configuration == "flags-on" {
        return AllFlagProposals
    }
    return run.proposals
}

/// Returns effective `ClusterOptions` for a `--test262` request (`L8-30`, `O16`).
export EffectiveRequestClusterOptions(base: octavian.ClusterOptions, run: &RunArgs, req: &Request): octavian.ClusterOptions from base {
    var opts := base
    if req.configuration == "lockdown" {
        opts.lockdown = true
    } else if req.configuration.Len() > 0 && run.tiers.Len() == 0 {
        opts.tier_mode = EffectiveTierMode(req.configuration, "")
    }
    opts.proposals = octavian.ParseClusterProposals(EffectiveRequestProposals(run, req))
    opts.experimental_structs = run.experimental_structs
    opts.mutex_policy = run.mutex_policy
    opts.spectre_index_mask = run.spectre_index_mask
    return opts
}

/// Returns true iff `b[pos..]` starts with ASCII `word` immediately followed by a path separator (`/` or `\`).
HasPathComponentAt(b: []u8, pos: int, word: str): bool {
    wb := word.AsBytes()
    if pos + wb.Len() >= b.Len() {
        return false
    }
    for j in 0..wb.Len() {
        if b[pos + j] != wb[j] {
            return false
        }
    }
    return IsSep(b[pos + wb.Len()])
}

/// Returns true iff `b[pos..]` begins with one of Test262's top-level suite subdirectories so interior `/test/`
/// directories such as `built-ins/RegExp/prototype/test/*` are never confused with the Test262 `test/` root.
HasSuiteSubdirAt(b: []u8, pos: int): bool {
    return HasPathComponentAt(b, pos, "built-ins") ||
        HasPathComponentAt(b, pos, "language") ||
        HasPathComponentAt(b, pos, "annexB") ||
        HasPathComponentAt(b, pos, "intl402") ||
        HasPathComponentAt(b, pos, "staging")
}

/// The harness directory of test `path`: the `harness/` sibling of the Test262 `test/` root (either separator).
/// Prefers the last `test/` component immediately followed by a standard Test262 top-level suite directory
/// (`built-ins/`, `language/`, `annexB/`, `intl402/`, `staging/`), falling back to the first `test/` component
/// for synthetic test paths so interior `/test/` directories (e.g. `built-ins/RegExp/prototype/test/*`) resolve cleanly.
export HarnessDir(a: &Arena, path: str): OutOfMemory!str from a {
    b := path.AsBytes()
    var first_cut := -1
    var suite_cut := -1
    var i := 0
    for i + 5 <= b.Len() {
        if b[i] == 116 && b[i + 1] == 101 && b[i + 2] == 115 && b[i + 3] == 116 && IsSep(b[i + 4]) && (i == 0 || IsSep(b[i - 1])) {
            if first_cut < 0 {
                first_cut = i
            }
            if HasSuiteSubdirAt(b, i + 5) {
                suite_cut = i
            }
        }
        i += 1
    }
    cut := if suite_cut >= 0 { suite_cut } else { first_cut }
    if cut < 0 {
        return "harness/"
    }
    // `cut` is the offset of an ASCII byte after a separator (or 0), a character boundary.
    return try a.Fmt("{root}harness/", (root: path[0..cut]))
}

// `/` or `\`.
IsSep(b: u8): bool {
    return b == 47 || b == 92
}

/// Returns true when the warm worker cluster has reached its per-cluster test threshold.
export ShouldResetWorkerCluster(cluster_tests: u32, reset_limit: u32): bool {
    return reset_limit > 0 && cluster_tests >= reset_limit
}

/// Mutable state for a warm `--test262` worker session.
export struct WorkerSessionState {
    export has_cluster: bool
    export opts: octavian.ClusterOptions
    export tests_in_cluster: u32
    export reset_limit: u32
    export resets: u32
    export last_cluster_id: u32
    export last_can_block: bool
}

/// Creates a fresh `WorkerSessionState` with `reset_limit` tests per warm cluster.
export NewWorkerSessionState(base: octavian.ClusterOptions, reset_limit: u32): WorkerSessionState {
    return WorkerSessionState(
        has_cluster: false,
        opts: base,
        tests_in_cluster: 0,
        reset_limit: reset_limit,
        resets: 0,
        last_cluster_id: 0,
        last_can_block: true,
    )
}

SameClusterOptions(a: &octavian.ClusterOptions, b: &octavian.ClusterOptions): bool {
    return a.lockdown == b.lockdown &&
        a.tier_mode == b.tier_mode &&
        a.proposals == b.proposals &&
        a.experimental_structs == b.experimental_structs &&
        a.mutex_policy == b.mutex_policy &&
        a.shared_memory == b.shared_memory &&
        a.backstop == b.backstop &&
        a.agents_module == b.agents_module &&
        a.spectre_index_mask == b.spectre_index_mask &&
        a.jsx.mode == b.jsx.mode &&
        a.jsx.factory == b.jsx.factory &&
        a.jsx.fragment_factory == b.jsx.fragment_factory &&
        a.jsx.import_source == b.jsx.import_source
}

/// Closes `cl_opt` if present.
export CloseOptionalCluster(cl_opt: ?octavian.Cluster, e: mut octavian.Engine) {
    if cl := cl_opt {
        cl.Close(mut *e)
    }
}

// Reused across requests without borrowing the interactive shell.
view struct WorkerJob {
    sys: &System
    run: &RunArgs
    cluster: octavian.ClusterOptions
    status: atomic.Atomic[u32]
}

/// Runs the test262 worker until standard input ends and returns status 0, or 2 when the engine cannot start
/// or a line is no request.
export RunTest262(sys: &System, run: &RunArgs, cluster: octavian.ClusterOptions, opts: octavian.Options): ExitStatus {
    job := WorkerJob(sys: sys, run: run, cluster: cluster, status: atomic.Atomic[u32].New(0))
    octavian.RunWithHeap[&WorkerJob](sys.arena, sys.heap, sys.io, opts, &job, Test262Body) else {
        return ExitStatus.Usage
    }
    // relaxed; octavian.RunWithHeap joined the body
    return StatusOf(job.status.Load(atomic.Relaxed))
}

// octavian.RunWithHeap's body for the worker: a warm cluster across requests, each request in a fresh spawned agent.
Test262Body(e: mut octavian.Engine, sc: &Scope, job: &WorkerJob into sc) {
    _ = sc
    RunTest262Loop(mut *e, job.sys, job)
}

SavePendingLine(alloc: &Alloc, dst: mut HeapList[u8], line: str): bool {
    dst.Clear()
    for ch in line.AsBytes() {
        dst.Push(alloc, ch) else {
            dst.Clear()
            return false
        }
    }
    return true
}

// Runs one warm-cluster generation inside its own sub-arena `cl_a`, closing the cluster and freeing `cl_a` before
// returning `true` when the next request triggers cluster renewal (reset limit or cluster-option change), or `false`
// on EOF / malformed input.
RunWarmClusterGeneration(
    e: mut octavian.Engine,
    sys: &System,
    job: &WorkerJob,
    input: mut Reader,
    ws: mut WorkerSessionState,
    pending: mut HeapList[u8],
    has_pending: mut bool,
): bool {
    var cl_a := sys.arena.Sub() else {
        return false
    }
    defer cl_a.Free()
    var warm_cl: ?octavian.Cluster = none
    for {
        var a := Arena.New(sys.heap) else {
            CloseOptionalCluster(warm_cl, mut *e)
            return false
        }
        var text: str = ""
        if *has_pending {
            *has_pending = false
            raw_s := str.From(pending.Items()) else {
                pending.Clear()
                a.Free()
                CloseOptionalCluster(warm_cl, mut *e)
                return false
            }
            text = a.Dup(raw_s) else {
                pending.Clear()
                a.Free()
                CloseOptionalCluster(warm_cl, mut *e)
                return false
            }
            pending.Clear()
        } else {
            line := input.Line(&a) else {
                a.Free()
                CloseOptionalCluster(warm_cl, mut *e)
                return false
            }
            t := line else {
                a.Free()
                CloseOptionalCluster(warm_cl, mut *e)
                return false
            }
            text = t
        }
        // A line that is not a request gets no result, so the worker ends and the runner sees it end.
        req := ParseRequest(&a, text) else {
            sys.PrintErr("octavian: --test262: malformed request\n") else {}
            // relaxed; read after octavian.RunWithHeap returns
            job.status.Store(StatusIndex(ExitStatus.Usage), atomic.Relaxed)
            a.Free()
            CloseOptionalCluster(warm_cl, mut *e)
            return false
        }
        req_cluster := EffectiveRequestClusterOptions(job.cluster, job.run, &req)
        need_renew := ws.has_cluster && (ShouldResetWorkerCluster(ws.tests_in_cluster, ws.reset_limit) || !SameClusterOptions(&ws.opts, &req_cluster))
        if need_renew {
            if !SavePendingLine(sys.heap.Alloc(), mut *pending, text) {
                a.Free()
                CloseOptionalCluster(warm_cl, mut *e)
                return false
            }
            *has_pending = true
            ws.resets += 1
            ws.has_cluster = false
            ws.tests_in_cluster = 0
            a.Free()
            CloseOptionalCluster(warm_cl, mut *e)
            return true
        }
        start := time.Now(sys.io)
        var o := Failed("", "", "")
        warm_cl = ExecuteTest262RequestIn(mut *e, &cl_a, &a, job, &req, warm_cl, mut *ws, mut o)
        Finish(sys, &a, &req, start, &o)
        a.Free()
    }
}

RunTest262Loop(e: mut octavian.Engine, sys: &System, job: &WorkerJob) {
    var input := sys.Stdin()
    var ws := NewWorkerSessionState(job.cluster, WorkerClusterResetTests)
    alloc := sys.heap.Alloc()
    var pending := HeapList[u8].New(alloc)
    defer pending.Free(alloc)
    var has_pending := false
    for RunWarmClusterGeneration(mut *e, sys, job, mut input, mut ws, mut pending, mut has_pending) {}
}

// Executes one test262 request in a fresh spawned agent of the warm worker cluster.
ExecuteTest262Request(
    e: mut octavian.Engine,
    a: &Arena into out,
    job: &WorkerJob,
    req: &Request,
    warm_cl: ?octavian.Cluster,
    ws: mut WorkerSessionState,
    out: mut Outcome,
): ?octavian.Cluster from job, warm_cl *job into ws {
    return ExecuteTest262RequestIn(mut *e, job.sys.arena, a, job, req, warm_cl, mut *ws, mut *out)
}

// Executes one test262 request allocating any newly created warm cluster inside `cl_a`.
ExecuteTest262RequestIn(
    e: mut octavian.Engine,
    cl_a: &Arena,
    a: &Arena into out,
    job: &WorkerJob,
    req: &Request,
    warm_cl: ?octavian.Cluster,
    ws: mut WorkerSessionState,
    out: mut Outcome,
): ?octavian.Cluster from cl_a, warm_cl *job into ws {
    body := fs.ReadText(a, job.sys.io, req.path) else {
        *out = Failed("", "Unsupported", "cannot read the test file")
        return warm_cl
    }
    test_src := if req.mode == "strict" { a.Fmt("\"use strict\";\n{b}", (b: body)) else { body } } else { body }

    var inc_list := List[octavian.SpawnEvalInclude].New(a)
    if req.mode != "raw" {
        dir := HarnessDir(a, req.path) else {
            *out = Failed("", "InternalError", "out of memory")
            return warm_cl
        }
        for name in req.includes.Items() {
            inc_name := a.Dup(name) else {
                *out = Failed("", "InternalError", "out of memory")
                return warm_cl
            }
            path := a.Fmt("{d}{n}", (d: dir, n: name)) else {
                *out = Failed("", "InternalError", "out of memory")
                return warm_cl
            }
            inc_src := fs.ReadText(a, job.sys.io, path) else {
                *out = Failed("", "Unsupported", "cannot read a harness file")
                return warm_cl
            }
            inc_list.Push(octavian.SpawnEvalInclude(name: inc_name, source: inc_src)) else {
                *out = Failed("", "InternalError", "out of memory")
                return warm_cl
            }
        }
    }

    req_cluster := EffectiveRequestClusterOptions(job.cluster, job.run, req)
    need_new := !ws.has_cluster || ShouldResetWorkerCluster(ws.tests_in_cluster, ws.reset_limit) || !SameClusterOptions(&ws.opts, &req_cluster)
    var cur_cl := warm_cl
    if need_new {
        if ws.has_cluster {
            ws.resets += 1
        }
        CloseOptionalCluster(cur_cl, mut *e)
        new_cl := e.NewCluster(cl_a, req_cluster) else {
            ws.has_cluster = false
            ws.tests_in_cluster = 0
            *out = Failed("", "InternalError", "cannot create a cluster")
            return none
        }
        ws.has_cluster = true
        ws.opts = req_cluster
        ws.tests_in_cluster = 0
        cur_cl = some(new_cl)
    }

    var spawn_opts := octavian.AgentSpawnOptions.Default()
    spawn_opts.can_block = req.can_block
    spawn_opts.seed = job.run.seed
    if job.run.nursery_blocks > 0 {
        spawn_opts.nursery_blocks = Cast[int](job.run.nursery_blocks)
    }
    eff_dl := EffectiveTimeoutMs(job.run)
    if eff_dl > 0 {
        spawn_opts.hard_deadline_ns = u64(eff_dl) *% 1_000_000
    }

    eval_req := octavian.SpawnEvalRequest(
        source_name: req.path,
        source: test_src,
        includes: inc_list.Items(),
        is_async: req.is_async,
        is_module: req.mode == "module",
        capture_output: false,
    )

    var cl := cur_cl else {
        *out = Failed("", "InternalError", "cannot create a cluster")
        return none
    }
    ws.last_cluster_id = cl.Id()
    ws.tests_in_cluster += 1
    ev_out := cl.SpawnTest262(&*e, a, spawn_opts, eval_req) else {
        *out = Failed("", "InternalError", "cannot run request agent")
        return some(cl)
    }
    ws.last_can_block = ev_out.can_block
    *out = if ev_out.pass {
        Outcome(pass: true, phase: "", error_type: "", message: "", async_done: ev_out.async_done)
    } else if ev_out.harness_failed {
        Failed("", ev_out.error_type, ev_out.message)
    } else {
        Outcome(pass: false, phase: ev_out.phase, error_type: ev_out.error_type, message: ev_out.message, async_done: ev_out.async_done)
    }
    return some(cl)
}

// Writes the result line of `o`, timed from `start`.
Finish(sys: &System, a: &Arena, req: &Request, start: time.Instant, o: &Outcome) {
    ms := time.Now(sys.io).Since(start).Nanos() / 1_000_000
    WriteResult(sys, a, req, o, ms)
}

Failed(phase: str, error_type: str, message: str): Outcome from phase, error_type, message {
    return Outcome(pass: false, phase: phase, error_type: error_type, message: message, async_done: false)
}

/// Writes one result line: JSON, `null` for an absent phase, type or message.
export WriteResult(sys: &System, a: &Arena, req: &Request, o: &Outcome, ms: i64) {
    line := FormatResult(a, req, o, ms) else {
        return
    }
    sys.Print("{l}\n", (l: line)) else {}
}

/// The result line of `o` for `req`, without its newline.
export FormatResult(a: &Arena, req: &Request, o: &Outcome, ms: i64): OutOfMemory!str from a {
    return try a.Fmt(
        "{{\"id\":{id},\"status\":\"{st}\",\"phase\":{ph},\"error_type\":{et},\"message\":{msg},\"async_done\":{done},\"ms\":{ms}}}",
        (
            id: req.id,
            st: if o.pass { "pass" } else { "fail" },
            ph: try JsonOrNull(a, o.phase),
            et: try JsonOrNull(a, o.error_type),
            msg: try JsonOrNull(a, o.message),
            done: if o.async_done { "true" } else { "false" },
            ms: ms,
        ),
    )
}

// `s` as a JSON string, or `null` when it is empty.
JsonOrNull(a: &Arena, s: str): OutOfMemory!str from a {
    if s.Len() == 0 {
        return "null"
    }
    var out := List[u8].New(a)
    try out.Push(34)
    for b in s.AsBytes() {
        if b == 34 || b == 92 {
            try out.Push(92)
            try out.Push(b)
        } else if b < 32 {
            try PushHexEscape(mut out, b)
        } else {
            try out.Push(b)
        }
    }
    try out.Push(34)
    var buf := try a.Slice[u8](out.Len())
    for i in 0..out.Len() {
        buf[i] = out.Items()[i]
    }
    return str.From(buf[..]) else { "null" }
}

// `\u00XX` for control byte `b`.
PushHexEscape(out: mut List[u8], b: u8): OutOfMemory!void {
    hex := "0123456789abcdef".AsBytes()
    for c in "\\u00".AsBytes() {
        try out.Push(c)
    }
    try out.Push(hex[Cast[int](b >> 4)])
    try out.Push(hex[Cast[int](b & 15)])
}
