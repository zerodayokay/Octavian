// Why: Builds, verifies, and benchmarks Octavian binary `"OCTI"` cold-start heap snapshots.
// What: `BenchSnippet`, `BuildCtx`, `EvalCheckCtx`, `BenchStats`, `BenchCtx`, and `Main`.
// How: Provides `build`, `verify`, and `bench` subcommands that capture boot snapshots, validate snapshot headers/fingerprints, and compare fresh vs snapshot startup latencies.

import octavian
import std.fs
import std.proc
import std.simd
import std.time

const BenchSnippet: str = """
var o = Object.assign({ a: 1 }, { b: 2 });
var s = [1, 2, 3].map(function (x) { return x * 2; }).reduce(function (a, b) { return a + b; }, 0);
print(Object.keys(o).length + s);
"""

struct BuildCtx {
    a: &Arena
    io: Io
    out_path: str
    ok: bool
    bytes_len: int
    atoms: u32
    symbols: u32
    shapes: u32
    cells: u32
    relocs: u32
    globals: u32
    fingerprint: u64
    capture_us: i64
    err_msg: str
}

RunBuildSuite(e: mut octavian.Engine, sc: &Scope, ctx: mut BuildCtx) {
    _ = sc
    opts := octavian.ClusterOptions.Default()
    t0 := time.Now(ctx.io)
    snap := octavian.CaptureBootSnapshot(mut *e, ctx.a, opts) else {
        ctx.err_msg = "CaptureBootSnapshot failed"
        return
    }
    ctx.capture_us = time.Now(ctx.io).Since(t0).Nanos() / 1000
    info := octavian.VerifyBootSnapshot(snap, opts) else {
        ctx.err_msg = "VerifyBootSnapshot failed on freshly captured snapshot"
        return
    }
    if ctx.out_path.Len() > 0 {
        fs.WriteAll(ctx.io, ctx.out_path, snap) else {
            ctx.err_msg = "failed writing snapshot file"
            return
        }
    }
    ctx.bytes_len = snap.Len()
    ctx.atoms = info.atom_count
    ctx.symbols = info.symbol_count
    ctx.shapes = info.shape_count
    ctx.cells = info.cell_count
    ctx.relocs = info.reloc_count
    ctx.globals = info.global_count
    ctx.fingerprint = info.abi_fingerprint
    ctx.ok = true
}

struct EvalCheckCtx {
    ok: bool
}

RunBenchEvalBody(w: mut octavian.Inside, ctx: mut EvalCheckCtx) {
    _ = w.Eval("mkimage-bench.js", BenchSnippet) else {
        ctx.ok = false
        return
    }
    out := w.Output()
    ctx.ok = out.Len() == 3 && simd.Equal(out, b"14\n")
}

struct BenchStats {
    min_us: i64
    median_us: i64
    mean_us: i64
}

SortI64(xs: mut []i64) {
    n := xs.Len()
    for i in 1..n {
        v := xs[i]
        var j := i - 1
        for j >= 0 && xs[j] > v {
            xs[j + 1] = xs[j]
            j -= 1
        }
        xs[j + 1] = v
    }
}

ComputeStats(samples: mut []i64): BenchStats {
    if samples.Len() == 0 {
        return BenchStats(min_us: 0, median_us: 0, mean_us: 0)
    }
    SortI64(samples)
    var sum: i64 = 0
    for i in 0..samples.Len() {
        sum += samples[i]
    }
    mid := samples.Len() / 2
    return BenchStats(
        min_us: samples[0],
        median_us: samples[mid],
        mean_us: sum / Cast[i64](samples.Len()),
    )
}

struct BenchCtx {
    a: &Arena
    io: Io
    snap_bytes: []u8
    iters: int
    ok: bool
    fresh: BenchStats
    raw_snap: BenchStats
    prep_snap: BenchStats
    err_msg: str
}

RunBenchSuite(e: mut octavian.Engine, sc: &Scope, ctx: mut BenchCtx) {
    _ = sc
    opts := octavian.ClusterOptions.Default()
    prep := octavian.PrepareBootSnapshot(ctx.a, ctx.snap_bytes, opts) else {
        ctx.err_msg = "PrepareBootSnapshot failed"
        return
    }
    var cl := e.NewCluster(ctx.a, opts) else {
        ctx.err_msg = "NewCluster failed"
        return
    }
    defer cl.Close(mut *e)

    fresh_us := ctx.a.Slice[i64](ctx.iters) else {
        ctx.err_msg = "OOM"
        return
    }
    raw_us := ctx.a.Slice[i64](ctx.iters) else {
        ctx.err_msg = "OOM"
        return
    }
    prep_us := ctx.a.Slice[i64](ctx.iters) else {
        ctx.err_msg = "OOM"
        return
    }

    // One warmup iteration per path to settle VM pages.
    var warm := EvalCheckCtx(ok: false)
    _ = cl.Enter(&*e, ctx.a, some(1), mut warm, RunBenchEvalBody) else {
        ctx.err_msg = "warmup Enter failed"
        return
    }
    if !warm.ok {
        ctx.err_msg = "warmup Enter parity mismatch"
        return
    }
    warm.ok = false
    _ = cl.EnterFromSnapshot(&*e, ctx.a, ctx.snap_bytes, some(2), mut warm, RunBenchEvalBody) else {
        ctx.err_msg = "warmup EnterFromSnapshot failed"
        return
    }
    if !warm.ok {
        ctx.err_msg = "warmup EnterFromSnapshot parity mismatch"
        return
    }

    for i in 0..ctx.iters {
        var sub := ctx.a.Sub() else {
            ctx.err_msg = "OOM"
            return
        }
        var c1 := EvalCheckCtx(ok: false)
        t0 := time.Now(ctx.io)
        _ = cl.Enter(&*e, &sub, some(Cast[u64](100 + i)), mut c1, RunBenchEvalBody) else {
            sub.Free()
            ctx.err_msg = "Enter failed"
            return
        }
        fresh_us[i] = time.Now(ctx.io).Since(t0).Nanos() / 1000
        sub.Free()
        if !c1.ok {
            ctx.err_msg = "Enter parity mismatch"
            return
        }

        var sub2 := ctx.a.Sub() else {
            ctx.err_msg = "OOM"
            return
        }
        var c2 := EvalCheckCtx(ok: false)
        t1 := time.Now(ctx.io)
        _ = cl.EnterFromSnapshot(&*e, &sub2, ctx.snap_bytes, some(Cast[u64](200 + i)), mut c2, RunBenchEvalBody) else {
            sub2.Free()
            ctx.err_msg = "EnterFromSnapshot failed"
            return
        }
        raw_us[i] = time.Now(ctx.io).Since(t1).Nanos() / 1000
        sub2.Free()
        if !c2.ok {
            ctx.err_msg = "EnterFromSnapshot parity mismatch"
            return
        }

        var sub3 := ctx.a.Sub() else {
            ctx.err_msg = "OOM"
            return
        }
        var c3 := EvalCheckCtx(ok: false)
        t2 := time.Now(ctx.io)
        _ = cl.EnterFromPreparedSnapshot(&*e, &sub3, &prep, some(Cast[u64](300 + i)), mut c3, RunBenchEvalBody) else {
            sub3.Free()
            ctx.err_msg = "EnterFromPreparedSnapshot failed"
            return
        }
        prep_us[i] = time.Now(ctx.io).Since(t2).Nanos() / 1000
        sub3.Free()
        if !c3.ok {
            ctx.err_msg = "EnterFromPreparedSnapshot parity mismatch"
            return
        }
    }

    ctx.fresh = ComputeStats(fresh_us)
    ctx.raw_snap = ComputeStats(raw_us)
    ctx.prep_snap = ComputeStats(prep_us)
    ctx.ok = true
}

ParsePositiveInt(s: str): ?int {
    bs := s.AsBytes()
    if bs.Len() == 0 {
        return none
    }
    var acc := 0
    for b in bs {
        if b < b'0' || b > b'9' {
            return none
        }
        acc = acc * 10 + Cast[int](b - b'0')
        if acc > 1000 {
            return some(1000)
        }
    }
    return if acc > 0 { some(acc) } else { none }
}

PrintUsage(sys: &System) {
    sys.Print("usage:\n") else {}
    sys.Print("  oct_mkimage build <out.octi>\n") else {}
    sys.Print("  oct_mkimage verify <in.octi>\n") else {}
    sys.Print("  oct_mkimage bench <in.octi> [iters]\n") else {}
}

FormatUsAsMs(a: &Arena, us: i64): str from a {
    ms := us / 1000
    rem := us % 1000
    pad := if rem < 10 {
        "00"
    } else if rem < 100 {
        "0"
    } else {
        ""
    }
    return a.Fmt("{m}.{p}{r}ms", (m: ms, p: pad, r: rem)) else { "0.000ms" }
}

PrintMs(sys: &System, label: str, st: BenchStats) {
    s_min := FormatUsAsMs(sys.arena, st.min_us)
    s_med := FormatUsAsMs(sys.arena, st.median_us)
    s_mean := FormatUsAsMs(sys.arena, st.mean_us)
    sys.Print(
        "  {lbl}: min={a} ({u0}us)  median={c} ({u1}us)  mean={e} ({u2}us)\n",
        (lbl: label, a: s_min, u0: st.min_us, c: s_med, u1: st.median_us, e: s_mean, u2: st.mean_us),
    ) else {}
}

/// Entry point for `oct_mkimage`: build, verify, and benchmark `"OCTI"` heap snapshots.
export Main(sys: &System) {
    args := sys.args
    if args.Len() < 2 {
        PrintUsage(sys)
        proc.Exit(2)
    }
    cmd := args[1]
    if cmd == "-h" || cmd == "--help" {
        PrintUsage(sys)
        return
    }
    if cmd == "build" {
        if args.Len() != 3 {
            PrintUsage(sys)
            proc.Exit(2)
        }
        var ctx := BuildCtx(
            a: sys.arena,
            io: sys.io,
            out_path: args[2],
            ok: false,
            bytes_len: 0,
            atoms: 0,
            symbols: 0,
            shapes: 0,
            cells: 0,
            relocs: 0,
            globals: 0,
            fingerprint: 0,
            capture_us: 0,
            err_msg: "",
        )
        _ = octavian.Run(sys.arena, sys.io, octavian.Options.Default(), mut ctx, RunBuildSuite) else {
            sys.PrintErr("oct_mkimage build: engine run failed\n") else {}
            proc.Exit(1)
        }
        if !ctx.ok {
            sys.PrintErr("oct_mkimage build: {m}\n", (m: ctx.err_msg)) else {}
            proc.Exit(1)
        }
        sys.Print(
            "oct_mkimage build: wrote {p} ({n} bytes; atoms={at}, symbols={sy}, shapes={sh}, cells={ce}, relocs={re}, globals={gl}, fp={fp}, capture={us}us)\n",
            (p: args[2], n: ctx.bytes_len, at: ctx.atoms, sy: ctx.symbols, sh: ctx.shapes, ce: ctx.cells, re: ctx.relocs, gl: ctx.globals, fp: ctx.fingerprint, us: ctx.capture_us),
        ) else {}
        return
    }
    if cmd == "verify" {
        if args.Len() != 3 {
            PrintUsage(sys)
            proc.Exit(2)
        }
        data := fs.ReadBytes(sys.arena, sys.io, args[2]) else {
            sys.PrintErr("oct_mkimage verify: cannot read `{p}`\n", (p: args[2])) else {}
            proc.Exit(1)
        }
        info := octavian.VerifyBootSnapshot(data, octavian.ClusterOptions.Default()) else {
            sys.PrintErr("oct_mkimage verify: INVALID snapshot `{p}`\n", (p: args[2])) else {}
            proc.Exit(1)
        }
        sys.Print(
            "oct_mkimage verify: ok `{p}` (v{v}, {n} bytes; atoms={at}, symbols={sy}, shapes={sh}, cells={ce}, relocs={re}, intrinsics={in_n}, globals={gl}, fp={fp})\n",
            (p: args[2], v: info.version, n: info.total_bytes, at: info.atom_count, sy: info.symbol_count, sh: info.shape_count, ce: info.cell_count, re: info.reloc_count, in_n: info.intrinsic_count, gl: info.global_count, fp: info.abi_fingerprint),
        ) else {}
        return
    }
    if cmd == "bench" {
        if args.Len() < 3 || args.Len() > 4 {
            PrintUsage(sys)
            proc.Exit(2)
        }
        var iters := 10
        if args.Len() == 4 {
            iters = ParsePositiveInt(args[3]) else {
                sys.PrintErr("oct_mkimage bench: invalid iteration count `{s}`\n", (s: args[3])) else {}
                proc.Exit(2)
            }
            if iters > 200 {
                iters = 200
            }
        }
        data := fs.ReadBytes(sys.arena, sys.io, args[2]) else {
            sys.PrintErr("oct_mkimage bench: cannot read `{p}`\n", (p: args[2])) else {}
            proc.Exit(1)
        }
        var ctx := BenchCtx(
            a: sys.arena,
            io: sys.io,
            snap_bytes: data,
            iters: iters,
            ok: false,
            fresh: BenchStats(min_us: 0, median_us: 0, mean_us: 0),
            raw_snap: BenchStats(min_us: 0, median_us: 0, mean_us: 0),
            prep_snap: BenchStats(min_us: 0, median_us: 0, mean_us: 0),
            err_msg: "",
        )
        _ = octavian.Run(sys.arena, sys.io, octavian.Options.Default(), mut ctx, RunBenchSuite) else {
            sys.PrintErr("oct_mkimage bench: engine run failed\n") else {}
            proc.Exit(1)
        }
        if !ctx.ok {
            sys.PrintErr("oct_mkimage bench: {m}\n", (m: ctx.err_msg)) else {}
            proc.Exit(1)
        }
        sys.Print("oct_mkimage bench ({p}, {n} bytes, {k} iters, parity=OK):\n", (p: args[2], n: data.Len(), k: iters)) else {}
        PrintMs(sys, "fresh Cluster.Enter          ", ctx.fresh)
        PrintMs(sys, "EnterFromSnapshot (raw bytes)", ctx.raw_snap)
        PrintMs(sys, "EnterFromPreparedSnapshot    ", ctx.prep_snap)
        return
    }
    sys.PrintErr("oct_mkimage: unknown command `{c}`\n", (c: cmd)) else {}
    PrintUsage(sys)
    proc.Exit(2)
}
