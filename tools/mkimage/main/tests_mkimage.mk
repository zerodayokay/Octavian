// Why: Tests end-to-end boot snapshot capture, verification, and benchmark parity in `oct_mkimage`.
// What: `MkimageTestCtx`, `RunMkimageUnit`, and one `test` block.
// How: Captures a live boot snapshot, checks header cell counts, and runs `RunBenchSuite` to confirm identical output across fresh, raw-snapshot, and prepared-snapshot entry.

import octavian

struct MkimageTestCtx {
    a: &Arena
    io: Io
    ok: bool
}

RunMkimageUnit(e: mut octavian.Engine, sc: &Scope, ctx: mut MkimageTestCtx) {
    _ = sc
    opts := octavian.ClusterOptions.Default()
    snap := octavian.CaptureBootSnapshot(mut *e, ctx.a, opts) else { return }
    info := octavian.VerifyBootSnapshot(snap, opts) else { return }
    if info.version != 1 || info.cell_count < 100 {
        return
    }
    var bctx := BenchCtx(
        a: ctx.a,
        io: ctx.io,
        snap_bytes: snap,
        iters: 2,
        ok: false,
        fresh: BenchStats(min_us: 0, median_us: 0, mean_us: 0),
        raw_snap: BenchStats(min_us: 0, median_us: 0, mean_us: 0),
        prep_snap: BenchStats(min_us: 0, median_us: 0, mean_us: 0),
        err_msg: "",
    )
    RunBenchSuite(mut *e, sc, mut bctx)
    ctx.ok = bctx.ok
}

test "oct_mkimage build, verify, and bench parity" (sys: &System) {
    var ctx := MkimageTestCtx(a: sys.arena, io: sys.io, ok: false)
    _ = try octavian.Run(sys.arena, sys.io, octavian.Options.Default(), mut ctx, RunMkimageUnit)
    Assert(ctx.ok)
}
