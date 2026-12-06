// Why: Cluster.Enter must wire live ClockHooks, RootScope, SymbolRegistry, and entropy sources into the entered environment.
// What: test verifying ClockHooks.NowEpochNs, LocalOffsetSec, TZ name, and non-zero cluster/agent wiring.
// How: enters a default cluster, queries env.clock, and asserts zero leaked blocks on exit.

import oct_heap.word
import std.atomic

view struct ClockCheckCtx {
    a: &Arena
    ok: atomic.Atomic[u32]
    epoch_ns: atomic.Atomic[i64]
    tz_len: atomic.Atomic[i32]
    leaked_blocks: atomic.Atomic[i64]
}

ClockCheckBody(w: mut Inside, ctx: mut &ClockCheckCtx) {
    env := mut w.env
    clk := env.clock else {
        return
    }
    now_ns := clk.NowEpochNs() else {
        return
    }
    off := clk.LocalOffsetSec(now_ns / 1_000_000_000)
    var tz_buf: [64]u8 = [0; 64]
    tz_len := clk.WriteLocalTzId(mut tz_buf[..])
    rs := env.root_scope else {
        return
    }
    r := rs.Push(word.BoxInt32(99))
    defer r.Pop()
    rnd := env.random_state.Next()
    good := now_ns > 1_577_836_800_000_000_000 &&
        off >= -50400 && off <= 50400 &&
        tz_len > 0 &&
        env.symbol_reg.IsSome() &&
        env.hash_gen.IsSome() &&
        env.pinned_syms.IsSome() &&
        r.Get() == word.BoxInt32(99) &&
        rnd >= 0.0 && rnd < 1.0
    c := *ctx
    c.epoch_ns.Store(now_ns, atomic.Release)
    c.tz_len.Store(Trunc[i32](tz_len), atomic.Release)
    c.ok.Store(if good { 1 } else { 0 }, atomic.Release)
}

ClockRunBody(e: mut Engine, sc: &Scope, ctx: &ClockCheckCtx into sc) {
    _ = sc
    var cl := e.NewCluster(ctx.a, ClusterOptions.Default()) else {
        return
    }
    defer cl.Close(e)
    var st := ctx
    census := cl.Enter(&*e, ctx.a, some(42), mut st, ClockCheckBody) else {
        return
    }
    ctx.leaked_blocks.Store(Cast[i64](census.leaked_blocks), atomic.Release)
}

test "O01 Cluster.Enter wires live ClockHooks, RootScope, SymbolRegistry, AgentHashGen, PinnedSymbolAllocator, and RandomState" (sys: &System) {
    ctx := ClockCheckCtx(
        a: sys.arena,
        ok: atomic.Atomic[u32].New(0),
        epoch_ns: atomic.Atomic[i64].New(0),
        tz_len: atomic.Atomic[i32].New(0),
        leaked_blocks: atomic.Atomic[i64].New(-1),
    )
    Run[&ClockCheckCtx](sys.arena, sys.io, Options.Default(), &ctx, ClockRunBody) else {
        Assert(false)
        return
    }
    Assert(ctx.leaked_blocks.Load(atomic.Acquire) == 0)
    Assert(ctx.ok.Load(atomic.Acquire) == 1)
    Assert(ctx.epoch_ns.Load(atomic.Acquire) > 0)
    Assert(ctx.tz_len.Load(atomic.Acquire) > 0)
}
