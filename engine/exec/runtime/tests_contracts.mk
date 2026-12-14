// Why: shared runtime contract structs and hooks on Env must keep their layout, callback
// behavior, and seeded PRNG invariants intact across subsystem boundaries.
// What: unit test checking Env.root_scope, ClockHooks, RandomState, and TierHooks fields.
// How: wires test ClockHooks and RootScope instances onto Env and verifies epoch, offset,
// timezone writes, PRNG seeding, and entry_route_addr propagation.

import oct_base.hash
import oct_heap.word
import oct_object.string
import std.dyn
import stdrt = std.runtime

struct TestClockState {
    epoch_ns: i64
    offset_sec: i32
}

TestClockNow(host: ?dyn.SharedRef, ctx: u64): i64 {
    _ = ctx
    if r := host {
        return r.Get[TestClockState]().epoch_ns
    }
    return 0
}

TestClockOffset(host: ?dyn.SharedRef, ctx: u64, utc_sec: i64): i32 {
    _ = ctx
    _ = utc_sec
    if r := host {
        return r.Get[TestClockState]().offset_sec
    }
    return 0
}

TestClockTzId(host: ?dyn.SharedRef, ctx: u64, dst: mut []u8): int {
    _ = host
    _ = ctx
    src := "Etc/UTC".AsBytes()
    n := if src.Len() < dst.Len() { src.Len() } else { dst.Len() }
    for i in 0..n {
        dst[i] = src[i]
    }
    return n
}

MutateEnvWhileRooted(env: mut Env): word.Value {
    // Exercise a mut Env call (PRNG advance + global_object read) while caller holds a Root[word.Value] from env.root_scope.
    _ = env.random_state.Next()
    return env.global_object
}

ContractsBody(env: mut Env, fx: &Fixture, ck: mut string.Checks) {
    _ = fx
    var root_scope := stdrt.RootScope.New()
    defer root_scope.Free()
    cs := TestClockState(epoch_ns: 1_700_000_000_000_000_000, offset_sec: 14400)
    el := HostEventLoopHooks(
        host: none,
        ctx: 9,
        wake: none,
        on_enqueue_microtask: none,
        drain_microtasks: none,
        async_context_snapshot: none,
        async_context_enter: none,
        async_context_leave: none,
    )
    mh := HostModuleHooks(
        host: none,
        ctx: 0,
        resolve_module: none,
        load_module: none,
        init_import_meta: none,
        import_dynamic: none,
        ensure_can_compile_strings: none,
    )
    var th := TierHooks.Default()
    ck.That(th.entry_route_addr == 0)
    th.entry_route_addr = 0x1234_5678
    var sub := Env(
        s: mut *env.s,
        pk: env.pk,
        cycle: mut *env.cycle,
        ss: env.ss,
        agent: env.agent,
        atoms: env.atoms,
        realm: mut *env.realm,
        names: env.names,
        call: env.call,
        vs: mut *env.vs,
        code: mut *env.code,
        ray: env.ray,
        tier: some(th),
        first_glint_budget: none,
        natives: env.natives,
        out: mut *env.out, embed_buf: mut *env.embed_buf,
        script: none,
        scratch: env.scratch,
        jobs: mut *env.jobs,
        trusted_rem: mut *env.trusted_rem,
        types: env.types,
        after_collect: env.after_collect,
        proxy: env.proxy,
        clock: some(ClockHooks(
            host: some(dyn.SharedRef.Of(&cs)),
            ctx: 0,
            now_epoch_ns: some(TestClockNow),
            local_offset_sec: some(TestClockOffset),
            local_tz_id: some(TestClockTzId),
        )),
        symbol_reg: env.symbol_reg,
        hash_gen: env.hash_gen,
        pinned_syms: none,
        random_state: RandomState.Seed(hash.Secret.New(42, 7), 1, 0),
        global_object: word.BoxInt32(77),
        root_scope: some(&root_scope),
        interrupt_hooks: env.interrupt_hooks,
        host_event_loop: some(el),
        module_hooks: some(mh),
    )

    // 1. std.runtime.RootScope attached via Env.root_scope works across `mut Env` calls without borrow conflict.
    if rs := sub.root_scope {
        r := rs.Push(word.BoxInt32(123))
        defer r.Pop()
        ck.That(rs.Len() == 1 && r.Get() == word.BoxInt32(123))
        g := MutateEnvWhileRooted(mut sub)
        ck.That(g == word.BoxInt32(77))
        r.Set(word.BoxInt32(456))
        ck.That(r.Get() == word.BoxInt32(456))
    } else {
        ck.That(false)
    }
    ck.That(root_scope.Len() == 0)

    // 2. ClockHooks via std.dyn.SharedRef (zero Io, zero unsafe).
    if clk := sub.clock {
        if ns := clk.NowEpochNs() {
            ck.That(ns == 1_700_000_000_000_000_000)
        } else {
            ck.That(false)
        }
        ck.That(clk.LocalOffsetSec(1_700_000_000) == 14400)
        var tz_buf: [32]u8 = [0; 32]
        n := clk.WriteLocalTzId(mut tz_buf)
        ck.That(n == 7 && tz_buf[0] == b'E' && tz_buf[6] == b'C')
    } else {
        ck.That(false)
    }

    // 3. RandomState on Env produces repeatable deterministic [0, 1) values (advanced once in MutateEnvWhileRooted).
    x1 := sub.random_state.Next()
    ck.That(x1 >= 0.0 && x1 < 1.0 && x1.Bits() == 0x3FA1_60D8_51DD_EB90)

    // 4. TierHooks.entry_route_addr & host hooks.
    if tier := sub.tier {
        ck.That(tier.entry_route_addr == 0x1234_5678)
    } else {
        ck.That(false)
    }
    if hel := sub.host_event_loop {
        hel.Wake()
        hel.OnEnqueueMicrotask()
        ck.That(hel.SnapshotAsyncContext() == 0 && hel.EnterAsyncContext(5) == 0)
        hel.LeaveAsyncContext(0)
    } else {
        ck.That(false)
    }
    ck.That(sub.module_hooks.IsSome())
}

test "O01 shared contracts: Env RootScope across mut Env, ClockHooks, RandomState, TierHooks.entry_route_addr, and host hooks" (sys: &System) {
    Assert(try WithEnv(sys, ContractsBody))
}
