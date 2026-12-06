// Why: Runtime tier hooks need a safe entry dispatcher into installed x86-64 JIT code and scoped native-shim callbacks.
// What: Enter, Win64 route callers, and scoped TierHook dispatch helpers (TierHookScopeRef, WithTierHookScopeU64, WithTierHookScopeDeopt).
// How: Routes staged first-Glint and first-Helios entries to Win64 native code via raw function pointers while gating live generated entry on valid unwind metadata.

import oct_exec.runtime
import oct_heap.word
import std.atomic
import std.raw

/// The JIT entry hook for runtime.TierHooks. The caller holds the live mutable Env and has resolved
/// code_addr and fp through an installed function's trusted record.
export Enter(ctx: uint, env: mut runtime.Env, code_addr: uint, fp: u64): word.Value {
    _ = ctx
    _ = code_addr
    _ = fp
    // OCT: Win64 generated entry stays gated until valid unwind metadata is supplied.
    return EntInternal(env)
}

type FirstGlintRoute = fn(uint, uint, uint, u64): u64

CallFirstRouteWin64(route_addr: uint, env: mut runtime.Env, code_addr: uint, fp: u64): word.Value {
    return CallWin64Route(route_addr, env, code_addr, fp)
}

CallWin64Route(route_addr: uint, env: mut runtime.Env, code_addr: uint, fp: u64): word.Value {
    c_addr := raw.Addr(raw.OfMut(mut *env.s.agent_cx))
    env_addr := raw.Addr(raw.OfMut(env))
    unsafe "invariant: route_addr is the sealed Win64 scalar CT2.3 entry of a still-owned tier code region, and the same Env and Cx are lent for this synchronous call; established by: the calling Enter hook validating its scoped TierRuntime or witness bundle and frame state" {
        route := raw.FnFromAddr[FirstGlintRoute](route_addr)
        return route(c_addr, env_addr, code_addr, fp)
    }
}

// Shared hook-scope decoder for synchronous `TierHooks` witness scopes.
TierHookScopeRef[S](ctx: uint, env: &runtime.Env): ?&S {
    tier := env.tier else { return none }
    if ctx == 0 || ctx != tier.ctx {
        return none
    }
    return some(RtRef[S](ctx))
}

view struct TierScopeU64Call[S, Arg] {
    env: mut runtime.Env
    arg: &Arg
    out: mut u64
    body: fn(mut runtime.Env, mut S, &Arg): u64
}

// Shared mutable hook-scope dispatcher returning `u64` for synchronous `TierHooks` witness scopes.
WithTierHookScopeU64[S, Arg](ctx: uint, env: mut runtime.Env, arg: &Arg,
    body: fn(mut runtime.Env, mut S, &Arg): u64): ?u64 {
    tier := env.tier else { return none }
    if ctx == 0 || ctx != tier.ctx {
        return none
    }
    var out: u64 = 0
    call := TierScopeU64Call[S, Arg](env: env, arg: arg, out: mut out, body: body)
    RtWithMut[S, TierScopeU64Call[S, Arg]](ctx, call, fn(st: mut S, c: TierScopeU64Call[S, Arg]) {
        TierScopeU64Call(env: e, arg: a, out: o, body: f) := c
        *o = f(e, st, a)
    })
    return some(out)
}

view struct TierScopeDeoptCall[S, Arg] {
    env: mut runtime.Env
    arg: &Arg
    out: mut ?FirstHeliosDeoptAction
    body: fn(mut runtime.Env, mut S, &Arg): FirstHeliosDeoptAction
}

// Shared mutable hook-scope dispatcher returning `FirstHeliosDeoptAction` for synchronous `TierHooks` witness scopes.
WithTierHookScopeDeopt[S, Arg](ctx: uint, env: mut runtime.Env, arg: &Arg,
    body: fn(mut runtime.Env, mut S, &Arg): FirstHeliosDeoptAction): ?FirstHeliosDeoptAction {
    tier := env.tier else { return none }
    if ctx == 0 || ctx != tier.ctx {
        return none
    }
    var out: ?FirstHeliosDeoptAction = none
    call := TierScopeDeoptCall[S, Arg](env: env, arg: arg, out: mut out, body: body)
    RtWithMut[S, TierScopeDeoptCall[S, Arg]](ctx, call, fn(st: mut S, c: TierScopeDeoptCall[S, Arg]) {
        TierScopeDeoptCall(env: e, arg: a, out: o, body: f) := c
        *o = some(f(e, st, a))
    })
    return out
}

FirstGlintEnter(ctx: uint, env: mut runtime.Env, code_addr: uint, fp: u64): word.Value {
    run := FirstGlintScopeOf(ctx, &*env) else { return EntInternal(env) }
    // relaxed; the one active agent uses phase on its own stack.
    phase := run.phase.Load(atomic.Relaxed)
    if Target.os != Os.Windows || Target.arch != Arch.X64 || phase != FirstGlintReady ||
        code_addr != uint(run.frames.glint.start) || !run.ReadyFrame(&*env, fp) {
        return EntInternal(env)
    }
    // relaxed; generated shims on this task observe the phase through the same scoped context.
    run.phase.Store(FirstGlintEntering, atomic.Relaxed)
    route_addr := uint(run.route)
    return CallFirstRouteWin64(route_addr, env, code_addr, fp)
}

FirstHeliosEnter(ctx: uint, env: mut runtime.Env, code_addr: uint, fp: u64): word.Value {
    run := FirstHeliosScopeOf(ctx, &*env) else { return EntInternal(env) }
    // relaxed; the one active agent uses phase on its own stack.
    phase := run.phase.Load(atomic.Relaxed)
    if Target.os != Os.Windows || Target.arch != Arch.X64 ||
        (phase != FirstHeliosReady && phase != FirstHeliosValidated && phase != FirstHeliosBroken) ||
        code_addr != uint(run.installed.published.ranges[2].start) || !run.ReadyFrame(&*env, fp) {
        return EntInternal(env)
    }
    // relaxed; generated shims on this task observe the phase through the same scoped context.
    run.phase.Store(FirstHeliosEntering, atomic.Relaxed)
    route_addr := uint(run.installed.published.ranges[1].start)
    return CallFirstRouteWin64(route_addr, env, code_addr, fp)
}
