import oct_exec.runtime
import oct_heap.word
import std.atomic
import std.raw

/// The CT2 route-3 hook for runtime.TierHooks (L-424). The caller holds the live mutable Env and has resolved
/// code_addr and fp through an installed function's trusted record.
export Enter(ctx: uint, env: mut runtime.Env, code_addr: uint, fp: u64): word.Value {
    _ = ctx
    _ = code_addr
    _ = fp
    // OCT: Win64 generated entry is held by L-426 until L4-38 supplies valid unwind metadata.
    return EntInternal(env)
}

type FirstGlintRoute = fn(uint, uint, uint, u64): u64
type WasmEntryStubFn = fn(uint, u64, uint): u64
type WasmFastJsStubFn = fn(uint, u64, u64, uint): u64

enum NativeCallKind: u8 {
    Win64Route
    WasmEntry
    WasmFastJs
}

CallFirstRouteWin64(route_addr: uint, env: mut runtime.Env, code_addr: uint, fp: u64): word.Value {
    return CallWin64Route(route_addr, env, code_addr, fp)
}

CallWin64Route(route_addr: uint, env: mut runtime.Env, code_addr: uint, fp: u64): word.Value {
    c_addr := raw.Addr(raw.OfMut(mut *env.s.agent_cx))
    env_addr := raw.Addr(raw.OfMut(env))
    return CallNativeCode(NativeCallKind.Win64Route, route_addr, c_addr, u64(env_addr), u64(code_addr), fp)
}

CallWasmEntryStub(stub_addr: uint, ctx_addr: uint, target_pc: u64, arg_buf_addr: uint): u64 {
    return CallNativeCode(NativeCallKind.WasmEntry, stub_addr, ctx_addr, target_pc, u64(arg_buf_addr), 0)
}

CallWasmFastJsWrapper(stub_addr: uint, ctx_addr: uint, target_pc: u64, argc: u64, argv_addr: uint): word.Value {
    return CallNativeCode(NativeCallKind.WasmFastJs, stub_addr, ctx_addr, target_pc, argc, u64(argv_addr))
}

CallNativeCode(kind: NativeCallKind, entry_addr: uint, a0: uint, a1: u64, a2: u64, a3: u64): u64 {
    if entry_addr == 0 || a0 == 0 {
        return match kind {
            .Win64Route { word.Exc }
            .WasmEntry { u64(7) }
            .WasmFastJs { word.Fallback }
        }
    }
    match kind {
        .Win64Route {
            if a1 == 0 || a2 == 0 {
                return word.Exc
            }
        }
        .WasmEntry {
            if a1 == 0 || a2 == 0 {
                return u64(7)
            }
        }
        .WasmFastJs {
            if a1 == 0 || a3 == 0 {
                return word.Fallback
            }
        }
    }
    unsafe "invariant: entry_addr is a non-zero sealed RX entry of a still-owned tier/wasm code region matching kind's C-ABI signature, and all lent non-zero runtime/ctx/buffer addresses remain valid for this synchronous call; established by: the zero-address guards above and the calling Enter or LiveWasmRuntime hook validating its scoped runtime, CodeSpace ownership, and pinned buffers" {
        return match kind {
            .Win64Route {
                route := raw.FnFromAddr[FirstGlintRoute](entry_addr)
                route(a0, Trunc[uint](a1), Trunc[uint](a2), a3)
            }
            .WasmEntry {
                stub := raw.FnFromAddr[WasmEntryStubFn](entry_addr)
                stub(a0, a1, Trunc[uint](a2))
            }
            .WasmFastJs {
                fast := raw.FnFromAddr[WasmFastJsStubFn](entry_addr)
                fast(a0, a1, a2, Trunc[uint](a3))
            }
        }
    }
}

// Shared audited hook-scope decoder for synchronous `TierHooks` witness scopes (`L-570`).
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

// Shared audited mutable hook-scope dispatcher returning `u64` for synchronous `TierHooks` witness scopes (`L-570`).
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

// Shared audited mutable hook-scope dispatcher returning `FirstHeliosDeoptAction` (`L-570`).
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
