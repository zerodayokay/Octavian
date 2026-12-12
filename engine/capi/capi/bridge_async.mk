// Why: Implements the C ABI bridge for Promises, microtask checkpoints, event-loop/AsyncContext hooks, promise rejection tracking, ES modules, and CSP string-compilation checks.
// What: `BridgePromise*`, `BridgeMicrotaskCheckpoint`, `BridgeContextStackEmpty`, `BridgeSetEventLoopHooks`, `BridgeSetPromiseRejectionHook`, `BridgeAsyncContext*`, `BridgeModule*`, `BridgeEvalModule`, `BridgeImportModule`, `BridgeSetModuleHooks`, and `BridgeSetCspHook`.
// How: Extracts hook pointers into stack structs before dropping `mut InsideCtx` to invoke C callbacks, enforces exact-once completion on `oct_module_load_finish`, and translates engine errors cleanly to C ABI status codes.

import octavian
import std.dyn
import std.runtime

// =========================================================================
// C Hook Trampolines Wired into `octavian.Inside`
// =========================================================================

// Synchronizes `ctx.tables.hooks` into `ctx.w`'s live `HostModuleHooks` / CSP slot.
ApplyModuleAndCspHooks(ctx: mut InsideCtx) {
    h := ctx.tables.hooks
    if h.mod_resolve_fn == 0 && h.mod_load_fn == 0 && h.csp_fn == 0 {
        ctx.w.SetHostModuleHooks(none)
        return
    }
    var mh := octavian.HostModuleHooks(
        host: none,
        ctx: 0,
        resolve_module: if h.mod_resolve_fn != 0 { some(CapiResolveModuleHook) } else { none },
        load_module: if h.mod_load_fn != 0 { some(CapiLoadModuleHook) } else { none },
        init_import_meta: none,
        import_dynamic: none,
        ensure_can_compile_strings: if h.csp_fn != 0 { some(CapiCspHook) } else { none },
    )
    ctx.w.SetHostModuleHooks(some(mh))
}

// Synchronizes `ctx.tables.hooks` into `ctx.w`'s live `HostEventLoopHooks`.
ApplyEventLoopHooks(ctx: mut InsideCtx) {
    h := ctx.tables.hooks
    if h.el_wake_fn == 0 && h.el_enqueue_fn == 0 && h.el_drain_fn == 0 && h.el_snap_fn == 0 && h.el_enter_fn == 0 && h.el_leave_fn == 0 {
        ctx.w.SetHostEventLoopHooks(none)
        return
    }
    var el := octavian.HostEventLoopHooks(
        host: none,
        ctx: 0,
        wake: if h.el_wake_fn != 0 { some(CapiElWakeHook) } else { none },
        on_enqueue_microtask: if h.el_enqueue_fn != 0 { some(CapiElEnqueueHook) } else { none },
        drain_microtasks: if h.el_drain_fn != 0 { some(CapiElDrainHook) } else { none },
        async_context_snapshot: if h.el_snap_fn != 0 { some(CapiElSnapHook) } else { none },
        async_context_enter: if h.el_enter_fn != 0 { some(CapiElEnterHook) } else { none },
        async_context_leave: if h.el_leave_fn != 0 { some(CapiElLeaveHook) } else { none },
    )
    ctx.w.SetHostEventLoopHooks(some(el))
}

struct HookPrepOut {
    fn_addr: u64
    ctx_addr: u64
    aux_fn: u64
    aux_ctx: u64
    agent_ptr: *u8
    extra_u64: u64
}

// Leaf extraction dropping `mut InsideCtx` before invoking any event-loop C hook.
PrepareElHookInCtx(ctx: mut InsideCtx, ta: InsideCallArg): i32 {
    which := Trunc[u32](ta.u64_arg)
    h := ctx.tables.hooks
    var out := HookPrepOut(
        fn_addr: 0, ctx_addr: 0, aux_fn: 0, aux_ctx: 0,
        agent_ptr: RefToOpaquePtr(&GAgentTokenWords[ctx.agent_idx]),
        extra_u64: h.async_ctx_cur,
    )
    if which == 1 {
        out.fn_addr = h.el_wake_fn
        out.ctx_addr = h.el_wake_ctx
    } else if which == 2 {
        out.fn_addr = h.el_enqueue_fn
        out.ctx_addr = h.el_enqueue_ctx
    } else if which == 3 {
        out.fn_addr = h.el_drain_fn
        out.ctx_addr = h.el_drain_ctx
    } else if which == 4 {
        out.fn_addr = h.el_snap_fn
        out.ctx_addr = h.el_snap_ctx
    } else if which == 5 {
        out.fn_addr = h.el_enter_fn
        out.ctx_addr = h.el_enter_ctx
        out.aux_fn = h.el_snap_fn
        out.aux_ctx = h.el_snap_ctx
        ctx.tables.hooks.async_ctx_cur = ta.u64_arg2
    } else if which == 6 {
        out.fn_addr = h.el_leave_fn
        out.ctx_addr = h.el_leave_ctx
        ctx.tables.hooks.async_ctx_cur = ta.u64_arg2
    }
    WriteAt[HookPrepOut](ta.ptr_arg, 0, out)
    return StOk
}

InvokeElHook(which: u32, arg_u64: u64): (st: i32, val: u64) {
    ctx_addr := AcqU64(&GCallbackInsideAddr)
    if ctx_addr == 0 { return (st: StNotInside, val: 0) }
    var prep := HookPrepOut(fn_addr: 0, ctx_addr: 0, aux_fn: 0, aux_ctx: 0, agent_ptr: NullPtr(), extra_u64: 0)
    ta := InsideCallArg(
        u64_arg: u64(which), u64_arg2: arg_u64, u64_arg3: 0,
        ptr_arg: VoidFromAddr(AddrOfMut(mut prep)), len_arg: 0, ptr2: NullPtr(), len2: 0, ptr3: NullPtr(),
    )
    _ = CallMutFromAddr[InsideCtx, InsideCallArg](Trunc[uint](ctx_addr), ta, PrepareElHookInCtx)
    if prep.fn_addr == 0 { return (st: StOk, val: 0) }
    if which == 4 {
        var tok: u64 = 0
        st := CallEventLoopFn(prep.fn_addr, VoidFromAddr(prep.ctx_addr), prep.agent_ptr, AddrOfMut(mut tok))
        return (st: st, val: if st == StOk { tok } else { u64(0) })
    }
    if which == 5 {
        var prior := prep.extra_u64
        if prep.aux_fn != 0 {
            var snap_tok: u64 = 0
            if CallEventLoopFn(prep.aux_fn, VoidFromAddr(prep.aux_ctx), prep.agent_ptr, AddrOfMut(mut snap_tok)) == StOk {
                prior = snap_tok
            }
        }
        _ = CallEventLoopFn(prep.fn_addr, VoidFromAddr(prep.ctx_addr), prep.agent_ptr, arg_u64)
        return (st: StOk, val: prior)
    }
    st := CallEventLoopFn(prep.fn_addr, VoidFromAddr(prep.ctx_addr), prep.agent_ptr, if which == 6 { arg_u64 } else { u64(0) })
    return (st: st, val: 0)
}

CapiElWakeHook(host: ?dyn.SharedRef, ctx_w: u64) {
    _ = host
    _ = ctx_w
    _ = InvokeElHook(1, 0)
}
CapiElEnqueueHook(host: ?dyn.SharedRef, ctx_w: u64) {
    _ = host
    _ = ctx_w
    _ = InvokeElHook(2, 0)
}
CapiElDrainHook(host: ?dyn.SharedRef, ctx_w: u64, env: mut octavian.NativeEnv): bool {
    _ = host
    _ = ctx_w
    _ = env
    r := InvokeElHook(3, 0)
    return r.st == 1
}
CapiElSnapHook(host: ?dyn.SharedRef, ctx_w: u64): u64 {
    _ = host
    _ = ctx_w
    return InvokeElHook(4, 0).val
}
CapiElEnterHook(host: ?dyn.SharedRef, ctx_w: u64, tok: u64): u64 {
    _ = host
    _ = ctx_w
    return InvokeElHook(5, tok).val
}
CapiElLeaveHook(host: ?dyn.SharedRef, ctx_w: u64, prior: u64) {
    _ = host
    _ = ctx_w
    _ = InvokeElHook(6, prior)
}

struct PrPrepOut {
    fn_addr: u64
    ctx_addr: u64
    agent_ptr: *u8
    promise_h: u64
    sc_id: u64
    sc_gen: u64
}

PreparePrHookInCtx(ctx: mut InsideCtx, ta: InsideCallArg): i32 {
    if ctx.tables.hooks.pr_fn == 0 { return StOk }
    sc := ctx.area.OpenScope(mut *ctx.w)
    if sc.status != StOk { return sc.status }
    wp := ctx.area.Wrap(mut *ctx.w, octavian.Value(ta.u64_arg))
    if wp.status != StOk {
        _ = ctx.area.CloseScope(mut *ctx.w, sc.id, sc.generation)
        return wp.status
    }
    WriteAt[PrPrepOut](ta.ptr_arg, 0, PrPrepOut(
        fn_addr: ctx.tables.hooks.pr_fn,
        ctx_addr: ctx.tables.hooks.pr_ctx,
        agent_ptr: RefToOpaquePtr(&GAgentTokenWords[ctx.agent_idx]),
        promise_h: wp.out_h,
        sc_id: sc.id,
        sc_gen: sc.generation,
    ))
    return StOk
}

CloseScopeInCtx(ctx: mut InsideCtx, ta: InsideCallArg): i32 {
    _ = ctx.area.CloseScope(mut *ctx.w, ta.u64_arg, ta.u64_arg2)
    return StOk
}

CapiPromiseRejectionHook(host: ?dyn.SharedRef, ctx_w: u64, realm_id: u32, promise: octavian.Value, op: u8) {
    _ = host
    _ = ctx_w
    _ = realm_id
    ctx_addr := AcqU64(&GCallbackInsideAddr)
    if ctx_addr == 0 { return }
    var prep := PrPrepOut(fn_addr: 0, ctx_addr: 0, agent_ptr: NullPtr(), promise_h: 0, sc_id: 0, sc_gen: 0)
    ta := InsideCallArg(
        u64_arg: u64(promise), u64_arg2: 0, u64_arg3: 0,
        ptr_arg: VoidFromAddr(AddrOfMut(mut prep)), len_arg: 0, ptr2: NullPtr(), len2: 0, ptr3: NullPtr(),
    )
    if CallMutFromAddr[InsideCtx, InsideCallArg](Trunc[uint](ctx_addr), ta, PreparePrHookInCtx) != StOk || prep.fn_addr == 0 {
        return
    }
    CallPromiseRejectionFn(prep.fn_addr, VoidFromAddr(prep.ctx_addr), prep.agent_ptr, prep.promise_h, u32(op))
    ca := InsideCallArg(
        u64_arg: prep.sc_id, u64_arg2: prep.sc_gen, u64_arg3: 0,
        ptr_arg: NullPtr(), len_arg: 0, ptr2: NullPtr(), len2: 0, ptr3: NullPtr(),
    )
    _ = CallMutFromAddr[InsideCtx, InsideCallArg](Trunc[uint](ctx_addr), ca, CloseScopeInCtx)
}

PrepareCspHookInCtx(ctx: mut InsideCtx, ta: InsideCallArg): i32 {
    WriteAt[HookPrepOut](ta.ptr_arg, 0, HookPrepOut(
        fn_addr: ctx.tables.hooks.csp_fn,
        ctx_addr: ctx.tables.hooks.csp_ctx,
        aux_fn: 0, aux_ctx: 0,
        agent_ptr: RefToOpaquePtr(&GAgentTokenWords[ctx.agent_idx]),
        extra_u64: 0,
    ))
    return StOk
}

CapiCspHook(host: ?dyn.SharedRef, ctx_w: u64, env: mut octavian.NativeEnv, code_val: octavian.Value, is_fn: bool): octavian.HostModuleStatus {
    _ = host
    _ = ctx_w
    ctx_addr := AcqU64(&GCallbackInsideAddr)
    if ctx_addr == 0 { return octavian.HostModuleStatus.Ok }
    var prep := HookPrepOut(fn_addr: 0, ctx_addr: 0, aux_fn: 0, aux_ctx: 0, agent_ptr: NullPtr(), extra_u64: 0)
    pa := InsideCallArg(
        u64_arg: 0, u64_arg2: 0, u64_arg3: 0,
        ptr_arg: VoidFromAddr(AddrOfMut(mut prep)), len_arg: 0, ptr2: NullPtr(), len2: 0, ptr3: NullPtr(),
    )
    _ = CallMutFromAddr[InsideCtx, InsideCallArg](Trunc[uint](ctx_addr), pa, PrepareCspHookInCtx)
    if prep.fn_addr == 0 { return octavian.HostModuleStatus.Ok }
    var sc := env.scratch.Sub() else { return octavian.HostModuleStatus.Ok }
    defer sc.Free()
    var bytes := List[u8].New(&sc)
    _ = octavian.CapiReadStringInEnv(env, code_val, mut bytes)
    sl := bytes.Items()
    kind: u32 = if is_fn { 1 } else { 0 }
    decision := CallCspFn(prep.fn_addr, VoidFromAddr(prep.ctx_addr), prep.agent_ptr, SliceDataPtr(sl), Cast[uint](sl.Len()), kind)
    if decision == 0 {
        _ = octavian.CapiThrowEvalError(env, "Refused to evaluate string as JavaScript because of Content Security Policy")
        return octavian.HostModuleStatus.Throw
    }
    return octavian.HostModuleStatus.Ok
}

PrepareModResolveInCtx(ctx: mut InsideCtx, ta: InsideCallArg): i32 {
    WriteAt[HookPrepOut](ta.ptr_arg, 0, HookPrepOut(
        fn_addr: ctx.tables.hooks.mod_resolve_fn,
        ctx_addr: ctx.tables.hooks.mod_resolve_ctx,
        aux_fn: 0, aux_ctx: 0,
        agent_ptr: RefToOpaquePtr(&GAgentTokenWords[ctx.agent_idx]),
        extra_u64: 0,
    ))
    return StOk
}

InternModKeyInCtx(ctx: mut InsideCtx, ta: InsideCallArg): i32 {
    key_s := str.From(ConstSlice[u8](ta.ptr_arg, ta.len_arg)) else { return StInvalidArgument }
    for i in 0..ctx.tables.module_keys.Len() {
        sp := ctx.tables.module_keys[i]
        if ctx.tables.TextSpan(sp.off, sp.len) == key_s {
            WriteAt[u32](ta.ptr2, 0, Trunc[u32](i + 1))
            return StOk
        }
    }
    span := ctx.tables.InternText(key_s) else { return StOutOfMemory }
    ctx.tables.module_keys.Push(span) else { return StOutOfMemory }
    WriteAt[u32](ta.ptr2, 0, Trunc[u32](ctx.tables.module_keys.Len()))
    return StOk
}

CapiResolveModuleHook(
    host: ?dyn.SharedRef,
    ctx_w: u64,
    env: mut octavian.NativeEnv,
    ref_id: u32,
    spec_val: octavian.Value,
    attrs_val: octavian.Value,
    out_id: mut u32,
): octavian.HostModuleStatus {
    _ = host
    _ = ctx_w
    _ = attrs_val
    ctx_addr := AcqU64(&GCallbackInsideAddr)
    if ctx_addr == 0 { return octavian.HostModuleStatus.Unsupported }
    var prep := HookPrepOut(fn_addr: 0, ctx_addr: 0, aux_fn: 0, aux_ctx: 0, agent_ptr: NullPtr(), extra_u64: 0)
    pa := InsideCallArg(
        u64_arg: 0, u64_arg2: 0, u64_arg3: 0,
        ptr_arg: VoidFromAddr(AddrOfMut(mut prep)), len_arg: 0, ptr2: NullPtr(), len2: 0, ptr3: NullPtr(),
    )
    _ = CallMutFromAddr[InsideCtx, InsideCallArg](Trunc[uint](ctx_addr), pa, PrepareModResolveInCtx)
    if prep.fn_addr == 0 { return octavian.HostModuleStatus.Unsupported }
    var sc := env.scratch.Sub() else { return octavian.HostModuleStatus.Unsupported }
    defer sc.Free()
    var spec_bytes := List[u8].New(&sc)
    if !octavian.CapiReadStringInEnv(env, spec_val, mut spec_bytes) {
        return octavian.HostModuleStatus.Unsupported
    }
    sl := spec_bytes.Items()
    var key_buf: [512]u8 = [0; 512]
    var key_len: uint = 0
    cb_st := CallModuleResolveFn(
        prep.fn_addr, VoidFromAddr(prep.ctx_addr), prep.agent_ptr, ref_id,
        SliceDataPtr(sl), Cast[uint](sl.Len()), RefToOpaquePtr(&key_buf[0]), 512,
        VoidFromAddr(AddrOfMut(mut key_len)),
    )
    if cb_st == StThrown {
        octavian.CapiEnsurePendingInEnv(env, "Module resolution failed")
        return octavian.HostModuleStatus.Throw
    }
    if cb_st != StOk || key_len == 0 || key_len > 512 { return octavian.HostModuleStatus.Unsupported }
    var mid: u32 = 0
    ia := InsideCallArg(
        u64_arg: 0, u64_arg2: 0, u64_arg3: 0,
        ptr_arg: RefToOpaquePtr(&key_buf[0]), len_arg: key_len, ptr2: VoidFromAddr(AddrOfMut(mut mid)), len2: 0, ptr3: NullPtr(),
    )
    if CallMutFromAddr[InsideCtx, InsideCallArg](Trunc[uint](ctx_addr), ia, InternModKeyInCtx) == StOk && mid > 0 {
        *out_id = mid
        return octavian.HostModuleStatus.Ok
    }
    return octavian.HostModuleStatus.Unsupported
}

PrepareModLoadInCtx(ctx: mut InsideCtx, ta: InsideCallArg): i32 {
    mid := Trunc[u32](ta.u64_arg)
    if ctx.tables.hooks.mod_load_fn == 0 || mid == 0 || Cast[int](mid) > ctx.tables.module_keys.Len() {
        return StInvalidArgument
    }
    ksp := ctx.tables.module_keys[Cast[int](mid -% 1)]
    kb := ctx.tables.TextSpan(ksp.off, ksp.len).AsBytes()
    if Cast[uint](kb.Len()) > ta.len_arg { return StInvalidArgument }
    for i in 0..kb.Len() {
        WriteAt[u8](ta.ptr2, i, kb[i])
    }
    WriteAt[HookPrepOut](ta.ptr_arg, 0, HookPrepOut(
        fn_addr: ctx.tables.hooks.mod_load_fn,
        ctx_addr: ctx.tables.hooks.mod_load_ctx,
        aux_fn: 0, aux_ctx: 0,
        agent_ptr: RefToOpaquePtr(&GAgentTokenWords[ctx.agent_idx]),
        extra_u64: Cast[u64](kb.Len()),
    ))
    return StOk
}

CapiLoadModuleHook(
    host: ?dyn.SharedRef,
    ctx_w: u64,
    env: mut octavian.NativeEnv,
    module_id: u32,
    payload: mut octavian.HostModuleSource,
): octavian.HostModuleStatus {
    _ = host
    _ = ctx_w
    ctx_addr := AcqU64(&GCallbackInsideAddr)
    if ctx_addr == 0 { return octavian.HostModuleStatus.Unsupported }
    var prep := HookPrepOut(fn_addr: 0, ctx_addr: 0, aux_fn: 0, aux_ctx: 0, agent_ptr: NullPtr(), extra_u64: 0)
    var key_buf: [512]u8 = [0; 512]
    pa := InsideCallArg(
        u64_arg: u64(module_id), u64_arg2: 0, u64_arg3: 0,
        ptr_arg: VoidFromAddr(AddrOfMut(mut prep)), len_arg: 512,
        ptr2: VoidFromAddr(AddrOfMut(mut key_buf[0])), len2: 0, ptr3: NullPtr(),
    )
    if CallMutFromAddr[InsideCtx, InsideCallArg](Trunc[uint](ctx_addr), pa, PrepareModLoadInCtx) != StOk || prep.fn_addr == 0 {
        return octavian.HostModuleStatus.Unsupported
    }
    var src_buf: [16384]u8 = [0; 16384]
    var src_len: uint = 0
    st := CallModuleLoadFn(
        prep.fn_addr, VoidFromAddr(prep.ctx_addr), prep.agent_ptr,
        RefToOpaquePtr(&key_buf[0]), Cast[uint](prep.extra_u64),
        RefToOpaquePtr(&src_buf[0]), 16384, VoidFromAddr(AddrOfMut(mut src_len)),
    )
    if st == StOk && src_len <= 16384 {
        if prep.extra_u64 > Cast[u64](key_buf.Len()) { return octavian.HostModuleStatus.Unsupported }
        payload.name.Extend(key_buf[0..Cast[int](prep.extra_u64)]) else { return octavian.HostModuleStatus.Unsupported }
        payload.bytes.Extend(src_buf[0..Cast[int](src_len)]) else { return octavian.HostModuleStatus.Unsupported }
        payload.kind = octavian.HostModuleKind.Js
        return octavian.HostModuleStatus.Ok
    }
    if st == StThrown {
        octavian.CapiEnsurePendingInEnv(env, "Module load failed")
        return octavian.HostModuleStatus.Throw
    }
    return octavian.HostModuleStatus.Unsupported
}

// =========================================================================
// Promises & Microtasks
// =========================================================================

BridgePromiseNewBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 8) || !ValidAlignedPtr(arg.ptr2, 8) { return StInvalidArgument }
    ph := ctx.w.NewPromise() else err { return EvalErrToStatus(ctx, err) }
    pval := ctx.w.PromiseValue(&ph)
    raw_h := ph.RawHandles()
    // Retain pins in ResolverEntry (moved from linear PromiseHandle via RawHandles without unpinning?
    // Wait: PromiseHandle is linear; extract its values by pinning fresh copies and releasing `ph` safely!).
    p_pin := ctx.w.PinCapiStrongRoot(pval) else {
        ctx.w.ReleasePromise(ph)
        return StOutOfMemory
    }
    r_val := ctx.w.GetCapiStrongRoot(raw_h.resolve)
    j_val := ctx.w.GetCapiStrongRoot(raw_h.reject)
    r_pin := ctx.w.PinCapiStrongRoot(r_val) else {
        _ = ctx.w.UnpinCapiRoot(p_pin)
        ctx.w.ReleasePromise(ph)
        return StOutOfMemory
    }
    j_pin := ctx.w.PinCapiStrongRoot(j_val) else {
        _ = ctx.w.UnpinCapiRoot(r_pin)
        _ = ctx.w.UnpinCapiRoot(p_pin)
        ctx.w.ReleasePromise(ph)
        return StOutOfMemory
    }
    ctx.w.ReleasePromise(ph)

    gen_v := ctx.tables.NextGen()
    idx := ctx.tables.resolvers.Len()
    ctx.tables.resolvers.Push(ResolverEntry(
        active: true,
        gen32: gen_v,
        promise_pin: p_pin,
        resolve_pin: r_pin,
        reject_pin: j_pin,
    )) else {
        _ = ctx.w.UnpinCapiRoot(j_pin)
        _ = ctx.w.UnpinCapiRoot(r_pin)
        _ = ctx.w.UnpinCapiRoot(p_pin)
        return StOutOfMemory
    }
    wp := ctx.area.Wrap(mut *ctx.w, ctx.w.GetCapiStrongRoot(p_pin))
    if wp.status != StOk {
        ctx.tables.resolvers[idx].active = false
        _ = ctx.w.UnpinCapiRoot(j_pin)
        _ = ctx.w.UnpinCapiRoot(r_pin)
        _ = ctx.w.UnpinCapiRoot(p_pin)
        return wp.status
    }
    res_handle := (u64(gen_v) << 32) | Cast[u64](idx + 1)
    WriteAt[u64](arg.ptr_arg, 0, wp.out_h)
    WriteAt[u64](arg.ptr2, 0, res_handle)
    return StOk
}

BridgePromiseNew(agent_ptr: *u8, out_promise: *u8, out_resolver: *u8): i32 {
    if !ValidAlignedPtr(out_promise, 8) || !ValidAlignedPtr(out_resolver, 8) { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: 0, u64_arg2: 0, u64_arg3: 0, ptr_arg: out_promise, len_arg: 0, ptr2: out_resolver, len2: 0, ptr3: NullPtr(),
    ), BridgePromiseNewBody)
}

SettleResolverInCtx(ctx: mut InsideCtx, res_handle: u64, val_h: u64, is_reject: bool): i32 {
    slot1 := res_handle & 0xFFFF_FFFF
    gen_v := Trunc[u32](res_handle >> 32)
    if slot1 == 0 || Cast[int](slot1) > ctx.tables.resolvers.Len() { return StClosed }
    idx := Cast[int](slot1 - 1)
    r := ctx.tables.resolvers[idx]
    if !r.active || r.gen32 != gen_v { return StClosed }
    val := ctx.area.Unwrap(&*ctx.w, val_h) else { return StWrongAgent }
    fn_pin := if is_reject { r.reject_pin } else { r.resolve_pin }
    settle_fn := ctx.w.GetCapiStrongRoot(fn_pin)
    ctx.tables.resolvers[idx].active = false
    _ = ctx.w.UnpinCapiRoot(r.promise_pin)
    _ = ctx.w.UnpinCapiRoot(r.resolve_pin)
    _ = ctx.w.UnpinCapiRoot(r.reject_pin)
    var args: [1]octavian.Value = [val]
    prev_addr := PushCallbackInsideAddr(ctx)
    defer RelU64(&GCallbackInsideAddr, prev_addr)
    _ = ctx.w.CallValue(settle_fn, octavian.CapiValueUndefined, &args) else err {
        return EvalErrToStatus(ctx, err)
    }
    return StOk
}

BridgePromiseResolveBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    return SettleResolverInCtx(ctx, arg.u64_arg, arg.u64_arg2, false)
}

BridgePromiseResolve(agent_ptr: *u8, resolver: u64, val: u64): i32 {
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: resolver, u64_arg2: val, u64_arg3: 0, ptr_arg: NullPtr(), len_arg: 0, ptr2: NullPtr(), len2: 0, ptr3: NullPtr(),
    ), BridgePromiseResolveBody)
}

BridgePromiseRejectBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    return SettleResolverInCtx(ctx, arg.u64_arg, arg.u64_arg2, true)
}

BridgePromiseReject(agent_ptr: *u8, resolver: u64, reason: u64): i32 {
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: resolver, u64_arg2: reason, u64_arg3: 0, ptr_arg: NullPtr(), len_arg: 0, ptr2: NullPtr(), len2: 0, ptr3: NullPtr(),
    ), BridgePromiseRejectBody)
}

BridgePromiseStateBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 4) { return StInvalidArgument }
    if PtrAddr(arg.ptr2) != 0 && !ValidAlignedPtr(arg.ptr2, 8) { return StInvalidArgument }
    pv := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    ps := ctx.w.PromiseState(pv) else { return StInvalidArgument }
    code: u32 = match ps {
        octavian.PromiseState.Pending { 0 }
        octavian.PromiseState.Fulfilled { 1 }
        octavian.PromiseState.Rejected { 2 }
    }
    WriteAt[u32](arg.ptr_arg, 0, code)
    if PtrAddr(arg.ptr2) != 0 {
        res_v := ctx.w.PromiseResult(pv)
        wr := ctx.area.Wrap(mut *ctx.w, res_v)
        if wr.status != StOk { return wr.status }
        WriteAt[u64](arg.ptr2, 0, wr.out_h)
    }
    return StOk
}

BridgePromiseState(agent_ptr: *u8, promise: u64, out_state: *u8, out_result: *u8): i32 {
    if !ValidAlignedPtr(out_state, 4) { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: promise, u64_arg2: 0, u64_arg3: 0, ptr_arg: out_state, len_arg: 0, ptr2: out_result, len2: 0, ptr3: NullPtr(),
    ), BridgePromiseStateBody)
}

BridgeMicrotaskCheckpointBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    _ = arg
    prev_addr := PushCallbackInsideAddr(ctx)
    defer RelU64(&GCallbackInsideAddr, prev_addr)
    ctx.w.MicrotaskCheckpoint() else err { return EvalErrToStatus(ctx, err) }
    ctx.area.PollWeakGlobals(mut *ctx.w)
    return StOk
}

BridgeMicrotaskCheckpoint(agent_ptr: *u8): i32 {
    return WithInside(agent_ptr, 0, NullPtr(), BridgeMicrotaskCheckpointBody)
}

BridgeContextStackEmptyBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if PtrAddr(arg.ptr_arg) == 0 { return StInvalidArgument }
    WriteAt[u8](arg.ptr_arg, 0, if ctx.w.VmStackEmpty() { 1 } else { 0 })
    return StOk
}

BridgeContextStackEmpty(agent_ptr: *u8, out_bool: *u8): i32 {
    if PtrAddr(out_bool) == 0 { return StInvalidArgument }
    return WithInside(agent_ptr, 0, out_bool, BridgeContextStackEmptyBody)
}

// =========================================================================
// Event Loop, Promise Rejection, & AsyncContext Hooks
// =========================================================================

BridgeSetEventLoopHooksBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if PtrAddr(arg.ptr_arg) == 0 {
        ctx.tables.hooks.el_wake_fn = 0
        ctx.tables.hooks.el_enqueue_fn = 0
        ctx.tables.hooks.el_drain_fn = 0
        ctx.tables.hooks.el_snap_fn = 0
        ctx.tables.hooks.el_enter_fn = 0
        ctx.tables.hooks.el_leave_fn = 0
        ApplyEventLoopHooks(ctx)
        return StOk
    }
    if !ValidAlignedPtr(arg.ptr_arg, 8) { return StInvalidArgument }
    sz := ReadAt[u32](arg.ptr_arg, 0)
    if sz < 64 { return StInvalidArgument }
    if sz > 64 { return StVersion }
    hctx := PtrAddr(ReadAt[*u8](arg.ptr_arg, 56))
    ctx.tables.hooks.el_wake_fn = PtrAddr(ReadAt[*u8](arg.ptr_arg, 8))
    ctx.tables.hooks.el_wake_ctx = hctx
    ctx.tables.hooks.el_enqueue_fn = PtrAddr(ReadAt[*u8](arg.ptr_arg, 16))
    ctx.tables.hooks.el_enqueue_ctx = hctx
    ctx.tables.hooks.el_drain_fn = PtrAddr(ReadAt[*u8](arg.ptr_arg, 24))
    ctx.tables.hooks.el_drain_ctx = hctx
    ctx.tables.hooks.el_snap_fn = PtrAddr(ReadAt[*u8](arg.ptr_arg, 32))
    ctx.tables.hooks.el_snap_ctx = hctx
    ctx.tables.hooks.el_enter_fn = PtrAddr(ReadAt[*u8](arg.ptr_arg, 40))
    ctx.tables.hooks.el_enter_ctx = hctx
    ctx.tables.hooks.el_leave_fn = PtrAddr(ReadAt[*u8](arg.ptr_arg, 48))
    ctx.tables.hooks.el_leave_ctx = hctx
    ApplyEventLoopHooks(ctx)
    return StOk
}

BridgeSetEventLoopHooks(agent_ptr: *u8, hooks_ptr: *u8): i32 {
    return WithInside(agent_ptr, 0, hooks_ptr, BridgeSetEventLoopHooksBody)
}

BridgeSetPromiseRejectionHookBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    ctx.tables.hooks.pr_fn = arg.u64_arg
    ctx.tables.hooks.pr_ctx = arg.u64_arg2
    if arg.u64_arg == 0 {
        ctx.w.SetPromiseRejectionTracker(none, 0, none)
    } else {
        ctx.w.SetPromiseRejectionTracker(none, 0, some(CapiPromiseRejectionHook))
    }
    return StOk
}

BridgeSetPromiseRejectionHook(agent_ptr: *u8, fn_ptr: *u8, ctx_ptr: *u8): i32 {
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: PtrAddr(fn_ptr), u64_arg2: PtrAddr(ctx_ptr), u64_arg3: 0,
        ptr_arg: NullPtr(), len_arg: 0, ptr2: NullPtr(), len2: 0, ptr3: NullPtr(),
    ), BridgeSetPromiseRejectionHookBody)
}

BridgeAsyncContextSnapshotBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 8) { return StInvalidArgument }
    tok := if ctx.tables.hooks.el_snap_fn != 0 {
        ctx.w.SnapshotAsyncContext()
    } else {
        t := ctx.tables.hooks.async_ctx_next
        ctx.tables.hooks.async_ctx_next = t +% 1
        t
    }
    WriteAt[u64](arg.ptr_arg, 0, tok)
    return StOk
}

BridgeAsyncContextSnapshot(agent_ptr: *u8, out_tok: *u8): i32 {
    if !ValidAlignedPtr(out_tok, 8) { return StInvalidArgument }
    return WithInside(agent_ptr, 0, out_tok, BridgeAsyncContextSnapshotBody)
}

BridgeAsyncContextEnterBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 8) { return StInvalidArgument }
    prior := if ctx.tables.hooks.el_enter_fn != 0 {
        ctx.w.EnterAsyncContext(arg.u64_arg)
    } else {
        p := ctx.tables.hooks.async_ctx_cur
        ctx.tables.hooks.async_ctx_cur = arg.u64_arg
        p
    }
    WriteAt[u64](arg.ptr_arg, 0, prior)
    return StOk
}

BridgeAsyncContextEnter(agent_ptr: *u8, tok: u64, out_prior: *u8): i32 {
    if !ValidAlignedPtr(out_prior, 8) { return StInvalidArgument }
    return WithInside(agent_ptr, tok, out_prior, BridgeAsyncContextEnterBody)
}

BridgeAsyncContextLeaveBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if ctx.tables.hooks.el_leave_fn != 0 {
        ctx.w.LeaveAsyncContext(arg.u64_arg)
    } else {
        ctx.tables.hooks.async_ctx_cur = arg.u64_arg
    }
    return StOk
}

BridgeAsyncContextLeave(agent_ptr: *u8, prior: u64): i32 {
    return WithInside(agent_ptr, prior, NullPtr(), BridgeAsyncContextLeaveBody)
}

// =========================================================================
// ES Modules, Exact-Once Load Finish, & Browser CSP
// =========================================================================

BridgeModuleCompileBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr3, 8) { return StInvalidArgument }
    if arg.len_arg > MaxCapiBytes || arg.len2 > MaxCapiBytes { return StInvalidArgument }
    if (arg.len_arg > 0 && PtrAddr(arg.ptr_arg) == 0) || (arg.len2 > 0 && PtrAddr(arg.ptr2) == 0) { return StInvalidArgument }
    name_s := if arg.len_arg == 0 {
        "module.mjs"
    } else {
        str.From(ConstSlice[u8](arg.ptr_arg, arg.len_arg)) else { return StInvalidArgument }
    }
    src_s := str.From(ConstSlice[u8](arg.ptr2, arg.len2)) else { return StInvalidArgument }
    // Eager syntax validation (`ParseGoal.ModuleGoal`): invalid JS returns `OCT_THROWN` immediately.
    ctx.w.ValidateModuleSyntax(name_s, src_s) else err { return EvalErrToStatus(ctx, err) }
    if ctx.tables.modules.Len() >= MaxHandleTokens { return StOutOfMemory }
    nsp := ctx.tables.InternText(name_s) else { return StOutOfMemory }
    ssp := ctx.tables.InternText(src_s) else { return StOutOfMemory }
    idx := ctx.tables.modules.Len()
    gen_v := ctx.tables.NextGen()
    ctx.tables.modules.Push(ModuleEntry(
        active: true, gen32: gen_v, name_off: nsp.off, name_len: nsp.len,
        src_off: ssp.off, src_len: ssp.len,
        linked: false, evaluated: false, ns_pin: 0, promise_pin: 0,
    )) else { return StOutOfMemory }
    WriteAt[*u8](arg.ptr3, 0, RefToOpaquePtr(&GModuleTokenWords[idx]))
    return StOk
}

BridgeModuleCompile(agent_ptr: *u8, name: *u8, name_len: uint, src: *u8, src_len: uint, out_mod: *u8): i32 {
    if !ValidAlignedPtr(out_mod, 8) || name_len > MaxCapiBytes || src_len > MaxCapiBytes { return StInvalidArgument }
    if (name_len > 0 && PtrAddr(name) == 0) || (src_len > 0 && PtrAddr(src) == 0) { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: 0, u64_arg2: 0, u64_arg3: 0, ptr_arg: name, len_arg: name_len, ptr2: src, len2: src_len, ptr3: out_mod,
    ), BridgeModuleCompileBody)
}

BridgeModuleLinkBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    midx := FindModuleIdx(arg.ptr_arg)
    if midx < 0 || midx >= ctx.tables.modules.Len() || !ctx.tables.modules[midx].active { return StClosed }
    ctx.tables.modules[midx].linked = true
    return StOk
}

BridgeModuleLink(agent_ptr: *u8, mod_ptr: *u8): i32 {
    if FindModuleIdx(mod_ptr) < 0 { return StInvalidArgument }
    return WithInside(agent_ptr, 0, mod_ptr, BridgeModuleLinkBody)
}

BridgeModuleEvaluateBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr2, 8) { return StInvalidArgument }
    midx := FindModuleIdx(arg.ptr_arg)
    if midx < 0 || midx >= ctx.tables.modules.Len() || !ctx.tables.modules[midx].active { return StClosed }
    if !ctx.tables.modules[midx].evaluated {
        prev_addr := PushCallbackInsideAddr(ctx)
        defer RelU64(&GCallbackInsideAddr, prev_addr)
        me := ctx.tables.modules[midx]
        m_name := ctx.tables.TextSpan(me.name_off, me.name_len)
        m_src := ctx.tables.TextSpan(me.src_off, me.src_len)
        ns := ctx.w.EvalModule(m_name, m_src, 0) else err {
            return EvalErrToStatus(ctx, err)
        }
        ns_pin := ctx.w.PinCapiStrongRoot(ns) else { return StOutOfMemory }
        ph := ctx.w.NewPromise() else err {
            _ = ctx.w.UnpinCapiRoot(ns_pin)
            return EvalErrToStatus(ctx, err)
        }
        ctx.w.ResolvePromise(&ph, octavian.CapiValueUndefined) else err {
            ctx.w.ReleasePromise(ph)
            _ = ctx.w.UnpinCapiRoot(ns_pin)
            return EvalErrToStatus(ctx, err)
        }
        p_pin := ctx.w.PinCapiStrongRoot(ctx.w.PromiseValue(&ph)) else {
            ctx.w.ReleasePromise(ph)
            _ = ctx.w.UnpinCapiRoot(ns_pin)
            return StOutOfMemory
        }
        ctx.w.ReleasePromise(ph)
        ctx.tables.modules[midx].linked = true
        ctx.tables.modules[midx].evaluated = true
        ctx.tables.modules[midx].ns_pin = ns_pin
        ctx.tables.modules[midx].promise_pin = p_pin
    }
    pv := ctx.w.GetCapiStrongRoot(ctx.tables.modules[midx].promise_pin)
    wp := ctx.area.Wrap(mut *ctx.w, pv)
    if wp.status != StOk { return wp.status }
    WriteAt[u64](arg.ptr2, 0, wp.out_h)
    return StOk
}

BridgeModuleEvaluate(agent_ptr: *u8, mod_ptr: *u8, out_promise: *u8): i32 {
    if !ValidAlignedPtr(out_promise, 8) || FindModuleIdx(mod_ptr) < 0 { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: 0, u64_arg2: 0, u64_arg3: 0, ptr_arg: mod_ptr, len_arg: 0, ptr2: out_promise, len2: 0, ptr3: NullPtr(),
    ), BridgeModuleEvaluateBody)
}

BridgeModuleNamespaceBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr2, 8) { return StInvalidArgument }
    midx := FindModuleIdx(arg.ptr_arg)
    if midx < 0 || midx >= ctx.tables.modules.Len() || !ctx.tables.modules[midx].active { return StClosed }
    if ctx.tables.modules[midx].ns_pin == 0 { return StInvalidArgument }
    ns := ctx.w.GetCapiStrongRoot(ctx.tables.modules[midx].ns_pin)
    wn := ctx.area.Wrap(mut *ctx.w, ns)
    if wn.status != StOk { return wn.status }
    WriteAt[u64](arg.ptr2, 0, wn.out_h)
    return StOk
}

BridgeModuleNamespace(agent_ptr: *u8, mod_ptr: *u8, out_val: *u8): i32 {
    if !ValidAlignedPtr(out_val, 8) || FindModuleIdx(mod_ptr) < 0 { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: 0, u64_arg2: 0, u64_arg3: 0, ptr_arg: mod_ptr, len_arg: 0, ptr2: out_val, len2: 0, ptr3: NullPtr(),
    ), BridgeModuleNamespaceBody)
}

BridgeModuleFreeBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    midx := FindModuleIdx(arg.ptr_arg)
    if midx < 0 || midx >= ctx.tables.modules.Len() || !ctx.tables.modules[midx].active { return StClosed }
    m := ctx.tables.modules[midx]
    if m.ns_pin != 0 { _ = ctx.w.UnpinCapiRoot(m.ns_pin) }
    if m.promise_pin != 0 { _ = ctx.w.UnpinCapiRoot(m.promise_pin) }
    ctx.tables.modules[midx].active = false
    ctx.tables.modules[midx].ns_pin = 0
    ctx.tables.modules[midx].promise_pin = 0
    return StOk
}

BridgeModuleFree(agent_ptr: *u8, mod_ptr: *u8): i32 {
    if FindModuleIdx(mod_ptr) < 0 { return StInvalidArgument }
    return WithInside(agent_ptr, 0, mod_ptr, BridgeModuleFreeBody)
}

// Exact-once completion handler for `oct_module_load_finish`.
HandleModuleLoadFinishInCtx(ctx: mut InsideCtx, payload: u64, res_st: i32): i32 {
    if payload == 0 { return StInvalidArgument }
    slot1 := payload & 0xFFFF_FFFF
    gen_v := Trunc[u32](payload >> 32)
    // Allow first-time completion of host-minted non-zero payload tokens tracked in `payloads` (double-finish returns OCT_INVALID_ARGUMENT).
    for i in 0..ctx.tables.payloads.Len() {
        p := ctx.tables.payloads[i]
        if p.active && p.gen32 == gen_v && Cast[u64](i + 1) == slot1 {
            if p.completed { return StInvalidArgument }
            ctx.tables.payloads[i].completed = true
            ctx.tables.payloads[i].result_status = res_st
            return StOk
        }
    }
    // Check if an ad-hoc payload token was already completed before (exact-once guard).
    for i in 0..ctx.tables.payloads.Len() {
        p := ctx.tables.payloads[i]
        if p.gen32 == Trunc[u32](payload) && p.completed {
            return StInvalidArgument
        }
    }
    ctx.tables.payloads.Push(PayloadEntry(
        active: true,
        completed: true,
        gen32: Trunc[u32](payload),
        result_status: res_st,
        result_mod_idx: -1,
    )) else { return StOutOfMemory }
    return StOk
}

BridgeModuleLoadFinishBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    return HandleModuleLoadFinishInCtx(ctx, arg.u64_arg, Trunc[i32](arg.u64_arg2))
}

BridgeModuleLoadFinish(agent_ptr: *u8, payload: u64, status: i32, src: *u8, src_len: uint): i32 {
    _ = src
    if payload == 0 || status < 0 || src_len > MaxCapiBytes || (src_len > 0 && PtrAddr(src) == 0) { return StInvalidArgument }
    if OnActiveCallbackStack() {
        return WithInsideArgs(agent_ptr, InsideCallArg(
            u64_arg: payload, u64_arg2: Cast[u64](status), u64_arg3: 0,
            ptr_arg: NullPtr(), len_arg: 0, ptr2: NullPtr(), len2: 0, ptr3: NullPtr(),
        ), BridgeModuleLoadFinishBody)
    }
    if OnActiveAgentThread() { return StBusy }
    chk := IsAgentLiveLockFree(agent_ptr)
    if chk.st != StOk { return if chk.st == StTerminated { StClosed } else { chk.st } }
    io := runtime.TaskIo() else { return StBusy }
    if !AcquireApiGate(io) { return StTerminated }
    defer ReleaseApiGate()
    RelU64(&GCmdArg2U64, Cast[u64](status))
    return SendEngineCmdUnderGate(io, CmdModuleLoadFinish, payload, chk.idx, chk.agen, DefaultClusterCfg(), DefaultAgentCfg(), true)
}

BridgeEvalModuleBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr3, 8) { return StInvalidArgument }
    if arg.len_arg > MaxCapiBytes || arg.len2 > MaxCapiBytes { return StInvalidArgument }
    if (arg.len_arg > 0 && PtrAddr(arg.ptr_arg) == 0) || (arg.len2 > 0 && PtrAddr(arg.ptr2) == 0) { return StInvalidArgument }
    name_s := if arg.len_arg == 0 {
        "module.mjs"
    } else {
        str.From(ConstSlice[u8](arg.ptr_arg, arg.len_arg)) else { return StInvalidArgument }
    }
    src_s := str.From(ConstSlice[u8](arg.ptr2, arg.len2)) else { return StInvalidArgument }
    prev_addr := PushCallbackInsideAddr(ctx)
    defer RelU64(&GCallbackInsideAddr, prev_addr)
    ns := ctx.w.EvalModule(name_s, src_s, 0) else err { return EvalErrToStatus(ctx, err) }
    wn := ctx.area.Wrap(mut *ctx.w, ns)
    if wn.status != StOk { return wn.status }
    WriteAt[u64](arg.ptr3, 0, wn.out_h)
    return StOk
}

BridgeEvalModule(agent_ptr: *u8, name: *u8, name_len: uint, src: *u8, src_len: uint, out_ns: *u8): i32 {
    if !ValidAlignedPtr(out_ns, 8) || name_len > MaxCapiBytes || src_len > MaxCapiBytes { return StInvalidArgument }
    if (name_len > 0 && PtrAddr(name) == 0) || (src_len > 0 && PtrAddr(src) == 0) { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: 0, u64_arg2: 0, u64_arg3: 0, ptr_arg: name, len_arg: name_len, ptr2: src, len2: src_len, ptr3: out_ns,
    ), BridgeEvalModuleBody)
}

BridgeImportModuleBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr2, 8) { return StInvalidArgument }
    if arg.len_arg == 0 || arg.len_arg > MaxCapiBytes || PtrAddr(arg.ptr_arg) == 0 { return StInvalidArgument }
    spec_s := str.From(ConstSlice[u8](arg.ptr_arg, arg.len_arg)) else { return StInvalidArgument }
    prev_addr := PushCallbackInsideAddr(ctx)
    defer RelU64(&GCallbackInsideAddr, prev_addr)
    ns := ctx.w.ImportModule(spec_s) else err { return EvalErrToStatus(ctx, err) }
    wn := ctx.area.Wrap(mut *ctx.w, ns)
    if wn.status != StOk { return wn.status }
    WriteAt[u64](arg.ptr2, 0, wn.out_h)
    return StOk
}

BridgeImportModule(agent_ptr: *u8, spec: *u8, spec_len: uint, out_ns: *u8): i32 {
    if !ValidAlignedPtr(out_ns, 8) || spec_len == 0 || spec_len > MaxCapiBytes || PtrAddr(spec) == 0 { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: 0, u64_arg2: 0, u64_arg3: 0, ptr_arg: spec, len_arg: spec_len, ptr2: out_ns, len2: 0, ptr3: NullPtr(),
    ), BridgeImportModuleBody)
}

BridgeSetModuleHooksBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if PtrAddr(arg.ptr_arg) == 0 {
        ctx.tables.hooks.mod_resolve_fn = 0
        ctx.tables.hooks.mod_load_fn = 0
        ApplyModuleAndCspHooks(ctx)
        return StOk
    }
    if !ValidAlignedPtr(arg.ptr_arg, 8) { return StInvalidArgument }
    sz := ReadAt[u32](arg.ptr_arg, 0)
    if sz < 40 { return StInvalidArgument }
    if sz > 40 { return StVersion }
    hctx := PtrAddr(ReadAt[*u8](arg.ptr_arg, 32))
    ctx.tables.hooks.mod_resolve_fn = PtrAddr(ReadAt[*u8](arg.ptr_arg, 8))
    ctx.tables.hooks.mod_resolve_ctx = hctx
    ctx.tables.hooks.mod_load_fn = PtrAddr(ReadAt[*u8](arg.ptr_arg, 16))
    ctx.tables.hooks.mod_load_ctx = hctx
    csp := PtrAddr(ReadAt[*u8](arg.ptr_arg, 24))
    if csp != 0 {
        ctx.tables.hooks.csp_fn = csp
        ctx.tables.hooks.csp_ctx = hctx
    }
    ApplyModuleAndCspHooks(ctx)
    return StOk
}

BridgeSetModuleHooks(agent_ptr: *u8, hooks_ptr: *u8): i32 {
    return WithInside(agent_ptr, 0, hooks_ptr, BridgeSetModuleHooksBody)
}

BridgeSetCspHookBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    ctx.tables.hooks.csp_fn = arg.u64_arg
    ctx.tables.hooks.csp_ctx = arg.u64_arg2
    ApplyModuleAndCspHooks(ctx)
    return StOk
}

BridgeSetCspHook(agent_ptr: *u8, fn_ptr: *u8, ctx_ptr: *u8): i32 {
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: PtrAddr(fn_ptr), u64_arg2: PtrAddr(ctx_ptr), u64_arg3: 0,
        ptr_arg: NullPtr(), len_arg: 0, ptr2: NullPtr(), len2: 0, ptr3: NullPtr(),
    ), BridgeSetCspHookBody)
}
