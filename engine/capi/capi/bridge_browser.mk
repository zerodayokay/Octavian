// Why: Implements the C ABI bridge for multi-realm browser embedding, `WindowProxy`, cross-origin access checks, HTML script execution contexts, structured serialization, snapshot images, and inspector/profiler/trace hooks.
// What: `BridgeRealm*`, `BridgeWindowProxy*`, `BridgeAgentSetHooks`, `BridgeRealmSetHooks`, `BridgePrepareToRunScript`, `BridgeCleanUpAfterRunningScript`, `BridgeEntryRealm`, `BridgeIncumbentRealm`, `BridgeSkipIncumbentAdd`, `BridgeActiveScript`, `BridgePushScriptContext`, `BridgePopScriptContext`, `BridgeSerialize`/`BridgeDeserialize`, `BridgeImageCapture`, `BridgeInspector*`, `BridgeDebugger*`, `BridgeProfiler*`, `BridgeHeapSnapshot`, and `BridgeAllocTracking`.
// How: Coordinates cross-origin callbacks by dropping `mut InsideCtx` before invoking C, maintains HTML entry/incumbent realm tracking, and streams serialization/profiling/snapshot output through `CallWriterFn`.

import oct_inspector.inspector
import octavian
import std.runtime

struct AccessCheckPrepOut {
    fn_addr: u64
    ctx_addr: u64
    caller_origin: u32
    target_origin: u32
}

// Leaf lookup translating realm IDs to origin keys and dropping `mut InsideCtx` before C callback.
PrepareAccessCheckInCtx(ctx: mut InsideCtx, ta: InsideCallArg): i32 {
    if ctx.tables.hooks.access_check_fn == 0 {
        return StOk
    }
    caller_rid := Trunc[u32](ta.u64_arg)
    target_rid := Trunc[u32](ta.u64_arg2)
    caller_origin := ctx.w.RealmOriginKey(caller_rid) else { caller_rid }
    target_origin := ctx.w.RealmOriginKey(target_rid) else { target_rid }
    WriteAt[AccessCheckPrepOut](ta.ptr_arg, 0, AccessCheckPrepOut(
        fn_addr: ctx.tables.hooks.access_check_fn,
        ctx_addr: ctx.tables.hooks.access_check_ctx,
        caller_origin: caller_origin,
        target_origin: target_origin,
    ))
    return StOk
}

CapiAccessCheckTrampoline(ctx_w: u64, caller_realm_id: u32, target_realm_id: u32, proxy_val: u64, target_val: u64): bool {
    _ = ctx_w
    _ = proxy_val
    _ = target_val
    ctx_addr := AcqU64(&GCallbackInsideAddr)
    if ctx_addr == 0 { return true }
    var prep := AccessCheckPrepOut(fn_addr: 0, ctx_addr: 0, caller_origin: 0, target_origin: 0)
    ta := InsideCallArg(
        u64_arg: u64(caller_realm_id), u64_arg2: u64(target_realm_id), u64_arg3: 0,
        ptr_arg: VoidFromAddr(AddrOfMut(mut prep)), len_arg: 0, ptr2: NullPtr(), len2: 0, ptr3: NullPtr(),
    )
    _ = CallMutFromAddr[InsideCtx, InsideCallArg](Trunc[uint](ctx_addr), ta, PrepareAccessCheckInCtx)
    if prep.fn_addr == 0 { return true }
    return CallAccessCheckFn(prep.fn_addr, VoidFromAddr(prep.ctx_addr), prep.caller_origin, prep.target_origin, 0) != 0
}

BridgeRealmNewBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr2, 8) { return StInvalidArgument }
    var origin_key: u32 = 0
    var host_data: u64 = 0
    if PtrAddr(arg.ptr_arg) != 0 {
        if !ValidAlignedPtr(arg.ptr_arg, 8) { return StInvalidArgument }
        layout := LayoutStatus(ReadAt[u32](arg.ptr_arg, 0), RealmOptionsSize)
        if layout != StOk { return layout }
        origin_key = ReadAt[u32](arg.ptr_arg, 4)
        host_data = ReadAt[u64](arg.ptr_arg, 8)
    }
    if ctx.tables.realms.Len() >= MaxHandleTokens { return StOutOfMemory }
    rid := ctx.w.CreateSecondaryRealmFull() else err { return EvalErrToStatus(ctx, err) }
    _ = ctx.w.SetRealmOriginKey(rid, origin_key)
    idx := ctx.tables.realms.Len()
    gen_v := ctx.tables.NextGen()
    ctx.tables.realms.Push(RealmEntry(
        active: true, gen32: gen_v, realm_id: rid, host_data: host_data,
        origin_key: origin_key, access_check_fn: 0, access_check_ctx: 0,
    )) else { return StOutOfMemory }
    WriteAt[*u8](arg.ptr2, 0, RefToOpaquePtr(&GRealmTokenWords[idx]))
    return StOk
}

BridgeRealmNew(agent_ptr: *u8, opts_ptr: *u8, out_realm: *u8): i32 {
    if !ValidAlignedPtr(out_realm, 8) { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: 0, u64_arg2: 0, u64_arg3: 0, ptr_arg: opts_ptr, len_arg: 0, ptr2: out_realm, len2: 0, ptr3: NullPtr(),
    ), BridgeRealmNewBody)
}

BridgeRealmGlobalBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr2, 8) { return StInvalidArgument }
    var rid := ctx.w.ActiveRealmId()
    if PtrAddr(arg.ptr_arg) != 0 {
        ridx := FindRealmIdx(arg.ptr_arg)
        if ridx < 0 || ridx >= ctx.tables.realms.Len() || !ctx.tables.realms[ridx].active { return StInvalidArgument }
        rid = ctx.tables.realms[ridx].realm_id
    }
    g := ctx.w.RealmGlobalObject(rid) else { return StInvalidArgument }
    wg := ctx.area.Wrap(mut *ctx.w, g)
    if wg.status != StOk { return wg.status }
    WriteAt[u64](arg.ptr2, 0, wg.out_h)
    return StOk
}

BridgeRealmGlobal(agent_ptr: *u8, realm_ptr: *u8, out_val: *u8): i32 {
    if !ValidAlignedPtr(out_val, 8) || (PtrAddr(realm_ptr) != 0 && FindRealmIdx(realm_ptr) < 0) { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: 0, u64_arg2: 0, u64_arg3: 0, ptr_arg: realm_ptr, len_arg: 0, ptr2: out_val, len2: 0, ptr3: NullPtr(),
    ), BridgeRealmGlobalBody)
}

FindRealmTokenForId(ctx: &InsideCtx, realm_id: u32): ?*u8 {
    for i in 0..ctx.tables.realms.Len() {
        if ctx.tables.realms[i].active && ctx.tables.realms[i].realm_id == realm_id {
            return some(RefToOpaquePtr(&GRealmTokenWords[i]))
        }
    }
    return none
}

BridgeCurrentRealmBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 8) { return StInvalidArgument }
    rid := ctx.w.ActiveRealmId()
    tok := FindRealmTokenForId(&*ctx, rid) else { return StInvalidArgument }
    WriteAt[*u8](arg.ptr_arg, 0, tok)
    return StOk
}

BridgeCurrentRealm(agent_ptr: *u8, out_realm: *u8): i32 {
    if !ValidAlignedPtr(out_realm, 8) { return StInvalidArgument }
    return WithInside(agent_ptr, 0, out_realm, BridgeCurrentRealmBody)
}

BridgeRealmSetHostDataBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    ridx := FindRealmIdx(arg.ptr_arg)
    if ridx < 0 || ridx >= ctx.tables.realms.Len() || !ctx.tables.realms[ridx].active { return StInvalidArgument }
    ctx.tables.realms[ridx].host_data = arg.u64_arg
    return StOk
}

BridgeRealmSetHostData(agent_ptr: *u8, realm_ptr: *u8, data: u64): i32 {
    if FindRealmIdx(realm_ptr) < 0 { return StInvalidArgument }
    return WithInside(agent_ptr, data, realm_ptr, BridgeRealmSetHostDataBody)
}

BridgeRealmGetHostDataBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr2, 8) { return StInvalidArgument }
    ridx := FindRealmIdx(arg.ptr_arg)
    if ridx < 0 || ridx >= ctx.tables.realms.Len() || !ctx.tables.realms[ridx].active { return StInvalidArgument }
    WriteAt[u64](arg.ptr2, 0, ctx.tables.realms[ridx].host_data)
    return StOk
}

BridgeRealmGetHostData(agent_ptr: *u8, realm_ptr: *u8, out_data: *u8): i32 {
    if FindRealmIdx(realm_ptr) < 0 || !ValidAlignedPtr(out_data, 8) { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: 0, u64_arg2: 0, u64_arg3: 0, ptr_arg: realm_ptr, len_arg: 0, ptr2: out_data, len2: 0, ptr3: NullPtr(),
    ), BridgeRealmGetHostDataBody)
}

BridgeRealmSetOriginKeyBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    ridx := FindRealmIdx(arg.ptr_arg)
    if ridx < 0 || ridx >= ctx.tables.realms.Len() || !ctx.tables.realms[ridx].active { return StInvalidArgument }
    key := Trunc[u32](arg.u64_arg)
    if !ctx.w.SetRealmOriginKey(ctx.tables.realms[ridx].realm_id, key) { return StInvalidArgument }
    ctx.tables.realms[ridx].origin_key = key
    return StOk
}

BridgeRealmSetOriginKey(agent_ptr: *u8, realm_ptr: *u8, key: u32): i32 {
    if FindRealmIdx(realm_ptr) < 0 { return StInvalidArgument }
    return WithInside(agent_ptr, u64(key), realm_ptr, BridgeRealmSetOriginKeyBody)
}

BridgeWindowProxyNewBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 8) { return StInvalidArgument }
    target := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    wp_opt := ctx.w.NewWindowProxyValue(target) else err { return EvalErrToStatus(ctx, err) }
    wp := wp_opt else { return StInvalidArgument }
    w := ctx.area.Wrap(mut *ctx.w, wp)
    if w.status != StOk { return w.status }
    WriteAt[u64](arg.ptr_arg, 0, w.out_h)
    return StOk
}

BridgeWindowProxyNew(agent_ptr: *u8, target_window: u64, out_val: *u8): i32 {
    if !ValidAlignedPtr(out_val, 8) { return StInvalidArgument }
    return WithInside(agent_ptr, target_window, out_val, BridgeWindowProxyNewBody)
}

BridgeWindowProxySwapBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    proxy := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    new_win := ctx.area.Unwrap(&*ctx.w, arg.u64_arg2) else { return StWrongAgent }
    return if ctx.w.SwapWindowProxyTarget(proxy, new_win) { StOk } else { StInvalidArgument }
}

BridgeWindowProxySwap(agent_ptr: *u8, proxy: u64, new_win: u64): i32 {
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: proxy, u64_arg2: new_win, u64_arg3: 0, ptr_arg: NullPtr(), len_arg: 0, ptr2: NullPtr(), len2: 0, ptr3: NullPtr(),
    ), BridgeWindowProxySwapBody)
}

ApplyOctHooksInCtx(ctx: mut InsideCtx, hooks_ptr: *u8): i32 {
    if PtrAddr(hooks_ptr) == 0 {
        ctx.tables.hooks.access_check_fn = 0
        ctx.tables.hooks.csp_fn = 0
        ctx.tables.hooks.pr_fn = 0
        ctx.w.SetRealmAccessCheckHook(none, 0)
        ctx.w.SetPromiseRejectionTracker(none, 0, none)
        ApplyModuleAndCspHooks(ctx)
        return StOk
    }
    if !ValidAlignedPtr(hooks_ptr, 8) { return StInvalidArgument }
    sz := ReadAt[u32](hooks_ptr, 0)
    if sz < 48 { return StInvalidArgument }
    if sz > 48 { return StVersion }
    hctx := PtrAddr(ReadAt[*u8](hooks_ptr, 40))
    ac_fn := PtrAddr(ReadAt[*u8](hooks_ptr, 8))
    csp_fn := PtrAddr(ReadAt[*u8](hooks_ptr, 16))
    pr_fn := PtrAddr(ReadAt[*u8](hooks_ptr, 24))
    wake_fn := PtrAddr(ReadAt[*u8](hooks_ptr, 32))
    ctx.tables.hooks.access_check_fn = ac_fn
    ctx.tables.hooks.access_check_ctx = hctx
    ctx.w.SetRealmAccessCheckHook(if ac_fn != 0 { some(CapiAccessCheckTrampoline) } else { none }, 0)
    ctx.tables.hooks.csp_fn = csp_fn
    ctx.tables.hooks.csp_ctx = hctx
    ApplyModuleAndCspHooks(ctx)
    ctx.tables.hooks.pr_fn = pr_fn
    ctx.tables.hooks.pr_ctx = hctx
    ctx.w.SetPromiseRejectionTracker(none, 0, if pr_fn != 0 { some(CapiPromiseRejectionHook) } else { none })
    if wake_fn != 0 {
        ctx.tables.hooks.el_wake_fn = wake_fn
        ctx.tables.hooks.el_wake_ctx = hctx
        ApplyEventLoopHooks(ctx)
    }
    return StOk
}

BridgeAgentSetHooksBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    return ApplyOctHooksInCtx(ctx, arg.ptr_arg)
}

BridgeAgentSetHooks(agent_ptr: *u8, hooks_ptr: *u8): i32 {
    return WithInside(agent_ptr, 0, hooks_ptr, BridgeAgentSetHooksBody)
}

BridgeRealmSetHooksBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    ridx := FindRealmIdx(arg.ptr_arg)
    if ridx < 0 || ridx >= ctx.tables.realms.Len() || !ctx.tables.realms[ridx].active { return StInvalidArgument }
    return ApplyOctHooksInCtx(ctx, arg.ptr2)
}

BridgeRealmSetHooks(agent_ptr: *u8, realm_ptr: *u8, hooks_ptr: *u8): i32 {
    if FindRealmIdx(realm_ptr) < 0 { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: 0, u64_arg2: 0, u64_arg3: 0, ptr_arg: realm_ptr, len_arg: 0, ptr2: hooks_ptr, len2: 0, ptr3: NullPtr(),
    ), BridgeRealmSetHooksBody)
}

BridgePrepareToRunScriptBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    ridx := FindRealmIdx(arg.ptr_arg)
    if ridx < 0 || ridx >= ctx.tables.realms.Len() || !ctx.tables.realms[ridx].active { return StInvalidArgument }
    rid := ctx.tables.realms[ridx].realm_id
    ctx.tables.entry_realm_stack.Push(rid) else { return StOutOfMemory }
    _ = ctx.w.SwitchRealm(rid)
    return StOk
}

BridgePrepareToRunScript(agent_ptr: *u8, realm_ptr: *u8): i32 {
    if FindRealmIdx(realm_ptr) < 0 { return StInvalidArgument }
    return WithInside(agent_ptr, 0, realm_ptr, BridgePrepareToRunScriptBody)
}

BridgeCleanUpAfterRunningScriptBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    ridx := FindRealmIdx(arg.ptr_arg)
    if ridx < 0 || ridx >= ctx.tables.realms.Len() || !ctx.tables.realms[ridx].active { return StInvalidArgument }
    n := ctx.tables.entry_realm_stack.Len()
    if n == 0 || ctx.tables.entry_realm_stack[n - 1] != ctx.tables.realms[ridx].realm_id {
        return StInvalidArgument
    }
    _ = ctx.tables.entry_realm_stack.Pop()
    if ctx.tables.entry_realm_stack.Len() > 0 {
        _ = ctx.w.SwitchRealm(ctx.tables.entry_realm_stack[ctx.tables.entry_realm_stack.Len() - 1])
    } else {
        _ = ctx.w.SwitchRealm(1)
        prev_addr := PushCallbackInsideAddr(ctx)
        defer RelU64(&GCallbackInsideAddr, prev_addr)
        ctx.w.MicrotaskCheckpoint() else err { return EvalErrToStatus(ctx, err) }
    }
    return StOk
}

BridgeCleanUpAfterRunningScript(agent_ptr: *u8, realm_ptr: *u8): i32 {
    if FindRealmIdx(realm_ptr) < 0 { return StInvalidArgument }
    return WithInside(agent_ptr, 0, realm_ptr, BridgeCleanUpAfterRunningScriptBody)
}

BridgeEntryRealmBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 8) { return StInvalidArgument }
    rid := if ctx.tables.entry_realm_stack.Len() > 0 {
        ctx.tables.entry_realm_stack[ctx.tables.entry_realm_stack.Len() - 1]
    } else {
        ctx.w.ActiveRealmId()
    }
    tok := FindRealmTokenForId(&*ctx, rid) else { return StInvalidArgument }
    WriteAt[*u8](arg.ptr_arg, 0, tok)
    return StOk
}

BridgeEntryRealm(agent_ptr: *u8, out_realm: *u8): i32 {
    if !ValidAlignedPtr(out_realm, 8) { return StInvalidArgument }
    return WithInside(agent_ptr, 0, out_realm, BridgeEntryRealmBody)
}

BridgeIncumbentRealmBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 8) { return StInvalidArgument }
    // Walk stops at innermost ECMAScript frame rather than scanning the full stack.
    _ = ctx.w.WalkToIncumbentScript()
    var rid := ctx.w.ActiveRealmId()
    if ctx.tables.skip_incumbent > 0 && ctx.tables.entry_realm_stack.Len() > 0 {
        rid = ctx.tables.entry_realm_stack[ctx.tables.entry_realm_stack.Len() - 1]
    } else if ctx.tables.script_ctx_stack.Len() > 0 {
        rid = ctx.tables.script_ctx_stack[ctx.tables.script_ctx_stack.Len() - 1].realm_id
    }
    tok := FindRealmTokenForId(&*ctx, rid) else { return StInvalidArgument }
    WriteAt[*u8](arg.ptr_arg, 0, tok)
    return StOk
}

BridgeIncumbentRealm(agent_ptr: *u8, out_realm: *u8): i32 {
    if !ValidAlignedPtr(out_realm, 8) { return StInvalidArgument }
    return WithInside(agent_ptr, 0, out_realm, BridgeIncumbentRealmBody)
}

BridgeSkipIncumbentAddBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    delta64 := Cast[i64](arg.u64_arg) - 0x8000_0000
    next64 := Cast[i64](ctx.tables.skip_incumbent) + delta64
    if next64 < 0 || next64 > 0x7FFF_FFFF { return StInvalidArgument }
    ctx.tables.skip_incumbent = Cast[i32](next64)
    return StOk
}

BridgeSkipIncumbentAdd(agent_ptr: *u8, delta: i32): i32 {
    biased := Cast[u64](Cast[i64](delta) + 0x8000_0000)
    return WithInside(agent_ptr, biased, NullPtr(), BridgeSkipIncumbentAddBody)
}

BridgeActiveScriptBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 8) { return StInvalidArgument }
    n := ctx.tables.script_ctx_stack.Len()
    w := if n > 0 { ctx.tables.script_ctx_stack[n - 1].script_word } else { u64(0) }
    WriteAt[u64](arg.ptr_arg, 0, w)
    return StOk
}

BridgeActiveScript(agent_ptr: *u8, out_word: *u8): i32 {
    if !ValidAlignedPtr(out_word, 8) { return StInvalidArgument }
    return WithInside(agent_ptr, 0, out_word, BridgeActiveScriptBody)
}

BridgePushScriptContextBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    ridx := FindRealmIdx(arg.ptr_arg)
    if ridx < 0 || ridx >= ctx.tables.realms.Len() || !ctx.tables.realms[ridx].active { return StInvalidArgument }
    rid := ctx.tables.realms[ridx].realm_id
    ctx.tables.script_ctx_stack.Push(ScriptCtxEntry(realm_id: rid, script_word: arg.u64_arg)) else { return StOutOfMemory }
    _ = ctx.w.SwitchRealm(rid)
    return StOk
}

BridgePushScriptContext(agent_ptr: *u8, realm_ptr: *u8, script_word: u64): i32 {
    if FindRealmIdx(realm_ptr) < 0 { return StInvalidArgument }
    return WithInside(agent_ptr, script_word, realm_ptr, BridgePushScriptContextBody)
}

BridgePopScriptContextBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    _ = arg
    if ctx.tables.script_ctx_stack.Len() == 0 { return StInvalidArgument }
    _ = ctx.tables.script_ctx_stack.Pop()
    if ctx.tables.script_ctx_stack.Len() > 0 {
        _ = ctx.w.SwitchRealm(ctx.tables.script_ctx_stack[ctx.tables.script_ctx_stack.Len() - 1].realm_id)
    } else if ctx.tables.entry_realm_stack.Len() > 0 {
        _ = ctx.w.SwitchRealm(ctx.tables.entry_realm_stack[ctx.tables.entry_realm_stack.Len() - 1])
    } else {
        _ = ctx.w.SwitchRealm(1)
    }
    return StOk
}

BridgePopScriptContext(agent_ptr: *u8): i32 {
    return WithInside(agent_ptr, 0, NullPtr(), BridgePopScriptContextBody)
}

// =========================================================================
// Structured Serialization & Snapshot Capture (IG3)
// =========================================================================

BridgeSerializeBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if arg.u64_arg3 == 0 { return StInvalidArgument }
    if arg.len_arg > MaxCapiArgs || (arg.len_arg > 0 && !ValidAlignedPtr(arg.ptr_arg, 8)) { return StInvalidArgument }
    var sc := ctx.tables.a.Sub() else { return StOutOfMemory }
    defer sc.Free()
    var transfers := List[octavian.Value].New(&sc)
    if arg.len_arg > 0 {
        raw_t := ConstSlice[u64](arg.ptr_arg, arg.len_arg)
        for i in 0..raw_t.Len() {
            tv := ctx.area.Unwrap(&*ctx.w, raw_t[i]) else { return StWrongAgent }
            transfers.Push(tv) else { return StOutOfMemory }
        }
    }
    var out_buf := List[u8].New(&sc)
    for_storage := (arg.u64_arg2 & 1) != 0
    val := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    ctx.w.SerializeWithTransferSlice(&sc, val, transfers.Items(), for_storage, mut out_buf) else err {
        return EvalErrToStatus(ctx, err)
    }
    items := out_buf.Items()
    return CallWriterFn(arg.u64_arg3, arg.ptr2, SliceDataPtr(items), Cast[uint](items.Len()))
}

BridgeSerialize(agent_ptr: *u8, val: u64, transfer: *u8, n: uint, flags: u32, writer: *u8, ctx_ptr: *u8): i32 {
    if PtrAddr(writer) == 0 || n > MaxCapiArgs || (n > 0 && !ValidAlignedPtr(transfer, 8)) { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: val, u64_arg2: u64(flags), u64_arg3: PtrAddr(writer),
        ptr_arg: transfer, len_arg: n, ptr2: ctx_ptr, len2: 0, ptr3: NullPtr(),
    ), BridgeSerializeBody)
}

BridgeDeserializeBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr3, 8) { return StInvalidArgument }
    if arg.len_arg == 0 || arg.len_arg > MaxCapiBytes || PtrAddr(arg.ptr2) == 0 { return StInvalidArgument }
    var switched := false
    var prev_realm: u32 = 0
    if PtrAddr(arg.ptr_arg) != 0 {
        ridx := FindRealmIdx(arg.ptr_arg)
        if ridx < 0 || ridx >= ctx.tables.realms.Len() || !ctx.tables.realms[ridx].active { return StInvalidArgument }
        prev := ctx.w.SwitchRealm(ctx.tables.realms[ridx].realm_id) else { return StInvalidArgument }
        prev_realm = prev
        switched = true
    }
    defer {
        if switched { _ = ctx.w.SwitchRealm(prev_realm) }
    }
    bytes := ConstSlice[u8](arg.ptr2, arg.len_arg)
    if bytes.Len() < 8 || bytes[0] != 0x4F || bytes[1] != 0x43 || bytes[2] != 0x54 || bytes[3] != 0x53 {
        return StVersion
    }
    val := ctx.w.DeserializeFromBytes(bytes, (arg.u64_arg & 1) != 0) else err { return EvalErrToStatus(ctx, err) }
    w := ctx.area.Wrap(mut *ctx.w, val)
    if w.status != StOk { return w.status }
    WriteAt[u64](arg.ptr3, 0, w.out_h)
    return StOk
}

BridgeDeserialize(agent_ptr: *u8, realm_ptr: *u8, bytes: *u8, len: uint, flags: u32, out_val: *u8): i32 {
    if !ValidAlignedPtr(out_val, 8) || len == 0 || len > MaxCapiBytes || PtrAddr(bytes) == 0 { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: u64(flags), u64_arg2: 0, u64_arg3: 0, ptr_arg: realm_ptr, len_arg: len, ptr2: bytes, len2: 0, ptr3: out_val,
    ), BridgeDeserializeBody)
}

BridgeImageCaptureBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if arg.u64_arg != 0 || arg.u64_arg2 == 0 { return StInvalidArgument }
    if !ctx.w.VmStackEmpty() || ctx.w.HasPendingMicrotasks() { return StBusy }
    // C function pointers, native classes and other realms have no portable representation.
    if ctx.tables.realms.Len() != 1 || ctx.tables.host_fns.Len() != 0 || ctx.tables.classes.Len() != 0 {
        return StUnsupported
    }
    var sc := ctx.tables.a.Sub() else { return StOutOfMemory }
    defer sc.Free()
    image := ctx.w.CaptureSnapshot(&sc) else err {
        return match err {
            OutOfMemory { StOutOfMemory }
            _ { StUnsupported }
        }
    }
    return CallWriterFn(arg.u64_arg2, arg.ptr_arg, SliceDataPtr(image), Cast[uint](image.Len()))
}

BridgeImageCapture(agent_ptr: *u8, flags: u32, writer: *u8, ctx_ptr: *u8): i32 {
    if PtrAddr(writer) == 0 { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: u64(flags), u64_arg2: PtrAddr(writer), u64_arg3: 0, ptr_arg: ctx_ptr, len_arg: 0, ptr2: NullPtr(), len2: 0, ptr3: NullPtr(),
    ), BridgeImageCaptureBody)
}

// =========================================================================
// Inspector (CDP), Debugger, CPU Profiler, Heap Snapshot, Alloc Tracking
// =========================================================================

struct CapiCdpSink {
    send_fn: u64
    send_ctx: u64
}

impl inspector.CdpSink for CapiCdpSink {
    SendMessage(mut self, json_text: str) {
        if self.send_fn == 0 { return }
        b := json_text.AsBytes()
        CallSendFn(self.send_fn, VoidFromAddr(self.send_ctx), SliceDataPtr(b), Cast[uint](b.Len()))
    }
}

BridgeInspectorConnectBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr2, 8) || arg.u64_arg == 0 { return StInvalidArgument }
    if ctx.tables.cdp_connected { return StBusy }
    ctx.tables.cdp_connected = true
    ctx.tables.cdp_send_fn = arg.u64_arg
    ctx.tables.cdp_send_ctx = PtrAddr(arg.ptr_arg)
    ctx.tables.cdp_gen = ctx.tables.cdp_gen +% 1
    sidx := Cast[int](ctx.tables.cdp_gen % Cast[u64](TokenPoolCount))
    WriteAt[*u8](arg.ptr2, 0, RefToOpaquePtr(&GSessionTokenWords[sidx]))
    return StOk
}

BridgeInspectorConnect(agent_ptr: *u8, send_fn: *u8, ctx_ptr: *u8, out_session: *u8): i32 {
    if PtrAddr(send_fn) == 0 || !ValidAlignedPtr(out_session, 8) { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: PtrAddr(send_fn), u64_arg2: 0, u64_arg3: 0, ptr_arg: ctx_ptr, len_arg: 0, ptr2: out_session, len2: 0, ptr3: NullPtr(),
    ), BridgeInspectorConnectBody)
}

DispatchCdpInCtx(ctx: mut InsideCtx, sidx: int, msg_bytes: []u8): i32 {
    if !ctx.tables.cdp_connected { return StClosed }
    expected := Cast[int](ctx.tables.cdp_gen % Cast[u64](TokenPoolCount))
    if sidx != expected { return StClosed }
    msg_s := str.From(msg_bytes) else { return StInvalidArgument }
    prev_addr := PushCallbackInsideAddr(ctx)
    defer RelU64(&GCallbackInsideAddr, prev_addr)
    var sink := CapiCdpSink(send_fn: ctx.tables.cdp_send_fn, send_ctx: ctx.tables.cdp_send_ctx)
    ctx.tables.cdp.HandleMessage(mut *ctx.w, msg_s, mut sink)
    return StOk
}

HandleForeignInspectorDispatch(ctx: mut InsideCtx, sidx_u64: u64): i32 {
    var local_buf: [MaxInspBufBytes]u8 = [0; MaxInspBufBytes]
    n := LoadInspMsg(mut local_buf)
    if n <= 0 || n > MaxInspBufBytes { return StInvalidArgument }
    return DispatchCdpInCtx(ctx, Cast[int](sidx_u64), local_buf[0..n])
}

BridgeInspectorDispatchBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    return DispatchCdpInCtx(ctx, Cast[int](arg.u64_arg), ConstSlice[u8](arg.ptr_arg, arg.len_arg))
}

BridgeInspectorDispatch(session_ptr: *u8, msg: *u8, len: uint): i32 {
    sidx := FindSessionIdx(session_ptr)
    if sidx < 0 || len == 0 || len > Cast[uint](MaxInspBufBytes) || PtrAddr(msg) == 0 { return StInvalidArgument }
    if OnActiveCallbackStack() {
        aidx := Cast[int](AcqI32(&GCallbackAgentIdx))
        if aidx < 0 || aidx >= MaxAgentTokens { return StClosed }
        return WithInsideArgs(RefToOpaquePtr(&GAgentTokenWords[aidx]), InsideCallArg(
            u64_arg: Cast[u64](sidx), u64_arg2: 0, u64_arg3: 0, ptr_arg: msg, len_arg: len, ptr2: NullPtr(), len2: 0, ptr3: NullPtr(),
        ), BridgeInspectorDispatchBody)
    }
    if OnActiveAgentThread() { return StBusy }
    io := runtime.TaskIo() else { return StBusy }
    if !AcquireApiGate(io) { return StTerminated }
    defer ReleaseApiGate()
    StoreInspMsg(ConstSlice[u8](msg, len))
    return SendEngineCmdUnderGate(io, CmdInspectorDispatch, Cast[u64](sidx), -1, 0, DefaultClusterCfg(), DefaultAgentCfg(), true)
}

BridgeInspectorCloseBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    sidx := Cast[int](arg.u64_arg)
    if !ctx.tables.cdp_connected || sidx != Cast[int](ctx.tables.cdp_gen % Cast[u64](TokenPoolCount)) { return StClosed }
    ctx.tables.cdp_connected = false
    ctx.tables.cdp_send_fn = 0
    ctx.tables.cdp_send_ctx = 0
    return StOk
}

BridgeInspectorClose(session_ptr: *u8): i32 {
    sidx := FindSessionIdx(session_ptr)
    if sidx < 0 { return StInvalidArgument }
    if !OnActiveCallbackStack() { return StNotInside }
    aidx := Cast[int](AcqI32(&GCallbackAgentIdx))
    if aidx < 0 || aidx >= MaxAgentTokens { return StClosed }
    return WithInside(RefToOpaquePtr(&GAgentTokenWords[aidx]), Cast[u64](sidx), NullPtr(), BridgeInspectorCloseBody)
}

BridgeDebuggerAttachBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    _ = arg
    ctx.tables.dbg_attached = true
    ctx.tables.cdp.dbg.SetEnabled(true)
    return StOk
}

BridgeDebuggerAttach(agent_ptr: *u8): i32 {
    return WithInside(agent_ptr, 0, NullPtr(), BridgeDebuggerAttachBody)
}

BridgeDebuggerDetachBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    _ = arg
    ctx.tables.dbg_attached = false
    ctx.tables.cdp.dbg.SetEnabled(false)
    return StOk
}

BridgeDebuggerDetach(agent_ptr: *u8): i32 {
    return WithInside(agent_ptr, 0, NullPtr(), BridgeDebuggerDetachBody)
}

BridgeDebuggerSetBreakpointBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr2, 4) || arg.len_arg == 0 || arg.len_arg > MaxCapiBytes || PtrAddr(arg.ptr_arg) == 0 {
        return StInvalidArgument
    }
    if !ctx.tables.dbg_attached { return StClosed }
    url_s := str.From(ConstSlice[u8](arg.ptr_arg, arg.len_arg)) else { return StInvalidArgument }
    line1 := if arg.u64_arg == 0 { u32(1) } else { Trunc[u32](arg.u64_arg) }
    col1 := if arg.u64_arg2 == 0 { u32(1) } else { Trunc[u32](arg.u64_arg2) }
    bp := ctx.w.SetBreakpointByUrl(mut ctx.tables.cdp.dbg, url_s, line1, col1) else {
        return StInvalidArgument
    }
    WriteAt[u32](arg.ptr2, 0, bp.id)
    return StOk
}

BridgeDebuggerSetBreakpoint(agent_ptr: *u8, url: *u8, url_len: uint, line: u32, col: u32, out_id: *u8): i32 {
    if !ValidAlignedPtr(out_id, 4) || url_len == 0 || url_len > MaxCapiBytes || PtrAddr(url) == 0 { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: u64(line), u64_arg2: u64(col), u64_arg3: 0, ptr_arg: url, len_arg: url_len, ptr2: out_id, len2: 0, ptr3: NullPtr(),
    ), BridgeDebuggerSetBreakpointBody)
}

BridgeDebuggerRemoveBreakpointBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ctx.tables.dbg_attached { return StClosed }
    return if ctx.w.RemoveBreakpoint(mut ctx.tables.cdp.dbg, Trunc[u32](arg.u64_arg)) { StOk } else { StInvalidArgument }
}

BridgeDebuggerRemoveBreakpoint(agent_ptr: *u8, bp_id: u32): i32 {
    return WithInside(agent_ptr, u64(bp_id), NullPtr(), BridgeDebuggerRemoveBreakpointBody)
}

BridgeDebuggerStepBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ctx.tables.dbg_attached { return StClosed }
    mode := Trunc[u32](arg.u64_arg)
    if mode > 2 { return StInvalidArgument }
    act := if mode == 0 {
        octavian.DebugAction.StepInto
    } else if mode == 1 {
        octavian.DebugAction.StepOver
    } else {
        octavian.DebugAction.StepOut
    }
    ctx.tables.dbg_step_mode = mode
    ctx.tables.cdp.SetPendingAction(some(act))
    return StOk
}

BridgeDebuggerStep(agent_ptr: *u8, mode: u32): i32 {
    if mode > 2 { return StInvalidArgument }
    return WithInside(agent_ptr, u64(mode), NullPtr(), BridgeDebuggerStepBody)
}

BridgeDebuggerResumeBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    _ = arg
    if !ctx.tables.dbg_attached { return StClosed }
    ctx.tables.dbg_step_mode = 0
    ctx.tables.cdp.SetPendingAction(some(octavian.DebugAction.Continue))
    return StOk
}

BridgeDebuggerResume(agent_ptr: *u8): i32 {
    return WithInside(agent_ptr, 0, NullPtr(), BridgeDebuggerResumeBody)
}

BridgeProfilerStartBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    us := Trunc[u32](arg.u64_arg)
    if us > 0 { ctx.tables.cdp.dbg.meta.cpu_sampling_interval_us = u64(us) }
    octavian.StartCpuProfilerMeta(&*ctx.w.EnvMut(), mut ctx.tables.cdp.dbg.meta)
    return StOk
}

BridgeProfilerStart(agent_ptr: *u8, interval_us: u32): i32 {
    return WithInside(agent_ptr, u64(interval_us), NullPtr(), BridgeProfilerStartBody)
}

BridgeProfilerStopBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if arg.u64_arg == 0 { return StInvalidArgument }
    var sc := ctx.tables.a.Sub() else { return StOutOfMemory }
    defer sc.Free()
    prof_json := octavian.StopCpuProfilerJsonMeta(&*ctx.w.EnvMut(), mut ctx.tables.cdp.dbg.meta, &sc) else {
        return StOutOfMemory
    }
    b := prof_json.AsBytes()
    return CallWriterFn(arg.u64_arg, arg.ptr_arg, SliceDataPtr(b), Cast[uint](b.Len()))
}

BridgeProfilerStop(agent_ptr: *u8, writer: *u8, ctx_ptr: *u8): i32 {
    if PtrAddr(writer) == 0 { return StInvalidArgument }
    return WithInside(agent_ptr, PtrAddr(writer), ctx_ptr, BridgeProfilerStopBody)
}

BridgeHeapSnapshotBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if arg.u64_arg == 0 { return StInvalidArgument }
    var sc := ctx.tables.a.Sub() else { return StOutOfMemory }
    defer sc.Free()
    var out := List[u8].New(&sc)
    ctx.w.CaptureHeapSnapshotBytes(&sc, mut out) else { return StOutOfMemory }
    b := out.Items()
    return CallWriterFn(arg.u64_arg, arg.ptr_arg, SliceDataPtr(b), Cast[uint](b.Len()))
}

BridgeHeapSnapshot(agent_ptr: *u8, writer: *u8, ctx_ptr: *u8): i32 {
    if PtrAddr(writer) == 0 { return StInvalidArgument }
    return WithInside(agent_ptr, PtrAddr(writer), ctx_ptr, BridgeHeapSnapshotBody)
}

BridgeAllocTrackingBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    _ = ctx.w.SetAllocTracking(arg.u64_arg != 0)
    return StOk
}

BridgeAllocTracking(agent_ptr: *u8, enable: u8): i32 {
    return WithInside(agent_ptr, u64(enable), NullPtr(), BridgeAllocTrackingBody)
}

const NsPerTraceMicrosecond: u64 = 1000

BridgeAgentTraceCountersBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    var sc := ctx.tables.a.Sub() else { return StOutOfMemory }
    defer sc.Free()
    stats := ctx.w.AgentStatsSnapshot()
    // Use logical engine and agent ids so samples can be concatenated without exposing addresses.
    engine := FindEngineIdx(VoidFromAddr(AcqU64(&GActiveEngineTokenAddr)))
    payload := sc.Fmt(
        "{{\"traceEvents\":[{{\"name\":\"octavian.agent\",\"cat\":\"octavian\",\"ph\":\"C\",\"ts\":{ts},\"pid\":{engine},\"tid\":{agent},\"args\":{{\"collections\":{gc},\"externalBuffers\":{ext},\"pendingMicrotasks\":{jobs},\"nativeClasses\":{classes}}}}}]}}",
        (ts: octavian.MonotonicNowNs() / NsPerTraceMicrosecond, engine: engine, agent: ctx.agent_gen, gc: stats.collections,
            ext: stats.live_ext_buffers, jobs: stats.pending_microtasks, classes: stats.native_classes),
    ) else { return StOutOfMemory }
    bytes := payload.AsBytes()
    return CallWriterFn(arg.u64_arg, arg.ptr_arg, SliceDataPtr(bytes), Cast[uint](bytes.Len()))
}

BridgeAgentTraceCounters(agent_ptr: *u8, writer: *u8, ctx_ptr: *u8): i32 {
    if PtrAddr(writer) == 0 { return StInvalidArgument }
    return WithInside(agent_ptr, PtrAddr(writer), ctx_ptr, BridgeAgentTraceCountersBody)
}
