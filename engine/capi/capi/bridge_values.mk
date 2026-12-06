// Why: Implements the C ABI bridge for handle scopes, value classification/equality/coercion, strong and weak globals, strings, symbols, BigInts, and JS exceptions/errors.
// What: `BridgeScope*`, `BridgeValueKind`, `BridgeSameValue`, `BridgeStrictEquals`, `BridgeLooseEquals`, `BridgeTo*`, `BridgeGlobal*`, `BridgeString*`, `BridgeSymbolNew`, `BridgeBigInt*`, `BridgeThrow`, `BridgeTakeException`, `BridgeExceptionPending`, and `BridgeError*`.
// How: Runs each operation inside `WithInside` via `*Body` callbacks, keeping all JS values wrapped in scope-checked handles and returning typed status codes on errors or thrown exceptions.

import octavian
import std.runtime

// =========================================================================
// Scopes
// =========================================================================

BridgeScopeOpenBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 8) { return StInvalidArgument }
    r := ctx.area.OpenScope(mut *ctx.w)
    if r.status != StOk { return r.status }
    WriteAt[u64](arg.ptr_arg, 0, r.id)
    WriteAt[u64](arg.ptr_arg, 8, r.generation)
    return StOk
}

BridgeScopeOpen(agent_ptr: *u8, out_scope: *u8): i32 {
    if !ValidAlignedPtr(out_scope, 8) { return StInvalidArgument }
    return WithInside(agent_ptr, 0, out_scope, BridgeScopeOpenBody)
}

BridgeScopeCloseBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 8) { return StInvalidArgument }
    id := ReadAt[u64](arg.ptr_arg, 0)
    gen_v := ReadAt[u64](arg.ptr_arg, 8)
    st := ctx.area.CloseScope(mut *ctx.w, id, gen_v)
    WriteAt[u64](arg.ptr_arg, 0, 0)
    WriteAt[u64](arg.ptr_arg, 8, 0)
    return st
}

BridgeScopeClose(agent_ptr: *u8, scope_ptr: *u8): i32 {
    if !ValidAlignedPtr(scope_ptr, 8) { return StInvalidArgument }
    return WithInside(agent_ptr, 0, scope_ptr, BridgeScopeCloseBody)
}

BridgeScopeEscapeBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 8) || !ValidAlignedPtr(arg.ptr2, 8) { return StInvalidArgument }
    id := ReadAt[u64](arg.ptr_arg, 0)
    gen_v := ReadAt[u64](arg.ptr_arg, 8)
    r := ctx.area.Escape(mut *ctx.w, id, gen_v, arg.u64_arg)
    if r.status != StOk { return r.status }
    WriteAt[u64](arg.ptr2, 0, r.out_h)
    return StOk
}

BridgeScopeEscape(agent_ptr: *u8, scope_ptr: *u8, val: u64, out_val: *u8): i32 {
    if !ValidAlignedPtr(scope_ptr, 8) || !ValidAlignedPtr(out_val, 8) { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: val, u64_arg2: 0, u64_arg3: 0, ptr_arg: scope_ptr, len_arg: 0, ptr2: out_val, len2: 0, ptr3: NullPtr(),
    ), BridgeScopeEscapeBody)
}

// =========================================================================
// Value Kind, Equality, & Conversions
// =========================================================================

BridgeValueKindBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 4) { return StInvalidArgument }
    v := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    WriteAt[u32](arg.ptr_arg, 0, Cast[u32](ctx.w.ValueKind(v)))
    return StOk
}

BridgeValueKind(agent_ptr: *u8, val: u64, out_kind: *u8): i32 {
    if !ValidAlignedPtr(out_kind, 4) { return StInvalidArgument }
    return WithInside(agent_ptr, val, out_kind, BridgeValueKindBody)
}

BridgeSameValueBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if PtrAddr(arg.ptr_arg) == 0 { return StInvalidArgument }
    va := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    vb := ctx.area.Unwrap(&*ctx.w, arg.u64_arg2) else { return StWrongAgent }
    eq := ctx.w.SameValueBool(va, vb) else { return StOutOfMemory }
    WriteAt[u8](arg.ptr_arg, 0, if eq { 1 } else { 0 })
    return StOk
}

BridgeSameValue(agent_ptr: *u8, a: u64, b: u64, out_bool: *u8): i32 {
    if PtrAddr(out_bool) == 0 { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: a, u64_arg2: b, u64_arg3: 0, ptr_arg: out_bool, len_arg: 0, ptr2: NullPtr(), len2: 0, ptr3: NullPtr(),
    ), BridgeSameValueBody)
}

BridgeStrictEqualsBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if PtrAddr(arg.ptr_arg) == 0 { return StInvalidArgument }
    va := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    vb := ctx.area.Unwrap(&*ctx.w, arg.u64_arg2) else { return StWrongAgent }
    eq := ctx.w.StrictEqualsBool(va, vb) else err { return EvalErrToStatus(ctx, err) }
    WriteAt[u8](arg.ptr_arg, 0, if eq { 1 } else { 0 })
    return StOk
}

BridgeStrictEquals(agent_ptr: *u8, a: u64, b: u64, out_bool: *u8): i32 {
    if PtrAddr(out_bool) == 0 { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: a, u64_arg2: b, u64_arg3: 0, ptr_arg: out_bool, len_arg: 0, ptr2: NullPtr(), len2: 0, ptr3: NullPtr(),
    ), BridgeStrictEqualsBody)
}

BridgeLooseEqualsBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if PtrAddr(arg.ptr_arg) == 0 { return StInvalidArgument }
    va := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    vb := ctx.area.Unwrap(&*ctx.w, arg.u64_arg2) else { return StWrongAgent }
    eq := ctx.w.LooseEqualsBool(va, vb) else err { return EvalErrToStatus(ctx, err) }
    WriteAt[u8](arg.ptr_arg, 0, if eq { 1 } else { 0 })
    return StOk
}

BridgeLooseEquals(agent_ptr: *u8, a: u64, b: u64, out_bool: *u8): i32 {
    if PtrAddr(out_bool) == 0 { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: a, u64_arg2: b, u64_arg3: 0, ptr_arg: out_bool, len_arg: 0, ptr2: NullPtr(), len2: 0, ptr3: NullPtr(),
    ), BridgeLooseEqualsBody)
}

BridgeToBooleanBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if PtrAddr(arg.ptr_arg) == 0 { return StInvalidArgument }
    v := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    WriteAt[u8](arg.ptr_arg, 0, if ctx.w.ToBooleanVal(v) { 1 } else { 0 })
    return StOk
}

BridgeToBoolean(agent_ptr: *u8, val: u64, out_bool: *u8): i32 {
    if PtrAddr(out_bool) == 0 { return StInvalidArgument }
    return WithInside(agent_ptr, val, out_bool, BridgeToBooleanBody)
}

BridgeToNumberBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 8) { return StInvalidArgument }
    v := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    nv := ctx.w.ToNumberVal(v) else err { return EvalErrToStatus(ctx, err) }
    w := ctx.area.Wrap(mut *ctx.w, nv)
    if w.status != StOk { return w.status }
    WriteAt[u64](arg.ptr_arg, 0, w.out_h)
    return StOk
}

BridgeToNumber(agent_ptr: *u8, val: u64, out_val: *u8): i32 {
    if !ValidAlignedPtr(out_val, 8) { return StInvalidArgument }
    return WithInside(agent_ptr, val, out_val, BridgeToNumberBody)
}

BridgeToInt32Body(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 4) { return StInvalidArgument }
    v := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    iv := ctx.w.ToInt32Val(v) else err { return EvalErrToStatus(ctx, err) }
    WriteAt[i32](arg.ptr_arg, 0, iv)
    return StOk
}

BridgeToInt32(agent_ptr: *u8, val: u64, out_i32: *u8): i32 {
    if !ValidAlignedPtr(out_i32, 4) { return StInvalidArgument }
    return WithInside(agent_ptr, val, out_i32, BridgeToInt32Body)
}

BridgeToBigIntBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 8) { return StInvalidArgument }
    v := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    bv := ctx.w.ToBigIntVal(v) else err { return EvalErrToStatus(ctx, err) }
    w := ctx.area.Wrap(mut *ctx.w, bv)
    if w.status != StOk { return w.status }
    WriteAt[u64](arg.ptr_arg, 0, w.out_h)
    return StOk
}

BridgeToBigInt(agent_ptr: *u8, val: u64, out_val: *u8): i32 {
    if !ValidAlignedPtr(out_val, 8) { return StInvalidArgument }
    return WithInside(agent_ptr, val, out_val, BridgeToBigIntBody)
}

BridgeToStringBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 8) { return StInvalidArgument }
    v := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    sv := ctx.w.ToStringVal(v) else err { return EvalErrToStatus(ctx, err) }
    w := ctx.area.Wrap(mut *ctx.w, sv)
    if w.status != StOk { return w.status }
    WriteAt[u64](arg.ptr_arg, 0, w.out_h)
    return StOk
}

BridgeToString(agent_ptr: *u8, val: u64, out_val: *u8): i32 {
    if !ValidAlignedPtr(out_val, 8) { return StInvalidArgument }
    return WithInside(agent_ptr, val, out_val, BridgeToStringBody)
}

BridgeToObjectBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 8) { return StInvalidArgument }
    v := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    ov := ctx.w.ToObjectVal(v) else err { return EvalErrToStatus(ctx, err) }
    w := ctx.area.Wrap(mut *ctx.w, ov)
    if w.status != StOk { return w.status }
    WriteAt[u64](arg.ptr_arg, 0, w.out_h)
    return StOk
}

BridgeToObject(agent_ptr: *u8, val: u64, out_val: *u8): i32 {
    if !ValidAlignedPtr(out_val, 8) { return StInvalidArgument }
    return WithInside(agent_ptr, val, out_val, BridgeToObjectBody)
}

BridgeToPropertyKeyBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 8) { return StInvalidArgument }
    v := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    kv := ctx.w.ToPropertyKeyVal(v) else err { return EvalErrToStatus(ctx, err) }
    w := ctx.area.Wrap(mut *ctx.w, kv)
    if w.status != StOk { return w.status }
    WriteAt[u64](arg.ptr_arg, 0, w.out_h)
    return StOk
}

BridgeToPropertyKey(agent_ptr: *u8, val: u64, out_val: *u8): i32 {
    if !ValidAlignedPtr(out_val, 8) { return StInvalidArgument }
    return WithInside(agent_ptr, val, out_val, BridgeToPropertyKeyBody)
}

// =========================================================================
// Strong & Weak Globals
// =========================================================================

BridgeGlobalNewBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 8) { return StInvalidArgument }
    r := ctx.area.NewGlobal(mut *ctx.w, arg.u64_arg)
    if r.status != StOk { return r.status }
    WriteAt[u64](arg.ptr_arg, 0, r.out_g)
    return StOk
}

BridgeGlobalNew(agent_ptr: *u8, val: u64, out_global: *u8): i32 {
    if !ValidAlignedPtr(out_global, 8) { return StInvalidArgument }
    return WithInside(agent_ptr, val, out_global, BridgeGlobalNewBody)
}

BridgeGlobalNewWeakBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 8) { return StInvalidArgument }
    r := ctx.area.NewWeakGlobal(mut *ctx.w, arg.u64_arg, arg.u64_arg2, arg.u64_arg3)
    if r.status != StOk { return r.status }
    WriteAt[u64](arg.ptr_arg, 0, r.out_g)
    return StOk
}

BridgeGlobalNewWeak(agent_ptr: *u8, val: u64, on_collect: *u8, ctx_ptr: *u8, out_global: *u8): i32 {
    if !ValidAlignedPtr(out_global, 8) { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: val, u64_arg2: PtrAddr(on_collect), u64_arg3: PtrAddr(ctx_ptr),
        ptr_arg: out_global, len_arg: 0, ptr2: NullPtr(), len2: 0, ptr3: NullPtr(),
    ), BridgeGlobalNewWeakBody)
}

BridgeGlobalGetBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 8) { return StInvalidArgument }
    r := ctx.area.GetGlobal(mut *ctx.w, arg.u64_arg)
    if r.status != StOk { return r.status }
    WriteAt[u64](arg.ptr_arg, 0, r.out_h)
    return StOk
}

BridgeGlobalGet(agent_ptr: *u8, global_val: u64, out_val: *u8): i32 {
    if !ValidAlignedPtr(out_val, 8) { return StInvalidArgument }
    return WithInside(agent_ptr, global_val, out_val, BridgeGlobalGetBody)
}

BridgeGlobalFreeBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    return ctx.area.FreeGlobal(mut *ctx.w, arg.u64_arg)
}

BridgeGlobalFree(agent_ptr: *u8, global_val: u64): i32 {
    if OnActiveCallbackStack() {
        return WithInside(agent_ptr, global_val, NullPtr(), BridgeGlobalFreeBody)
    }
    if OnActiveAgentThread() { return StBusy }
    chk := IsAgentLiveLockFree(agent_ptr)
    if chk.st != StOk { return if chk.st == StTerminated { StClosed } else { chk.st } }
    io := runtime.TaskIo() else { return StBusy }
    return SendEngineCmdAndWait(io, CmdFreeGlobal, global_val, chk.idx, chk.agen, DefaultClusterCfg(), DefaultAgentCfg(), true)
}

// =========================================================================
// Strings
// =========================================================================

BridgeStringNewUtf8Body(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr2, 8) { return StInvalidArgument }
    if arg.len_arg > MaxCapiBytes || (arg.len_arg > 0 && PtrAddr(arg.ptr_arg) == 0) { return StInvalidArgument }
    sv := ctx.w.NewStringUtf8(ConstSlice[u8](arg.ptr_arg, arg.len_arg)) else { return StOutOfMemory }
    w := ctx.area.Wrap(mut *ctx.w, sv)
    if w.status != StOk { return w.status }
    WriteAt[u64](arg.ptr2, 0, w.out_h)
    return StOk
}

BridgeStringNewUtf8(agent_ptr: *u8, bytes: *u8, len: uint, out_val: *u8): i32 {
    if !ValidAlignedPtr(out_val, 8) || len > MaxCapiBytes || (len > 0 && PtrAddr(bytes) == 0) { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: 0, u64_arg2: 0, u64_arg3: 0, ptr_arg: bytes, len_arg: len, ptr2: out_val, len2: 0, ptr3: NullPtr(),
    ), BridgeStringNewUtf8Body)
}

BridgeStringNewWtf8Body(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr2, 8) { return StInvalidArgument }
    if arg.len_arg > MaxCapiBytes || (arg.len_arg > 0 && PtrAddr(arg.ptr_arg) == 0) { return StInvalidArgument }
    match ctx.w.NewStringWtf8(ConstSlice[u8](arg.ptr_arg, arg.len_arg)) {
        octavian.CapiWtf8Result.Ok(val: sv) {
            w := ctx.area.Wrap(mut *ctx.w, sv)
            if w.status != StOk { return w.status }
            WriteAt[u64](arg.ptr2, 0, w.out_h)
            return StOk
        }
        octavian.CapiWtf8Result.Invalid { return StInvalidArgument }
        octavian.CapiWtf8Result.Oom { return StOutOfMemory }
    }
}

BridgeStringNewWtf8(agent_ptr: *u8, bytes: *u8, len: uint, out_val: *u8): i32 {
    if !ValidAlignedPtr(out_val, 8) || len > MaxCapiBytes || (len > 0 && PtrAddr(bytes) == 0) { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: 0, u64_arg2: 0, u64_arg3: 0, ptr_arg: bytes, len_arg: len, ptr2: out_val, len2: 0, ptr3: NullPtr(),
    ), BridgeStringNewWtf8Body)
}

BridgeStringNewUtf16Body(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr2, 8) { return StInvalidArgument }
    if arg.len_arg > MaxCapiBytes / 2 || (arg.len_arg > 0 && !ValidAlignedPtr(arg.ptr_arg, 2)) { return StInvalidArgument }
    sv := ctx.w.NewStringUtf16(ConstSlice[u16](arg.ptr_arg, arg.len_arg)) else { return StOutOfMemory }
    w := ctx.area.Wrap(mut *ctx.w, sv)
    if w.status != StOk { return w.status }
    WriteAt[u64](arg.ptr2, 0, w.out_h)
    return StOk
}

BridgeStringNewUtf16(agent_ptr: *u8, units: *u8, len: uint, out_val: *u8): i32 {
    if !ValidAlignedPtr(out_val, 8) || len > MaxCapiBytes / 2 || (len > 0 && !ValidAlignedPtr(units, 2)) { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: 0, u64_arg2: 0, u64_arg3: 0, ptr_arg: units, len_arg: len, ptr2: out_val, len2: 0, ptr3: NullPtr(),
    ), BridgeStringNewUtf16Body)
}

BridgeStringLengthBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 8) { return StInvalidArgument }
    v := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    n := ctx.w.StringLength(v) else { return StInvalidArgument }
    WriteAt[uint](arg.ptr_arg, 0, Cast[uint](n))
    return StOk
}

BridgeStringLength(agent_ptr: *u8, val: u64, out_len: *u8): i32 {
    if !ValidAlignedPtr(out_len, 8) { return StInvalidArgument }
    return WithInside(agent_ptr, val, out_len, BridgeStringLengthBody)
}

BridgeStringViewBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 8) || !ValidAlignedPtr(arg.ptr2, 8) { return StInvalidArgument }
    v := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    if !octavian.IsWordString(v) { return StInvalidArgument }
    va := ctx.area.ViewArena()
    sv_opt := ctx.w.StringViewBytes(v, va) else { return StOutOfMemory }
    sv := sv_opt else { return StInvalidArgument }
    bs := match sv {
        octavian.CapiStrView.Borrowed(bytes: b) { b }
        octavian.CapiStrView.Copied(bytes: b) { b }
    }
    WriteAt[*u8](arg.ptr_arg, 0, SliceDataPtr(bs))
    WriteAt[uint](arg.ptr2, 0, Cast[uint](bs.Len()))
    return StOk
}

BridgeStringView(agent_ptr: *u8, val: u64, out_bytes: *u8, out_len: *u8): i32 {
    if !ValidAlignedPtr(out_bytes, 8) || !ValidAlignedPtr(out_len, 8) { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: val, u64_arg2: 0, u64_arg3: 0, ptr_arg: out_bytes, len_arg: 0, ptr2: out_len, len2: 0, ptr3: NullPtr(),
    ), BridgeStringViewBody)
}

BridgeStringCopyUtf16Body(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr2, 8) { return StInvalidArgument }
    if arg.len_arg > MaxCapiBytes / 2 || (arg.len_arg > 0 && !ValidAlignedPtr(arg.ptr_arg, 2)) { return StInvalidArgument }
    v := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    if !octavian.IsWordString(v) { return StInvalidArgument }
    dst := MutSlice[u16](arg.ptr_arg, arg.len_arg)
    total := ctx.w.StringCopyUtf16(v, dst) else { return StInvalidArgument }
    WriteAt[uint](arg.ptr2, 0, Cast[uint](total))
    return StOk
}

BridgeStringCopyUtf16(agent_ptr: *u8, val: u64, buf: *u8, cap: uint, out_len: *u8): i32 {
    if !ValidAlignedPtr(out_len, 8) || cap > MaxCapiBytes / 2 || (cap > 0 && !ValidAlignedPtr(buf, 2)) { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: val, u64_arg2: 0, u64_arg3: 0, ptr_arg: buf, len_arg: cap, ptr2: out_len, len2: 0, ptr3: NullPtr(),
    ), BridgeStringCopyUtf16Body)
}

// =========================================================================
// Symbol & BigInt
// =========================================================================

BridgeSymbolNewBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 8) { return StInvalidArgument }
    desc := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    sym := ctx.w.NewSymbolValue(desc) else err { return EvalErrToStatus(ctx, err) }
    w := ctx.area.Wrap(mut *ctx.w, sym)
    if w.status != StOk { return w.status }
    WriteAt[u64](arg.ptr_arg, 0, w.out_h)
    return StOk
}

BridgeSymbolNew(agent_ptr: *u8, desc: u64, out_val: *u8): i32 {
    if !ValidAlignedPtr(out_val, 8) { return StInvalidArgument }
    return WithInside(agent_ptr, desc, out_val, BridgeSymbolNewBody)
}

BridgeBigIntNewBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr2, 8) { return StInvalidArgument }
    if arg.len_arg > MaxCapiArgs || (arg.len_arg > 0 && !ValidAlignedPtr(arg.ptr_arg, 8)) { return StInvalidArgument }
    limbs := ConstSlice[u64](arg.ptr_arg, arg.len_arg)
    sign: i32 = if arg.u64_arg == 2 { -1 } else if arg.u64_arg == 1 { 1 } else { 0 }
    bi := ctx.w.NewBigIntValue(sign, limbs) else err { return EvalErrToStatus(ctx, err) }
    w := ctx.area.Wrap(mut *ctx.w, bi)
    if w.status != StOk { return w.status }
    WriteAt[u64](arg.ptr2, 0, w.out_h)
    return StOk
}

BridgeBigIntNew(agent_ptr: *u8, sign: i32, limbs: *u8, count: uint, out_val: *u8): i32 {
    if !ValidAlignedPtr(out_val, 8) || count > MaxCapiArgs || (count > 0 && !ValidAlignedPtr(limbs, 8)) { return StInvalidArgument }
    sign_enc: u64 = if sign < 0 { 2 } else if sign > 0 { 1 } else { 0 }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: sign_enc, u64_arg2: 0, u64_arg3: 0, ptr_arg: limbs, len_arg: count, ptr2: out_val, len2: 0, ptr3: NullPtr(),
    ), BridgeBigIntNewBody)
}

BridgeBigIntReadBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 4) || !ValidAlignedPtr(arg.ptr3, 8) { return StInvalidArgument }
    if arg.len_arg > MaxCapiArgs || (arg.len_arg > 0 && !ValidAlignedPtr(arg.ptr2, 8)) { return StInvalidArgument }
    v := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    dst := MutSlice[u64](arg.ptr2, arg.len_arg)
    got := ctx.w.ReadBigIntValue(v, dst) else { return StInvalidArgument }
    WriteAt[i32](arg.ptr_arg, 0, got.sign)
    WriteAt[uint](arg.ptr3, 0, Cast[uint](got.total_limbs))
    return StOk
}

BridgeBigIntRead(agent_ptr: *u8, val: u64, out_sign: *u8, limbs: *u8, cap: uint, out_count: *u8): i32 {
    if !ValidAlignedPtr(out_sign, 4) || !ValidAlignedPtr(out_count, 8) { return StInvalidArgument }
    if cap > MaxCapiArgs || (cap > 0 && !ValidAlignedPtr(limbs, 8)) { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: val, u64_arg2: 0, u64_arg3: 0, ptr_arg: out_sign, len_arg: cap, ptr2: limbs, len2: 0, ptr3: out_count,
    ), BridgeBigIntReadBody)
}

// =========================================================================
// Exceptions & Errors
// =========================================================================

BridgeThrowBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    v := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    ctx.w.SetPendingException(v)
    return StOk
}

BridgeThrow(agent_ptr: *u8, val: u64): i32 {
    return WithInside(agent_ptr, val, NullPtr(), BridgeThrowBody)
}

BridgeTakeExceptionBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 8) { return StInvalidArgument }
    exc := ctx.w.TakeException()
    w := ctx.area.Wrap(mut *ctx.w, exc)
    if w.status != StOk { return w.status }
    WriteAt[u64](arg.ptr_arg, 0, w.out_h)
    return StOk
}

BridgeTakeException(agent_ptr: *u8, out_val: *u8): i32 {
    if !ValidAlignedPtr(out_val, 8) { return StInvalidArgument }
    return WithInside(agent_ptr, 0, out_val, BridgeTakeExceptionBody)
}

BridgeExceptionPendingBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if PtrAddr(arg.ptr_arg) == 0 { return StInvalidArgument }
    WriteAt[u8](arg.ptr_arg, 0, if ctx.w.HasPendingException() { 1 } else { 0 })
    return StOk
}

BridgeExceptionPending(agent_ptr: *u8, out_bool: *u8): i32 {
    if PtrAddr(out_bool) == 0 { return StInvalidArgument }
    return WithInside(agent_ptr, 0, out_bool, BridgeExceptionPendingBody)
}

BridgeErrorNewBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr2, 8) { return StInvalidArgument }
    if arg.len_arg > MaxCapiBytes || (arg.len_arg > 0 && PtrAddr(arg.ptr_arg) == 0) { return StInvalidArgument }
    kind := Trunc[u32](arg.u64_arg)
    if kind > 7 { return StInvalidArgument }
    ev := ctx.w.NewErrorValue(kind, ConstSlice[u8](arg.ptr_arg, arg.len_arg)) else err { return EvalErrToStatus(ctx, err) }
    w := ctx.area.Wrap(mut *ctx.w, ev)
    if w.status != StOk { return w.status }
    WriteAt[u64](arg.ptr2, 0, w.out_h)
    return StOk
}

BridgeErrorNew(agent_ptr: *u8, kind: u32, msg: *u8, len: uint, out_val: *u8): i32 {
    if !ValidAlignedPtr(out_val, 8) || kind > 7 || len > MaxCapiBytes || (len > 0 && PtrAddr(msg) == 0) { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: u64(kind), u64_arg2: 0, u64_arg3: 0, ptr_arg: msg, len_arg: len, ptr2: out_val, len2: 0, ptr3: NullPtr(),
    ), BridgeErrorNewBody)
}

BridgeErrorMessageBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr2, 8) { return StInvalidArgument }
    if arg.len_arg > MaxCapiBytes || (arg.len_arg > 0 && PtrAddr(arg.ptr_arg) == 0) { return StInvalidArgument }
    v := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    var sc := ctx.tables.a.Sub() else { return StOutOfMemory }
    defer sc.Free()
    msg := ctx.w.FormatErrorMessage(&sc, v) else { return StOutOfMemory }
    mb := msg.AsBytes()
    dst := MutSlice[u8](arg.ptr_arg, arg.len_arg)
    n := if mb.Len() < dst.Len() { mb.Len() } else { dst.Len() }
    for i in 0..n { dst[i] = mb[i] }
    WriteAt[uint](arg.ptr2, 0, Cast[uint](mb.Len()))
    return StOk
}

BridgeErrorMessage(agent_ptr: *u8, val: u64, buf: *u8, cap: uint, out_len: *u8): i32 {
    if !ValidAlignedPtr(out_len, 8) || cap > MaxCapiBytes || (cap > 0 && PtrAddr(buf) == 0) { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: val, u64_arg2: 0, u64_arg3: 0, ptr_arg: buf, len_arg: cap, ptr2: out_len, len2: 0, ptr3: NullPtr(),
    ), BridgeErrorMessageBody)
}
