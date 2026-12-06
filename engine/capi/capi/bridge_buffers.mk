// Why: Implements the C ABI bridge for zero-copy `ArrayBuffer`, external `ArrayBuffer` finalization, tear-free `SharedArrayBuffer` atomics, `TypedArray`, and `DataView`.
// What: `BridgeArrayBuffer*`, `BridgePollBufferFinalizers`, `BridgeSharedArrayBufferNew`, `BridgeSharedLoad`/`BridgeSharedStore`/`BridgeSharedCas`, `BridgeTypedArray*`, and `BridgeDataViewNew`.
// How: Tracks external C buffer registrations in `AgentTables.ext_bufs` and runs `oct_free_fn` exact-once via `PopExtBufFinalizerInCtx` on detach, GC finalization, or agent teardown after dropping `mut InsideCtx`.

import std.dyn

struct ExtBufPopArg {
    ctx_word: u64
    out_fn: *u8
    out_ctx: *u8
    out_bytes: *u8
    out_len: *u8
}

// Leaf extraction dropping `mut InsideCtx` before invoking C `oct_free_fn`.
PopExtBufFinalizerInCtx(ctx: mut InsideCtx, ta: ExtBufPopArg): i32 {
    idx := Cast[int](ta.ctx_word -% 1)
    if idx < 0 || idx >= ctx.tables.ext_bufs.Len() { return StOk }
    e := ctx.tables.ext_bufs[idx]
    if !e.active || e.finalized { return StOk }
    ctx.tables.ext_bufs[idx].finalized = true
    ctx.tables.ext_bufs[idx].active = false
    WriteAt[u64](ta.out_fn, 0, e.c_free_fn)
    WriteAt[u64](ta.out_ctx, 0, e.c_ctx)
    WriteAt[u64](ta.out_bytes, 0, e.c_bytes_addr)
    WriteAt[uint](ta.out_len, 0, e.c_len)
    return StOk
}

// Global-free trampoline invoked exact-once by `octavian.Inside.ext_buffers` on detach / Halo GC / teardown.
// `ctx_word` is the 1-based index into the active agent's `AgentTables.ext_bufs`.
CapiExtBufferFinalizer(host: ?dyn.SharedRef, ctx_word: u64, byte_len: u64) {
    _ = host
    _ = byte_len
    if ctx_word == 0 { return }
    ctx_addr := AcqU64(&GCallbackInsideAddr)
    if ctx_addr == 0 { return }
    var fn_addr: u64 = 0
    var c_ctx: u64 = 0
    var c_bytes: u64 = 0
    var c_len: uint = 0
    ta := ExtBufPopArg(
        ctx_word: ctx_word,
        out_fn: VoidFromAddr(AddrOfMut(mut fn_addr)),
        out_ctx: VoidFromAddr(AddrOfMut(mut c_ctx)),
        out_bytes: VoidFromAddr(AddrOfMut(mut c_bytes)),
        out_len: VoidFromAddr(AddrOfMut(mut c_len)),
    )
    _ = CallMutFromAddr[InsideCtx, ExtBufPopArg](Trunc[uint](ctx_addr), ta, PopExtBufFinalizerInCtx)
    if fn_addr != 0 {
        CallFreeFn(fn_addr, VoidFromAddr(c_ctx), VoidFromAddr(c_bytes), c_len)
    }
}

BridgeArrayBufferNewBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 8) { return StInvalidArgument }
    ab := ctx.w.NewArrayBufferWithMax(arg.u64_arg, arg.u64_arg2) else err { return EvalErrToStatus(ctx, err) }
    w := ctx.area.Wrap(mut *ctx.w, ab)
    if w.status != StOk { return w.status }
    WriteAt[u64](arg.ptr_arg, 0, w.out_h)
    return StOk
}

BridgeArrayBufferNew(agent_ptr: *u8, len: uint, max_len: uint, out_val: *u8): i32 {
    if !ValidAlignedPtr(out_val, 8) || len > MaxCapiBytes || max_len > MaxCapiBytes || (max_len != 0 && len > max_len) { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: u64(len), u64_arg2: u64(max_len), u64_arg3: 0, ptr_arg: out_val, len_arg: 0, ptr2: NullPtr(), len2: 0, ptr3: NullPtr(),
    ), BridgeArrayBufferNewBody)
}

BridgeArrayBufferNewExternalBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr3, 8) { return StInvalidArgument }
    if arg.len_arg > MaxCapiBytes || (arg.len_arg > 0 && PtrAddr(arg.ptr_arg) == 0) { return StInvalidArgument }
    if !ctx.area.HasSlotCapacity(1) { return StOutOfMemory }
    src_bytes := ConstSlice[u8](arg.ptr_arg, arg.len_arg)
    entry_idx := ctx.tables.ext_bufs.Len()
    ctx.tables.ext_bufs.Push(CExtBufEntry(
        active: true,
        finalized: false,
        c_bytes_addr: PtrAddr(arg.ptr_arg),
        c_len: arg.len_arg,
        c_free_fn: arg.u64_arg,
        c_ctx: arg.u64_arg2,
    )) else { return StOutOfMemory }
    ctx_word := Cast[u64](entry_idx + 1)
    ab := ctx.w.NewExternalArrayBuffer(src_bytes, none, ctx_word, some(CapiExtBufferFinalizer)) else err {
        ctx.tables.ext_bufs[entry_idx].active = false
        ctx.tables.ext_bufs[entry_idx].finalized = true
        ctx.tables.ext_bufs[entry_idx].c_free_fn = 0
        return EvalErrToStatus(ctx, err)
    }
    w := ctx.area.Wrap(mut *ctx.w, ab)
    if w.status != StOk {
        ctx.tables.ext_bufs[entry_idx].active = false
        ctx.tables.ext_bufs[entry_idx].finalized = true
        ctx.tables.ext_bufs[entry_idx].c_free_fn = 0
        return w.status
    }
    WriteAt[u64](arg.ptr3, 0, w.out_h)
    return StOk
}

BridgeArrayBufferNewExternal(agent_ptr: *u8, bytes: *u8, len: uint, free_fn: *u8, ctx_ptr: *u8, out_val: *u8): i32 {
    if !ValidAlignedPtr(out_val, 8) || len > MaxCapiBytes || (len > 0 && PtrAddr(bytes) == 0) { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: PtrAddr(free_fn), u64_arg2: PtrAddr(ctx_ptr), u64_arg3: 0,
        ptr_arg: bytes, len_arg: len, ptr2: NullPtr(), len2: 0, ptr3: out_val,
    ), BridgeArrayBufferNewExternalBody)
}

BridgeArrayBufferDataBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 8) || !ValidAlignedPtr(arg.ptr2, 8) { return StInvalidArgument }
    v := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    bview := ctx.w.BytesView(v) else { return StInvalidArgument }
    WriteAt[*u8](arg.ptr_arg, 0, SliceDataPtr(bview))
    WriteAt[uint](arg.ptr2, 0, Cast[uint](bview.Len()))
    return StOk
}

BridgeArrayBufferData(agent_ptr: *u8, buf: u64, out_bytes: *u8, out_len: *u8): i32 {
    if !ValidAlignedPtr(out_bytes, 8) || !ValidAlignedPtr(out_len, 8) { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: buf, u64_arg2: 0, u64_arg3: 0, ptr_arg: out_bytes, len_arg: 0, ptr2: out_len, len2: 0, ptr3: NullPtr(),
    ), BridgeArrayBufferDataBody)
}

BridgeArrayBufferDetachBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    v := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    prev_addr := PushCallbackInsideAddr(ctx)
    defer RelU64(&GCallbackInsideAddr, prev_addr)
    if !ctx.w.DetachArrayBuffer(v) { return StInvalidArgument }
    return StOk
}

BridgeArrayBufferDetach(agent_ptr: *u8, buf: u64): i32 {
    return WithInside(agent_ptr, buf, NullPtr(), BridgeArrayBufferDetachBody)
}

BridgePollBufferFinalizersBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    prev_addr := PushCallbackInsideAddr(ctx)
    defer RelU64(&GCallbackInsideAddr, prev_addr)
    ran := ctx.w.PollBufferFinalizers()
    if ValidAlignedPtr(arg.ptr_arg, 4) { WriteAt[u32](arg.ptr_arg, 0, ran) }
    return StOk
}

BridgePollBufferFinalizers(agent_ptr: *u8, out_ran: *u8): i32 {
    if PtrAddr(out_ran) != 0 && !ValidAlignedPtr(out_ran, 4) { return StInvalidArgument }
    return WithInside(agent_ptr, 0, out_ran, BridgePollBufferFinalizersBody)
}

BridgeSharedArrayBufferNewBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 8) { return StInvalidArgument }
    sab := ctx.w.NewSharedArrayBufferWithMax(arg.u64_arg, arg.u64_arg2) else err { return EvalErrToStatus(ctx, err) }
    w := ctx.area.Wrap(mut *ctx.w, sab)
    if w.status != StOk { return w.status }
    WriteAt[u64](arg.ptr_arg, 0, w.out_h)
    return StOk
}

BridgeSharedArrayBufferNew(agent_ptr: *u8, len: uint, max_len: uint, out_val: *u8): i32 {
    if !ValidAlignedPtr(out_val, 8) || len > MaxCapiBytes || max_len > MaxCapiBytes || (max_len != 0 && len > max_len) { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: u64(len), u64_arg2: u64(max_len), u64_arg3: 0, ptr_arg: out_val, len_arg: 0, ptr2: NullPtr(), len2: 0, ptr3: NullPtr(),
    ), BridgeSharedArrayBufferNewBody)
}

ValidSharedWidth(width: u32): bool {
    return width == 1 || width == 2 || width == 4 || width == 8
}

BridgeSharedLoadBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 8) { return StInvalidArgument }
    v := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    width := Trunc[u32](arg.u64_arg3 & 0xFFFF_FFFF)
    order := Trunc[u32](arg.u64_arg3 >> 32)
    if !ValidSharedWidth(width) || order > 1 { return StInvalidArgument }
    got := ctx.w.SharedLoadValue(v, arg.u64_arg2, width, order != 0) else { return StInvalidArgument }
    WriteAt[u64](arg.ptr_arg, 0, got)
    return StOk
}

BridgeSharedLoad(agent_ptr: *u8, sab: u64, offset: uint, width: u32, order: u32, out_val: *u8): i32 {
    if !ValidAlignedPtr(out_val, 8) || !ValidSharedWidth(width) || order > 1 { return StInvalidArgument }
    packed := u64(width) | (u64(order) << 32)
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: sab, u64_arg2: u64(offset), u64_arg3: packed, ptr_arg: out_val, len_arg: 0, ptr2: NullPtr(), len2: 0, ptr3: NullPtr(),
    ), BridgeSharedLoadBody)
}

BridgeSharedStoreBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    v := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    width := Trunc[u32](arg.len_arg & 0xFFFF)
    order := Trunc[u32]((arg.len_arg >> 16) & 0xFFFF)
    if !ValidSharedWidth(width) || order > 1 { return StInvalidArgument }
    if !ctx.w.SharedStoreValue(v, arg.u64_arg2, width, order != 0, arg.u64_arg3) { return StInvalidArgument }
    return StOk
}

BridgeSharedStore(agent_ptr: *u8, sab: u64, offset: uint, width: u32, order: u32, val: u64): i32 {
    if !ValidSharedWidth(width) || order > 1 { return StInvalidArgument }
    packed := Cast[uint](width & 0xFFFF) | (Cast[uint](order & 0xFFFF) << 16)
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: sab, u64_arg2: u64(offset), u64_arg3: val, ptr_arg: NullPtr(), len_arg: packed, ptr2: NullPtr(), len2: 0, ptr3: NullPtr(),
    ), BridgeSharedStoreBody)
}

BridgeSharedCasBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 8) { return StInvalidArgument }
    v := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    offset := u64(arg.len_arg)
    width := Trunc[u32](arg.len2)
    if !ValidSharedWidth(width) { return StInvalidArgument }
    prev := ctx.w.SharedCasValue(v, offset, width, arg.u64_arg2, arg.u64_arg3) else { return StInvalidArgument }
    WriteAt[u64](arg.ptr_arg, 0, prev)
    return StOk
}

BridgeSharedCas(agent_ptr: *u8, sab: u64, offset: uint, width: u32, expected: u64, desired: u64, out_prev: *u8): i32 {
    if !ValidAlignedPtr(out_prev, 8) || !ValidSharedWidth(width) { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: sab, u64_arg2: expected, u64_arg3: desired, ptr_arg: out_prev, len_arg: offset, ptr2: NullPtr(), len2: Cast[uint](width), ptr3: NullPtr(),
    ), BridgeSharedCasBody)
}

BridgeTypedArrayNewBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 8) { return StInvalidArgument }
    buf := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    kind := Trunc[u32](arg.u64_arg2)
    ta_opt := ctx.w.NewTypedArrayValue(kind, buf, u64(arg.len_arg), u64(arg.len2)) else err { return EvalErrToStatus(ctx, err) }
    ta := ta_opt else { return StInvalidArgument }
    w := ctx.area.Wrap(mut *ctx.w, ta)
    if w.status != StOk { return w.status }
    WriteAt[u64](arg.ptr_arg, 0, w.out_h)
    return StOk
}

BridgeTypedArrayNew(agent_ptr: *u8, kind: u32, buf: u64, byte_offset: uint, length: uint, out_val: *u8): i32 {
    if !ValidAlignedPtr(out_val, 8) || kind > 11 { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: buf, u64_arg2: u64(kind), u64_arg3: 0, ptr_arg: out_val, len_arg: byte_offset, ptr2: NullPtr(), len2: length, ptr3: NullPtr(),
    ), BridgeTypedArrayNewBody)
}

BridgeTypedArrayInfoBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 8) { return StInvalidArgument }
    sz := ReadAt[u32](arg.ptr_arg, 0)
    if sz < 48 { return StInvalidArgument }
    if sz > 48 { return StVersion }
    v := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    info := ctx.w.InspectTypedArray(v) else { return StInvalidArgument }
    wb := ctx.area.Wrap(mut *ctx.w, info.buffer)
    if wb.status != StOk { return wb.status }
    WriteAt[u32](arg.ptr_arg, 4, info.kind)
    WriteAt[u64](arg.ptr_arg, 8, wb.out_h)
    WriteAt[uint](arg.ptr_arg, 16, Cast[uint](info.byte_offset))
    WriteAt[uint](arg.ptr_arg, 24, Cast[uint](info.byte_length))
    WriteAt[uint](arg.ptr_arg, 32, Cast[uint](info.array_length))
    WriteAt[u32](arg.ptr_arg, 40, if info.length_tracking { 1 } else { 0 })
    WriteAt[u32](arg.ptr_arg, 44, 0)
    return StOk
}

BridgeTypedArrayInfo(agent_ptr: *u8, ta: u64, out_info: *u8): i32 {
    if !ValidAlignedPtr(out_info, 8) { return StInvalidArgument }
    return WithInside(agent_ptr, ta, out_info, BridgeTypedArrayInfoBody)
}

BridgeDataViewNewBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 8) { return StInvalidArgument }
    buf := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    dv := ctx.w.NewDataViewValue(buf, u64(arg.len_arg), u64(arg.len2)) else err { return EvalErrToStatus(ctx, err) }
    w := ctx.area.Wrap(mut *ctx.w, dv)
    if w.status != StOk { return w.status }
    WriteAt[u64](arg.ptr_arg, 0, w.out_h)
    return StOk
}

BridgeDataViewNew(agent_ptr: *u8, buf: u64, byte_offset: uint, byte_len: uint, out_val: *u8): i32 {
    if !ValidAlignedPtr(out_val, 8) { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: buf, u64_arg2: 0, u64_arg3: 0, ptr_arg: out_val, len_arg: byte_offset, ptr2: NullPtr(), len2: byte_len, ptr3: NullPtr(),
    ), BridgeDataViewNewBody)
}
