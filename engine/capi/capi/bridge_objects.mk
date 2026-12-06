// Why: Implements the C ABI bridge for JS objects, arrays, property descriptors, prototypes, integrity levels, evaluation, calls, compiled scripts, and C host functions.
// What: `BridgeObjectNew`, `BridgeArray*`, `BridgeGet*`/`BridgeSet*`/`BridgeHas*`/`BridgeDelete`/`BridgeDefineProperty`/`BridgeGetOwnProperty`/`BridgeOwnKeys`, `Bridge*Prototype`/`BridgePreventExtensions`/`BridgeIsExtensible`/`BridgeFreeze`/`BridgeSeal`/`BridgeInstanceOf`, `BridgeEval`, `BridgeCall`, `BridgeConstruct`, `BridgeFunctionNew`, `BridgeScript*`, and `CapiHostNativeTrampoline`.
// How: Runs host callbacks via two-phase `PrepareHostCallInCtx`/`FinishHostCallInCtx` so `mut InsideCtx` is released before calling into C, supporting both same-thread recursion-guarded calls and caller-thread forwarding.

import octavian

const PropFlagHasValue: u32 = 1 << 0
const PropFlagHasWritable: u32 = 1 << 1
const PropFlagWritable: u32 = 1 << 2
const PropFlagHasEnumerable: u32 = 1 << 3
const PropFlagEnumerable: u32 = 1 << 4
const PropFlagHasConfigurable: u32 = 1 << 5
const PropFlagConfigurable: u32 = 1 << 6
const PropFlagHasGet: u32 = 1 << 7
const PropFlagHasSet: u32 = 1 << 8

const FnFlagCallerThread: u32 = 1 << 0
const FnFlagConstructor: u32 = 1 << 1

const DefaultProtoSentinel: u64 = 0xFFFA_0000_0000_0000

// =========================================================================
// Objects, Arrays, Properties, Prototypes, Integrity, InstanceOf
// =========================================================================

BridgeObjectNewBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr2, 8) { return StInvalidArgument }
    var switched := false
    var prev_realm: u32 = 0
    if PtrAddr(arg.ptr_arg) != 0 {
        r_idx := FindRealmIdx(arg.ptr_arg)
        if r_idx < 0 || r_idx >= ctx.tables.realms.Len() || !ctx.tables.realms[r_idx].active { return StInvalidArgument }
        prev := ctx.w.SwitchRealm(ctx.tables.realms[r_idx].realm_id) else { return StInvalidArgument }
        prev_realm = prev
        switched = true
    }
    defer {
        if switched { _ = ctx.w.SwitchRealm(prev_realm) }
    }
    var ov := octavian.CapiValueUndefined
    if arg.u64_arg == 0 || arg.u64_arg == DefaultProtoSentinel {
        ov = ctx.w.NewObjectValue(none) else err { return EvalErrToStatus(ctx, err) }
    } else {
        pv := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
        ov = ctx.w.NewObjectValue(some(pv)) else err { return EvalErrToStatus(ctx, err) }
    }
    w := ctx.area.Wrap(mut *ctx.w, ov)
    if w.status != StOk { return w.status }
    WriteAt[u64](arg.ptr2, 0, w.out_h)
    return StOk
}

BridgeObjectNew(agent_ptr: *u8, realm_ptr: *u8, proto: u64, out_val: *u8): i32 {
    if !ValidAlignedPtr(out_val, 8) { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: proto, u64_arg2: 0, u64_arg3: 0, ptr_arg: realm_ptr, len_arg: 0, ptr2: out_val, len2: 0, ptr3: NullPtr(),
    ), BridgeObjectNewBody)
}

BridgeArrayNewBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 8) { return StInvalidArgument }
    av := ctx.w.NewArrayValue(Trunc[u32](arg.u64_arg)) else err { return EvalErrToStatus(ctx, err) }
    w := ctx.area.Wrap(mut *ctx.w, av)
    if w.status != StOk { return w.status }
    WriteAt[u64](arg.ptr_arg, 0, w.out_h)
    return StOk
}

BridgeArrayNew(agent_ptr: *u8, len: u32, out_val: *u8): i32 {
    if !ValidAlignedPtr(out_val, 8) { return StInvalidArgument }
    return WithInside(agent_ptr, u64(len), out_val, BridgeArrayNewBody)
}

BridgeArrayLengthBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 8) { return StInvalidArgument }
    v := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    n_opt := ctx.w.ArrayLengthValue(v) else err { return EvalErrToStatus(ctx, err) }
    n := n_opt else { return StInvalidArgument }
    WriteAt[u64](arg.ptr_arg, 0, n)
    return StOk
}

BridgeArrayLength(agent_ptr: *u8, arr: u64, out_len: *u8): i32 {
    if !ValidAlignedPtr(out_len, 8) { return StInvalidArgument }
    return WithInside(agent_ptr, arr, out_len, BridgeArrayLengthBody)
}

BridgeGetBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 8) { return StInvalidArgument }
    vo := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    vk := ctx.area.Unwrap(&*ctx.w, arg.u64_arg2) else { return StWrongAgent }
    res := ctx.w.ObjGetValue(vo, vk) else err { return EvalErrToStatus(ctx, err) }
    w := ctx.area.Wrap(mut *ctx.w, res)
    if w.status != StOk { return w.status }
    WriteAt[u64](arg.ptr_arg, 0, w.out_h)
    return StOk
}

BridgeGet(agent_ptr: *u8, obj: u64, key: u64, out_val: *u8): i32 {
    if !ValidAlignedPtr(out_val, 8) { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: obj, u64_arg2: key, u64_arg3: 0, ptr_arg: out_val, len_arg: 0, ptr2: NullPtr(), len2: 0, ptr3: NullPtr(),
    ), BridgeGetBody)
}

BridgeSetBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    vo := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    vk := ctx.area.Unwrap(&*ctx.w, arg.u64_arg2) else { return StWrongAgent }
    vv := ctx.area.Unwrap(&*ctx.w, arg.u64_arg3) else { return StWrongAgent }
    ok := ctx.w.ObjSetValue(vo, vk, vv) else err { return EvalErrToStatus(ctx, err) }
    if PtrAddr(arg.ptr_arg) != 0 { WriteAt[u8](arg.ptr_arg, 0, if ok { 1 } else { 0 }) }
    return StOk
}

BridgeSet(agent_ptr: *u8, obj: u64, key: u64, val: u64, out_ok: *u8): i32 {
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: obj, u64_arg2: key, u64_arg3: val, ptr_arg: out_ok, len_arg: 0, ptr2: NullPtr(), len2: 0, ptr3: NullPtr(),
    ), BridgeSetBody)
}

BridgeGetIndexBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 8) { return StInvalidArgument }
    vo := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    res := ctx.w.ObjGetIndexValue(vo, Trunc[u32](arg.u64_arg2)) else err { return EvalErrToStatus(ctx, err) }
    w := ctx.area.Wrap(mut *ctx.w, res)
    if w.status != StOk { return w.status }
    WriteAt[u64](arg.ptr_arg, 0, w.out_h)
    return StOk
}

BridgeGetIndex(agent_ptr: *u8, obj: u64, index: u32, out_val: *u8): i32 {
    if !ValidAlignedPtr(out_val, 8) { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: obj, u64_arg2: u64(index), u64_arg3: 0, ptr_arg: out_val, len_arg: 0, ptr2: NullPtr(), len2: 0, ptr3: NullPtr(),
    ), BridgeGetIndexBody)
}

BridgeSetIndexBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    vo := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    vv := ctx.area.Unwrap(&*ctx.w, arg.u64_arg3) else { return StWrongAgent }
    ok := ctx.w.ObjSetIndexValue(vo, Trunc[u32](arg.u64_arg2), vv) else err { return EvalErrToStatus(ctx, err) }
    if PtrAddr(arg.ptr_arg) != 0 { WriteAt[u8](arg.ptr_arg, 0, if ok { 1 } else { 0 }) }
    return StOk
}

BridgeSetIndex(agent_ptr: *u8, obj: u64, index: u32, val: u64, out_ok: *u8): i32 {
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: obj, u64_arg2: u64(index), u64_arg3: val, ptr_arg: out_ok, len_arg: 0, ptr2: NullPtr(), len2: 0, ptr3: NullPtr(),
    ), BridgeSetIndexBody)
}

BridgeHasBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if PtrAddr(arg.ptr_arg) == 0 { return StInvalidArgument }
    vo := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    vk := ctx.area.Unwrap(&*ctx.w, arg.u64_arg2) else { return StWrongAgent }
    res := ctx.w.ObjHasValue(vo, vk) else err { return EvalErrToStatus(ctx, err) }
    WriteAt[u8](arg.ptr_arg, 0, if res { 1 } else { 0 })
    return StOk
}

BridgeHas(agent_ptr: *u8, obj: u64, key: u64, out_bool: *u8): i32 {
    if PtrAddr(out_bool) == 0 { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: obj, u64_arg2: key, u64_arg3: 0, ptr_arg: out_bool, len_arg: 0, ptr2: NullPtr(), len2: 0, ptr3: NullPtr(),
    ), BridgeHasBody)
}

BridgeHasOwnBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if PtrAddr(arg.ptr_arg) == 0 { return StInvalidArgument }
    vo := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    vk := ctx.area.Unwrap(&*ctx.w, arg.u64_arg2) else { return StWrongAgent }
    res := ctx.w.ObjHasOwnValue(vo, vk) else err { return EvalErrToStatus(ctx, err) }
    WriteAt[u8](arg.ptr_arg, 0, if res { 1 } else { 0 })
    return StOk
}

BridgeHasOwn(agent_ptr: *u8, obj: u64, key: u64, out_bool: *u8): i32 {
    if PtrAddr(out_bool) == 0 { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: obj, u64_arg2: key, u64_arg3: 0, ptr_arg: out_bool, len_arg: 0, ptr2: NullPtr(), len2: 0, ptr3: NullPtr(),
    ), BridgeHasOwnBody)
}

BridgeDeleteBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if PtrAddr(arg.ptr_arg) == 0 { return StInvalidArgument }
    vo := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    vk := ctx.area.Unwrap(&*ctx.w, arg.u64_arg2) else { return StWrongAgent }
    res := ctx.w.ObjDeleteValue(vo, vk) else err { return EvalErrToStatus(ctx, err) }
    WriteAt[u8](arg.ptr_arg, 0, if res { 1 } else { 0 })
    return StOk
}

BridgeDelete(agent_ptr: *u8, obj: u64, key: u64, out_bool: *u8): i32 {
    if PtrAddr(out_bool) == 0 { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: obj, u64_arg2: key, u64_arg3: 0, ptr_arg: out_bool, len_arg: 0, ptr2: NullPtr(), len2: 0, ptr3: NullPtr(),
    ), BridgeDeleteBody)
}

BridgeDefinePropertyBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 8) { return StInvalidArgument }
    sz := ReadAt[u32](arg.ptr_arg, 0)
    if sz < 32 { return StInvalidArgument }
    if sz > 32 { return StVersion }
    flags := ReadAt[u32](arg.ptr_arg, 4)
    vo := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    vk := ctx.area.Unwrap(&*ctx.w, arg.u64_arg2) else { return StWrongAgent }
    var vv := octavian.CapiValueUndefined
    var vg := octavian.CapiValueUndefined
    var vs := octavian.CapiValueUndefined
    var present: u8 = 0
    var attrs: u8 = 0
    if (flags & PropFlagHasValue) != 0 {
        present |= octavian.CapiDescValue
        vv = ctx.area.Unwrap(&*ctx.w, ReadAt[u64](arg.ptr_arg, 8)) else { return StWrongAgent }
    }
    if (flags & PropFlagHasWritable) != 0 {
        present |= octavian.CapiDescWritable
        if (flags & PropFlagWritable) != 0 { attrs |= octavian.CapiAttrWritable }
    }
    if (flags & PropFlagHasEnumerable) != 0 {
        present |= octavian.CapiDescEnumerable
        if (flags & PropFlagEnumerable) != 0 { attrs |= octavian.CapiAttrEnumerable }
    }
    if (flags & PropFlagHasConfigurable) != 0 {
        present |= octavian.CapiDescConfigurable
        if (flags & PropFlagConfigurable) != 0 { attrs |= octavian.CapiAttrConfigurable }
    }
    if (flags & PropFlagHasGet) != 0 {
        present |= octavian.CapiDescGet
        vg = ctx.area.Unwrap(&*ctx.w, ReadAt[u64](arg.ptr_arg, 16)) else { return StWrongAgent }
    }
    if (flags & PropFlagHasSet) != 0 {
        present |= octavian.CapiDescSet
        vs = ctx.area.Unwrap(&*ctx.w, ReadAt[u64](arg.ptr_arg, 24)) else { return StWrongAgent }
    }
    d := octavian.CapiPropDesc(present: present, attrs: attrs, value: vv, get: vg, set: vs)
    ok := ctx.w.ObjDefinePropValue(vo, vk, d) else err { return EvalErrToStatus(ctx, err) }
    if PtrAddr(arg.ptr2) != 0 { WriteAt[u8](arg.ptr2, 0, if ok { 1 } else { 0 }) }
    return StOk
}

BridgeDefineProperty(agent_ptr: *u8, obj: u64, key: u64, desc_ptr: *u8, out_ok: *u8): i32 {
    if !ValidAlignedPtr(desc_ptr, 8) { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: obj, u64_arg2: key, u64_arg3: 0, ptr_arg: desc_ptr, len_arg: 0, ptr2: out_ok, len2: 0, ptr3: NullPtr(),
    ), BridgeDefinePropertyBody)
}

BridgeGetOwnPropertyBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 8) || PtrAddr(arg.ptr2) == 0 { return StInvalidArgument }
    sz := ReadAt[u32](arg.ptr_arg, 0)
    if sz < 32 { return StInvalidArgument }
    if sz > 32 { return StVersion }
    vo := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    vk := ctx.area.Unwrap(&*ctx.w, arg.u64_arg2) else { return StWrongAgent }
    got_opt := ctx.w.ObjGetOwnPropValue(vo, vk) else err { return EvalErrToStatus(ctx, err) }
    desc := got_opt else {
        WriteAt[u8](arg.ptr2, 0, 0)
        WriteAt[u32](arg.ptr_arg, 4, 0)
        WriteAt[u64](arg.ptr_arg, 8, u64(octavian.CapiValueUndefined))
        WriteAt[u64](arg.ptr_arg, 16, u64(octavian.CapiValueUndefined))
        WriteAt[u64](arg.ptr_arg, 24, u64(octavian.CapiValueUndefined))
        return StOk
    }
    var flags: u32 = 0
    if (desc.present & octavian.CapiDescValue) != 0 { flags |= PropFlagHasValue }
    if (desc.present & octavian.CapiDescWritable) != 0 {
        flags |= PropFlagHasWritable
        if (desc.attrs & octavian.CapiAttrWritable) != 0 { flags |= PropFlagWritable }
    }
    if (desc.present & octavian.CapiDescEnumerable) != 0 {
        flags |= PropFlagHasEnumerable
        if (desc.attrs & octavian.CapiAttrEnumerable) != 0 { flags |= PropFlagEnumerable }
    }
    if (desc.present & octavian.CapiDescConfigurable) != 0 {
        flags |= PropFlagHasConfigurable
        if (desc.attrs & octavian.CapiAttrConfigurable) != 0 { flags |= PropFlagConfigurable }
    }
    if (desc.present & octavian.CapiDescGet) != 0 { flags |= PropFlagHasGet }
    if (desc.present & octavian.CapiDescSet) != 0 { flags |= PropFlagHasSet }
    wv := ctx.area.Wrap(mut *ctx.w, desc.value)
    if wv.status != StOk { return wv.status }
    wg := ctx.area.Wrap(mut *ctx.w, desc.get)
    if wg.status != StOk { return wg.status }
    ws := ctx.area.Wrap(mut *ctx.w, desc.set)
    if ws.status != StOk { return ws.status }
    WriteAt[u32](arg.ptr_arg, 4, flags)
    WriteAt[u64](arg.ptr_arg, 8, wv.out_h)
    WriteAt[u64](arg.ptr_arg, 16, wg.out_h)
    WriteAt[u64](arg.ptr_arg, 24, ws.out_h)
    WriteAt[u8](arg.ptr2, 0, 1)
    return StOk
}

BridgeGetOwnProperty(agent_ptr: *u8, obj: u64, key: u64, out_desc: *u8, out_found: *u8): i32 {
    if !ValidAlignedPtr(out_desc, 8) || PtrAddr(out_found) == 0 { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: obj, u64_arg2: key, u64_arg3: 0, ptr_arg: out_desc, len_arg: 0, ptr2: out_found, len2: 0, ptr3: NullPtr(),
    ), BridgeGetOwnPropertyBody)
}

BridgeOwnKeysBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 8) { return StInvalidArgument }
    vo := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    arr := ctx.w.ObjOwnKeysArray(vo, Trunc[u32](arg.u64_arg2)) else err { return EvalErrToStatus(ctx, err) }
    w := ctx.area.Wrap(mut *ctx.w, arr)
    if w.status != StOk { return w.status }
    WriteAt[u64](arg.ptr_arg, 0, w.out_h)
    return StOk
}

BridgeOwnKeys(agent_ptr: *u8, obj: u64, flags: u32, out_arr: *u8): i32 {
    if !ValidAlignedPtr(out_arr, 8) { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: obj, u64_arg2: u64(flags), u64_arg3: 0, ptr_arg: out_arr, len_arg: 0, ptr2: NullPtr(), len2: 0, ptr3: NullPtr(),
    ), BridgeOwnKeysBody)
}

BridgeGetPrototypeBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 8) { return StInvalidArgument }
    vo := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    pv := ctx.w.ObjGetProtoValue(vo) else err { return EvalErrToStatus(ctx, err) }
    w := ctx.area.Wrap(mut *ctx.w, pv)
    if w.status != StOk { return w.status }
    WriteAt[u64](arg.ptr_arg, 0, w.out_h)
    return StOk
}

BridgeGetPrototype(agent_ptr: *u8, obj: u64, out_val: *u8): i32 {
    if !ValidAlignedPtr(out_val, 8) { return StInvalidArgument }
    return WithInside(agent_ptr, obj, out_val, BridgeGetPrototypeBody)
}

BridgeSetPrototypeBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    vo := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    vp := ctx.area.Unwrap(&*ctx.w, arg.u64_arg2) else { return StWrongAgent }
    ok := ctx.w.ObjSetProtoValue(vo, vp) else err { return EvalErrToStatus(ctx, err) }
    if PtrAddr(arg.ptr_arg) != 0 { WriteAt[u8](arg.ptr_arg, 0, if ok { 1 } else { 0 }) }
    return StOk
}

BridgeSetPrototype(agent_ptr: *u8, obj: u64, proto: u64, out_ok: *u8): i32 {
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: obj, u64_arg2: proto, u64_arg3: 0, ptr_arg: out_ok, len_arg: 0, ptr2: NullPtr(), len2: 0, ptr3: NullPtr(),
    ), BridgeSetPrototypeBody)
}

BridgePreventExtensionsBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    vo := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    ok := ctx.w.ObjPreventExtensionsValue(vo) else err { return EvalErrToStatus(ctx, err) }
    if PtrAddr(arg.ptr_arg) != 0 { WriteAt[u8](arg.ptr_arg, 0, if ok { 1 } else { 0 }) }
    return StOk
}

BridgePreventExtensions(agent_ptr: *u8, obj: u64, out_ok: *u8): i32 {
    return WithInside(agent_ptr, obj, out_ok, BridgePreventExtensionsBody)
}

BridgeIsExtensibleBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if PtrAddr(arg.ptr_arg) == 0 { return StInvalidArgument }
    vo := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    ok := ctx.w.ObjIsExtensibleValue(vo) else err { return EvalErrToStatus(ctx, err) }
    WriteAt[u8](arg.ptr_arg, 0, if ok { 1 } else { 0 })
    return StOk
}

BridgeIsExtensible(agent_ptr: *u8, obj: u64, out_bool: *u8): i32 {
    if PtrAddr(out_bool) == 0 { return StInvalidArgument }
    return WithInside(agent_ptr, obj, out_bool, BridgeIsExtensibleBody)
}

BridgeFreezeBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    vo := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    ok := ctx.w.ObjSetIntegrity(vo, true) else err { return EvalErrToStatus(ctx, err) }
    if PtrAddr(arg.ptr_arg) != 0 { WriteAt[u8](arg.ptr_arg, 0, if ok { 1 } else { 0 }) }
    return StOk
}

BridgeFreeze(agent_ptr: *u8, obj: u64, out_ok: *u8): i32 {
    return WithInside(agent_ptr, obj, out_ok, BridgeFreezeBody)
}

BridgeSealBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    vo := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    ok := ctx.w.ObjSetIntegrity(vo, false) else err { return EvalErrToStatus(ctx, err) }
    if PtrAddr(arg.ptr_arg) != 0 { WriteAt[u8](arg.ptr_arg, 0, if ok { 1 } else { 0 }) }
    return StOk
}

BridgeSeal(agent_ptr: *u8, obj: u64, out_ok: *u8): i32 {
    return WithInside(agent_ptr, obj, out_ok, BridgeSealBody)
}

BridgeInstanceOfBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if PtrAddr(arg.ptr_arg) == 0 { return StInvalidArgument }
    vv := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    vc := ctx.area.Unwrap(&*ctx.w, arg.u64_arg2) else { return StWrongAgent }
    res := ctx.w.ObjInstanceOfValue(vv, vc) else err { return EvalErrToStatus(ctx, err) }
    WriteAt[u8](arg.ptr_arg, 0, if res { 1 } else { 0 })
    return StOk
}

BridgeInstanceOf(agent_ptr: *u8, val: u64, ctor: u64, out_bool: *u8): i32 {
    if PtrAddr(out_bool) == 0 { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: val, u64_arg2: ctor, u64_arg3: 0, ptr_arg: out_bool, len_arg: 0, ptr2: NullPtr(), len2: 0, ptr3: NullPtr(),
    ), BridgeInstanceOfBody)
}

// =========================================================================
// Eval, Call, Construct, C Host Functions, Compiled Scripts
// =========================================================================

BridgeEvalBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if ctx.terminated { return StClosed }
    if !ValidAlignedPtr(arg.ptr3, 8) { return StInvalidArgument }
    if arg.len_arg > MaxCapiBytes || arg.len2 > MaxCapiBytes { return StInvalidArgument }
    if (arg.len_arg > 0 && PtrAddr(arg.ptr_arg) == 0) || (arg.len2 > 0 && PtrAddr(arg.ptr2) == 0) { return StInvalidArgument }
    name_s := str.From(ConstSlice[u8](arg.ptr_arg, arg.len_arg)) else { return StInvalidArgument }
    src_s := str.From(ConstSlice[u8](arg.ptr2, arg.len2)) else { return StInvalidArgument }
    prev_addr := PushCallbackInsideAddr(ctx)
    defer RelU64(&GCallbackInsideAddr, prev_addr)
    res := ctx.w.Eval(name_s, src_s) else err { return EvalErrToStatus(ctx, err) }
    w := ctx.area.Wrap(mut *ctx.w, res)
    if w.status != StOk { return w.status }
    WriteAt[u64](arg.ptr3, 0, w.out_h)
    return StOk
}

BridgeEval(agent_ptr: *u8, name: *u8, name_len: uint, src: *u8, src_len: uint, out_val: *u8): i32 {
    if !ValidAlignedPtr(out_val, 8) || name_len > MaxCapiBytes || src_len > MaxCapiBytes { return StInvalidArgument }
    if (name_len > 0 && PtrAddr(name) == 0) || (src_len > 0 && PtrAddr(src) == 0) { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: 0, u64_arg2: 0, u64_arg3: 0, ptr_arg: name, len_arg: name_len, ptr2: src, len2: src_len, ptr3: out_val,
    ), BridgeEvalBody)
}

BridgeCallBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if ctx.terminated { return StClosed }
    if !ValidAlignedPtr(arg.ptr2, 8) { return StInvalidArgument }
    if arg.len_arg > MaxCapiArgs || (arg.len_arg > 0 && !ValidAlignedPtr(arg.ptr_arg, 8)) { return StInvalidArgument }
    raw_args := ConstSlice[u64](arg.ptr_arg, arg.len_arg)
    var sc := ctx.tables.a.Sub() else { return StOutOfMemory }
    defer sc.Free()
    var unpacked := List[octavian.Value].New(&sc)
    for ah in raw_args {
        uv := ctx.area.Unwrap(&*ctx.w, ah) else { return StWrongAgent }
        unpacked.Push(uv) else { return StOutOfMemory }
    }
    fn_v := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    this_v := ctx.area.Unwrap(&*ctx.w, arg.u64_arg2) else { return StWrongAgent }
    prev_addr := PushCallbackInsideAddr(ctx)
    defer RelU64(&GCallbackInsideAddr, prev_addr)
    res := ctx.w.CallValue(fn_v, this_v, unpacked.Items()) else err { return EvalErrToStatus(ctx, err) }
    w := ctx.area.Wrap(mut *ctx.w, res)
    if w.status != StOk { return w.status }
    WriteAt[u64](arg.ptr2, 0, w.out_h)
    return StOk
}

BridgeCall(agent_ptr: *u8, fn_val: u64, this_val: u64, args: *u8, argc: uint, out_val: *u8): i32 {
    if !ValidAlignedPtr(out_val, 8) || argc > MaxCapiArgs || (argc > 0 && !ValidAlignedPtr(args, 8)) { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: fn_val, u64_arg2: this_val, u64_arg3: 0, ptr_arg: args, len_arg: argc, ptr2: out_val, len2: 0, ptr3: NullPtr(),
    ), BridgeCallBody)
}

BridgeConstructBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if ctx.terminated { return StClosed }
    if !ValidAlignedPtr(arg.ptr2, 8) { return StInvalidArgument }
    if arg.len_arg > MaxCapiArgs || (arg.len_arg > 0 && !ValidAlignedPtr(arg.ptr_arg, 8)) { return StInvalidArgument }
    raw_args := ConstSlice[u64](arg.ptr_arg, arg.len_arg)
    var sc := ctx.tables.a.Sub() else { return StOutOfMemory }
    defer sc.Free()
    var unpacked := List[octavian.Value].New(&sc)
    for ah in raw_args {
        uv := ctx.area.Unwrap(&*ctx.w, ah) else { return StWrongAgent }
        unpacked.Push(uv) else { return StOutOfMemory }
    }
    ctor_v := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    nt_v := if arg.u64_arg2 == 0 || arg.u64_arg2 == DefaultProtoSentinel {
        ctor_v
    } else {
        ctx.area.Unwrap(&*ctx.w, arg.u64_arg2) else { return StWrongAgent }
    }
    prev_addr := PushCallbackInsideAddr(ctx)
    defer RelU64(&GCallbackInsideAddr, prev_addr)
    res := ctx.w.ConstructValue(ctor_v, unpacked.Items(), nt_v) else err { return EvalErrToStatus(ctx, err) }
    w := ctx.area.Wrap(mut *ctx.w, res)
    if w.status != StOk { return w.status }
    WriteAt[u64](arg.ptr2, 0, w.out_h)
    return StOk
}

BridgeConstruct(agent_ptr: *u8, ctor: u64, args: *u8, argc: uint, new_target: u64, out_val: *u8): i32 {
    if !ValidAlignedPtr(out_val, 8) || argc > MaxCapiArgs || (argc > 0 && !ValidAlignedPtr(args, 8)) { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: ctor, u64_arg2: new_target, u64_arg3: 0, ptr_arg: args, len_arg: argc, ptr2: out_val, len2: 0, ptr3: NullPtr(),
    ), BridgeConstructBody)
}

// Layout matching `oct_forward_host_args` in `octavian.h` for `OCT_FN_CALLER_THREAD`.
struct ForwardHostArgsBlock {
    ctx: *u8
    agent: *u8
    this_val: u64
    args: *u8
    argc: uint
    out: *u8
}

struct HostPrepOut {
    fn_addr: u64
    ctx_addr: u64
    agent_ptr: *u8
    this_h: u64
    sc_id: u64
    sc_gen: u64
    flags: u32
    depth: u32
}

struct HostPrepArg {
    dyn_id: u32
    this_v: octavian.Value
    argc: u32
    raw_args_ptr: *u8
    c_args_ptr: *u8
    out_prep: *u8
}

struct HostFinishArg {
    sc_id: u64
    sc_gen: u64
    cb_st: i32
    out_h: u64
    out_val: *u8
}

// Phase 1: opens scope, wraps args, bumps depth, and drops `mut InsideCtx` before invoking C.
PrepareHostCallInCtx(ctx: mut InsideCtx, ta: HostPrepArg): i32 {
    var found := false
    var entry := CHostFnEntry(dyn_id: 0, fn_addr: 0, ctx_addr: 0, flags: 0)
    for e in ctx.tables.host_fns.Items() {
        if e.dyn_id == ta.dyn_id {
            entry = e
            found = true
            break
        }
    }
    if !found || entry.fn_addr == 0 { return StInvalidArgument }
    if ctx.tables.c_frame_depth >= MaxCFrameDepth { return StWouldBlock }
    sc := ctx.area.OpenScope(mut *ctx.w)
    if sc.status != StOk { return sc.status }
    w_this := ctx.area.Wrap(mut *ctx.w, ta.this_v)
    if w_this.status != StOk {
        _ = ctx.area.CloseScope(mut *ctx.w, sc.id, sc.generation)
        return w_this.status
    }
    for i in 0..Cast[int](ta.argc) {
        raw_v := octavian.Value(ReadAt[u64](ta.raw_args_ptr, i * 8))
        wa := ctx.area.Wrap(mut *ctx.w, raw_v)
        if wa.status != StOk {
            _ = ctx.area.CloseScope(mut *ctx.w, sc.id, sc.generation)
            return wa.status
        }
        WriteAt[u64](ta.c_args_ptr, i * 8, wa.out_h)
    }
    ctx.tables.c_frame_depth = ctx.tables.c_frame_depth +% 1
    WriteAt[HostPrepOut](ta.out_prep, 0, HostPrepOut(
        fn_addr: entry.fn_addr,
        ctx_addr: entry.ctx_addr,
        agent_ptr: RefToOpaquePtr(&GAgentTokenWords[ctx.agent_idx]),
        this_h: w_this.out_h,
        sc_id: sc.id,
        sc_gen: sc.generation,
        flags: entry.flags,
        depth: ctx.tables.c_frame_depth,
    ))
    return StOk
}

// Phase 2: unwraps return handle, closes scope, and decrements C frame depth.
FinishHostCallInCtx(ctx: mut InsideCtx, fa: HostFinishArg): i32 {
    defer {
        _ = ctx.area.CloseScope(mut *ctx.w, fa.sc_id, fa.sc_gen)
        if ctx.tables.c_frame_depth > 0 {
            ctx.tables.c_frame_depth = ctx.tables.c_frame_depth -% 1
        }
    }
    if fa.cb_st == StOk {
        uv := ctx.area.Unwrap(&*ctx.w, fa.out_h) else { return StWrongAgent }
        WriteAt[u64](fa.out_val, 0, u64(uv))
    }
    return fa.cb_st
}

// Non-capturing `octavian.NativeEnv` trampoline for all C `oct_function_new` callbacks.
CapiHostNativeTrampoline(env: mut octavian.NativeEnv, fp: u64): octavian.Value {
    dyn_id := octavian.CapiFrameDynId(&*env, fp) else {
        return octavian.CapiThrowTypeError(env, "Invalid native host function")
    }
    if !OnActiveCallbackStack() {
        return octavian.CapiThrowTypeError(env, "Host function invoked outside active C callback")
    }
    ctx_addr := AcqU64(&GCallbackInsideAddr)
    if ctx_addr == 0 {
        return octavian.CapiThrowTypeError(env, "Missing C callback context")
    }
    // Disable blocking (`[[CanBlock]] = false`) for the duration of the C host callback.
    prev_can_block := octavian.CapiSetCanBlockInEnv(env, false)
    defer {
        _ = octavian.CapiSetCanBlockInEnv(env, prev_can_block)
    }

    this_v := octavian.CapiFrameThis(&*env, fp)
    argc := octavian.CapiFrameArgCount(&*env, fp)
    var arg_words: [32]u64 = [u64(octavian.CapiValueUndefined); 32]
    argc_use := if argc > 32 { u32(32) } else { argc }
    for i in 0..Cast[int](argc_use) {
        arg_words[i] = u64(octavian.CapiFrameArg(&*env, fp, Trunc[u32](i)))
    }
    var c_args: [32]u64 = [u64(octavian.CapiValueUndefined); 32]
    var prep := HostPrepOut(fn_addr: 0, ctx_addr: 0, agent_ptr: NullPtr(), this_h: 0, sc_id: 0, sc_gen: 0, flags: 0, depth: 0)
    pa := HostPrepArg(
        dyn_id: dyn_id,
        this_v: this_v,
        argc: argc_use,
        raw_args_ptr: RefToOpaquePtr(&arg_words[0]),
        c_args_ptr: VoidFromAddr(AddrOfMut(mut c_args[0])),
        out_prep: VoidFromAddr(AddrOfMut(mut prep)),
    )
    var st := CallMutFromAddr[InsideCtx, HostPrepArg](Trunc[uint](ctx_addr), pa, PrepareHostCallInCtx)
    var ret_word: u64 = u64(octavian.CapiValueUndefined)
    if st == StOk {
        var out_h: u64 = u64(octavian.CapiValueUndefined)
        args_cptr := if argc_use > 0 { RefToOpaquePtr(&c_args[0]) } else { NullPtr() }
        out_cptr := VoidFromAddr(AddrOfMut(mut out_h))
        var cb_st := StOk
        if (prep.flags & FnFlagCallerThread) != 0 {
            var fa := ForwardHostArgsBlock(
                ctx: VoidFromAddr(prep.ctx_addr),
                agent: prep.agent_ptr,
                this_val: prep.this_h,
                args: args_cptr,
                argc: Cast[uint](argc_use),
                out: out_cptr,
            )
            cb_st = RequestCallerThreadForward(ReqKindForwardHost, prep.fn_addr, AddrOf(&fa), prep.depth)
        } else {
            cb_st = CallHostFn(prep.fn_addr, VoidFromAddr(prep.ctx_addr), prep.agent_ptr, prep.this_h, args_cptr, Cast[uint](argc_use), out_cptr)
        }
        fin := HostFinishArg(
            sc_id: prep.sc_id,
            sc_gen: prep.sc_gen,
            cb_st: cb_st,
            out_h: out_h,
            out_val: VoidFromAddr(AddrOfMut(mut ret_word)),
        )
        st = CallMutFromAddr[InsideCtx, HostFinishArg](Trunc[uint](ctx_addr), fin, FinishHostCallInCtx)
    }
    if st == StOk {
        return octavian.Value(ret_word)
    }
    if st == StWouldBlock {
        return octavian.CapiThrowRangeError(env, "Maximum C host frame depth exceeded (K12)")
    }
    if st == StTerminated {
        return octavian.CapiTermWord()
    }
    if st == StThrown {
        octavian.CapiEnsurePendingInEnv(env, "Host callback threw exception")
        return octavian.CapiExcWord()
    }
    if st == StUnsupported {
        return octavian.CapiThrowTypeError(env, "Caller-thread host function requires active oct_run waiter")
    }
    return octavian.CapiThrowIn(env, 0, "C host function returned error status")
}

BridgeFunctionNewBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr2, 8) || !ValidAlignedPtr(arg.ptr3, 8) { return StInvalidArgument }
    if arg.u64_arg == 0 { return StInvalidArgument }
    sz := ReadAt[u32](arg.ptr2, 0)
    if sz < 24 { return StInvalidArgument }
    if sz > 32 { return StVersion }
    arity := ReadAt[u32](arg.ptr2, 4)
    name_ptr := ReadAt[*u8](arg.ptr2, 8)
    name_len := ReadAt[uint](arg.ptr2, 16)
    flags := if sz >= 28 { ReadAt[u32](arg.ptr2, 24) } else { u32(0) }
    if name_len > 256 || (name_len > 0 && PtrAddr(name_ptr) == 0) { return StInvalidArgument }
    name_s := if name_len == 0 {
        ""
    } else {
        str.From(ConstSlice[u8](name_ptr, name_len)) else { return StInvalidArgument }
    }
    var switched := false
    var prev_realm: u32 = 0
    if PtrAddr(arg.ptr_arg) != 0 {
        r_idx := FindRealmIdx(arg.ptr_arg)
        if r_idx < 0 || r_idx >= ctx.tables.realms.Len() || !ctx.tables.realms[r_idx].active { return StInvalidArgument }
        prev := ctx.w.SwitchRealm(ctx.tables.realms[r_idx].realm_id) else { return StInvalidArgument }
        prev_realm = prev
        switched = true
    }
    defer {
        if switched { _ = ctx.w.SwitchRealm(prev_realm) }
    }
    is_ctor := (flags & FnFlagConstructor) != 0
    made := ctx.w.NewCapiHostFunction(name_s, arity, is_ctor, CapiHostNativeTrampoline) else err {
        return EvalErrToStatus(ctx, err)
    }
    ctx.tables.host_fns.Push(CHostFnEntry(
        dyn_id: made.dyn_id,
        fn_addr: arg.u64_arg,
        ctx_addr: arg.u64_arg2,
        flags: flags,
    )) else { return StOutOfMemory }
    w := ctx.area.Wrap(mut *ctx.w, made.val)
    if w.status != StOk { return w.status }
    WriteAt[u64](arg.ptr3, 0, w.out_h)
    return StOk
}

BridgeFunctionNew(agent_ptr: *u8, realm_ptr: *u8, desc_ptr: *u8, fn_ptr: *u8, ctx_ptr: *u8, out_val: *u8): i32 {
    if !ValidAlignedPtr(desc_ptr, 8) || !ValidAlignedPtr(out_val, 8) || PtrAddr(fn_ptr) == 0 { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: PtrAddr(fn_ptr), u64_arg2: PtrAddr(ctx_ptr), u64_arg3: 0,
        ptr_arg: realm_ptr, len_arg: 0, ptr2: desc_ptr, len2: 0, ptr3: out_val,
    ), BridgeFunctionNewBody)
}

BridgeScriptCompileBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr3, 8) { return StInvalidArgument }
    if arg.len_arg > MaxCapiBytes || arg.len2 > MaxCapiBytes { return StInvalidArgument }
    if (arg.len_arg > 0 && PtrAddr(arg.ptr_arg) == 0) || (arg.len2 > 0 && PtrAddr(arg.ptr2) == 0) { return StInvalidArgument }
    name_s := if arg.len_arg == 0 {
        "script.js"
    } else {
        str.From(ConstSlice[u8](arg.ptr_arg, arg.len_arg)) else { return StInvalidArgument }
    }
    src_s := str.From(ConstSlice[u8](arg.ptr2, arg.len2)) else { return StInvalidArgument }
    rec := ctx.w.CompileScriptDebug(mut ctx.tables.cdp.dbg, name_s, src_s) else err {
        return EvalErrToStatus(ctx, err)
    }
    if ctx.tables.scripts.Len() >= MaxHandleTokens { return StOutOfMemory }
    idx := ctx.tables.scripts.Len()
    gen_v := ctx.tables.NextGen()
    ctx.tables.scripts.Push(ScriptEntry(active: true, gen32: gen_v, root_fn: rec.root_fn)) else { return StOutOfMemory }
    WriteAt[*u8](arg.ptr3, 0, RefToOpaquePtr(&GScriptTokenWords[idx]))
    return StOk
}

BridgeScriptCompile(agent_ptr: *u8, name: *u8, name_len: uint, src: *u8, src_len: uint, out_script: *u8): i32 {
    if !ValidAlignedPtr(out_script, 8) || name_len > MaxCapiBytes || src_len > MaxCapiBytes { return StInvalidArgument }
    if (name_len > 0 && PtrAddr(name) == 0) || (src_len > 0 && PtrAddr(src) == 0) { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: 0, u64_arg2: 0, u64_arg3: 0, ptr_arg: name, len_arg: name_len, ptr2: src, len2: src_len, ptr3: out_script,
    ), BridgeScriptCompileBody)
}

BridgeScriptRunBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if ctx.terminated { return StClosed }
    if !ValidAlignedPtr(arg.ptr2, 8) { return StInvalidArgument }
    sidx := FindScriptIdx(arg.ptr_arg)
    if sidx < 0 || sidx >= ctx.tables.scripts.Len() || !ctx.tables.scripts[sidx].active { return StClosed }
    root_fn := ctx.tables.scripts[sidx].root_fn
    prev_addr := PushCallbackInsideAddr(ctx)
    defer RelU64(&GCallbackInsideAddr, prev_addr)
    res := ctx.w.RunCompiledScriptFn(root_fn) else err { return EvalErrToStatus(ctx, err) }
    w := ctx.area.Wrap(mut *ctx.w, res)
    if w.status != StOk { return w.status }
    WriteAt[u64](arg.ptr2, 0, w.out_h)
    return StOk
}

BridgeScriptRun(agent_ptr: *u8, script_ptr: *u8, out_val: *u8): i32 {
    if !ValidAlignedPtr(out_val, 8) || FindScriptIdx(script_ptr) < 0 { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: 0, u64_arg2: 0, u64_arg3: 0, ptr_arg: script_ptr, len_arg: 0, ptr2: out_val, len2: 0, ptr3: NullPtr(),
    ), BridgeScriptRunBody)
}

BridgeScriptFreeBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    sidx := FindScriptIdx(arg.ptr_arg)
    if sidx < 0 || sidx >= ctx.tables.scripts.Len() || !ctx.tables.scripts[sidx].active { return StClosed }
    ctx.tables.scripts[sidx].active = false
    return StOk
}

BridgeScriptFree(agent_ptr: *u8, script_ptr: *u8): i32 {
    if FindScriptIdx(script_ptr) < 0 { return StInvalidArgument }
    return WithInside(agent_ptr, 0, script_ptr, BridgeScriptFreeBody)
}
