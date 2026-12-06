// Why: Implements the C ABI bridge for native host classes, `oct_member` GC-traced fields, and `oct_visit` tracing during GC.
// What: `RegisterOneCClassInCtx`, `RunNativeTracePass`, `BridgeClassRegisterBatch`, `BridgeNativeNew`, `BridgeAllocOld`, `BridgeNativeExternal`, `BridgeNativeGetSlot`, `BridgeNativeSetSlot`, `BridgeMemberGet`, `BridgeMemberSet`, and `BridgeVisit`.
// How: Maps C `oct_member` offsets into a hidden GC-traced bag slot, validates instance brands and bounds with overflow-free arithmetic, and restricts `oct_visit` strictly to active `RunNativeTracePass` execution.

import octavian
import std.runtime

const EmptyCapiBrandSlots: []octavian.BrandSlotDesc = []

// =========================================================================
// Native Classes, `oct_member`, & `oct_visit`
// =========================================================================

RegisterOneCClassInCtx(
    ctx: mut InsideCtx,
    name: str,
    parent_id: u32,
    slot_count: u32,
    ext_bytes: u32,
    is_htmldda: bool,
    trace_fn: u64,
    fin_fn: u64,
    fin_ctx: u64,
): (st: i32, class_id: u32) {
    var p_off := 0
    var p_len := 0
    if parent_id != 0 {
        if pm := FindClassMeta(&*ctx, parent_id) {
            p_off = pm.name_off
            p_len = pm.name_len
        } else {
            return (st: StInvalidArgument, class_id: 0)
        }
    }
    nsp := ctx.tables.InternText(name) else { return (st: StOutOfMemory, class_id: 0) }
    parent_name := if parent_id != 0 { ctx.tables.TextSpan(p_off, p_len) } else { "" }
    name_s := ctx.tables.TextSpan(nsp.off, nsp.len)
    // Reserve 1 hidden GC-traced inline slot for `oct_member` bag whenever `ext_bytes >= 8`.
    total_slots := if ext_bytes >= 8 { slot_count +% 1 } else { slot_count }
    cid := ctx.w.RegisterNativeClassWithFlags(octavian.NativeClassDesc(
        name: name_s,
        parent_name: parent_name,
        member_count: total_slots,
        weak_slot_mask: 0,
        has_external: ext_bytes > 0,
        brand_slots: EmptyCapiBrandSlots,
        methods: octavian.EmptyNativeClassMethods,
        ctor: none,
        trace: none,
    ), is_htmldda) else err {
        st := match err {
            OutOfMemory { StOutOfMemory }
            _ { StInvalidArgument }
        }
        return (st: st, class_id: 0)
    }
    ctx.tables.classes.Push(CClassMeta(
        name_off: nsp.off,
        name_len: nsp.len,
        class_id: cid,
        parent_id: parent_id,
        slot_count: slot_count,
        external_bytes: ext_bytes,
        is_htmldda: is_htmldda,
        trace_fn: trace_fn,
        finalize_fn: fin_fn,
        finalize_ctx: fin_ctx,
    )) else { return (st: StOutOfMemory, class_id: 0) }
    return (st: StOk, class_id: cid)
}

FindClassMeta(ctx: &InsideCtx, class_id: u32): ?CClassMeta {
    for c in ctx.tables.classes.Items() {
        if c.class_id == class_id { return some(c) }
    }
    return none
}

// Invokes every live C class instance's `trace_fn` while GC tracing is active (`GInGcTrace == 1`).
RunNativeTracePass(ctx: mut InsideCtx) {
    if ctx.tables.in_native_trace {
        return
    }
    ctx.tables.in_native_trace = true
    defer {
        ctx.tables.in_native_trace = false
    }
    var sc := ctx.tables.a.Sub() else { return }
    defer sc.Free()
    var snap := List[int].New(&sc)
    for i in 0..ctx.tables.instances.Len() {
        if ctx.tables.instances[i].active {
            snap.Push(i) else { break }
        }
    }
    b := runtime.StackBounds()
    RelU64(&GTraceStackLo, u64(b.lo))
    RelU64(&GTraceStackHi, u64(b.hi))
    RelU64(&GTraceVisited, 0)
    prev_trace_ctx := AcqU64(&GTraceInsideAddr)
    RelU64(&GTraceInsideAddr, AddrOfMut(ctx))
    defer {
        RelU32(&GInGcTrace, 0)
        RelU64(&GTraceExtLo, 0)
        RelU64(&GTraceExtHi, 0)
        RelI32(&GTraceInstIdx, -1)
        RelU32(&GTraceBagSlot, 0)
        RelU64(&GTraceInsideAddr, prev_trace_ctx)
    }
    visitor_ptr := RefToOpaquePtr(&GVisitorTokenWord)
    for idx in snap.Items() {
        if idx < 0 || idx >= ctx.tables.instances.Len() { continue }
        inst := ctx.tables.instances[idx]
        if !inst.active { continue }
        if inst.weak_pin != 0 {
            live := ctx.w.ReadWeakRefPin(inst.weak_pin)
            if !octavian.IsWordRef(live) {
                ctx.tables.instances[idx].active = false
                if !inst.finalized {
                    ctx.tables.instances[idx].finalized = true
                    _ = ctx.w.UnpinCapiRoot(inst.weak_pin)
                    if cm := FindClassMeta(&*ctx, inst.class_id) {
                        if cm.finalize_fn != 0 {
                            CallClassFinalizeFn(cm.finalize_fn, VoidFromAddr(cm.finalize_ctx), VoidFromAddr(inst.ext_addr))
                        }
                    }
                }
                continue
            }
        }
        if cm := FindClassMeta(&*ctx, inst.class_id) {
            if cm.trace_fn != 0 && inst.ext_addr != 0 && inst.ext_len > 0 {
                RelU64(&GTraceInsideAddr, AddrOfMut(ctx))
                RelI32(&GTraceInstIdx, Trunc[i32](idx))
                RelU32(&GTraceBagSlot, cm.slot_count)
                RelU64(&GTraceExtLo, inst.ext_addr)
                RelU64(&GTraceExtHi, inst.ext_addr +% u64(inst.ext_len))
                RelU32(&GInGcTrace, 1)
                CallTraceFn(cm.trace_fn, visitor_ptr, VoidFromAddr(inst.ext_addr))
                RelU32(&GInGcTrace, 0)
                RelU64(&GTraceExtLo, 0)
                RelU64(&GTraceExtHi, 0)
                RelI32(&GTraceInstIdx, -1)
                RelU32(&GTraceBagSlot, 0)
            }
        }
    }
    ctx.tables.trace_visited_count = ctx.tables.trace_visited_count +% AcqU64(&GTraceVisited)
}

struct ParsedBatchClass {
    name_off: int
    name_len: int
    parent_off: int
    parent_len: int
    parent_id: u32
    slot_count: u32
    ext_bytes: u32
    is_htmldda: bool
    trace_fn: u64
    fin_fn: u64
    fin_ctx: u64
}

CopyStrInArena(a: &Arena, s: str): ?str from a {
    sb := s.AsBytes()
    if sb.Len() == 0 {
        return some("")
    }
    buf := a.Slice[u8](sb.Len()) else { return none }
    for i in 0..sb.Len() {
        buf[i] = sb[i]
    }
    s_out := str.From(buf[..]) else { return none }
    return some(s_out)
}

RegisterBatchInArena(sc: &Arena, ctx: mut InsideCtx, parsed: []ParsedBatchClass, out_ids: *u8): i32 {
    var descs := List[octavian.NativeClassDesc].New(sc)
    var dda_flags := List[bool].New(sc)
    for p in parsed {
        name_s := CopyStrInArena(sc, ctx.tables.TextSpan(p.name_off, p.name_len)) else { return StOutOfMemory }
        parent_s := if p.parent_id != 0 {
            CopyStrInArena(sc, ctx.tables.TextSpan(p.parent_off, p.parent_len)) else { return StOutOfMemory }
        } else {
            ""
        }
        total_slots := if p.ext_bytes >= 8 { p.slot_count +% 1 } else { p.slot_count }
        descs.Push(octavian.NativeClassDesc(
            name: name_s,
            parent_name: parent_s,
            member_count: total_slots,
            weak_slot_mask: 0,
            has_external: p.ext_bytes > 0,
            brand_slots: EmptyCapiBrandSlots,
            methods: octavian.EmptyNativeClassMethods,
            ctor: none,
            trace: none,
        )) else { return StOutOfMemory }
        dda_flags.Push(p.is_htmldda) else { return StOutOfMemory }
    }
    ids := ctx.w.RegisterNativeClassesWithFlags(sc, descs.Items(), dda_flags.Items()) else err {
        return match err {
            OutOfMemory { StOutOfMemory }
            _ { StInvalidArgument }
        }
    }
    if ids.Len() != parsed.Len() { return StOutOfMemory }
    for i in 0..parsed.Len() {
        p := parsed[i]
        cid := ids[i]
        ctx.tables.classes.Push(CClassMeta(
            name_off: p.name_off,
            name_len: p.name_len,
            class_id: cid,
            parent_id: p.parent_id,
            slot_count: p.slot_count,
            external_bytes: p.ext_bytes,
            is_htmldda: p.is_htmldda,
            trace_fn: p.trace_fn,
            finalize_fn: p.fin_fn,
            finalize_ctx: p.fin_ctx,
        )) else { return StOutOfMemory }
        WriteAt[u32](out_ids, i * 4, cid)
    }
    return StOk
}

BridgeClassRegisterBatchBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    count := arg.len_arg
    if count == 0 { return StOk }
    if count > 256 || !ValidAlignedPtr(arg.ptr_arg, 8) || !ValidAlignedPtr(arg.ptr2, 4) { return StInvalidArgument }
    var sc := ctx.tables.a.Sub() else { return StOutOfMemory }
    defer sc.Free()
    var parsed := List[ParsedBatchClass].New(&sc)
    for i in 0..Cast[int](count) {
        off := i * 64
        sz := ReadAt[u32](arg.ptr_arg, off)
        if sz < 56 { return StInvalidArgument }
        if sz > 64 { return StVersion }
        name_ptr := ReadAt[*u8](arg.ptr_arg, off + 8)
        name_len := ReadAt[uint](arg.ptr_arg, off + 16)
        parent_id := ReadAt[u32](arg.ptr_arg, off + 24)
        slot_count := ReadAt[u32](arg.ptr_arg, off + 28)
        ext_bytes := ReadAt[u32](arg.ptr_arg, off + 32)
        flags := ReadAt[u32](arg.ptr_arg, off + 36)
        trace_fn := PtrAddr(ReadAt[*u8](arg.ptr_arg, off + 40))
        fin_fn := PtrAddr(ReadAt[*u8](arg.ptr_arg, off + 48))
        fin_ctx := if sz >= 64 { PtrAddr(ReadAt[*u8](arg.ptr_arg, off + 56)) } else { u64(0) }
        if name_len == 0 || name_len > 256 || PtrAddr(name_ptr) == 0 { return StInvalidArgument }
        cname := str.From(ConstSlice[u8](name_ptr, name_len)) else { return StInvalidArgument }
        var p_off := 0
        var p_len := 0
        if parent_id != 0 {
            if pm := FindClassMeta(&*ctx, parent_id) {
                p_off = pm.name_off
                p_len = pm.name_len
            } else {
                return StInvalidArgument
            }
        }
        nsp := ctx.tables.InternText(cname) else { return StOutOfMemory }
        parsed.Push(ParsedBatchClass(
            name_off: nsp.off,
            name_len: nsp.len,
            parent_off: p_off,
            parent_len: p_len,
            parent_id: parent_id,
            slot_count: slot_count,
            ext_bytes: ext_bytes,
            is_htmldda: (flags & 1) != 0,
            trace_fn: trace_fn,
            fin_fn: fin_fn,
            fin_ctx: fin_ctx,
        )) else { return StOutOfMemory }
    }
    return RegisterBatchInArena(&sc, ctx, parsed.Items(), arg.ptr2)
}

BridgeClassRegisterBatch(agent_ptr: *u8, descs: *u8, count: uint, out_ids: *u8): i32 {
    if count > 0 && (!ValidAlignedPtr(descs, 8) || !ValidAlignedPtr(out_ids, 4)) { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: 0, u64_arg2: 0, u64_arg3: 0, ptr_arg: descs, len_arg: count, ptr2: out_ids, len2: 0, ptr3: NullPtr(),
    ), BridgeClassRegisterBatchBody)
}

AllocNativeInstInCtx(ctx: mut InsideCtx, realm_ptr: *u8, class_id: u32, old_space: bool, out_val: *u8): i32 {
    if !ValidAlignedPtr(out_val, 8) { return StInvalidArgument }
    cm := FindClassMeta(&*ctx, class_id) else { return StInvalidArgument }
    var switched := false
    var prev_realm: u32 = 0
    if PtrAddr(realm_ptr) != 0 {
        r_idx := FindRealmIdx(realm_ptr)
        if r_idx < 0 || r_idx >= ctx.tables.realms.Len() || !ctx.tables.realms[r_idx].active { return StInvalidArgument }
        prev := ctx.w.SwitchRealm(ctx.tables.realms[r_idx].realm_id) else { return StInvalidArgument }
        prev_realm = prev
        switched = true
    }
    defer {
        if switched { _ = ctx.w.SwitchRealm(prev_realm) }
    }
    var ext_addr: u64 = 0
    if cm.external_bytes > 0 {
        words := (Cast[int](cm.external_bytes) + 7) / 8
        buf := ctx.tables.a.Slice[u64](words) else { return StOutOfMemory }
        for k in 0..words { buf[k] = 0 }
        ext_addr = AddrOf(&buf[0])
    }
    if !ctx.area.HasSlotCapacity(1) { return StOutOfMemory }
    inst_idx := ctx.tables.instances.Len()
    gen_v := ctx.tables.NextGen()
    inst_handle := (u64(gen_v) << 32) | Cast[u64](inst_idx + 1)
    made := ctx.w.AllocNativeInstanceWithWeakPin(class_id, inst_handle, old_space) else { return StOutOfMemory }
    ctx.tables.instances.Push(CInstanceEntry(
        active: true, finalized: false, gen32: gen_v, class_id: class_id,
        weak_pin: made.weak_pin, ext_addr: ext_addr, ext_len: cm.external_bytes,
    )) else {
        if made.weak_pin != 0 { _ = ctx.w.UnpinCapiRoot(made.weak_pin) }
        return StOutOfMemory
    }
    wo := ctx.area.Wrap(mut *ctx.w, made.obj)
    if wo.status != StOk {
        ctx.tables.instances[inst_idx].active = false
        ctx.tables.instances[inst_idx].finalized = true
        if made.weak_pin != 0 { _ = ctx.w.UnpinCapiRoot(made.weak_pin) }
        return wo.status
    }
    WriteAt[u64](out_val, 0, wo.out_h)
    return StOk
}

BridgeNativeNewBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    return AllocNativeInstInCtx(ctx, arg.ptr_arg, Trunc[u32](arg.u64_arg), false, arg.ptr2)
}

BridgeNativeNew(agent_ptr: *u8, realm_ptr: *u8, class_id: u32, out_val: *u8): i32 {
    if !ValidAlignedPtr(out_val, 8) { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: u64(class_id), u64_arg2: 0, u64_arg3: 0, ptr_arg: realm_ptr, len_arg: 0, ptr2: out_val, len2: 0, ptr3: NullPtr(),
    ), BridgeNativeNewBody)
}

BridgeAllocOldBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    return AllocNativeInstInCtx(ctx, arg.ptr_arg, Trunc[u32](arg.u64_arg), true, arg.ptr2)
}

BridgeAllocOld(agent_ptr: *u8, realm_ptr: *u8, class_id: u32, out_val: *u8): i32 {
    if !ValidAlignedPtr(out_val, 8) { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: u64(class_id), u64_arg2: 0, u64_arg3: 0, ptr_arg: realm_ptr, len_arg: 0, ptr2: out_val, len2: 0, ptr3: NullPtr(),
    ), BridgeAllocOldBody)
}

ResolveInstanceEntry(ctx: &InsideCtx, obj: octavian.Value): ?CInstanceEntry {
    ext_h := ctx.w.NativeExternalHandle(obj) else { return none }
    slot1 := ext_h & 0xFFFF_FFFF
    gen_v := Trunc[u32](ext_h >> 32)
    if slot1 == 0 || Cast[int](slot1) > ctx.tables.instances.Len() { return none }
    inst := ctx.tables.instances[Cast[int](slot1 - 1)]
    if !inst.active || inst.gen32 != gen_v { return none }
    return some(inst)
}

BridgeNativeExternalBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 8) { return StInvalidArgument }
    obj := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    class_id := Trunc[u32](arg.u64_arg2)
    if !ctx.w.NativeIsInstance(obj, class_id) { return StInvalidArgument }
    inst := ResolveInstanceEntry(&*ctx, obj) else { return StInvalidArgument }
    WriteAt[*u8](arg.ptr_arg, 0, VoidFromAddr(inst.ext_addr))
    return StOk
}

BridgeNativeExternal(agent_ptr: *u8, val: u64, class_id: u32, out_ptr: *u8): i32 {
    if !ValidAlignedPtr(out_ptr, 8) { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: val, u64_arg2: u64(class_id), u64_arg3: 0, ptr_arg: out_ptr, len_arg: 0, ptr2: NullPtr(), len2: 0, ptr3: NullPtr(),
    ), BridgeNativeExternalBody)
}

BridgeNativeGetSlotBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 8) { return StInvalidArgument }
    obj := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    inst := ResolveInstanceEntry(&*ctx, obj) else { return StInvalidArgument }
    cm := FindClassMeta(&*ctx, inst.class_id) else { return StInvalidArgument }
    slot := Trunc[u32](arg.u64_arg2)
    if slot >= cm.slot_count { return StInvalidArgument }
    val := ctx.w.NativeGetSlot(obj, slot) else { return StInvalidArgument }
    w := ctx.area.Wrap(mut *ctx.w, val)
    if w.status != StOk { return w.status }
    WriteAt[u64](arg.ptr_arg, 0, w.out_h)
    return StOk
}

BridgeNativeGetSlot(agent_ptr: *u8, obj: u64, slot: u32, out_val: *u8): i32 {
    if !ValidAlignedPtr(out_val, 8) { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: obj, u64_arg2: u64(slot), u64_arg3: 0, ptr_arg: out_val, len_arg: 0, ptr2: NullPtr(), len2: 0, ptr3: NullPtr(),
    ), BridgeNativeGetSlotBody)
}

BridgeNativeSetSlotBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    obj := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    val := ctx.area.Unwrap(&*ctx.w, arg.u64_arg3) else { return StWrongAgent }
    inst := ResolveInstanceEntry(&*ctx, obj) else { return StInvalidArgument }
    cm := FindClassMeta(&*ctx, inst.class_id) else { return StInvalidArgument }
    slot := Trunc[u32](arg.u64_arg2)
    if slot >= cm.slot_count { return StInvalidArgument }
    if !ctx.w.NativeSetSlot(obj, slot, val) { return StInvalidArgument }
    return StOk
}

BridgeNativeSetSlot(agent_ptr: *u8, obj: u64, slot: u32, val: u64): i32 {
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: obj, u64_arg2: u64(slot), u64_arg3: val, ptr_arg: NullPtr(), len_arg: 0, ptr2: NullPtr(), len2: 0, ptr3: NullPtr(),
    ), BridgeNativeSetSlotBody)
}

MemberInBounds(inst: &CInstanceEntry, m_ptr: *u8): bool {
    if !ValidAlignedPtr(m_ptr, 8) || inst.ext_addr == 0 || inst.ext_len < 8 { return false }
    addr := PtrAddr(m_ptr)
    return addr >= inst.ext_addr && (addr -% inst.ext_addr) <= (u64(inst.ext_len) -% 8)
}

BridgeMemberGetBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 8) || !ValidAlignedPtr(arg.ptr2, 8) { return StInvalidArgument }
    obj := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    inst := ResolveInstanceEntry(&*ctx, obj) else { return StInvalidArgument }
    if !MemberInBounds(&inst, arg.ptr_arg) { return StInvalidArgument }
    cm := FindClassMeta(&*ctx, inst.class_id) else { return StInvalidArgument }
    elem_idx := Trunc[u32]((PtrAddr(arg.ptr_arg) -% inst.ext_addr) >> 3)
    val := ctx.w.GetNativeMemberBagSlot(obj, cm.slot_count, elem_idx)
    w := ctx.area.Wrap(mut *ctx.w, val)
    if w.status != StOk { return w.status }
    WriteAt[u64](arg.ptr2, 0, w.out_h)
    return StOk
}

BridgeMemberGet(agent_ptr: *u8, inst_val: u64, member_ptr: *u8, out_val: *u8): i32 {
    if !ValidAlignedPtr(member_ptr, 8) || !ValidAlignedPtr(out_val, 8) { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: inst_val, u64_arg2: 0, u64_arg3: 0, ptr_arg: member_ptr, len_arg: 0, ptr2: out_val, len2: 0, ptr3: NullPtr(),
    ), BridgeMemberGetBody)
}

BridgeMemberSetBody(ctx: mut InsideCtx, arg: InsideCallArg): i32 {
    if !ValidAlignedPtr(arg.ptr_arg, 8) { return StInvalidArgument }
    obj := ctx.area.Unwrap(&*ctx.w, arg.u64_arg) else { return StWrongAgent }
    val := ctx.area.Unwrap(&*ctx.w, arg.u64_arg2) else { return StWrongAgent }
    inst := ResolveInstanceEntry(&*ctx, obj) else { return StInvalidArgument }
    if !MemberInBounds(&inst, arg.ptr_arg) { return StInvalidArgument }
    cm := FindClassMeta(&*ctx, inst.class_id) else { return StInvalidArgument }
    elem_idx := Trunc[u32]((PtrAddr(arg.ptr_arg) -% inst.ext_addr) >> 3)
    if !ctx.w.SetNativeMemberBagSlot(obj, cm.slot_count, elem_idx, val) { return StOutOfMemory }
    // Diagnostic non-pin tag only; never read or trusted on get/set/visit.
    WriteAt[u64](arg.ptr_arg, 0, (u64(inst.gen32) << 32) | u64(elem_idx +% 1))
    return StOk
}

BridgeMemberSet(agent_ptr: *u8, inst_val: u64, member_ptr: *u8, val: u64): i32 {
    if !ValidAlignedPtr(member_ptr, 8) { return StInvalidArgument }
    return WithInsideArgs(agent_ptr, InsideCallArg(
        u64_arg: inst_val, u64_arg2: val, u64_arg3: 0, ptr_arg: member_ptr, len_arg: 0, ptr2: NullPtr(), len2: 0, ptr3: NullPtr(),
    ), BridgeMemberSetBody)
}

struct VisitMemberArg {
    inst_idx: i32
    bag_slot: u32
    elem_idx: u32
}

VisitMemberInTraceCtx(ctx: mut InsideCtx, va: VisitMemberArg): i32 {
    idx := Cast[int](va.inst_idx)
    if idx < 0 || idx >= ctx.tables.instances.Len() { return StInvalidArgument }
    inst := ctx.tables.instances[idx]
    if !inst.active || inst.weak_pin == 0 { return StInvalidArgument }
    live := ctx.w.ReadWeakRefPin(inst.weak_pin)
    if !octavian.IsWordRef(live) { return StOk }
    tr := ctx.w.TraceNativeMemberBagSlot(live, va.bag_slot, va.elem_idx)
    add_n := if tr.visited > 0 { u64(tr.visited) } else { u64(1) }
    _ = AddU64(&GTraceVisited, add_n)
    return StOk
}

// Strictly rejects calls outside active GC trace (`StNotInside`), invalid visitor (`StNotInside`/`StInvalidArgument`),
// and out-of-bounds `oct_member` pointers with overflow-free arithmetic (`StInvalidArgument`).
BridgeVisit(visitor_ptr: *u8, member_ptr: *u8): i32 {
    if PtrAddr(visitor_ptr) == 0 || !ValidAlignedPtr(member_ptr, 8) { return StInvalidArgument }
    if !OnActiveTraceStack() { return StNotInside }
    if PtrAddr(visitor_ptr) != AddrOf(&GVisitorTokenWord) { return StNotInside }
    lo := AcqU64(&GTraceExtLo)
    hi := AcqU64(&GTraceExtHi)
    m_addr := PtrAddr(member_ptr)
    if lo == 0 || hi <= lo || (hi -% lo) < 8 || m_addr < lo || (m_addr -% lo) > (hi -% lo -% 8) {
        return StInvalidArgument
    }
    ctx_addr := AcqU64(&GTraceInsideAddr)
    if ctx_addr == 0 { return StNotInside }
    va := VisitMemberArg(
        inst_idx: AcqI32(&GTraceInstIdx),
        bag_slot: AcqU32(&GTraceBagSlot),
        elem_idx: Trunc[u32]((m_addr -% lo) >> 3),
    )
    return CallMutFromAddr[InsideCtx, VisitMemberArg](Trunc[uint](ctx_addr), va, VisitMemberInTraceCtx)
}
