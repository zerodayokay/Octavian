// JS-backed WebAssembly cell accessors and linear-memory / table helper operations for `NativeWasmInst` (`plan/W1.md`, `L-677`).
// 100% pure safe Mk (zero unsafe); strict CS38 moving-GC rooting across every allocating operation.

import front_wasm = oct_front.wasm
import oct_exec.builtins.bigint
import oct_exec.builtins.buffer
import oct_exec.builtins.object
import oct_exec.runtime
import oct_exec.wasm
import oct_heap.barrier
import oct_heap.cage
import oct_heap.shared_mem
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.realm
import oct_object.shape
import oct_object.value
import std.atomic
import std.raw
import wasm_jit = wasm

// Exact cell layout constants matching `engine/exec/builtins/wasm/{module,instance,memory,table_global}.mk`.
const JsWasmModCellBytes: u64 = cage.ObjectHeaderBytes +% 8
const JsWasmInstCellBytes: u64 = cage.ObjectHeaderBytes +% 16
const JsWasmMemCellBytes: u64 = cage.ObjectHeaderBytes +% 16
const JsWasmSingleCellBytes: u64 = cage.ObjectHeaderBytes +% 8

const JsInstSlotModule: u32 = 0
const JsInstSlotFuncs: u32 = 1
const JsInstSlotMems: u32 = 2
const JsInstSlotTables: u32 = 3
const JsInstSlotGlobals: u32 = 4
const JsInstSlotElems: u32 = 5
const JsInstSlotDataDropped: u32 = 6
const JsInstSlotImportFuncs: u32 = 7

const JsMemFlagHasMax: u32 = 1
const JsMemFlagShared: u32 = 2
const JsMemFlagDataStore: u32 = 4
const JsMemFlagHeapFallback: u32 = 8
const JsMemFlagGuardedExternal: u32 = 16
const JsMemHandleFlagGuardedExternal: u64 = u64(1) << 62
const JsMemMetaPages: u64 = 0
const JsMemMetaMax: u64 = 4
const JsMemMetaFlags: u64 = 8
const JsMemMetaStoreId: u64 = 12
const JsMemMetaWords: u32 = 4

const JsTableFlagHasMax: u64 = u64(1) << 32
const JsTableFlagExternRef: u64 = u64(1) << 33
const JsGlobalFlagMutable: u64 = u64(1) << 8

// Stack-linked GC-rooted activation frame pushed during each JS -> native Wasm call (re-entrancy safe).
view struct JsWasmCallFrame {
    t: &runtime.Temps
    inst_slot: u64
    ref_tbl_slot: u64
    tmp_slot: u64
    prev_addr: uint
}

// ---- Low-Level JS Cell Accessors (Zero Allocation) ----

JsLoadAnySlot(env: &runtime.Env, obj_idx: u32, i: u32): word.Value {
    store_idx := env.s.bt.CellLoadRef32(env.s.c, obj_idx, cage.ObjectHeaderBytes, cage.OffElements)
    if store_idx == 0 {
        return word.Undefined
    }
    len := env.s.bt.CellLoadRef32(env.s.c, store_idx, elements.StoreHeaderBytes, elements.OffStoreLength)
    if i >= len {
        return word.Undefined
    }
    cap := env.s.bt.CellLoadRef32(env.s.c, store_idx, elements.StoreHeaderBytes, elements.OffStoreCapacity)
    size := elements.LatticeStoreBytes(elements.KindPackedAny, cap)
    return env.s.bt.CellLoadValue(env.s.c, store_idx, size, elements.StoreHeaderBytes +% (u64(i) << 3))
}

JsStoreAnySlot(env: mut runtime.Env, obj_idx: u32, i: u32, val: word.Value): bool {
    store_idx := env.s.bt.CellLoadRef32(env.s.c, obj_idx, cage.ObjectHeaderBytes, cage.OffElements)
    if store_idx == 0 {
        return false
    }
    cap := env.s.bt.CellLoadRef32(env.s.c, store_idx, elements.StoreHeaderBytes, elements.OffStoreCapacity)
    if i >= cap {
        return false
    }
    size := elements.LatticeStoreBytes(elements.KindPackedAny, cap)
    return barrier.WriteBarrierValue(env.s.c, mut *env.s.bt, mut *env.s.bctx, mut *env.s.agent_cx, store_idx, size, elements.StoreHeaderBytes +% (u64(i) << 3), val)
}

JsAnySlotLen(env: &runtime.Env, obj_idx: u32): u32 {
    store_idx := env.s.bt.CellLoadRef32(env.s.c, obj_idx, cage.ObjectHeaderBytes, cage.OffElements)
    if store_idx == 0 {
        return 0
    }
    return env.s.bt.CellLoadRef32(env.s.c, store_idx, elements.StoreHeaderBytes, elements.OffStoreLength)
}

JsAllocAnyHolder(env: mut runtime.Env): ?word.Value {
    t := runtime.ReserveTop(env, 1) else { return none }
    defer runtime.Release(env, t)
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, realm.ProtoNull, 0, 0, env.realm.Subspace(), 0)) else {
        return none
    }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedAny, closure.NoSlots[..]) else {
        return none
    }
    t.Store(mut *env.vs, 0, word.EncodeObjectUnchecked(o.idx))
    return some(t.Load(&*env.vs, 0))
}

JsPushAnySlot(env: mut runtime.Env, t: &runtime.Temps, holder_slot: u64, val_slot: u64): ?u32 {
    holder_idx := word.RefIndex(t.Load(&*env.vs, holder_slot))
    store_idx := env.s.bt.CellLoadRef32(env.s.c, holder_idx, cage.ObjectHeaderBytes, cage.OffElements)
    var len: u32 = 0
    var cap: u32 = 0
    if store_idx != 0 {
        len = env.s.bt.CellLoadRef32(env.s.c, store_idx, elements.StoreHeaderBytes, elements.OffStoreLength)
        cap = env.s.bt.CellLoadRef32(env.s.c, store_idx, elements.StoreHeaderBytes, elements.OffStoreCapacity)
    }
    if len >= cap {
        new_cap := if cap == 0 { u32(8) } else { cap *% 2 }
        var h := runtime.HeapOf(mut *env.s)
        sv := elements.NewLatticeStore(mut h, elements.KindPackedAny, new_cap, len +% 1, 0) else {
            return none
        }
        old_store := h.Blocks().CellLoadRef32(h.Cage(), word.RefIndex(t.Load(&*env.vs, holder_slot)), cage.ObjectHeaderBytes, cage.OffElements)
        if old_store != 0 && len > 0 {
            old_cap := h.Blocks().CellLoadRef32(h.Cage(), old_store, elements.StoreHeaderBytes, elements.OffStoreCapacity)
            old_size := elements.LatticeStoreBytes(elements.KindPackedAny, old_cap)
            var i: u32 = 0
            for i < len {
                old_v := h.Blocks().CellLoadValue(h.Cage(), old_store, old_size, elements.StoreHeaderBytes +% (u64(i) << 3))
                _ = elements.WriteSlot(mut h, &sv, i, old_v, true)
                i = i +% 1
            }
        }
        _ = elements.WriteSlot(mut h, &sv, len, t.Load(&*env.vs, val_slot), true)
        if !elements.InstallStore(mut h, word.RefIndex(t.Load(&*env.vs, holder_slot)), &sv) {
            return none
        }
        return some(len)
    }
    if !JsStoreAnySlot(env, holder_idx, len, t.Load(&*env.vs, val_slot)) {
        return none
    }
    st_now := env.s.bt.CellLoadRef32(env.s.c, word.RefIndex(t.Load(&*env.vs, holder_slot)), cage.ObjectHeaderBytes, cage.OffElements)
    size := elements.LatticeStoreBytes(elements.KindPackedAny, cap)
    _ = env.s.bt.CellStoreRef32(env.s.c, st_now, size, elements.OffStoreLength, len +% 1)
    return some(len)
}

JsIsWasmObjType(env: &runtime.Env, v: word.Value, want: u16): bool {
    if !word.IsObject(v) {
        return false
    }
    idx := word.RefIndex(v)
    sid := env.s.bt.CellLoadShapeId(env.s.c, idx, cage.ObjectHeaderBytes)
    return env.ss.GetShape(sid).instance_type == want
}

JsDecodeExportedWasmFn(env: &runtime.Env, v: word.Value): ?(inst_obj: word.Value, func_idx: u32) {
    if !JsIsWasmObjType(env, v, cell.InstanceMethodFunction) {
        return none
    }
    idx := word.RefIndex(v)
    if env.s.bt.CellLoadRef32(env.s.c, idx, closure.OffHomeObject, closure.OffCaptureCount) != 2 {
        return none
    }
    size := closure.CaptureOffset(2)
    cap0 := env.s.bt.CellLoadValue(env.s.c, idx, size, closure.OffFirstCapture)
    if !JsIsWasmObjType(env, cap0, cell.InstanceWasmInstance) {
        return none
    }
    cap1 := env.s.bt.CellLoadValue(env.s.c, idx, size, closure.OffFirstCapture +% 8)
    if !word.IsInt32(cap1) {
        return none
    }
    return some((inst_obj: cap0, func_idx: Trunc[u32](word.UnboxInt32(cap1))))
}

JsReadMemMetaU32(env: &runtime.Env, mem_idx: u32, off: u64): u32 {
    store := env.s.bt.CellLoadRef32(env.s.c, mem_idx, cage.ObjectHeaderBytes, cage.OffElements)
    if store == 0 {
        return 0
    }
    size := elements.LatticeStoreBytes(elements.KindPackedInt32, JsMemMetaWords)
    return env.s.bt.CellLoadRef32(env.s.c, store, size, elements.StoreHeaderBytes +% off)
}

JsWriteMemMetaU32(env: &runtime.Env, mem_idx: u32, off: u64, val: u32): bool {
    store := env.s.bt.CellLoadRef32(env.s.c, mem_idx, cage.ObjectHeaderBytes, cage.OffElements)
    if store == 0 {
        return false
    }
    size := elements.LatticeStoreBytes(elements.KindPackedInt32, JsMemMetaWords)
    return env.s.bt.CellStoreRef32(env.s.c, store, size, elements.StoreHeaderBytes +% off, val)
}

JsInstMemObj(env: &runtime.Env, inst_obj: word.Value, mem_idx: u32): ?u32 {
    mems := JsLoadAnySlot(env, word.RefIndex(inst_obj), JsInstSlotMems)
    if !word.IsObject(mems) {
        return none
    }
    m := JsLoadAnySlot(env, word.RefIndex(mems), mem_idx)
    if !JsIsWasmObjType(env, m, cell.InstanceWasmMemory) {
        return none
    }
    return some(word.RefIndex(m))
}

JsInstTableObj(env: &runtime.Env, inst_obj: word.Value, tbl_idx: u32): ?u32 {
    tbls := JsLoadAnySlot(env, word.RefIndex(inst_obj), JsInstSlotTables)
    if !word.IsObject(tbls) {
        return none
    }
    tb := JsLoadAnySlot(env, word.RefIndex(tbls), tbl_idx)
    if !JsIsWasmObjType(env, tb, cell.InstanceWasmTable) {
        return none
    }
    return some(word.RefIndex(tb))
}

JsInstGlobalObj(env: &runtime.Env, inst_obj: word.Value, glob_idx: u32): ?u32 {
    globs := JsLoadAnySlot(env, word.RefIndex(inst_obj), JsInstSlotGlobals)
    if !word.IsObject(globs) {
        return none
    }
    g := JsLoadAnySlot(env, word.RefIndex(globs), glob_idx)
    if !JsIsWasmObjType(env, g, cell.InstanceWasmGlobal) {
        return none
    }
    return some(word.RefIndex(g))
}

JsGlobalTypeOf(env: &runtime.Env, glob_idx: u32): front_wasm.GlobalType {
    meta := env.s.bt.CellLoadValue(env.s.c, glob_idx, JsWasmSingleCellBytes, cell.OffWasmHandle)
    vt := front_wasm.ValType.FromByte(Trunc[u8](meta & 0xFF)) else { front_wasm.ValType.I32 }
    return front_wasm.GlobalType(val_type: vt, mutable: (meta & JsGlobalFlagMutable) != 0)
}

JsLoadGlobalBits(env: &runtime.Env, glob_idx: u32): (lo: u64, hi: u64) {
    w0 := u64(Trunc[u32](word.UnboxInt32(JsLoadAnySlot(env, glob_idx, 0))))
    w1 := u64(Trunc[u32](word.UnboxInt32(JsLoadAnySlot(env, glob_idx, 1))))
    w2 := u64(Trunc[u32](word.UnboxInt32(JsLoadAnySlot(env, glob_idx, 2))))
    w3 := u64(Trunc[u32](word.UnboxInt32(JsLoadAnySlot(env, glob_idx, 3))))
    return (lo: w0 | (w1 << 32), hi: w2 | (w3 << 32))
}

JsStoreGlobalBits(env: mut runtime.Env, glob_idx: u32, lo: u64, hi: u64) {
    _ = JsStoreAnySlot(env, glob_idx, 0, word.BoxInt32(Trunc[i32](Trunc[u32](lo & 0xFFFF_FFFF))))
    _ = JsStoreAnySlot(env, glob_idx, 1, word.BoxInt32(Trunc[i32](Trunc[u32](lo >> 32))))
    _ = JsStoreAnySlot(env, glob_idx, 2, word.BoxInt32(Trunc[i32](Trunc[u32](hi & 0xFFFF_FFFF))))
    _ = JsStoreAnySlot(env, glob_idx, 3, word.BoxInt32(Trunc[i32](Trunc[u32](hi >> 32))))
}

JsReadWasmModuleBytes(env: &runtime.Env, alloc: &Alloc, mod_idx: u32): OutOfMemory!HeapList[u8] from alloc {
    handle := env.s.bt.CellLoadValue(env.s.c, mod_idx, JsWasmModCellBytes, cell.OffWasmHandle)
    byte_len := Trunc[u32](handle & 0xFFFF_FFFF)
    var out := HeapList[u8].New(alloc)
    onerr out.Free(alloc)
    if byte_len == 0 {
        return out
    }
    store_idx := env.s.bt.CellLoadRef32(env.s.c, mod_idx, cage.ObjectHeaderBytes, cage.OffElements)
    if store_idx == 0 {
        return out
    }
    store_size := buffer.BufferStoreSize(env, store_idx)
    try out.Reserve(alloc, Cast[int](byte_len))
    var i: u32 = 0
    for i < byte_len {
        try out.Push(alloc, buffer.ReadByte(env, store_idx, store_size, u64(i)))
        i = i +% 1
    }
    return out
}

JsInternRef(env: mut runtime.Env, f: &JsWasmCallFrame, v: word.Value): u64 {
    if word.IsNull(v) {
        return 0
    }
    // Root `v` in `f.t[f.tmp_slot]` BEFORE lazily allocating `ref_tbl` (strict CS38!).
    f.t.Store(mut *env.vs, f.tmp_slot, v)
    if !word.IsObject(f.t.Load(&*env.vs, f.ref_tbl_slot)) {
        rt := JsAllocAnyHolder(env) else { return 0 }
        f.t.Store(mut *env.vs, f.ref_tbl_slot, rt)
    }
    slot := JsPushAnySlot(env, f.t, f.ref_tbl_slot, f.tmp_slot) else { return 0 }
    return u64(slot) +% 1
}

JsResolveRef(env: &runtime.Env, f: &JsWasmCallFrame, handle: u64): word.Value {
    if handle == 0 {
        return word.Null
    }
    rt := f.t.Load(&*env.vs, f.ref_tbl_slot)
    if !word.IsObject(rt) {
        return word.Null
    }
    return JsLoadAnySlot(env, word.RefIndex(rt), Trunc[u32](handle -% 1))
}

JsConvertToWasmSlot(env: mut runtime.Env, f: &JsWasmCallFrame, t: &runtime.Temps, val_slot: u64, vt: front_wasm.ValType): ?wasm_jit.WasmArgSlot {
    return match vt {
        .I32 {
            n := object.ToNumber(env, t.Load(&*env.vs, val_slot)) else { return none }
            some(wasm_jit.WasmArgSlot(lo: u64(Trunc[u32](object.Int32Of(n))), hi: 0))
        }
        .I64 {
            i := bigint.ToBigInt64(env, t.Load(&*env.vs, val_slot)) else { return none }
            some(wasm_jit.WasmArgSlot(lo: Trunc[u64](i), hi: 0))
        }
        .F32 {
            n := object.ToNumber(env, t.Load(&*env.vs, val_slot)) else { return none }
            fx := Cast[f32](n)
            some(wasm_jit.WasmArgSlot(lo: u64(fx.Bits()), hi: 0))
        }
        .F64 {
            n := object.ToNumber(env, t.Load(&*env.vs, val_slot)) else { return none }
            some(wasm_jit.WasmArgSlot(lo: n.Bits(), hi: 0))
        }
        .FuncRef {
            if word.IsNull(t.Load(&*env.vs, val_slot)) {
                some(wasm_jit.WasmArgSlot(lo: 0, hi: 0))
            } else if JsDecodeExportedWasmFn(&*env, t.Load(&*env.vs, val_slot)).IsSome() {
                h := JsInternRef(env, f, t.Load(&*env.vs, val_slot))
                some(wasm_jit.WasmArgSlot(lo: h, hi: 0))
            } else {
                _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "WebAssembly funcref must be null or an exported WebAssembly function")
                none
            }
        }
        .ExternRef {
            if word.IsNull(t.Load(&*env.vs, val_slot)) {
                some(wasm_jit.WasmArgSlot(lo: 0, hi: 0))
            } else {
                h := JsInternRef(env, f, t.Load(&*env.vs, val_slot))
                some(wasm_jit.WasmArgSlot(lo: h, hi: 0))
            }
        }
        .V128 {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "v128 values cannot cross the JavaScript/WebAssembly boundary")
            none
        }
    }
}

JsSlotToJsVal(env: mut runtime.Env, f: &JsWasmCallFrame, vt: front_wasm.ValType, slot: wasm_jit.WasmArgSlot): word.Value {
    return match vt {
        .I32 { word.BoxInt32(Trunc[i32](Trunc[u32](slot.lo))) }
        .I64 { bigint.FromInt64(env, Trunc[i64](slot.lo)) }
        .F32 { value.FromNumber(Cast[f64](f32.FromBits(Trunc[u32](slot.lo)))) }
        .F64 { value.FromNumber(f64.FromBits(slot.lo)) }
        .FuncRef | .ExternRef { JsResolveRef(&*env, f, slot.lo) }
        .V128 { runtime.ThrowIn(env, runtime.ErrorKind.TypeError, "v128 values cannot cross the JavaScript/WebAssembly boundary") }
    }
}

// ---- Active JS Env + Frame Dispatcher for `NativeWasmInst` Helpers ----

view struct JsHelperEnvCall[A] {
    inst: mut NativeWasmInst
    frame: &JsWasmCallFrame
    arg: &A
    out: mut WasmHelperOut
    body: fn(mut runtime.Env, mut NativeWasmInst, &JsWasmCallFrame, &A): WasmHelperOut
}

WithJsWasmEnv[A](
    inst: mut NativeWasmInst,
    arg: &A,
    def_out: WasmHelperOut,
    body: fn(mut runtime.Env, mut NativeWasmInst, &JsWasmCallFrame, &A): WasmHelperOut,
): WasmHelperOut {
    env_addr := Trunc[uint](inst.vm_ctx.env_ptr)
    frame_addr := inst.js_frame_addr
    if env_addr == 0 || (env_addr & 7) != 0 || frame_addr == 0 || (frame_addr & 7) != 0 {
        return def_out
    }
    frame := RtRef[JsWasmCallFrame](frame_addr)
    var out := def_out
    call := JsHelperEnvCall[A](inst: inst, frame: frame, arg: arg, out: mut out, body: body)
    RtWithMut[runtime.Env, JsHelperEnvCall[A]](env_addr, call, fn(env: mut runtime.Env, c: JsHelperEnvCall[A]) {
        JsHelperEnvCall(inst: im, frame: fr, arg: a, out: o, body: f) := c
        *o = f(env, im, fr, a)
    })
    return out
}

// ---- Guarded External Linear-Memory Locked Helpers ----

struct GuardedMemInfo {
    ok: bool
    base: u64
    size: u64
}

LiveWasmLookupGuardedMem(ctx: uint, mem_id: u32): ?(base: u64, size: u64) {
    if ctx == 0 || (ctx & 7) != 0 || mem_id == 0 {
        return none
    }
    st_ro := RtRef[LiveTierState](ctx)
    // acquire; pairs with the release in LiveTierRuntime.Close
    if st_ro.magic != LiveTierMagic || st_ro.self_addr != ctx || st_ro.closed_atomic.Load(atomic.Acquire) != 0 {
        return none
    }
    lock_ref := RtRef[atomic.Spin[u32]](raw.Addr(raw.Of(&st_ro.state_lock)))
    var g := lock_ref.Lock()
    defer g.Unlock()
    var out := GuardedMemInfo(ok: false, base: 0, size: 0)
    RtWithMut[LiveTierState, (mid: u32, info: mut GuardedMemInfo)](
        ctx,
        (mid: mem_id, info: mut out),
        fn(st: mut LiveTierState, a: (mid: u32, info: mut GuardedMemInfo)) {
            if st.closed || a.mid == 0 || Cast[int](a.mid) > st.wasm.ext_memories.Len() {
                return
            }
            if reg := &st.wasm.ext_memories[Cast[int](a.mid -% 1)] {
                if reg.IsGuarded() && reg.Base() != 0 {
                    a.info.ok = true
                    a.info.base = u64(reg.Base())
                    a.info.size = reg.ByteLen()
                }
            }
        },
    )
    if !out.ok {
        return none
    }
    return some((base: out.base, size: out.size))
}

LiveWasmMemCopyWithin(ctx: uint, mem_id: u32, dst: u64, src: u64, len: u64): bool {
    if ctx == 0 || (ctx & 7) != 0 || mem_id == 0 {
        return false
    }
    st_ro := RtRef[LiveTierState](ctx)
    // acquire; pairs with the release in LiveTierRuntime.Close
    if st_ro.magic != LiveTierMagic || st_ro.self_addr != ctx || st_ro.closed_atomic.Load(atomic.Acquire) != 0 {
        return false
    }
    lock_ref := RtRef[atomic.Spin[u32]](raw.Addr(raw.Of(&st_ro.state_lock)))
    var g := lock_ref.Lock()
    defer g.Unlock()
    var ok := false
    RtWithMut[LiveTierState, (mid: u32, dst: u64, src: u64, len: u64, ok: mut bool)](
        ctx,
        (mid: mem_id, dst: dst, src: src, len: len, ok: mut ok),
        fn(st: mut LiveTierState, a: (mid: u32, dst: u64, src: u64, len: u64, ok: mut bool)) {
            if st.closed || a.mid == 0 || Cast[int](a.mid) > st.wasm.ext_memories.Len() {
                return
            }
            if reg := mut st.wasm.ext_memories.ItemsMut()[Cast[int](a.mid -% 1)] {
                *a.ok = reg.CopyWithin(a.dst, a.src, a.len)
            }
        },
    )
    return ok
}

LiveWasmMemFill(ctx: uint, mem_id: u32, dst: u64, val: u8, len: u64): bool {
    if ctx == 0 || (ctx & 7) != 0 || mem_id == 0 {
        return false
    }
    st_ro := RtRef[LiveTierState](ctx)
    // acquire; pairs with the release in LiveTierRuntime.Close
    if st_ro.magic != LiveTierMagic || st_ro.self_addr != ctx || st_ro.closed_atomic.Load(atomic.Acquire) != 0 {
        return false
    }
    lock_ref := RtRef[atomic.Spin[u32]](raw.Addr(raw.Of(&st_ro.state_lock)))
    var g := lock_ref.Lock()
    defer g.Unlock()
    var ok := false
    RtWithMut[LiveTierState, (mid: u32, dst: u64, val: u8, len: u64, ok: mut bool)](
        ctx,
        (mid: mem_id, dst: dst, val: val, len: len, ok: mut ok),
        fn(st: mut LiveTierState, a: (mid: u32, dst: u64, val: u8, len: u64, ok: mut bool)) {
            if st.closed || a.mid == 0 || Cast[int](a.mid) > st.wasm.ext_memories.Len() {
                return
            }
            if reg := mut st.wasm.ext_memories.ItemsMut()[Cast[int](a.mid -% 1)] {
                *a.ok = reg.Fill(a.dst, a.val, a.len)
            }
        },
    )
    return ok
}

// ---- JS-Backed Linear Memory Helpers ----

JsWasmHelperMemGrow(inst: mut NativeWasmInst, mem_idx: u32, delta: u32): i32 {
    arg := WasmMemGrowArg(mem_idx: mem_idx, delta: delta)
    out := WithJsWasmEnv[WasmMemGrowArg](inst, &arg, WasmOutI32(-1), fn(env: mut runtime.Env, im: mut NativeWasmInst, fr: &JsWasmCallFrame, a: &WasmMemGrowArg): WasmHelperOut {
        inst_obj := fr.t.Load(&*env.vs, fr.inst_slot)
        mi := JsInstMemObj(&*env, inst_obj, a.mem_idx) else { return WasmOutI32(-1) }
        old_pages := JsReadMemMetaU32(&*env, mi, JsMemMetaPages)
        flags := JsReadMemMetaU32(&*env, mi, JsMemMetaFlags)
        has_max := (flags & JsMemFlagHasMax) != 0
        is_shared := (flags & JsMemFlagShared) != 0
        eff_max := if has_max { JsReadMemMetaU32(&*env, mi, JsMemMetaMax) } else { front_wasm.MaxMemoryPages }
        if a.delta > eff_max -% old_pages {
            return WasmOutI32(-1)
        }
        new_pages := old_pages +% a.delta
        new_bytes := u64(new_pages) << 16
        old_bytes := u64(old_pages) << 16

        if (flags & JsMemFlagGuardedExternal) != 0 {
            mem_id := JsReadMemMetaU32(&*env, mi, JsMemMetaStoreId)
            old_res := LiveWasmGrowMem(im.tier_state_addr, mem_id, a.delta)
            if old_res < 0 {
                return WasmOutI32(-1)
            }
            _ = JsWriteMemMetaU32(&*env, mi, JsMemMetaPages, new_pages)
            cached := env.s.bt.CellLoadValue(env.s.c, mi, JsWasmMemCellBytes, cell.OffWasmRefSlot)
            if word.IsObject(cached) {
                buffer.DetachWasmArrayBuffer(env, cached)
            }
            mi_now := JsInstMemObj(&*env, fr.t.Load(&*env.vs, fr.inst_slot), a.mem_idx) else { return WasmOutI32(Trunc[i32](old_pages)) }
            _ = barrier.WriteBarrierValue(env.s.c, mut *env.s.bt, mut *env.s.bctx, mut *env.s.agent_cx, mi_now, JsWasmMemCellBytes, cell.OffWasmRefSlot, word.Undefined)
            if a.mem_idx == 0 {
                im.vm_ctx.mem0_size = new_bytes
            }
            return WasmOutI32(Trunc[i32](old_pages))
        }

        if (flags & JsMemFlagDataStore) == 0 {
            return WasmOutI32(-1)
        }
        var store_idx := trusted.StoreIndex(raw: JsReadMemMetaU32(&*env, mi, JsMemMetaStoreId))
        if a.delta > 0 {
            var resized := true
            env.realm.ResizeSharedStore(env.s.c, env.s.tbl, store_idx, new_bytes) else { resized = false }
            if !resized {
                if is_shared {
                    return WasmOutI32(-1)
                }
                max_bytes := u64(eff_max) << 16
                old_cap := env.realm.SharedStoreMaxByteLength(store_idx)
                dbl := old_cap *% 2
                var next_cap := if new_bytes > dbl { new_bytes } else { dbl }
                if next_cap > max_bytes {
                    next_cap = max_bytes
                }
                new_store := env.realm.AllocateSharedStore(env.s.c, env.s.tbl, new_bytes, next_cap, trusted.StoreFlagResizable) else {
                    env.realm.AllocateSharedStore(env.s.c, env.s.tbl, new_bytes, new_bytes, trusted.StoreFlagResizable) else {
                        return WasmOutI32(-1)
                    }
                }
                if old_bytes > 0 {
                    old_sv := env.realm.SharedStoreView(store_idx)
                    new_sv := env.realm.SharedStoreView(new_store)
                    if !env.s.c.DataCopy(new_sv.offset, old_sv.offset, old_bytes) {
                        return WasmOutI32(-1)
                    }
                }
                if stores := env.realm.SharedStores() {
                    _ = stores.Detach(env.s.c, env.s.tbl, store_idx)
                }
                store_idx = new_store
                _ = JsWriteMemMetaU32(&*env, mi, JsMemMetaStoreId, new_store.raw)
                _ = env.s.bt.CellStoreValue(env.s.c, mi, JsWasmMemCellBytes, cell.OffWasmHandle, u64(new_store.raw))
            }
        }
        _ = JsWriteMemMetaU32(&*env, mi, JsMemMetaPages, new_pages)
        cached := env.s.bt.CellLoadValue(env.s.c, mi, JsWasmMemCellBytes, cell.OffWasmRefSlot)
        if !is_shared && word.IsObject(cached) {
            buffer.DetachWasmArrayBuffer(env, cached)
        }
        mi_now := JsInstMemObj(&*env, fr.t.Load(&*env.vs, fr.inst_slot), a.mem_idx) else { return WasmOutI32(Trunc[i32](old_pages)) }
        _ = barrier.WriteBarrierValue(env.s.c, mut *env.s.bt, mut *env.s.bctx, mut *env.s.agent_cx, mi_now, JsWasmMemCellBytes, cell.OffWasmRefSlot, word.Undefined)
        if a.mem_idx == 0 {
            sv := env.realm.SharedStoreView(store_idx)
            im.vm_ctx.mem0_base = env.s.c.DataBase() +% sv.offset
            im.vm_ctx.mem0_size = new_bytes
        }
        return WasmOutI32(Trunc[i32](old_pages))
    })
    return Trunc[i32](out.v)
}

JsWasmHelperMemCopy(inst: mut NativeWasmInst, dst_mem: u32, src_mem: u32, dst: u64, src: u64, len: u64): bool {
    arg := WasmMemCopyArg(dst_mem: dst_mem, src_mem: src_mem, dst: dst, src: src, len: len)
    return WithJsWasmEnv[WasmMemCopyArg](inst, &arg, WasmOutFail(), fn(env: mut runtime.Env, im: mut NativeWasmInst, fr: &JsWasmCallFrame, a: &WasmMemCopyArg): WasmHelperOut {
        inst_obj := fr.t.Load(&*env.vs, fr.inst_slot)
        di := JsInstMemObj(&*env, inst_obj, a.dst_mem) else { return WasmOutFail() }
        si := JsInstMemObj(&*env, inst_obj, a.src_mem) else { return WasmOutFail() }
        d_len := u64(JsReadMemMetaU32(&*env, di, JsMemMetaPages)) << 16
        s_len := u64(JsReadMemMetaU32(&*env, si, JsMemMetaPages)) << 16
        if a.dst > d_len || a.len > (d_len -% a.dst) || a.src > s_len || a.len > (s_len -% a.src) {
            return WasmOutFail()
        }
        if a.len == 0 {
            return WasmOutOk(0)
        }
        d_flags := JsReadMemMetaU32(&*env, di, JsMemMetaFlags)
        s_flags := JsReadMemMetaU32(&*env, si, JsMemMetaFlags)
        d_ext := (d_flags & JsMemFlagGuardedExternal) != 0
        s_ext := (s_flags & JsMemFlagGuardedExternal) != 0
        if d_ext && s_ext {
            d_id := JsReadMemMetaU32(&*env, di, JsMemMetaStoreId)
            s_id := JsReadMemMetaU32(&*env, si, JsMemMetaStoreId)
            if d_id == s_id {
                return WasmOutBool(LiveWasmMemCopyWithin(im.tier_state_addr, d_id, a.dst, a.src, a.len))
            }
            var tmp: [256]u8 = [0; 256]
            var done: u64 = 0
            for done < a.len {
                rem := a.len -% done
                step := if rem > 256 { u64(256) } else { rem }
                n := Cast[int](step)
                if !LiveWasmMemRead(im.tier_state_addr, s_id, a.src +% done, mut tmp[0..n]) ||
                    !LiveWasmMemWrite(im.tier_state_addr, d_id, a.dst +% done, tmp[0..n]) {
                    return WasmOutFail()
                }
                done = done +% step
            }
            return WasmOutOk(0)
        }
        if !d_ext && !s_ext {
            d_sv := env.realm.SharedStoreView(trusted.StoreIndex(raw: JsReadMemMetaU32(&*env, di, JsMemMetaStoreId)))
            s_sv := env.realm.SharedStoreView(trusted.StoreIndex(raw: JsReadMemMetaU32(&*env, si, JsMemMetaStoreId)))
            return WasmOutBool(env.s.c.DataCopy(d_sv.offset +% a.dst, s_sv.offset +% a.src, a.len))
        }
        // Mixed GuardedExternal <-> DataStore copy across distinct memories (disjoint, no overlap).
        var tmp: [256]u8 = [0; 256]
        var done: u64 = 0
        for done < a.len {
            rem := a.len -% done
            step := if rem > 256 { u64(256) } else { rem }
            n := Cast[int](step)
            if s_ext {
                s_id := JsReadMemMetaU32(&*env, si, JsMemMetaStoreId)
                if !LiveWasmMemRead(im.tier_state_addr, s_id, a.src +% done, mut tmp[0..n]) {
                    return WasmOutFail()
                }
                d_sv := env.realm.SharedStoreView(trusted.StoreIndex(raw: JsReadMemMetaU32(&*env, di, JsMemMetaStoreId)))
                if !env.s.c.DataCopyIn(d_sv.offset +% a.dst +% done, tmp[0..n]) {
                    return WasmOutFail()
                }
            } else {
                s_sv := env.realm.SharedStoreView(trusted.StoreIndex(raw: JsReadMemMetaU32(&*env, si, JsMemMetaStoreId)))
                if !env.s.c.DataCopyOut(mut tmp[0..n], s_sv.offset +% a.src +% done) {
                    return WasmOutFail()
                }
                d_id := JsReadMemMetaU32(&*env, di, JsMemMetaStoreId)
                if !LiveWasmMemWrite(im.tier_state_addr, d_id, a.dst +% done, tmp[0..n]) {
                    return WasmOutFail()
                }
            }
            done = done +% step
        }
        return WasmOutOk(0)
    }).ok
}

JsWasmHelperMemFill(inst: mut NativeWasmInst, mem_idx: u32, dst: u64, val: u8, len: u64): bool {
    arg := WasmMemFillArg(mem_idx: mem_idx, dst: dst, val: val, len: len)
    return WithJsWasmEnv[WasmMemFillArg](inst, &arg, WasmOutFail(), fn(env: mut runtime.Env, im: mut NativeWasmInst, fr: &JsWasmCallFrame, a: &WasmMemFillArg): WasmHelperOut {
        mi := JsInstMemObj(&*env, fr.t.Load(&*env.vs, fr.inst_slot), a.mem_idx) else { return WasmOutFail() }
        mlen := u64(JsReadMemMetaU32(&*env, mi, JsMemMetaPages)) << 16
        if a.dst > mlen || a.len > (mlen -% a.dst) {
            return WasmOutFail()
        }
        if a.len == 0 {
            return WasmOutOk(0)
        }
        flags := JsReadMemMetaU32(&*env, mi, JsMemMetaFlags)
        if (flags & JsMemFlagGuardedExternal) != 0 {
            mem_id := JsReadMemMetaU32(&*env, mi, JsMemMetaStoreId)
            return WasmOutBool(LiveWasmMemFill(im.tier_state_addr, mem_id, a.dst, a.val, a.len))
        }
        sv := env.realm.SharedStoreView(trusted.StoreIndex(raw: JsReadMemMetaU32(&*env, mi, JsMemMetaStoreId)))
        if (flags & JsMemFlagShared) != 0 {
            var i: u64 = 0
            for i < a.len {
                shared_mem.Store8(env.s.c, sv.offset +% a.dst +% i, a.val)
                i = i +% 1
            }
            return WasmOutOk(0)
        }
        return WasmOutBool(env.s.c.DataFill(sv.offset +% a.dst, a.val, a.len))
    }).ok
}

JsWasmHelperMemInit(inst: mut NativeWasmInst, mem_idx: u32, data_idx: u32, dst: u64, src: u64, len: u64): bool {
    arg := WasmMemInitArg(mem_idx: mem_idx, data_idx: data_idx, dst: dst, src: src, len: len)
    return WithJsWasmEnv[WasmMemInitArg](inst, &arg, WasmOutFail(), fn(env: mut runtime.Env, im: mut NativeWasmInst, fr: &JsWasmCallFrame, a: &WasmMemInitArg): WasmHelperOut {
        inst_obj := fr.t.Load(&*env.vs, fr.inst_slot)
        mi := JsInstMemObj(&*env, inst_obj, a.mem_idx) else { return WasmOutFail() }
        mref := im.ModuleRef() else { return WasmOutFail() }
        di := Cast[int](a.data_idx)
        if di < 0 || di >= mref.mod.data_segments.Len() {
            return WasmOutFail()
        }
        dd_holder := JsLoadAnySlot(&*env, word.RefIndex(inst_obj), JsInstSlotDataDropped)
        dropped := word.IsObject(dd_holder) && JsLoadAnySlot(&*env, word.RefIndex(dd_holder), a.data_idx) == word.True
        seg_bytes := mref.mod.data_segments[di].data.Items()
        seg_len := if dropped { u64(0) } else { Cast[u64](seg_bytes.Len()) }
        mlen := u64(JsReadMemMetaU32(&*env, mi, JsMemMetaPages)) << 16
        if a.src > seg_len || a.len > (seg_len -% a.src) || a.dst > mlen || a.len > (mlen -% a.dst) {
            return WasmOutFail()
        }
        if a.len == 0 {
            return WasmOutOk(0)
        }
        flags := JsReadMemMetaU32(&*env, mi, JsMemMetaFlags)
        if (flags & JsMemFlagGuardedExternal) != 0 {
            mem_id := JsReadMemMetaU32(&*env, mi, JsMemMetaStoreId)
            s0 := Cast[int](a.src)
            s1 := s0 + Cast[int](a.len)
            return WasmOutBool(LiveWasmMemWrite(im.tier_state_addr, mem_id, a.dst, seg_bytes[s0..s1]))
        }
        sv := env.realm.SharedStoreView(trusted.StoreIndex(raw: JsReadMemMetaU32(&*env, mi, JsMemMetaStoreId)))
        var k: u64 = 0
        for k < a.len {
            b := seg_bytes[Cast[int](a.src +% k)]
            if (flags & JsMemFlagShared) != 0 {
                shared_mem.Store8(env.s.c, sv.offset +% a.dst +% k, b)
            } else {
                env.s.c.DataStore8(sv.offset +% a.dst +% k, b)
            }
            k = k +% 1
        }
        return WasmOutOk(0)
    }).ok
}

JsWasmHelperDataDrop(inst: mut NativeWasmInst, data_idx: u32) {
    _ = WithJsWasmEnv[u32](inst, &data_idx, WasmOutFail(), fn(env: mut runtime.Env, im: mut NativeWasmInst, fr: &JsWasmCallFrame, d: &u32): WasmHelperOut {
        _ = im
        dd_holder := JsLoadAnySlot(&*env, word.RefIndex(fr.t.Load(&*env.vs, fr.inst_slot)), JsInstSlotDataDropped)
        if word.IsObject(dd_holder) {
            _ = JsStoreAnySlot(env, word.RefIndex(dd_holder), *d, word.True)
        }
        return WasmOutOk(0)
    })
}

// ---- JS-Backed Table & Element Helpers ----

JsWasmHelperTableGet(inst: mut NativeWasmInst, tbl_idx: u32, elem_idx: u32): ?u64 {
    arg := WasmTableGetArg(tbl_idx: tbl_idx, elem_idx: elem_idx)
    out := WithJsWasmEnv[WasmTableGetArg](inst, &arg, WasmOutFail(), fn(env: mut runtime.Env, im: mut NativeWasmInst, fr: &JsWasmCallFrame, a: &WasmTableGetArg): WasmHelperOut {
        _ = im
        ti := JsInstTableObj(&*env, fr.t.Load(&*env.vs, fr.inst_slot), a.tbl_idx) else { return WasmOutFail() }
        if a.elem_idx >= JsAnySlotLen(&*env, ti) {
            return WasmOutFail()
        }
        v := JsLoadAnySlot(&*env, ti, a.elem_idx)
        return WasmOutOk(JsInternRef(env, fr, v))
    })
    return if out.ok { some(out.v) } else { none }
}

JsWasmHelperTableSet(inst: mut NativeWasmInst, tbl_idx: u32, elem_idx: u32, ref_word: u64): bool {
    arg := WasmTableSetArg(tbl_idx: tbl_idx, elem_idx: elem_idx, ref_word: ref_word)
    return WithJsWasmEnv[WasmTableSetArg](inst, &arg, WasmOutFail(), fn(env: mut runtime.Env, im: mut NativeWasmInst, fr: &JsWasmCallFrame, a: &WasmTableSetArg): WasmHelperOut {
        ti := JsInstTableObj(&*env, fr.t.Load(&*env.vs, fr.inst_slot), a.tbl_idx) else { return WasmOutFail() }
        if a.elem_idx >= JsAnySlotLen(&*env, ti) {
            return WasmOutFail()
        }
        js_v := JsResolveRef(&*env, fr, a.ref_word)
        if !JsStoreAnySlot(env, ti, a.elem_idx, js_v) {
            return WasmOutFail()
        }
        if a.tbl_idx == 0 {
            _ = SyncJsTable0SlotToNative(env, im, fr, a.elem_idx)
        }
        return WasmOutOk(0)
    }).ok
}

JsWasmHelperTableSize(inst: mut NativeWasmInst, tbl_idx: u32): u32 {
    out := WithJsWasmEnv[u32](inst, &tbl_idx, WasmOutFail(), fn(env: mut runtime.Env, im: mut NativeWasmInst, fr: &JsWasmCallFrame, t_i: &u32): WasmHelperOut {
        _ = im
        tbl_obj_idx := JsInstTableObj(&*env, fr.t.Load(&*env.vs, fr.inst_slot), *t_i) else { return WasmOutOk(0) }
        return WasmOutOk(u64(JsAnySlotLen(&*env, tbl_obj_idx)))
    })
    return Trunc[u32](out.v)
}

JsWasmHelperTableGrow(inst: mut NativeWasmInst, tbl_idx: u32, init_ref: u64, delta: u32): i32 {
    arg := WasmTableGrowArg(tbl_idx: tbl_idx, init_ref: init_ref, delta: delta)
    out := WithJsWasmEnv[WasmTableGrowArg](inst, &arg, WasmOutI32(-1), fn(env: mut runtime.Env, im: mut NativeWasmInst, fr: &JsWasmCallFrame, a: &WasmTableGrowArg): WasmHelperOut {
        tbls := JsLoadAnySlot(&*env, word.RefIndex(fr.t.Load(&*env.vs, fr.inst_slot)), JsInstSlotTables)
        if !word.IsObject(tbls) {
            return WasmOutI32(-1)
        }
        tb := JsLoadAnySlot(&*env, word.RefIndex(tbls), a.tbl_idx)
        if !JsIsWasmObjType(&*env, tb, cell.InstanceWasmTable) {
            return WasmOutI32(-1)
        }
        init_js := JsResolveRef(&*env, fr, a.init_ref)
        gt := runtime.ReserveTopWith(env, [tb, init_js][..]) else { return WasmOutI32(-1) }
        defer runtime.Release(env, gt)
        ti := word.RefIndex(gt.Load(&*env.vs, 0))
        old_len := JsAnySlotLen(&*env, ti)
        if a.delta > wasm.MaxTableSize || old_len > wasm.MaxTableSize -% a.delta {
            return WasmOutI32(-1)
        }
        new_len := old_len +% a.delta
        meta := env.s.bt.CellLoadValue(env.s.c, ti, JsWasmSingleCellBytes, cell.OffWasmHandle)
        if (meta & JsTableFlagHasMax) != 0 && new_len > Trunc[u32](meta & 0xFFFF_FFFF) {
            return WasmOutI32(-1)
        }
        if a.delta > 0 {
            old_store := env.s.bt.CellLoadRef32(env.s.c, ti, cage.ObjectHeaderBytes, cage.OffElements)
            var old_cap: u32 = 0
            if old_store != 0 {
                old_cap = env.s.bt.CellLoadRef32(env.s.c, old_store, elements.StoreHeaderBytes, elements.OffStoreCapacity)
            }
            if new_len <= old_cap && old_store != 0 {
                var i := old_len
                for i < new_len {
                    if !JsStoreAnySlot(env, word.RefIndex(gt.Load(&*env.vs, 0)), i, gt.Load(&*env.vs, 1)) {
                        return WasmOutI32(-1)
                    }
                    i = i +% 1
                }
                st_now := env.s.bt.CellLoadRef32(env.s.c, word.RefIndex(gt.Load(&*env.vs, 0)), cage.ObjectHeaderBytes, cage.OffElements)
                size := elements.LatticeStoreBytes(elements.KindPackedAny, old_cap)
                _ = env.s.bt.CellStoreRef32(env.s.c, st_now, size, elements.OffStoreLength, new_len)
            } else {
                var new_cap := if old_cap == 0 { new_len } else { old_cap *% 2 }
                if new_cap < new_len { new_cap = new_len }
                if new_cap > wasm.MaxTableSize { new_cap = new_len }
                var h := runtime.HeapOf(mut *env.s)
                sv := elements.NewLatticeStore(mut h, elements.KindPackedAny, new_cap, new_len, 0) else { return WasmOutI32(-1) }
                tbl_now := word.RefIndex(gt.Load(&*env.vs, 0))
                old_st2 := h.Blocks().CellLoadRef32(h.Cage(), tbl_now, cage.ObjectHeaderBytes, cage.OffElements)
                if old_st2 != 0 && old_len > 0 {
                    old_c2 := h.Blocks().CellLoadRef32(h.Cage(), old_st2, elements.StoreHeaderBytes, elements.OffStoreCapacity)
                    old_sz2 := elements.LatticeStoreBytes(elements.KindPackedAny, old_c2)
                    var i: u32 = 0
                    for i < old_len {
                        ev := h.Blocks().CellLoadValue(h.Cage(), old_st2, old_sz2, elements.StoreHeaderBytes +% (u64(i) << 3))
                        _ = elements.WriteSlot(mut h, &sv, i, ev, true)
                        i = i +% 1
                    }
                }
                fill_v := gt.Load(&*env.vs, 1)
                var j := old_len
                for j < new_len {
                    _ = elements.WriteSlot(mut h, &sv, j, fill_v, true)
                    j = j +% 1
                }
                if !elements.InstallStore(mut h, word.RefIndex(gt.Load(&*env.vs, 0)), &sv) {
                    return WasmOutI32(-1)
                }
            }
        }
        if a.tbl_idx == 0 {
            _ = SyncJsTable0AllToNative(env, im, fr)
        }
        return WasmOutI32(Trunc[i32](old_len))
    })
    return Trunc[i32](out.v)
}

JsWasmHelperTableFill(inst: mut NativeWasmInst, tbl_idx: u32, dst: u32, val_ref: u64, len: u32): bool {
    arg := WasmTableFillArg(tbl_idx: tbl_idx, dst: dst, val_ref: val_ref, len: len)
    return WithJsWasmEnv[WasmTableFillArg](inst, &arg, WasmOutFail(), fn(env: mut runtime.Env, im: mut NativeWasmInst, fr: &JsWasmCallFrame, a: &WasmTableFillArg): WasmHelperOut {
        ti := JsInstTableObj(&*env, fr.t.Load(&*env.vs, fr.inst_slot), a.tbl_idx) else { return WasmOutFail() }
        sz := u64(JsAnySlotLen(&*env, ti))
        if u64(a.dst) > sz || u64(a.len) > (sz -% u64(a.dst)) {
            return WasmOutFail()
        }
        js_v := JsResolveRef(&*env, fr, a.val_ref)
        var i: u32 = 0
        for i < a.len {
            _ = JsStoreAnySlot(env, ti, a.dst +% i, js_v)
            i = i +% 1
        }
        if a.tbl_idx == 0 {
            _ = SyncJsTable0AllToNative(env, im, fr)
        }
        return WasmOutOk(0)
    }).ok
}

JsWasmHelperTableCopy(inst: mut NativeWasmInst, dst_tbl: u32, src_tbl: u32, dst: u32, src: u32, len: u32): bool {
    arg := WasmTableCopyArg(dst_tbl: dst_tbl, src_tbl: src_tbl, dst: dst, src: src, len: len)
    return WithJsWasmEnv[WasmTableCopyArg](inst, &arg, WasmOutFail(), fn(env: mut runtime.Env, im: mut NativeWasmInst, fr: &JsWasmCallFrame, a: &WasmTableCopyArg): WasmHelperOut {
        inst_obj := fr.t.Load(&*env.vs, fr.inst_slot)
        di := JsInstTableObj(&*env, inst_obj, a.dst_tbl) else { return WasmOutFail() }
        si := JsInstTableObj(&*env, inst_obj, a.src_tbl) else { return WasmOutFail() }
        dsz := u64(JsAnySlotLen(&*env, di))
        ssz := u64(JsAnySlotLen(&*env, si))
        if u64(a.dst) > dsz || u64(a.len) > (dsz -% u64(a.dst)) || u64(a.src) > ssz || u64(a.len) > (ssz -% u64(a.src)) {
            return WasmOutFail()
        }
        if a.len == 0 || (di == si && a.dst == a.src) {
            return WasmOutOk(0)
        }
        if di == si && a.dst > a.src && (a.dst -% a.src) < a.len {
            var rem := a.len
            for rem > 0 {
                rem = rem -% 1
                v := JsLoadAnySlot(&*env, si, a.src +% rem)
                _ = JsStoreAnySlot(env, di, a.dst +% rem, v)
            }
        } else {
            var i: u32 = 0
            for i < a.len {
                v := JsLoadAnySlot(&*env, si, a.src +% i)
                _ = JsStoreAnySlot(env, di, a.dst +% i, v)
                i = i +% 1
            }
        }
        if a.dst_tbl == 0 {
            _ = SyncJsTable0AllToNative(env, im, fr)
        }
        return WasmOutOk(0)
    }).ok
}

JsWasmHelperTableInit(inst: mut NativeWasmInst, tbl_idx: u32, elem_idx: u32, dst: u32, src: u32, len: u32): bool {
    arg := WasmTableInitArg(tbl_idx: tbl_idx, elem_idx: elem_idx, dst: dst, src: src, len: len)
    return WithJsWasmEnv[WasmTableInitArg](inst, &arg, WasmOutFail(), fn(env: mut runtime.Env, im: mut NativeWasmInst, fr: &JsWasmCallFrame, a: &WasmTableInitArg): WasmHelperOut {
        inst_obj := fr.t.Load(&*env.vs, fr.inst_slot)
        ti := JsInstTableObj(&*env, inst_obj, a.tbl_idx) else { return WasmOutFail() }
        elems := JsLoadAnySlot(&*env, word.RefIndex(inst_obj), JsInstSlotElems)
        if !word.IsObject(elems) {
            return WasmOutFail()
        }
        seg_w := JsLoadAnySlot(&*env, word.RefIndex(elems), a.elem_idx)
        seg_len := if word.IsObject(seg_w) { u64(JsAnySlotLen(&*env, word.RefIndex(seg_w))) } else { u64(0) }
        tbl_len := u64(JsAnySlotLen(&*env, ti))
        if u64(a.src) > seg_len || u64(a.len) > (seg_len -% u64(a.src)) || u64(a.dst) > tbl_len || u64(a.len) > (tbl_len -% u64(a.dst)) {
            return WasmOutFail()
        }
        if a.len > 0 {
            seg_idx := word.RefIndex(seg_w)
            var i: u32 = 0
            for i < a.len {
                v := JsLoadAnySlot(&*env, seg_idx, a.src +% i)
                _ = JsStoreAnySlot(env, ti, a.dst +% i, v)
                i = i +% 1
            }
            if a.tbl_idx == 0 {
                _ = SyncJsTable0AllToNative(env, im, fr)
            }
        }
        return WasmOutOk(0)
    }).ok
}

JsWasmHelperElemDrop(inst: mut NativeWasmInst, elem_idx: u32) {
    _ = WithJsWasmEnv[u32](inst, &elem_idx, WasmOutFail(), fn(env: mut runtime.Env, im: mut NativeWasmInst, fr: &JsWasmCallFrame, e: &u32): WasmHelperOut {
        _ = im
        elems := JsLoadAnySlot(&*env, word.RefIndex(fr.t.Load(&*env.vs, fr.inst_slot)), JsInstSlotElems)
        if word.IsObject(elems) {
            _ = JsStoreAnySlot(env, word.RefIndex(elems), *e, word.Undefined)
        }
        return WasmOutOk(0)
    })
}
