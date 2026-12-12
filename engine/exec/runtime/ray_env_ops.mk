// Why: Tier 0 Ray executes global/keyed ICs, object allocation, closure cells, inline
// Ray-to-Ray calls, and safepoints directly inside $pnone without NeedsEnv exits.
// What: RayEnvOps, FastCallPush, FastGetGlobalHit/Miss, FastSetGlobalHit/Miss,
// FastGetKeyedHit/Miss, FastSetKeyedHit/Miss, FastNewObject, FastLd*/St*Cell*,
// TryPushFastRayCall, PopFastRayReturn, NeedsSafepoint, and Safepoint.
// How: pairs zero-alloc fast-hit checks with slow misses that flush registers before
// allocating or calling generic fallbacks.

// Live Tier 0 Ray `$pnone` runtime fast-path operations:
// - Monomorphic `GlobalCell` ICs (`FastGetGlobalHit`/`MissGetGlobal`, `FastSetGlobalHit`/`MissSetGlobal`)
// - 4-shape polymorphic dense-array ICs (`FastGetKeyedHit`/`MissGetKeyed`, `FastSetKeyedHit`/`MissSetKeyed` + `TryUndictionary`)
// - `NewObject` with `shape.SlackTracker` (`FastNewObject`)
// - Inline closure/local cell ops (`FastLdCapture`, `FastLdCell`, `FastStCell`, `FastLdLocalCell`, `FastStLocalCell`)
// - Inline Ray-to-Ray call/return frame helpers (`TryPushFastRayCall`, `PopFastRayReturn`)
// - Safepoint + interrupt poll (`FastEnvPoll`)

import ic
import oct_front.lumen
import oct_heap.barrier
import oct_heap.cage
import oct_heap.cx
import oct_heap.halo
import oct_heap.roots
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.exotic
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_object.string
import std.runtime

/// Namespace type passed into `gen gens.RayDispatchEnv(rt.Rt, runtime.RayRt, runtime.RayEnvOps)`.
export struct RayEnvOps {}

/// An inline Ray call either pushed a frame, completed with a value
/// (including an exception), or left the operands alone for the slow call.
export struct FastCallPush {
    export ok: bool
    export result: ?word.Value
    export callee_fp: u64
    export callee_fn: u32
    export callee_regs: u32
    export same_fn: bool
}

const FastCallMiss: FastCallPush = FastCallPush(
    ok: false,
    result: none,
    callee_fp: 0,
    callee_fn: 0,
    callee_regs: 0,
    same_fn: false,
)

CompletedCall(result: word.Value): FastCallPush {
    var completed := FastCallMiss
    completed.result = some(result)
    return completed
}

// ============================================================================================================
// 1. Monomorphic GlobalCell ICs (`GetGlobal` / `SetGlobal`)
// ============================================================================================================

// Local inlined Fibonacci slot hash (avoids cross-module `ic.SiteSlot` call under `--lto=off`).
InlineSlot(fn_index: u32, pc: u32, mask: u32): int {
    h := ((u64(fn_index) << 32) | u64(pc)) *% ic.SiteSlotMultiplier
    return Cast[int](Trunc[u32](h >> 32) & mask)
}

/// Zero-allocation fast-hit path for `GetGlobal`: O(1) direct `GlobalCellTable` slot read.
export RayEnvOps.FastGetGlobalHit(env: mut Env, fn_index: u32, pc: u32): ?word.Value {
    entries := env.jobs.ray_ic.globals.Items()
    if entries.Len() == 0 {
        return none
    }
    ent := entries[InlineSlot(fn_index, pc, u32(ic.GlobalIcCap - 1))]
    if !ent.valid || ent.fn_index != fn_index || ent.pc != pc {
        return none
    }
    val := env.realm.FastReadGlobalCell(ent.realm_id, ent.is_scope, ent.cell_slot, ent.key_atom, ent.scope_len) else {
        return none
    }
    env.jobs.ray_ic.global_hits = env.jobs.ray_ic.global_hits +% 1
    return some(val)
}

/// Slow-path miss for `GetGlobal`: executes `GenericGetGlobal` and attaches monomorphic `GlobalIcEntry`.
export RayEnvOps.MissGetGlobal(env: mut Env, fn_index: u32, pc: u32, consts: []u8, k_idx: u32): word.Value {
    runtime.Cold()
    env.jobs.ray_ic.global_misses = env.jobs.ray_ic.global_misses +% 1
    atom := ConstField(consts, k_idx, lumen.ConstTag.Atom)
    res := GenericGetGlobal(env, atom)
    if !word.IsSentinel(res) {
        if info := env.realm.LookupGlobalCellSlot(atom) {
            var is_acc := false
            if !info.is_scope {
                if c := env.realm.GlobalObject().ReadGlobalCellAt(info.slot) {
                    is_acc = (c.attrs & shape.AttrAccessor) != 0
                }
            }
            if !is_acc {
                slot := env.jobs.ray_ic.GlobalSlot(fn_index, pc)
                if slot >= 0 {
                    env.jobs.ray_ic.globals.ItemsMut()[slot] = ic.GlobalIcEntry(
                        valid: true,
                        is_scope: info.is_scope,
                        writable: info.writable,
                        fn_index: fn_index,
                        pc: pc,
                        realm_id: env.realm.Id(),
                        key_atom: atom,
                        cell_slot: info.slot,
                        scope_len: info.scope_len,
                    )
                }
            }
        }
    }
    return res
}

/// Zero-allocation fast-hit path for `SetGlobal`: O(1) direct `GlobalCellTable` slot write + VC7 + GC barrier.
export RayEnvOps.FastSetGlobalHit(env: mut Env, fn_index: u32, pc: u32, val: word.Value): bool {
    entries := env.jobs.ray_ic.globals.Items()
    if entries.Len() == 0 {
        return false
    }
    ent := entries[InlineSlot(fn_index, pc, u32(ic.GlobalIcCap - 1))]
    if !ent.valid || !ent.writable || ent.fn_index != fn_index || ent.pc != pc {
        return false
    }
    is_ref := word.IsReference(val)
    obj_shape: u32 = if is_ref && word.IsObject(val) {
        env.s.bt.CellLoadShapeId(env.s.c, word.RefIndex(val), cage.ObjectHeaderBytes)
    } else {
        0
    }
    w := env.realm.FastWriteGlobalCell(ent.realm_id, ent.is_scope, ent.cell_slot, ent.key_atom, ent.scope_len, val, obj_shape, NoEpoch) else {
        return false
    }
    if w.status != exotic.GlobalWriteStatus.Ok {
        return false
    }
    if is_ref && halo.NamesNursery(&*env.s.bt, val) {
        RememberGlobalWrite(mut *env.trusted_rem, w)
    }
    env.jobs.ray_ic.global_hits = env.jobs.ray_ic.global_hits +% 1
    return true
}

/// Slow-path miss for `SetGlobal`: executes `GenericSetGlobal` and attaches monomorphic `GlobalIcEntry`.
/// Caller MUST have flushed `regs` to `env.vs` at `fp`.
export RayEnvOps.MissSetGlobal(
    env: mut Env,
    fp: u64,
    fn_index: u32,
    pc: u32,
    consts: []u8,
    k_idx: u32,
    strict: bool,
    v_reg: u32,
): word.Value {
    runtime.Cold()
    env.jobs.ray_ic.global_misses = env.jobs.ray_ic.global_misses +% 1
    atom := ConstField(consts, k_idx, lumen.ConstTag.Atom)
    res := GenericSetGlobal(env, atom, env.vs.ReadReg(fp, v_reg), strict)
    if !word.IsSentinel(res) {
        if info := env.realm.LookupGlobalCellSlot(atom) {
            if info.writable {
                slot := env.jobs.ray_ic.GlobalSlot(fn_index, pc)
                if slot >= 0 {
                    env.jobs.ray_ic.globals.ItemsMut()[slot] = ic.GlobalIcEntry(
                        valid: true,
                        is_scope: info.is_scope,
                        writable: true,
                        fn_index: fn_index,
                        pc: pc,
                        realm_id: env.realm.Id(),
                        key_atom: atom,
                        cell_slot: info.slot,
                        scope_len: info.scope_len,
                    )
                }
            }
        }
    }
    return res
}

// ============================================================================================================
// 2. Dense-Array Keyed Element ICs (`GetKeyed` / `SetKeyed` on Int32 / Ref32 / Double / Any + `TryUndictionary`)
// ============================================================================================================

ValueFitsElemCell(cell_type: u8, val: word.Value): bool {
    if cell_type == elements.CellInt32 {
        return word.IsInt32(val)
    }
    if cell_type == elements.CellDouble {
        return word.IsNumber(val)
    }
    if cell_type == elements.CellRef32 {
        return word.IsObject(val)
    }
    return !word.IsSentinel(val) && !word.IsInternalSpecial(val)
}

/// Non-allocating GetKeyed across dense stores and fixed numeric TypedArrays.
/// Returns `none` on hole, out-of-bounds, non-Int32 key, or shape miss so `GenericGetKeyed` walks the prototype chain.
export RayEnvOps.FastGetKeyedHit(
    env: mut Env,
    fn_index: u32,
    pc: u32,
    obj_val: word.Value,
    key_val: word.Value,
): ?word.Value {
    if word.IsString(obj_val) && word.IsInt32(key_val) {
        raw := word.UnboxInt32(key_val)
        if raw < 0 { return none }
        b := IndexedAscii(&*env, obj_val, Trunc[u32](raw)) else { return none }
        return CachedAsciiUnit(&*env, b)
    }
    if !word.IsObject(obj_val) || !word.IsInt32(key_val) {
        if word.IsString(key_val) {
            atom := ComputedPropertyAtom(env.s.Cells(), key_val) else { return none }
            return RayGetPropertyHit(env, fn_index, pc, obj_val, atom)
        }
        return none
    }
    raw_i := word.UnboxInt32(key_val)
    if raw_i < 0 {
        return none
    }
    sites := env.jobs.ray_ic.keyed.Items()
    if sites.Len() == 0 {
        return none
    }
    site := sites[InlineSlot(fn_index, pc, u32(ic.KeyedIcCap - 1))]
    if site.count == 0 || site.megamorphic || site.fn_index != fn_index || site.pc != pc {
        return none
    }
    obj := word.RefIndex(obj_val)
    cells := env.s.Cells()
    sid := cells.bt.CellLoadShapeId(cells.c, obj, cage.ObjectHeaderBytes)
    idx := Trunc[u32](raw_i)
    if site.buf_shape_id != 0 && site.count == 1 {
        hit := CachedTypedRead(env, &site, obj, sid, idx) else { return none }
        env.jobs.ray_ic.keyed_hits = env.jobs.ray_ic.keyed_hits +% 1
        return some(hit)
    }
    var h := HeapOf(mut *env.s)
    sv := elements.ReadStore(&h, obj)
    slot_idx := sv.start +% idx
    if idx >= sv.len || slot_idx >= sv.cap {
        return none
    }
    n := Cast[int](site.count)
    for i in 0..n {
        e := site.entries[i]
        if e.shape_id != sid || e.elem_kind != sv.kind {
            continue
        }
        val := elements.ReadSlot(&h, &sv, slot_idx) else {
            return none
        }
        env.jobs.ray_ic.keyed_hits = env.jobs.ray_ic.keyed_hits +% 1
        return some(val)
    }
    return none
}

const NonHeapBacking: u64 = FlagBufferExternalMem | FlagBufferDataStore | FlagBufferHostExt

TryAttachRayKeyed(
    cells: string.Cells,
    ss: &shape.ShapeSpace,
    ray_ic: mut ic.RayIcCache,
    fn_index: u32,
    pc: u32,
    obj_val: word.Value,
    for_write: bool,
) {
    if !word.IsObject(obj_val) {
        return
    }
    obj := word.RefIndex(obj_val)
    if !HasValidRayHeader(cells.bt, obj) {
        return
    }
    sid := cells.bt.CellLoadShapeId(cells.c, obj, cage.ObjectHeaderBytes)
    rec := ss.Table().Ref(sid).Header()
    if !rec.IsValid() || (rec.flags & (shape.ShapeFlagDictionary | shape.ShapeFlagUnstable)) != 0 {
        return
    }
    kind := cells.bt.CellLoadAux8(cells.c, obj, cage.ObjectHeaderBytes) & cage.KindMask
    if (rec.flags & shape.ShapeFlagIntegerIndexed) != 0 {
        if !cell.IsTypedArrayType(rec.instance_type) || kind < elements.KindTypedFirst || kind > elements.KindTypedLast {
            return
        }
        slot := ray_ic.KeyedSlot(fn_index, pc)
        if slot < 0 {
            return
        }
        ray_ic.AttachKeyedEntry(slot, fn_index, pc, ic.KeyedIcEntry(
            shape_id: sid,
            elem_kind: kind,
            is_array: false,
            writable: true,
        ))
        buf_w := cells.bt.CellLoadValue(cells.c, obj, TypedArrayCellBytes, OffTaBuffer)
        byte_off := cells.bt.CellLoadValue(cells.c, obj, TypedArrayCellBytes, OffTaByteOffset)
        if word.IsObject(buf_w) && byte_off <= ic.KeyedIcMaxByteOff {
            buf_idx := word.RefIndex(buf_w)
            if HasValidRayHeader(cells.bt, buf_idx) {
                buf_sid := cells.bt.CellLoadShapeId(cells.c, buf_idx, cage.ObjectHeaderBytes)
                buf_rec := ss.Table().Ref(buf_sid).Header()
                if buf_rec.IsValid() && buf_rec.instance_type == cell.InstanceArrayBuffer {
                    meta := cells.bt.CellLoadValue(cells.c, buf_idx, ArrayBufferFullCellBytes, OffBufferMeta)
                    ext := cells.bt.CellLoadValue(cells.c, buf_idx, ArrayBufferFullCellBytes, OffBufferExt)
                    store_idx := cells.bt.CellLoadRef32(cells.c, buf_idx, cage.ObjectHeaderBytes, cage.OffElements)
                    if (meta & (FlagBufferDetached | FlagBufferResizable)) == 0 &&
                        (ext & NonHeapBacking) == 0 && store_idx != 0 {
                        ray_ic.AttachTypedArrayBuffer(slot, fn_index, pc, buf_sid, Trunc[u32](byte_off))
                        return
                    }
                }
            }
        }
        ray_ic.AttachTypedArrayBuffer(slot, fn_index, pc, 0, ic.KeyedIcNoByteOff)
        return
    }
    if !IsPlainRayIcType(rec.instance_type, rec.flags) {
        return
    }
    is_array := rec.instance_type == shape.InstanceArray
    if for_write {
        if (rec.flags & shape.ShapeFlagFrozen) != 0 {
            return
        }
        if is_array && (rec.flags & shape.ShapeFlagLengthReadOnly) != 0 {
            return
        }
    }
    if !elements.IsLatticeKind(kind) {
        return
    }
    slot := ray_ic.KeyedSlot(fn_index, pc)
    if slot < 0 {
        return
    }
    ray_ic.AttachKeyedEntry(slot, fn_index, pc, ic.KeyedIcEntry(
        shape_id: sid,
        elem_kind: kind,
        is_array: is_array,
        writable: !for_write || ((rec.flags & shape.ShapeFlagFrozen) == 0),
    ))
}

/// Rooted slow-path miss for `GetKeyed`: caller MUST have flushed `regs` to `env.vs` at `fp`.
export RayEnvOps.MissGetKeyed(
    env: mut Env,
    fp: u64,
    fn_index: u32,
    pc: u32,
    o_reg: u32,
    k_reg: u32,
): word.Value {
    runtime.Cold()
    obj_val := env.vs.ReadReg(fp, o_reg)
    key_val := env.vs.ReadReg(fp, k_reg)
    if word.IsObject(obj_val) && word.IsString(key_val) {
        if atom := ComputedPropertyAtom(env.s.Cells(), key_val) {
            if value := TryCallGetter(env, fn_index, pc, obj_val, atom, true) { return value }
        }
    }
    env.jobs.ray_ic.keyed_misses = env.jobs.ray_ic.keyed_misses +% 1
    res := GenericGetKeyed(env, obj_val, key_val)
    if !word.IsSentinel(res) {
        k_after := env.vs.ReadReg(fp, k_reg)
        if word.IsInt32(k_after) && word.UnboxInt32(k_after) >= 0 {
            TryAttachRayKeyed(env.s.Cells(), env.ss, mut env.jobs.ray_ic, fn_index, pc, env.vs.ReadReg(fp, o_reg), false)
        } else if atom := ComputedPropertyAtom(env.s.Cells(), k_after) {
            TryAttachRayGetNamed(env.s.Cells(), env.ss, mut *env.realm, &env.names, mut *env.jobs, fn_index, pc, env.vs.ReadReg(fp, o_reg), atom, true)
        }
    }
    return res
}

/// Fixed numeric views, in-place dense writes and exact-end array appends. Only appends re-check the
/// inherited indexed properties. Holes, growth and widening use the generic path.
export RayEnvOps.FastSetKeyedHit(
    env: mut Env,
    fn_index: u32,
    pc: u32,
    obj_val: word.Value,
    key_val: word.Value,
    val: word.Value,
): bool {
    if !word.IsObject(obj_val) || !word.IsInt32(key_val) {
        if word.IsObject(obj_val) && word.IsString(key_val) {
            atom := ComputedPropertyAtom(env.s.Cells(), key_val) else { return false }
            return RaySetPropertyHit(env, fn_index, pc, obj_val, val, atom)
        }
        return false
    }
    raw_i := word.UnboxInt32(key_val)
    if raw_i < 0 {
        return false
    }
    sites := env.jobs.ray_ic.keyed.Items()
    if sites.Len() == 0 {
        return false
    }
    site := sites[InlineSlot(fn_index, pc, u32(ic.KeyedIcCap - 1))]
    if site.count == 0 || site.megamorphic || site.fn_index != fn_index || site.pc != pc {
        return false
    }
    obj := word.RefIndex(obj_val)
    cells := env.s.Cells()
    sid := cells.bt.CellLoadShapeId(cells.c, obj, cage.ObjectHeaderBytes)
    if site.buf_shape_id != 0 && site.count == 1 {
        if !CachedTypedWrite(&*env, &site, obj, sid, Trunc[u32](raw_i), val) {
            return false
        }
        env.jobs.ray_ic.keyed_hits = env.jobs.ray_ic.keyed_hits +% 1
        return true
    }
    kind := cells.bt.CellLoadAux8(cells.c, obj, cage.ObjectHeaderBytes) & cage.KindMask
    store_idx := cells.bt.CellLoadRef32(cells.c, obj, cage.ObjectHeaderBytes, cage.OffElements)
    if store_idx == 0 {
        return false
    }
    idx := Trunc[u32](raw_i)
    store_len := cells.bt.CellLoadRef32(cells.c, store_idx, elements.StoreHeaderBytes, elements.OffStoreLength)
    store_cap := cells.bt.CellLoadRef32(cells.c, store_idx, elements.StoreHeaderBytes, elements.OffStoreCapacity)
    store_start := cells.bt.CellLoadRef32(cells.c, store_idx, elements.StoreHeaderBytes, elements.OffStoreStart)
    slot_idx := store_start +% idx
    if idx > store_len || slot_idx >= store_cap {
        return false
    }
    n := Cast[int](site.count)
    for i in 0..n {
        e := site.entries[i]
        if e.shape_id != sid || e.elem_kind != kind || !e.writable {
            continue
        }
        cell_kind := elements.CellOf(kind)
        if !ValueFitsElemCell(cell_kind, val) {
            return false
        }
        if idx == store_len {
            if !e.is_array || !TryAppendElement(env, obj, sid, idx, val) {
                return false
            }
            if site.append_array_proto == 0 {
                ObservePackedAppend(env, InlineSlot(fn_index, pc, u32(ic.KeyedIcCap - 1)), sid, kind)
            }
            env.jobs.ray_ic.keyed_hits = env.jobs.ray_ic.keyed_hits +% 1
            return true
        }
        store_size := elements.LatticeStoreBytes(kind, store_cap)
        // Non-allocating direct in-place element write via `barrier` / `bt`.
        if cell_kind == elements.CellAny {
            off := elements.StoreHeaderBytes +% (u64(slot_idx) << 3)
            if elements.IsHoley(kind) && cells.bt.CellLoadValue(cells.c, store_idx, store_size, off) == word.Hole {
                return false
            }
            if !barrier.WriteBarrierValue(env.s.c, mut *env.s.bt, mut *env.s.bctx, mut *env.s.agent_cx, store_idx, store_size, off, val) {
                return false
            }
        } else if cell_kind == elements.CellDouble {
            off := elements.StoreHeaderBytes +% (u64(slot_idx) << 3)
            if elements.IsHoley(kind) && cells.bt.CellLoadValue(cells.c, store_idx, store_size, off) == elements.HoleNaN {
                return false
            }
            var bits: u64 = val
            if word.IsInt32(val) {
                bits = word.Box(f64(word.UnboxInt32(val)))
            } else {
                d := word.UnboxDouble(val)
                if d != d {
                    bits = word.CanonicalNaN
                }
            }
            if !env.s.bt.CellStoreValue(env.s.c, store_idx, store_size, off, bits) {
                return false
            }
        } else if cell_kind == elements.CellRef32 {
            off := elements.StoreHeaderBytes +% (u64(slot_idx) << 2)
            if elements.IsHoley(kind) && cells.bt.CellLoadRef32(cells.c, store_idx, store_size, off) == 0 {
                return false
            }
            if !barrier.WriteBarrierRef32(env.s.c, mut *env.s.bt, mut *env.s.bctx, mut *env.s.agent_cx, store_idx, store_size, off, word.RefIndex(val)) {
                return false
            }
        } else {
            off := elements.StoreHeaderBytes +% (u64(slot_idx) << 2)
            if kind == elements.KindHoleyInt32 {
                bm_off := elements.StoreHeaderBytes +% (u64(store_cap) << 2) +% (u64(slot_idx >> 5) << 2)
                bm := cells.bt.CellLoadRef32(cells.c, store_idx, store_size, bm_off)
                if (bm & (u32(1) << (slot_idx & 31))) == 0 {
                    return false
                }
            }
            if !env.s.bt.CellStoreRef32(env.s.c, store_idx, store_size, off, Trunc[u32](val)) {
                return false
            }
        }
        env.jobs.ray_ic.keyed_hits = env.jobs.ray_ic.keyed_hits +% 1
        return true
    }
    return false
}

/// Rooted slow-path miss for `SetKeyed`: runs `GenericSetKeyed`, attempts `TryUndictionary` when dense
/// dictionary elements qualify (`elements.ShouldTryUndictionary`), and attaches dense `KeyedIcEntry`.
/// Caller MUST have flushed `regs` to `env.vs` at `fp`.
export RayEnvOps.MissSetKeyed(
    env: mut Env,
    fp: u64,
    fn_index: u32,
    pc: u32,
    strict: bool,
    o_reg: u32,
    k_reg: u32,
    v_reg: u32,
): word.Value {
    runtime.Cold()
    env.jobs.ray_ic.keyed_misses = env.jobs.ray_ic.keyed_misses +% 1
    obj_val := env.vs.ReadReg(fp, o_reg)
    key_val := env.vs.ReadReg(fp, k_reg)
    var before_sid: u32 = 0
    if word.IsString(key_val) && word.IsObject(obj_val) {
        obj := word.RefIndex(obj_val)
        cells := env.s.Cells()
        if HasValidRayHeader(cells.bt, obj) {
            before_sid = cells.bt.CellLoadShapeId(cells.c, obj, cage.ObjectHeaderBytes)
        }
        if atom := ComputedPropertyAtom(cells, key_val) {
            if answer := TryGrowProperty(env, fp, fn_index, pc, o_reg, v_reg, atom, before_sid, true) { return answer }
        }
    }
    res := GenericSetKeyed(env, env.vs.ReadReg(fp, o_reg), env.vs.ReadReg(fp, k_reg), env.vs.ReadReg(fp, v_reg), strict)
    if word.IsSentinel(res) {
        return res
    }
    // GenericSetKeyed returns the assignment value, not a success bit.
    // Validate the resulting descriptor and reload the rooted value
    // after any conversion of the element store.
    o_after := env.vs.ReadReg(fp, o_reg)
    k_after := env.vs.ReadReg(fp, k_reg)
    if word.IsObject(o_after) && word.IsInt32(k_after) && word.UnboxInt32(k_after) >= 0 {
        obj_idx := word.RefIndex(o_after)
        var h := HeapOf(mut *env.s)
        if h.Kind(obj_idx) == elements.KindDictionary && elements.ShouldTryUndictionary(&h, obj_idx) {
            _ = elements.TryUndictionary(mut h, obj_idx) else {}
        }
        TryAttachRayKeyed(env.s.Cells(), env.ss, mut env.jobs.ray_ic, fn_index, pc, env.vs.ReadReg(fp, o_reg), true)
    } else if before_sid != 0 {
        if atom := ComputedPropertyAtom(env.s.Cells(), env.vs.ReadReg(fp, k_reg)) {
            TryAttachRaySetNamed(env, fn_index, pc, env.vs.ReadReg(fp, o_reg), atom, before_sid, true)
        }
    }
    return env.vs.ReadReg(fp, v_reg)
}

// Interned strings are pinned and carry their array-index status (HS1).
// Never intern or run ToPropertyKey speculatively. Arbitrary computed
// values, numeric strings and symbols retain the ordinary keyed path.
ComputedPropertyAtom(cells: string.Cells, key: word.Value): ?u32 {
    if !word.IsString(key) {
        return none
    }
    atom := word.RefIndex(key)
    if atom == 0 || (cells.Flags(atom) & (string.FlagAtom | string.FlagArrayIndex)) != string.FlagAtom {
        return none
    }
    return some(atom)
}

// ============================================================================================================
// 3. `NewObject` with `shape.SlackTracker`
// ============================================================================================================

/// Allocates an ordinary object at `(fn_index, pc)` using a per-site `shape.SlackTracker`.
/// Caller MUST have flushed `regs` to `env.vs` at `fp` before calling.
export RayEnvOps.FastNewObject(env: mut Env, fn_index: u32, pc: u32): word.Value {
    rid := env.realm.Id()
    sub := env.realm.Subspace()
    key := shape.MakeRootShapeKey(cell.InstanceOrdinary, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), 0, 0, sub, 0)
    if env.jobs.slack_sites.Len() == 0 {
        init_tracker := shape.SlackTracker.New(env.ss, none, key) else err {
            return Fault(env, err)
        }
        empty := SlackAllocSite(valid: false, fn_index: 0, pc: 0, realm_id: 0, pending_max: 0, tracker: init_tracker)
        env.jobs.slack_sites.Resize(SlackSitesCap, empty) else {
            return NewObjectIn(env)
        }
    }
    slot := ic.SiteSlot(fn_index, pc, SlackSitesMask)
    sites := env.jobs.slack_sites.ItemsMut()
    if !sites[slot].valid || sites[slot].fn_index != fn_index || sites[slot].pc != pc || sites[slot].realm_id != rid {
        tr := shape.SlackTracker.New(env.ss, none, key) else err {
            return Fault(env, err)
        }
        sites[slot] = SlackAllocSite(valid: true, fn_index: fn_index, pc: pc, realm_id: rid, pending_max: 0, tracker: tr)
    } else if !sites[slot].tracker.IsSettled() {
        _ = sites[slot].tracker.RecordObservation(env.ss, none, sites[slot].pending_max) else {}
    }
    alloc := sites[slot].tracker.BeginAlloc()
    env.jobs.ray_ic.RecordNewObjShape(fn_index, pc, rid, alloc.root_shape)
    env.jobs.ray_ic.last_alloc_site = Trunc[u32](slot)
    if sites[slot].tracker.IsSettled() {
        env.s.agent_cx.flags = env.s.agent_cx.flags & ~cx.FlagTrackSlack
    } else {
        env.s.agent_cx.flags = env.s.agent_cx.flags | cx.FlagTrackSlack
    }
    rec := env.ss.GetShape(alloc.root_shape)
    var h := HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h, alloc.root_shape, &rec, elements.KindPackedInt32, &closure.NoSlots) else err {
        return Fault(env, err)
    }
    return word.EncodeObject(o.idx) else {
        return InternalIn(env)
    }
}

// ============================================================================================================
// 4. Inline Closure & Local Cell Ops (`LdCapture`..`StLocalCellChecked`)
// ============================================================================================================

// Non-collecting capture read through `cells` + `vs`, supporting both inline captures and `>64` CaptureList.
FastCaptureOf(cells: string.Cells, vs: &stack.VmStack, fp: u64, cap_idx: u32): word.Value {
    f := vs.ReadFrameCell(fp, stack.CellCallee)
    if !word.IsObject(f) {
        return word.Undefined
    }
    return closure.LoadCaptureAny(cells.c, cells.bt, word.RefIndex(f), cap_idx)
}

// Non-collecting local cell read through `cells`.
FastLoadCellOf(cells: string.Cells, c: word.Value, checked: bool): ?word.Value {
    if !word.IsObject(c) {
        return none
    }
    v := cells.bt.CellLoadValue(cells.c, closure.CaptureCell(c), closure.CellBytes, closure.OffCellValue)
    if checked && closure.IsTdz(v) {
        return none
    }
    return some(v)
}

/// Zero-allocation fast `LdCapture`: reads capture slot `cap_idx` of the closure in frame `fp`.
export RayEnvOps.FastLdCapture(env: mut Env, fp: u64, cap_idx: u32): word.Value {
    return FastCaptureOf(env.s.Cells(), &*env.vs, fp, cap_idx)
}

/// Zero-allocation fast `LdLocalCell` / `LdLocalCellChecked`: returns `none` on TDZ or invalid cell so
/// the slow path flushes `regs` before allocating a ReferenceError.
export RayEnvOps.FastLdLocalCellHit(env: mut Env, c: word.Value, checked: bool): ?word.Value {
    return FastLoadCellOf(env.s.Cells(), c, checked)
}

/// Zero-allocation fast `StLocalCell` / `StLocalCellChecked`: returns `false` on TDZ or invalid cell.
export RayEnvOps.FastStLocalCellHit(env: mut Env, c: word.Value, v: word.Value, checked: bool): bool {
    if !word.IsObject(c) {
        return false
    }
    cid := closure.CaptureCell(c)
    if checked && closure.IsTdz(env.s.Cells().bt.CellLoadValue(env.s.Cells().c, cid, closure.CellBytes, closure.OffCellValue)) {
        return false
    }
    return barrier.WriteBarrierValue(env.s.c, mut *env.s.bt, mut *env.s.bctx, mut *env.s.agent_cx, cid, closure.CellBytes, closure.OffCellValue, v)
}

/// Zero-allocation fast `LdCell` / `LdCellChecked`: returns `none` on `ImportCell`, TDZ, or invalid cell.
export RayEnvOps.FastLdCellHit(env: mut Env, fp: u64, cap_idx: u32, checked: bool): ?word.Value {
    if checked {
        if img := FrameImage(&*env.code, &*env.vs, fp) {
            if lumen.ImageImportCell(img.Bytes(), Cast[int](cap_idx)).IsSome() {
                return none
            }
        }
    }
    cells := env.s.Cells()
    return FastLoadCellOf(cells, FastCaptureOf(cells, &*env.vs, fp, cap_idx), checked)
}

/// Zero-allocation fast `StCell` / `StCellChecked`: returns `false` on TDZ or invalid cell.
export RayEnvOps.FastStCellHit(env: mut Env, fp: u64, cap_idx: u32, v: word.Value, checked: bool): bool {
    c := FastCaptureOf(env.s.Cells(), &*env.vs, fp, cap_idx)
    if !word.IsObject(c) {
        return false
    }
    cid := closure.CaptureCell(c)
    if checked && closure.IsTdz(env.s.Cells().bt.CellLoadValue(env.s.Cells().c, cid, closure.CellBytes, closure.OffCellValue)) {
        return false
    }
    return barrier.WriteBarrierValue(env.s.c, mut *env.s.bt, mut *env.s.bctx, mut *env.s.agent_cx, cid, closure.CellBytes, closure.OffCellValue, v)
}

// ============================================================================================================
// 5. Fast Inline Ray-to-Ray Calls & Returns + Safepoint/Interrupt Polls
// ============================================================================================================

/// Attempts to push a fast Ray-to-Ray callee frame directly without `NeedsEnv` / `DecodeInstruction`.
/// Caller MUST have already flushed caller's active `regs[0..caller_reg_count]` into `env.vs` at `caller_fp`.
/// Returns `ok: true` when callee frame is pushed and ready to enter (with `same_fn` flagging direct self-recursion).
export RayEnvOps.TryPushFastRayCall(
    env: mut Env,
    caller_fp: u64,
    caller_fn: u32,
    call_pc: u32,
    callee_val: word.Value,
    this_val: word.Value,
    first_arg_reg: u32,
    argc: u32,
    sample_slot: u32,
): FastCallPush {
    if !word.IsObject(callee_val) {
        return FastCallMiss
    }
    f_idx := word.RefIndex(callee_val)
    header := env.s.bt.ReadCell(env.s.c, f_idx, cage.ObjectHeaderBytes) else { return FastCallMiss }
    rec := env.ss.Table().Ref(header.U32(cage.OffShapeId)).Header()
    // Accept ordinary sync functions and builtin methods. Bound and
    // exotic calls must preserve their target's argument and realm rules.
    t := rec.instance_type
    if (rec.flags & shape.ShapeFlagCallable) == 0 ||
        !cell.IsFunctionType(t) ||
        t == cell.InstanceBoundFunction ||
        t == cell.InstanceClassConstructor ||
        t == cell.InstanceGeneratorFunction ||
        t == cell.InstanceAsyncFunction ||
        t == cell.InstanceAsyncGeneratorFunction {
        return FastCallMiss
    }
    callee := header.Resize(closure.OffHomeObject) else { return FastCallMiss }
    callee_rid := callee.U32(closure.OffFunctionRealm)
    if callee_rid != 0 && callee_rid != env.realm.Id() {
        return FastCallMiss
    }
    callee_fn := callee.U32(closure.OffFunctionIndex)
    if callee_fn == env.natives.ScopeIndex() {
        return FastCallMiss
    }
    e := env.code.GetFunction(callee_fn) else {
        return FastCallMiss
    }
    if runtime.Unlikely(sample_slot != 0xFFFF_FFFF) {
        if th := env.tier {
            // A JavaScript target, a bound `fast_ok` host function, or a builtin the optimizing tier lowers by name
            //: other natives' sites are not sampled.
            if e.Kind() != trusted.CodeKindNative || env.jobs.HasHostFast(callee_fn) || th.SamplesNative(env.natives.OrdinalOf(callee_fn) else { NoSampledNative }) {
                if sample := th.sample_call_fn { sample(th.ctx, caller_fn, sample_slot, callee_fn) }
            }
        }
    }
    if e.Kind() != trusted.CodeKindRay {
        if e.Kind() != trusted.CodeKindNative || t != cell.InstanceMethodFunction ||
            rec.internal_words != Trunc[u8](closure.FunctionInternalWords(1)) ||
            callee.U32(closure.OffCaptureCount) != 1 { return FastCallMiss }
        result := TryAsyncRequestCall(env, &callee, callee_fn, this_val, caller_fp, first_arg_reg, argc) else {
            return FastCallMiss
        }
        RayRt.Cov(&*env.s.agent_cx, CovCall)
        return CompletedCall(result)
    }
    // Verify image is present before pushing.
    if env.code.States().Verified(callee_fn).IsNone() {
        return FastCallMiss
    }
    arity := e.Arity()
    regs := e.Regs()
    total_regs := 1 +% u32(arity) +% u32(regs)
    // Only use fast 256-slot reg window when callee fits in 256 registers.
    if total_regs > 256 {
        return FastCallMiss
    }
    RayRt.Cov(&*env.s.agent_cx, CovCall)
    if env.s.agent_cx.js_depth >= env.s.agent_cx.js_depth_limit {
        _ = ThrowIn(env, ErrorKind.RangeError, "Maximum call stack size exceeded")
        return CompletedCall(word.Exc)
    }
    callee_fp := env.s.agent_cx.vm_sp
    bytes := stack.LumenFrameBytes(arity, regs, u64(argc))
    if bytes > Room(&*env.s.agent_cx, callee_fp) {
        var rh := roots.Heap.NewRunning(mut *env.s.agent_cx, env.pk, &*env.code) else {
            _ = InternalIn(env)
            return CompletedCall(word.Exc)
        }
        if word.IsSentinel(GrowVmStack(mut rh, mut *env.vs, callee_fp, bytes)) {
            MaterializePendingError(env)
            return CompletedCall(word.Exc)
        }
    }
    cf := CallFrame(
        fn_index: callee_fn,
        arity: arity,
        regs: regs,
        argc: argc,
        return_state: u64(call_pc),
        callee: callee_val,
        new_target: word.Undefined,
        this: this_val,
        realm: env.s.agent_cx.realm,
    )
    WriteCalleeFrame(mut *env.s.agent_cx, mut *env.vs, callee_fp, bytes, &cf)
    env.s.agent_cx.js_depth = env.s.agent_cx.js_depth +% 1
    // Copy arguments from caller's VM stack registers into callee's argument slots.
    for i in 0..argc {
        env.vs.WriteFrameCell(callee_fp, stack.CellArgsBase +% u64(i), env.vs.ReadReg(caller_fp, first_arg_reg +% i))
    }
    Prologue(mut *env.vs, callee_fp, arity, regs, argc)
    env.jobs.ray_ic.inline_calls = env.jobs.ray_ic.inline_calls +% 1
    return FastCallPush(
        ok: true,
        result: none,
        callee_fp: callee_fp,
        callee_fn: callee_fn,
        callee_regs: total_regs,
        same_fn: callee_fn == caller_fn,
    )
}

/// Pops an inline-pushed Ray callee frame and increments the inline return counter.
export RayEnvOps.PopFastRayReturn(env: mut Env, fp: u64): u64 {
    env.jobs.ray_ic.inline_returns = env.jobs.ray_ic.inline_returns +% 1
    return PopFrame(mut *env.s.agent_cx, &*env.vs, fp)
}

/// True when a local GC safepoint (nursery or incremental OS1 old-space slice) or interrupt poke is due.
export RayEnvOps.NeedsSafepoint(env: &Env): bool {
    return SafepointDue(env) || env.pk.Pending()
}

/// Runs the GC safepoint if due, setting `cx.lumen_pc = pc`.
/// Caller MUST have flushed `regs` to `env.vs` at `fp` before calling and MUST reload after.
export RayEnvOps.Safepoint(env: mut Env, pc: u32) {
    runtime.Cold()
    env.s.agent_cx.lumen_pc = pc
    SafepointIfDue(env)
}

// ============================================================================================================
// 6. O(1) Megamorphic Property Cache Fast Paths (`GetNamed` / `SetNamed` for Ray & Helios `CallStub`, `O12B`)
// ============================================================================================================

FastMegaGet(cells: string.Cells, ric: mut ic.RayIcCache, realm_id: u32, obj_val: word.Value, key_atom: u32): ?word.Value {
    if !word.IsObject(obj_val) {
        return none
    }
    obj := word.RefIndex(obj_val)
    sid := cells.bt.CellLoadShapeId(cells.c, obj, cage.ObjectHeaderBytes)
    me := ric.LookupMegaProp(sid, key_atom, realm_id) else { return none }
    if me.kind == ic.PropKindOwnInline {
        ric.prop_hits = ric.prop_hits +% 1
        return some(cells.bt.CellLoadValue(cells.c, obj, u64(me.cell_size), u64(me.byte_off)))
    }
    if me.kind == ic.PropKindOwnOverflow {
        ov := cells.bt.CellLoadRef32(cells.c, obj, cage.ObjectHeaderBytes, cage.OffOverflow)
        if ov == 0 {
            return none
        }
        ov_cap := cells.bt.CellLoadRef32(cells.c, ov, cell.OverflowHeaderBytes, cell.OffOverflowCap)
        if me.overflow_idx >= ov_cap {
            return none
        }
        ric.prop_hits = ric.prop_hits +% 1
        return some(cells.bt.CellLoadValue(cells.c, ov, cell.OverflowCellSize(ov_cap), cell.OverflowSlotOffset(me.overflow_idx)))
    }
    return none
}

FastMegaSet(
    c: &cage.Cage,
    bt: mut trusted.BlockTable,
    bctx: mut barrier.BarrierContext,
    agent_cx: mut cx.Cx,
    ric: mut ic.RayIcCache,
    realm_id: u32,
    obj_val: word.Value,
    key_atom: u32,
    val: word.Value,
): bool {
    if !word.IsObject(obj_val) {
        return false
    }
    obj := word.RefIndex(obj_val)
    sid := bt.CellLoadShapeId(c, obj, cage.ObjectHeaderBytes)
    me := ric.LookupMegaProp(sid, key_atom, realm_id) else { return false }
    if !me.writable {
        return false
    }
    if me.kind == ic.PropKindOwnInline {
        if !barrier.WriteBarrierValue(c, bt, bctx, agent_cx, obj, u64(me.cell_size), u64(me.byte_off), val) {
            return false
        }
        ric.prop_hits = ric.prop_hits +% 1
        return true
    }
    if me.kind == ic.PropKindOwnOverflow {
        ov := bt.CellLoadRef32(c, obj, cage.ObjectHeaderBytes, cage.OffOverflow)
        if ov == 0 {
            return false
        }
        ov_cap := bt.CellLoadRef32(c, ov, cell.OverflowHeaderBytes, cell.OffOverflowCap)
        if me.overflow_idx >= ov_cap {
            return false
        }
        if !barrier.WriteBarrierValue(c, bt, bctx, agent_cx, ov, cell.OverflowCellSize(ov_cap), cell.OverflowSlotOffset(me.overflow_idx), val) {
            return false
        }
        ric.prop_hits = ric.prop_hits +% 1
        return true
    }
    return false
}

PopulateMegaProp(
    cells: string.Cells,
    ss: &shape.ShapeSpace,
    ric: mut ic.RayIcCache,
    realm_id: u32,
    proto_atom: u32,
    length_atom: u32,
    obj_val: word.Value,
    atom: u32,
    require_writable: bool,
) {
    if !word.IsObject(obj_val) || atom == NoAtom || atom == 0 || atom == proto_atom {
        return
    }
    obj := word.RefIndex(obj_val)
    if !HasValidRayHeader(cells.bt, obj) {
        return
    }
    sid := cells.bt.CellLoadShapeId(cells.c, obj, cage.ObjectHeaderBytes)
    rec := ss.GetShape(sid)
    if !IsPlainRayIcShape(&rec) || rec.instance_type == cell.InstanceGlobalObject || (rec.instance_type == shape.InstanceArray && atom == length_atom) {
        return
    }
    k := match prop.AtomPropertyKey(cells, atom) {
        .Named(k) { k }
        .Index(i: _) { return }
    }
    found := ss.LookupOwn(sid, &rec, k.Index(), k.hash).found else { return }
    if (found.attrs & shape.AttrAccessor) != 0 || (require_writable && (found.attrs & shape.AttrWritable) == 0) {
        return
    }
    loc := shape.ResolveSlot(&rec, found.slot)
    ric.StoreMegaProp(ic.MegaPropEntry(
        shape_id: sid, key_atom: atom, realm_id: realm_id,
        kind: if loc.is_inline { ic.PropKindOwnInline } else { ic.PropKindOwnOverflow },
        writable: (found.attrs & shape.AttrWritable) != 0,
        cell_size: Trunc[u32](cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))),
        byte_off: if loc.is_inline { Trunc[u32](loc.inline_byte_offset) } else { 0 },
        overflow_idx: if loc.is_inline { 0 } else { loc.overflow_slot_index },
    ))
}

/// Direct O(1) megamorphic `GetNamed` helper for Helios `CallStub` (`O12B`).
export MegaGetNamedFast(env: mut Env, obj_val: word.Value, key_atom: u32): word.Value {
    if hit := FastMegaGet(env.s.Cells(), mut env.jobs.ray_ic, env.realm.Id(), obj_val, key_atom) {
        return hit
    }
    if word.IsString(obj_val) && key_atom == env.names.length {
        return word.BoxInt32(Trunc[i32](env.s.Cells().Units(word.RefIndex(obj_val))))
    }
    obj_r := elements.PushWordRoot(env.root_scope, obj_val)
    defer obj_r.Pop()
    res := GenericGetNamed(env, obj_r.Get(), key_atom)
    if !word.IsSentinel(res) {
        PopulateMegaProp(env.s.Cells(), env.ss, mut env.jobs.ray_ic, env.realm.Id(), env.names.prototype, env.names.length, obj_r.Get(), key_atom, false)
    }
    return res
}

/// Direct O(1) megamorphic `SetNamed` helper for Helios `CallStub` (`O12B`).
export MegaSetNamedFast(env: mut Env, obj_val: word.Value, key_atom: u32, val: word.Value, strict: bool): word.Value {
    if FastMegaSet(env.s.c, mut *env.s.bt, mut *env.s.bctx, mut *env.s.agent_cx, mut env.jobs.ray_ic, env.realm.Id(), obj_val, key_atom, val) {
        return word.Undefined
    }
    obj_r := elements.PushWordRoot(env.root_scope, obj_val)
    defer obj_r.Pop()
    val_r := elements.PushWordRoot(env.root_scope, val)
    defer val_r.Pop()
    res := GenericSetNamed(env, obj_r.Get(), key_atom, val_r.Get(), strict)
    if word.IsSentinel(res) {
        return res
    }
    PopulateMegaProp(env.s.Cells(), env.ss, mut env.jobs.ray_ic, env.realm.Id(), env.names.prototype, env.names.length, obj_r.Get(), key_atom, true)
    return word.Undefined
}
