// Why: A cached assignment must respect setters and holes. Definitions
// instead create own properties without consulting inherited setters.
// What: Ray SetNamed and DefineNamed hits and rooted misses.
// How: Guard slots, prototype chains and shape transitions. Attach new
// entries only after the generic operation succeeds.

import ic
import oct_front.lumen
import oct_heap.barrier
import oct_heap.cage
import oct_heap.cx
import oct_heap.word
import oct_object.cell
import oct_object.exotic
import oct_object.prop
import oct_object.realm
import oct_object.shape
import std.runtime

/// Records an observed property count against the most recent unsettled `NewObject` `SlackTracker` site.
ObserveSlackProps(jobs: mut JobQueue, flags: u32, prop_count: u16) {
    if (flags & cx.FlagTrackSlack) == 0 {
        return
    }
    idx := Cast[int](jobs.ray_ic.last_alloc_site)
    sites := jobs.slack_sites.ItemsMut()
    if idx < 0 || idx >= sites.Len() || !sites[idx].valid || sites[idx].tracker.IsSettled() {
        return
    }
    if prop_count > sites[idx].pending_max {
        sites[idx].pending_max = prop_count
    }
}

// The overflow array can be larger than the shape currently needs.
// Re-read both its identity and capacity on every hit. A missing or
// full array still needs a rooted allocation on the ordinary path.
WriteRayOverflow(env: mut Env, obj: u32, index: u32, val: word.Value): bool {
    cells := env.s.Cells()
    ov := cells.bt.CellLoadRef32(cells.c, obj, cage.ObjectHeaderBytes, cage.OffOverflow)
    if ov == 0 {
        return false
    }
    cap := cells.bt.CellLoadRef32(cells.c, ov, cell.OverflowHeaderBytes, cell.OffOverflowCap)
    if index >= cap {
        return false
    }
    return barrier.WriteBarrierValue(env.s.c, mut *env.s.bt, mut *env.s.bctx, mut *env.s.agent_cx, ov,
        cell.OverflowCellSize(cap), cell.OverflowSlotOffset(index), val)
}

/// Zero-allocation fast-hit path for `SetNamed` in Ray.
/// Returns `true` on IC hit; `false` on miss. Never caches `SharedStruct`/`SharedArray` (`A13`).
export RayEnvOps.FastSetNamedHit(
    env: mut Env,
    fn_index: u32,
    pc: u32,
    obj_val: word.Value,
    val: word.Value,
): bool {
    return RaySetPropertyHit(env, fn_index, pc, obj_val, val, 0)
}

RaySetPropertyHit(env: mut Env, fn_index: u32, pc: u32, obj_val: word.Value, val: word.Value, dynamic_key: u32): bool {
    if !word.IsObject(obj_val) {
        return false
    }
    sites := env.jobs.ray_ic.props.Items()
    slot := ic.LookupPropSlot(sites, fn_index, pc, env.realm.Id(), dynamic_key)
    if slot < 0 { return false }
    site := &sites[slot]
    if site.megamorphic {
        atom := site.key_atom
        return FastMegaSet(env.s.c, mut *env.s.bt, mut *env.s.bctx, mut *env.s.agent_cx, mut env.jobs.ray_ic, env.realm.Id(), obj_val, atom, val)
    }
    if site.count == 0 {
        return false
    }
    obj := word.RefIndex(obj_val)
    cells := env.s.Cells()
    sid := cells.bt.CellLoadShapeId(cells.c, obj, cage.ObjectHeaderBytes)
    n := Cast[int](site.count)
    for i in 0..n {
        e := site.entries[i]
        if e.shape_id != sid {
            continue
        }
        if e.kind == ic.PropKindOwnInline && e.writable {
            if runtime.Unlikely(site.key_atom == env.names.prototype) {
                srec := env.ss.GetShape(sid)
                if IsLazyPrototype(cells, obj, &srec) {
                    return false
                }
            }
            if !barrier.WriteBarrierValue(env.s.c, mut *env.s.bt, mut *env.s.bctx, mut *env.s.agent_cx, obj, u64(e.cell_size), u64(e.byte_off), val) {
                return false
            }
            env.jobs.ray_ic.prop_hits = env.jobs.ray_ic.prop_hits +% 1
            return true
        }
        if e.kind == ic.PropKindOwnOverflow && e.writable {
            if runtime.Unlikely(site.key_atom == env.names.prototype) {
                srec := env.ss.GetShape(sid)
                if IsLazyPrototype(cells, obj, &srec) {
                    return false
                }
            }
            if !WriteRayOverflow(env, obj, e.overflow_idx, val) {
                return false
            }
            env.jobs.ray_ic.prop_hits = env.jobs.ray_ic.prop_hits +% 1
            return true
        }
        if (e.kind == ic.PropKindAddInline || e.kind == ic.PropKindAddOverflow) && e.writable {
            if e.proto_version != env.realm.ProtoVersion() {
                return false
            }
            if shape.ShapeStress(env.s.agent_cx.stress) {
                return false
            }
            if !VerifyAbsentProtoChain(&*env, sid, &e) {
                return false
            }
            // Write slot BEFORE publishing target shape id (O2 release store).
            stored := if e.kind == ic.PropKindAddInline {
                barrier.WriteBarrierValue(env.s.c, mut *env.s.bt, mut *env.s.bctx, mut *env.s.agent_cx, obj, u64(e.cell_size), u64(e.byte_off), val)
            } else {
                WriteRayOverflow(env, obj, e.overflow_idx, val)
            }
            if !stored || !env.s.bt.CellStoreShapeId(env.s.c, obj, cage.ObjectHeaderBytes, e.target_shape_id) {
                return false
            }
            prop_count := env.ss.Table().Ref(e.target_shape_id).Header().prop_count
            ObserveSlackProps(mut *env.jobs, env.s.agent_cx.flags, prop_count)
            env.jobs.ray_ic.prop_hits = env.jobs.ray_ic.prop_hits +% 1
            return true
        }
        if e.kind == ic.PropKindBrandSlot && e.writable {
            return FastBrandSlotSetHit(env, obj, &e, val)
        }
        if e.kind == ic.PropKindWindowProxy && e.writable {
            win_val := cells.bt.CellLoadValue(cells.c, obj, exotic.WindowProxyCellSize, exotic.OffWindowProxyTarget)
            if !word.IsObject(win_val) {
                return false
            }
            win_idx := word.RefIndex(win_val)
            if !HasValidRayHeader(cells.bt, win_idx) {
                return false
            }
            win_sid := cells.bt.CellLoadShapeId(cells.c, win_idx, cage.ObjectHeaderBytes)
            if win_sid != e.win_shape_id {
                return false
            }
            win_rec := env.ss.GetShape(win_sid)
            if !env.realm.CheckSubspaceAccess(win_rec.realm_subspace, obj_val, win_val) {
                return false
            }
            if !barrier.WriteBarrierValue(env.s.c, mut *env.s.bt, mut *env.s.bctx, mut *env.s.agent_cx, win_idx, u64(e.win_cell_size), u64(e.win_byte_off), val) {
                return false
            }
            env.jobs.ray_ic.prop_hits = env.jobs.ray_ic.prop_hits +% 1
            return true
        }
    }
    return false
}

// Attempts to attach a `SetNamed` IC entry after `GenericSetNamed` succeeded.
// Refuses `SharedStruct` / `SharedArray` so writes never bypass `A13`.
TryAttachRaySetNamed(env: mut Env, fn_index: u32, pc: u32, obj_val: word.Value, atom: u32, before_sid: u32, computed: bool) {
    if !word.IsObject(obj_val) || atom == NoAtom || atom == 0 {
        return
    }
    slot := env.jobs.ray_ic.ReservePropSlot(fn_index, pc, env.realm.Id(), if computed { atom } else { 0 })
    if slot < 0 {
        return
    }
    obj := word.RefIndex(obj_val)
    cells := env.s.Cells()
    if !HasValidRayHeader(cells.bt, obj) {
        return
    }
    after_sid := cells.bt.CellLoadShapeId(cells.c, obj, cage.ObjectHeaderBytes)
    after_rec := env.ss.GetShape(after_sid)
    k := match prop.AtomPropertyKey(cells, atom) {
        .Named(k) { k }
        .Index(i: _) { return }
    }
    rid := env.realm.Id()

    // WindowProxy target writable inline slot (`EX9`, `BW5`).
    if IsValidRayWindowProxy(&after_rec) {
        win_val := cells.bt.CellLoadValue(cells.c, obj, exotic.WindowProxyCellSize, exotic.OffWindowProxyTarget)
        if !word.IsObject(win_val) {
            return
        }
        win_idx := word.RefIndex(win_val)
        if !HasValidRayHeader(cells.bt, win_idx) {
            return
        }
        win_sid := cells.bt.CellLoadShapeId(cells.c, win_idx, cage.ObjectHeaderBytes)
        win_rec := env.ss.GetShape(win_sid)
        if !IsPlainRayIcShape(&win_rec) || !env.realm.CheckSubspaceAccess(win_rec.realm_subspace, obj_val, win_val) {
            return
        }
        found := env.ss.LookupOwn(win_sid, &win_rec, k.Index(), k.hash).found else {
            return
        }
        if (found.attrs & shape.AttrAccessor) != 0 || (found.attrs & shape.AttrWritable) == 0 {
            return
        }
        loc := shape.ResolveSlot(&win_rec, found.slot)
        if !loc.is_inline {
            return
        }
        var ent := ic.EmptyPropIcEntry
        ent.kind = ic.PropKindWindowProxy
        ent.shape_id = after_sid
        ent.win_shape_id = win_sid
        ent.win_cell_size = Trunc[u32](cell.ObjectCellSize(u32(win_rec.internal_words), u32(win_rec.inline_cap)))
        ent.win_byte_off = Trunc[u32](loc.inline_byte_offset)
        ent.writable = true
        env.jobs.ray_ic.AttachPropEntry(slot, fn_index, pc, atom, rid, ent)
        return
    }

    // Refuse non-plain shapes (including SharedStruct / SharedArray — A13).
    if !IsPlainRayIcShape(&after_rec) {
        return
    }
    if after_rec.instance_type == shape.InstanceArray && atom == env.names.length {
        return
    }
    ObserveSlackProps(mut *env.jobs, env.s.agent_cx.flags, after_rec.prop_count)

    // Case A: Adding a new data property (`before_sid -> after_sid` along `EdgeAddData`).
    if before_sid != 0 &&
        before_sid != after_sid &&
        after_rec.parent == before_sid &&
        after_rec.transition_kind == shape.EdgeAddData && after_rec.transition_attrs == shape.AttrDefaultData &&
        after_rec.transition_key == u64(atom) &&
        (after_rec.flags & shape.ShapeFlagIsPrototype) == 0 {
        before_rec := env.ss.GetShape(before_sid)
        subspace := env.realm.Subspace()
        if IsPlainAddInlineProtoShape(&before_rec, subspace) && (before_rec.flags & shape.ShapeFlagExtensible) != 0 && (before_rec.flags & shape.ShapeFlagIsPrototype) == 0 {
            prop_slot := u32(before_rec.prop_count)
            loc := shape.ResolveSlot(&before_rec, prop_slot)
            // Verify every prototype up to `null` is same-realm, plain, non-global, and absent of `atom` (`B2`).
            var proto_shapes: [ic.MaxRayProtoHops]u32 = [0; ic.MaxRayProtoHops]
            var cur_rec := before_rec
            var chain_len: int = 0
            var ok := true
            for {
                p := ResolveProtoIn(&*env, &cur_rec) else {
                    ok = false
                    break
                }
                if word.IsNull(p) {
                    break
                }
                if !word.IsObject(p) || chain_len >= ic.MaxRayProtoHops {
                    ok = false
                    break
                }
                p_idx := word.RefIndex(p)
                c2 := env.s.Cells()
                if !HasValidRayHeader(c2.bt, p_idx) {
                    ok = false
                    break
                }
                p_sid := c2.bt.CellLoadShapeId(c2.c, p_idx, cage.ObjectHeaderBytes)
                p_rec := env.ss.GetShape(p_sid)
                if !IsPlainAddInlineProtoShape(&p_rec, subspace) {
                    ok = false
                    break
                }
                if p_rec.instance_type == shape.InstanceArray && atom == env.names.length {
                    ok = false
                    break
                }
                if env.ss.LookupOwn(p_sid, &p_rec, k.Index(), k.hash).found.IsSome() {
                    ok = false
                    break
                }
                proto_shapes[chain_len] = p_sid
                chain_len = chain_len + 1
                cur_rec = p_rec
            }
            if ok {
                var ent := ic.EmptyPropIcEntry
                ent.kind = if loc.is_inline { ic.PropKindAddInline } else { ic.PropKindAddOverflow }
                ent.shape_id = before_sid
                ent.target_shape_id = after_sid
                ent.cell_size = Trunc[u32](cell.ObjectCellSize(u32(before_rec.internal_words), u32(before_rec.inline_cap)))
                if loc.is_inline {
                    ent.byte_off = Trunc[u32](loc.inline_byte_offset)
                } else {
                    ent.overflow_idx = loc.overflow_slot_index
                }
                ent.chain_len = Trunc[u8](chain_len)
                if cur_rec.prototype == realm.ProtoNull {
                    // Record a terminal intrinsic for an ordinary object,
                    // or for a constructor whose direct prototype points to it.
                    if chain_len == 1 {
                        if intr := realm.DecodeIntrinsicProto(before_rec.prototype) {
                            ent.proto_intrinsic = Trunc[u16](realm.IntrinsicIndex(intr)) +% 1
                        }
                    } else if chain_len == 2 && realm.IsObjectProto(before_rec.prototype) {
                        link := env.ss.Table().Ref(proto_shapes[0]).PrototypeWord()
                        if intr := realm.DecodeIntrinsicProto(link) {
                            ent.proto_intrinsic = Trunc[u16](realm.IntrinsicIndex(intr)) +% 1
                        }
                    }
                }
                ent.writable = true
                ent.proto_version = env.realm.ProtoVersion()
                ent.proto_shapes = proto_shapes
                AttachRayPropEntry(env.ss, mut env.jobs.ray_ic, slot, fn_index, pc, atom, rid, ent)
                return
            }
        }
    }

    // Case B: Overwriting an existing writable own data property (inline or overflow), or a `BrandSlot` prototype setter.
    found := env.ss.LookupOwn(after_sid, &after_rec, k.Index(), k.hash).found else {
        if before_sid == after_sid && after_rec.instance_type == cell.InstanceNativeClass {
            TryAttachRaySetBrandSlot(env, slot, fn_index, pc, atom, rid, after_sid, &after_rec, k.Index(), k.hash)
        }
        return
    }
    if (found.attrs & shape.AttrAccessor) != 0 || (found.attrs & shape.AttrWritable) == 0 {
        return
    }
    loc := shape.ResolveSlot(&after_rec, found.slot)
    var ent := ic.EmptyPropIcEntry
    ent.shape_id = after_sid
    ent.cell_size = Trunc[u32](cell.ObjectCellSize(u32(after_rec.internal_words), u32(after_rec.inline_cap)))
    ent.writable = true
    if loc.is_inline {
        ent.kind = ic.PropKindOwnInline
        ent.byte_off = Trunc[u32](loc.inline_byte_offset)
    } else {
        ent.kind = ic.PropKindOwnOverflow
        ent.overflow_idx = loc.overflow_slot_index
    }
    AttachRayPropEntry(env.ss, mut env.jobs.ray_ic, slot, fn_index, pc, atom, rid, ent)
    if atom != env.names.prototype && after_rec.instance_type != cell.InstanceGlobalObject {
        env.jobs.ray_ic.StoreMegaProp(ic.MegaPropEntry(
            shape_id: after_sid, key_atom: atom, realm_id: rid, kind: ent.kind,
            writable: true, cell_size: ent.cell_size, byte_off: ent.byte_off, overflow_idx: ent.overflow_idx,
        ))
    }
}

// An AddOverflow hit can require a larger store. Only the rooted miss
// path may allocate. Recheck the complete transition after installation,
// and never run a setter or proxy before falling back.
TryGrowProperty(
    env: mut Env, fp: u64, fn_index: u32, pc: u32, o_reg: u32, v_reg: u32,
    atom: u32, before_sid: u32, computed: bool,
): ?word.Value {
    if before_sid == 0 || shape.ShapeStress(env.s.agent_cx.stress) { return none }
    dynamic_key := if computed { atom } else { 0 }
    sites := env.jobs.ray_ic.props.Items()
    slot := ic.LookupPropSlot(sites, fn_index, pc, env.realm.Id(), dynamic_key)
    if slot < 0 { return none }
    site := &sites[slot]
    if site.megamorphic || site.key_atom != atom { return none }
    for i in 0..Cast[int](site.count) {
        e := &site.entries[i]
        if e.shape_id != before_sid { continue }
        if e.kind != ic.PropKindAddOverflow || !e.writable || e.proto_version != env.realm.ProtoVersion() ||
            !VerifyAbsentProtoChain(&*env, before_sid, e) {
            return none
        }
        rec := env.ss.GetShape(before_sid)
        if shape.AddTrigger(&rec, env.ss.ChildCount(before_sid), 0) != shape.DictionaryTrigger.None { return none }
        need := e.overflow_idx +% 1
        var h := HeapOf(mut *env.s)
        obj := word.RefIndex(env.vs.ReadReg(fp, o_reg))
        cap := prop.OverflowGrowth(&h, obj, need) else { return none }
        ov := prop.AllocOverflow(mut h, cap) else err { return some(Fault(env, err)) }
        receiver := env.vs.ReadReg(fp, o_reg)
        if !word.IsObject(receiver) || h.ShapeId(word.RefIndex(receiver)) != before_sid { return none }
        prop.InstallOverflow(mut h, word.RefIndex(receiver), ov, cap) else err { return some(Fault(env, err)) }
        value := env.vs.ReadReg(fp, v_reg)
        if RaySetPropertyHit(env, fn_index, pc, env.vs.ReadReg(fp, o_reg), value, dynamic_key) { return some(value) }
        return none
    }
    return none
}

/// Rooted slow-path miss for `SetNamed` with pre-decoded `atom`.
export RayEnvOps.MissSetNamedAtom(env: mut Env, fp: u64, fn_index: u32, pc: u32, atom: u32, strict: bool, o_reg: u32, v_reg: u32): word.Value {
    runtime.Cold()
    env.jobs.ray_ic.prop_misses = env.jobs.ray_ic.prop_misses +% 1
    obj_val := env.vs.ReadReg(fp, o_reg)
    var before_sid: u32 = 0
    if word.IsObject(obj_val) {
        obj_idx := word.RefIndex(obj_val)
        cells := env.s.Cells()
        if HasValidRayHeader(cells.bt, obj_idx) {
            before_sid = cells.bt.CellLoadShapeId(cells.c, obj_idx, cage.ObjectHeaderBytes)
        }
    }
    if answer := TryGrowProperty(env, fp, fn_index, pc, o_reg, v_reg, atom, before_sid, false) { return answer }
    res := GenericSetNamed(env, env.vs.ReadReg(fp, o_reg), atom, env.vs.ReadReg(fp, v_reg), strict)
    if word.IsSentinel(res) {
        return res
    }
    TryAttachRaySetNamed(env, fn_index, pc, env.vs.ReadReg(fp, o_reg), atom, before_sid, false)
    return env.vs.ReadReg(fp, v_reg)
}

/// Rooted slow-path miss for `SetNamed`: caller MUST have flushed `regs` to `env.vs` at `fp`.
export RayEnvOps.MissSetNamed(env: mut Env, fp: u64, fn_index: u32, pc: u32, consts: []u8, k_idx: u32, strict: bool, o_reg: u32, v_reg: u32): word.Value {
    atom := ConstField(consts, k_idx, lumen.ConstTag.Atom)
    return RayEnvOps.MissSetNamedAtom(env, fp, fn_index, pc, atom, strict, o_reg, v_reg)
}

/// Zero-allocation fast-hit path for `DefineNamed` (`CreateDataProperty`, ignores prototype setters, `O12B`).
export RayEnvOps.FastDefineNamedHit(env: mut Env, fn_index: u32, pc: u32, obj_val: word.Value, val: word.Value): bool {
    if !word.IsObject(obj_val) || shape.ShapeStress(env.s.agent_cx.stress) {
        return false
    }
    sites := env.jobs.ray_ic.props.Items()
    slot := ic.LookupPropSlot(sites, fn_index, pc, env.realm.Id(), 0)
    if slot < 0 { return false }
    site := &sites[slot]
    if site.count == 0 || site.megamorphic {
        return false
    }
    obj := word.RefIndex(obj_val)
    sid := env.s.Cells().bt.CellLoadShapeId(env.s.Cells().c, obj, cage.ObjectHeaderBytes)
    for i in 0..Cast[int](site.count) {
        e := site.entries[i]
        if e.shape_id != sid || e.kind != ic.PropKindDefineInline {
            continue
        }
        if !barrier.WriteBarrierValue(env.s.c, mut *env.s.bt, mut *env.s.bctx, mut *env.s.agent_cx, obj, u64(e.cell_size), u64(e.byte_off), val) ||
            !env.s.bt.CellStoreShapeId(env.s.c, obj, cage.ObjectHeaderBytes, e.target_shape_id) {
            return false
        }
        ObserveSlackProps(mut *env.jobs, env.s.agent_cx.flags, env.ss.Table().Ref(e.target_shape_id).Header().prop_count)
        env.jobs.ray_ic.prop_hits = env.jobs.ray_ic.prop_hits +% 1
        return true
    }
    return false
}

/// Rooted slow-path miss for `DefineNamed`: executes `GenericDefineNamed`, updates `SlackTracker`, and attaches `PropKindDefineInline`.
export RayEnvOps.MissDefineNamedAtom(env: mut Env, fp: u64, fn_index: u32, pc: u32, atom: u32, o_reg: u32, v_reg: u32): word.Value {
    runtime.Cold()
    env.jobs.ray_ic.prop_misses = env.jobs.ray_ic.prop_misses +% 1
    obj_val := env.vs.ReadReg(fp, o_reg)
    var before_sid: u32 = 0
    if word.IsObject(obj_val) {
        obj_idx := word.RefIndex(obj_val)
        if HasValidRayHeader(env.s.Cells().bt, obj_idx) {
            before_sid = env.s.Cells().bt.CellLoadShapeId(env.s.Cells().c, obj_idx, cage.ObjectHeaderBytes)
        }
    }
    res := GenericDefineNamed(env, obj_val, atom, env.vs.ReadReg(fp, v_reg))
    if word.IsSentinel(res) {
        return res
    }
    o_after := env.vs.ReadReg(fp, o_reg)
    if word.IsObject(o_after) && atom != NoAtom && atom != 0 {
        obj := word.RefIndex(o_after)
        cells := env.s.Cells()
        if HasValidRayHeader(cells.bt, obj) {
            after_sid := cells.bt.CellLoadShapeId(cells.c, obj, cage.ObjectHeaderBytes)
            after_rec := env.ss.GetShape(after_sid)
            if IsPlainRayIcShape(&after_rec) {
                ObserveSlackProps(mut *env.jobs, env.s.agent_cx.flags, after_rec.prop_count)
                if before_sid != 0 && before_sid != after_sid &&
                    after_rec.parent == before_sid && after_rec.transition_kind == shape.EdgeAddData &&
                    after_rec.transition_key == u64(atom) && after_rec.transition_attrs == shape.AttrDefaultData &&
                    (after_rec.flags & shape.ShapeFlagIsPrototype) == 0 {
                    before_rec := env.ss.GetShape(before_sid)
                    if before_rec.instance_type == shape.InstanceOrdinary && IsPlainRayIcShape(&before_rec) &&
                        (before_rec.flags & shape.ShapeFlagExtensible) != 0 && (before_rec.flags & shape.ShapeFlagIsPrototype) == 0 {
                        loc := shape.ResolveSlot(&before_rec, u32(before_rec.prop_count))
                        slot := env.jobs.ray_ic.ReservePropSlot(fn_index, pc, env.realm.Id(), 0)
                        if loc.is_inline && slot >= 0 {
                            var ent := ic.EmptyPropIcEntry
                            ent.kind = ic.PropKindDefineInline
                            ent.shape_id = before_sid
                            ent.target_shape_id = after_sid
                            ent.cell_size = Trunc[u32](cell.ObjectCellSize(u32(before_rec.internal_words), u32(before_rec.inline_cap)))
                            ent.byte_off = Trunc[u32](loc.inline_byte_offset)
                            ent.writable = true
                            AttachRayPropEntry(env.ss, mut env.jobs.ray_ic, slot, fn_index, pc, atom, env.realm.Id(), ent)
                        }
                    }
                }
            }
        }
    }
    return word.Undefined
}
