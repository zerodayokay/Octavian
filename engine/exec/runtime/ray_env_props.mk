// Why: monomorphic and 4-shape polymorphic property ICs let Tier 0 Ray read and write
// named properties inline while preserving prototype, Proxy, and SharedStruct guards.
// What: RayEnvOps.FastGetNamedHit, MissGetNamed, FastSetNamedHit, and MissSetNamed.
// How: validates shape IDs and prototype chains in place on hits and delegates misses to
// GenericGetNamed/GenericSetNamed with SlackTracker and IC attachment on success.

// Live monomorphic + 4-shape polymorphic property ICs (`GetNamed`, `GetNamedOpt`, `SetNamed`) directly inside
// Tier 0 Ray: zero-allocation fast hits (`FastGetNamedHit`, `FastSetNamedHit`) and rooted slow-path
// misses (`MissGetNamed`, `MissSetNamed`) with `ProtoLookupCache`, `SlackTracker`, `WindowProxy` access checks,
// `SharedStruct` (`A9`) reads / (`A13`) write exclusions, and lazy closure `.prototype` materialization guards.

import ic
import oct_front.lumen
import oct_heap.barrier
import oct_heap.cage
import oct_heap.trusted
import oct_heap.word
import oct_object.cell
import oct_object.elements
import oct_object.exotic
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_object.tuning
import std.atomic
import std.runtime

/// Returns true when `new_sid` is the exact post-`SlackTracker` settled twin of pre-slack shape `old_sid`:
/// identical ordinary-object prototype, flags, and transition chain, with `old_sid` at `SlackInitialInlineCap`
/// and `new_sid` settled at a different `inline_cap`. Bounded O(prop_count <= 64), zero allocations.
export IsSlackSettledReplacement(ss: &shape.ShapeSpace, old_sid: u32, new_sid: u32): bool {
    if old_sid == 0 || new_sid == 0 || old_sid == new_sid {
        return false
    }
    old_rec := ss.GetShape(old_sid)
    new_rec := ss.GetShape(new_sid)
    if !old_rec.IsValid() || !new_rec.IsValid() {
        return false
    }
    if old_rec.instance_type != shape.InstanceOrdinary || new_rec.instance_type != shape.InstanceOrdinary {
        return false
    }
    if old_rec.inline_cap != tuning.SlackInitialInlineCap || new_rec.inline_cap == tuning.SlackInitialInlineCap {
        return false
    }
    if old_rec.internal_words != new_rec.internal_words ||
        old_rec.prototype != new_rec.prototype ||
        old_rec.realm_subspace != new_rec.realm_subspace ||
        old_rec.flags != new_rec.flags ||
        old_rec.prop_count != new_rec.prop_count ||
        old_rec.prop_count > u16(shape.MaxInlineCap) {
        return false
    }
    var cur_old := old_sid
    var cur_new := new_sid
    for _ in 0..(Cast[int](shape.MaxInlineCap) + 1) {
        a := ss.GetShape(cur_old)
        b := ss.GetShape(cur_new)
        if !a.IsValid() || !b.IsValid() {
            return false
        }
        if a.transition_kind != b.transition_kind ||
            a.transition_key != b.transition_key ||
            a.transition_attrs != b.transition_attrs ||
            a.prop_count != b.prop_count {
            return false
        }
        if a.parent == 0 && b.parent == 0 {
            return a.instance_type == b.instance_type &&
                a.internal_words == b.internal_words &&
                a.prototype == b.prototype &&
                a.realm_subspace == b.realm_subspace &&
                a.flags == b.flags
        }
        if a.parent == 0 || b.parent == 0 {
            return false
        }
        cur_old = a.parent
        cur_new = b.parent
    }
    return false
}

/// Returns true when `failing_shape` is a settled `SlackTracker` replacement for an existing pre-slack entry
/// at Ray property IC site `(fn_index, pc)` in the active realm (`V2`: avoids poisoning `CheckKind.Shape` ledger).
export IsRaySiteSlackReplacement(env: &Env, fn_index: u32, pc: u32, failing_shape: u32): bool {
    if failing_shape == 0 {
        return false
    }
    sites := env.jobs.ray_ic.props.Items()
    if sites.Len() == 0 {
        return false
    }
    slot := InlineSlot(fn_index, pc, Trunc[u32](sites.Len() - 1))
    site := sites[slot]
    if site.fn_index != fn_index || site.pc != pc || site.realm_id != env.realm.Id() || site.megamorphic {
        return false
    }
    for i in 0..Cast[int](site.count) {
        if IsSlackSettledReplacement(env.ss, site.entries[i].shape_id, failing_shape) {
            return true
        }
    }
    return false
}

// Attaches `ent` into `ray_ic`, replacing any stale pre-slack twin shape in place so settling never causes
// monomorphic->2-arm demotion or 4-shape->megamorphic blowup at call #8.
AttachRayPropEntry(
    ss: &shape.ShapeSpace,
    ray_ic: mut ic.RayIcCache,
    slot: int,
    fn_index: u32,
    pc: u32,
    atom: u32,
    rid: u32,
    ent: ic.PropIcEntry,
) {
    var replace_sid: u32 = 0
    if ent.shape_id != 0 && slot >= 0 && slot < ray_ic.props.Len() {
        site := ray_ic.props.Items()[slot]
        if site.fn_index == fn_index && site.pc == pc && site.key_atom == atom && site.realm_id == rid && !site.megamorphic {
            n := Cast[int](site.count)
            var exact := false
            for i in 0..n {
                if site.entries[i].shape_id == ent.shape_id {
                    exact = true
                    break
                }
            }
            if !exact {
                for i in 0..n {
                    if IsSlackSettledReplacement(ss, site.entries[i].shape_id, ent.shape_id) {
                        replace_sid = site.entries[i].shape_id
                        break
                    }
                }
            }
        }
    }
    ray_ic.AttachPropEntryReplacing(slot, fn_index, pc, atom, rid, ent, replace_sid)
}

// Plain IC shape predicate matching `ic/attach.IsPlainIcShape` (rejects dictionary, exotic-get, unstable,
// Proxy, GlobalObject, mapped arguments, WindowProxy, ModuleNamespace, SharedStruct/Array, Mutex/Condition).
IsPlainRayIcShape(rec: &trusted.ShapeRecord): bool {
    if !rec.IsValid() {
        return false
    }
    if (rec.flags & (shape.ShapeFlagDictionary | shape.ShapeFlagExoticGet | shape.ShapeFlagUnstable)) != 0 {
        return false
    }
    t := rec.instance_type
    if t == cell.InstanceProxy ||
        t == cell.InstanceGlobalObject ||
        t == cell.InstanceMappedArguments ||
        t == cell.InstanceWindowProxy ||
        t == cell.InstanceModuleNamespace ||
        t == exotic.InstanceSharedStruct ||
        t == exotic.InstanceSharedArray ||
        t == exotic.InstanceMutex ||
        t == exotic.InstanceCondition {
        return false
    }
    return true
}

/// True when `rec` is a same-realm plain promotable prototype shape safe for `PropKindAddInline` VC3 guards (`B2`):
/// rejects `InstanceGlobalObject`, all non-plain exotic/shared instance types, `ShapeFlagNoTransitions`, and
/// cross-realm shapes (`rec.realm_subspace != subspace`).
export IsPlainAddInlineProtoShape(rec: &trusted.ShapeRecord, subspace: u16): bool {
    return IsPlainRayIcShape(rec) &&
        (rec.flags & shape.ShapeFlagNoTransitions) == 0 &&
        rec.realm_subspace == subspace
}

IsValidRayWindowProxy(rec: &trusted.ShapeRecord): bool {
    return rec.IsValid() &&
        rec.instance_type == exotic.InstanceWindowProxy &&
        u32(rec.internal_words) == exotic.WindowProxyInternalWords &&
        rec.inline_cap == 0 &&
        (rec.flags & shape.ShapeFlagExoticGet) != 0 &&
        (rec.flags & shape.ShapeFlagDictionary) == 0
}

/// Validates that cage object index `obj` has an HV4-accessible header before reading `OffShapeId` (`B2`).
export HasValidRayHeader(bt: &trusted.BlockTable, obj: u32): bool {
    return obj != 0 && bt.CheckCellAccess(obj, cage.OffShapeId, 4, cage.ObjectHeaderBytes) == cage.Hv4Status.Ok
}

// Walks `hops` prototypes from receiver shape `recv_sid`, verifying each prototype's current `shape_id`
// matches `proto_shapes[h]`. Returns the holder's cage index, or `none` if any link changed.
WalkGuardedProtos(env: &Env, recv_sid: u32, hops: int, proto_shapes: &[ic.MaxRayProtoHops]u32): ?u32 {
    if hops <= 0 || hops > ic.MaxRayProtoHops {
        return none
    }
    cells := env.s.Cells()
    var cur_sid := recv_sid
    var holder: u32 = 0
    for h in 0..hops {
        srec := env.ss.GetShape(cur_sid)
        p := ResolveProtoIn(env, &srec) else {
            return none
        }
        if !word.IsObject(p) {
            return none
        }
        holder = word.RefIndex(p)
        if !HasValidRayHeader(cells.bt, holder) {
            return none
        }
        next_sid := cells.bt.CellLoadShapeId(cells.c, holder, cage.ObjectHeaderBytes)
        if next_sid != proto_shapes[h] {
            return none
        }
        cur_sid = next_sid
    }
    return some(holder)
}

// Verifies the entire prototype chain of `recv_sid` up to `null` matches `proto_shapes[0..chain_len]`,
// ensuring no prototype gained a setter or read-only property shadowing an `AddInline` store.
VerifyAbsentProtoChain(env: &Env, recv_sid: u32, chain_len: int, proto_shapes: &[ic.MaxRayProtoHops]u32): bool {
    if chain_len > ic.MaxRayProtoHops {
        return false
    }
    cells := env.s.Cells()
    var cur_sid := recv_sid
    for h in 0..chain_len {
        srec := env.ss.GetShape(cur_sid)
        p := ResolveProtoIn(env, &srec) else {
            return false
        }
        if !word.IsObject(p) {
            return false
        }
        p_idx := word.RefIndex(p)
        if !HasValidRayHeader(cells.bt, p_idx) {
            return false
        }
        next_sid := cells.bt.CellLoadShapeId(cells.c, p_idx, cage.ObjectHeaderBytes)
        if next_sid != proto_shapes[h] {
            return false
        }
        cur_sid = next_sid
    }
    tail_rec := env.ss.GetShape(cur_sid)
    tail_p := ResolveProtoIn(env, &tail_rec) else {
        return false
    }
    return word.IsNull(tail_p)
}

/// Zero-allocation fast-hit path for `GetNamed` / `GetNamedOpt` inside `$pnone` Ray.
/// Returns `some(val)` on IC hit (or nullish short-circuit for `GetNamedOpt`); returns `none` on miss.
export RayEnvOps.FastGetNamedHit(
    env: mut Env,
    fn_index: u32,
    pc: u32,
    obj_val: word.Value,
    optional: bool,
): ?word.Value {
    if optional && (obj_val == word.Undefined || obj_val == word.Null) {
        return some(word.Undefined)
    }
    sites := env.jobs.ray_ic.props.Items()
    if sites.Len() == 0 {
        return none
    }
    slot := InlineSlot(fn_index, pc, Trunc[u32](sites.Len() - 1))
    site := sites[slot]
    if site.fn_index != fn_index || site.pc != pc || site.realm_id != env.realm.Id() {
        return none
    }
    if word.IsString(obj_val) {
        if !site.megamorphic {
            for i in 0..Cast[int](site.count) {
                if site.entries[i].kind == ic.PropKindStringLength {
                    env.jobs.ray_ic.prop_hits = env.jobs.ray_ic.prop_hits +% 1
                    return some(word.BoxInt32(Trunc[i32](env.s.Cells().Units(word.RefIndex(obj_val)))))
                }
            }
        }
        return none
    }
    if !word.IsObject(obj_val) {
        return none
    }
    if site.megamorphic {
        return FastMegaGet(env.s.Cells(), mut env.jobs.ray_ic, env.realm.Id(), obj_val, site.key_atom)
    }
    if site.count == 0 {
        return none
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
        if e.kind == ic.PropKindOwnInline {
            if runtime.Unlikely(site.key_atom == env.names.prototype) {
                srec := env.ss.GetShape(sid)
                if IsLazyPrototype(cells, obj, &srec) {
                    return none
                }
            }
            val := cells.bt.CellLoadValue(cells.c, obj, u64(e.cell_size), u64(e.byte_off))
            env.jobs.ray_ic.prop_hits = env.jobs.ray_ic.prop_hits +% 1
            return some(val)
        }
        if e.kind == ic.PropKindOwnOverflow {
            if runtime.Unlikely(site.key_atom == env.names.prototype) {
                srec := env.ss.GetShape(sid)
                if IsLazyPrototype(cells, obj, &srec) {
                    return none
                }
            }
            ov := cells.bt.CellLoadRef32(cells.c, obj, cage.ObjectHeaderBytes, cage.OffOverflow)
            if ov == 0 {
                return none
            }
            ov_cap := cells.bt.CellLoadRef32(cells.c, ov, cell.OverflowHeaderBytes, cell.OffOverflowCap)
            if e.overflow_idx >= ov_cap {
                return none
            }
            val := cells.bt.CellLoadValue(cells.c, ov, cell.OverflowCellSize(ov_cap), cell.OverflowSlotOffset(e.overflow_idx))
            env.jobs.ray_ic.prop_hits = env.jobs.ray_ic.prop_hits +% 1
            return some(val)
        }
        if e.kind == ic.PropKindProtoInline || e.kind == ic.PropKindProtoOverflow {
            if e.proto_version != env.realm.ProtoVersion() {
                return none
            }
            holder := WalkGuardedProtos(&*env, sid, Cast[int](e.holder_hops), &e.proto_shapes) else {
                return none
            }
            if runtime.Unlikely(site.key_atom == env.names.prototype) {
                hrec := env.ss.GetShape(cells.bt.CellLoadShapeId(cells.c, holder, cage.ObjectHeaderBytes))
                if IsLazyPrototype(cells, holder, &hrec) {
                    return none
                }
            }
            var val := word.Undefined
            if e.kind == ic.PropKindProtoInline {
                val = cells.bt.CellLoadValue(cells.c, holder, u64(e.cell_size), u64(e.byte_off))
            } else {
                ov := cells.bt.CellLoadRef32(cells.c, holder, cage.ObjectHeaderBytes, cage.OffOverflow)
                if ov == 0 {
                    return none
                }
                ov_cap := cells.bt.CellLoadRef32(cells.c, ov, cell.OverflowHeaderBytes, cell.OffOverflowCap)
                if e.overflow_idx >= ov_cap {
                    return none
                }
                val = cells.bt.CellLoadValue(cells.c, ov, cell.OverflowCellSize(ov_cap), cell.OverflowSlotOffset(e.overflow_idx))
            }
            env.jobs.ray_ic.prop_hits = env.jobs.ray_ic.prop_hits +% 1
            return some(val)
        }
        if e.kind == ic.PropKindBrandSlot {
            return FastBrandSlotGetHit(env, obj, &e)
        }
        if e.kind == ic.PropKindSharedStruct {
            r := cells.c.LoadAlignedWordRelaxed(obj, u64(e.cell_size), u64(e.byte_off))
            if !r.ok {
                return none
            }
            if word.IsReference(r.val) {
                // acquire; pairs with the release in PublishPrimitiveRef (A9)
                atomic.Fence(atomic.Acquire)
            }
            env.jobs.ray_ic.prop_hits = env.jobs.ray_ic.prop_hits +% 1
            return some(r.val)
        }
        if e.kind == ic.PropKindWindowProxy {
            win_val := cells.bt.CellLoadValue(cells.c, obj, exotic.WindowProxyCellSize, exotic.OffWindowProxyTarget)
            if !word.IsObject(win_val) {
                return none
            }
            win_idx := word.RefIndex(win_val)
            if !HasValidRayHeader(cells.bt, win_idx) {
                return none
            }
            win_sid := cells.bt.CellLoadShapeId(cells.c, win_idx, cage.ObjectHeaderBytes)
            if win_sid != e.win_shape_id {
                return none
            }
            win_rec := env.ss.GetShape(win_sid)
            if !env.realm.CheckSubspaceAccess(win_rec.realm_subspace, obj_val, win_val) {
                return none
            }
            val := cells.bt.CellLoadValue(cells.c, win_idx, u64(e.win_cell_size), u64(e.win_byte_off))
            if runtime.Unlikely(val == word.Uninitialized) {
                return none
            }
            env.jobs.ray_ic.prop_hits = env.jobs.ray_ic.prop_hits +% 1
            return some(val)
        }
        if e.kind == ic.PropKindAbsent {
            if e.chain_len == 0 || VerifyAbsentProtoChain(&*env, sid, Cast[int](e.chain_len), &e.proto_shapes) {
                env.jobs.ray_ic.prop_hits = env.jobs.ray_ic.prop_hits +% 1
                return some(word.Undefined)
            }
            return none
        }
    }
    return none
}

// Attempts to build and attach a `GetNamed` / `GetNamedOpt` IC entry for `(obj_val, atom)` without collecting.
TryAttachRayGetNamed(
    cells: string.Cells,
    ss: &shape.ShapeSpace,
    r: mut realm.Realm,
    names: &Names,
    jobs: mut JobQueue,
    fn_index: u32,
    pc: u32,
    obj_val: word.Value,
    atom: u32,
) {
    if atom == NoAtom || atom == 0 {
        return
    }
    slot := jobs.ray_ic.PropSlot(fn_index, pc)
    if slot < 0 {
        return
    }
    if word.IsString(obj_val) {
        if atom == names.length {
            var ent := ic.EmptyPropIcEntry
            ent.kind = ic.PropKindStringLength
            jobs.ray_ic.AttachPropEntry(slot, fn_index, pc, atom, r.Id(), ent)
        }
        return
    }
    if !word.IsObject(obj_val) {
        return
    }
    obj := word.RefIndex(obj_val)
    if !HasValidRayHeader(cells.bt, obj) {
        return
    }
    sid := cells.bt.CellLoadShapeId(cells.c, obj, cage.ObjectHeaderBytes)
    rec := ss.GetShape(sid)
    k := match prop.AtomPropertyKey(cells, atom) {
        .Named(k) { k }
        .Index(i: _) { return }
    }
    rid := r.Id()

    // 1. SharedStruct immutable shape (`04 5.1 A12`).
    if rec.instance_type == exotic.InstanceSharedStruct {
        if (rec.flags & (shape.ShapeFlagDictionary | shape.ShapeFlagExoticGet | shape.ShapeFlagUnstable)) != 0 {
            return
        }
        found := ss.LookupOwn(sid, &rec, k.Index(), k.hash).found else {
            return
        }
        if (found.attrs & shape.AttrAccessor) != 0 {
            return
        }
        loc := shape.ResolveSlot(&rec, found.slot)
        if !loc.is_inline {
            return
        }
        var ent := ic.EmptyPropIcEntry
        ent.kind = ic.PropKindSharedStruct
        ent.shape_id = sid
        ent.cell_size = Trunc[u32](cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap)))
        ent.byte_off = Trunc[u32](loc.inline_byte_offset)
        jobs.ray_ic.AttachPropEntry(slot, fn_index, pc, atom, rid, ent)
        return
    }

    // 2. WindowProxy forwarding (`EX9`, `06 11.3`, `BW5`).
    if IsValidRayWindowProxy(&rec) {
        win_val := cells.bt.CellLoadValue(cells.c, obj, exotic.WindowProxyCellSize, exotic.OffWindowProxyTarget)
        if !word.IsObject(win_val) {
            return
        }
        win_idx := word.RefIndex(win_val)
        if !HasValidRayHeader(cells.bt, win_idx) {
            return
        }
        win_sid := cells.bt.CellLoadShapeId(cells.c, win_idx, cage.ObjectHeaderBytes)
        win_rec := ss.GetShape(win_sid)
        if !IsPlainRayIcShape(&win_rec) {
            return
        }
        if !r.CheckSubspaceAccess(win_rec.realm_subspace, obj_val, win_val) {
            return
        }
        if win_rec.instance_type == shape.InstanceArray && atom == names.length {
            return
        }
        found := ss.LookupOwn(win_sid, &win_rec, k.Index(), k.hash).found else {
            return
        }
        if (found.attrs & shape.AttrAccessor) != 0 {
            return
        }
        loc := shape.ResolveSlot(&win_rec, found.slot)
        if !loc.is_inline {
            return
        }
        var ent := ic.EmptyPropIcEntry
        ent.kind = ic.PropKindWindowProxy
        ent.shape_id = sid
        ent.win_shape_id = win_sid
        ent.win_cell_size = Trunc[u32](cell.ObjectCellSize(u32(win_rec.internal_words), u32(win_rec.inline_cap)))
        ent.win_byte_off = Trunc[u32](loc.inline_byte_offset)
        ent.writable = (found.attrs & shape.AttrWritable) != 0
        jobs.ray_ic.AttachPropEntry(slot, fn_index, pc, atom, rid, ent)
        return
    }

    // 3. Plain own data property (inline or overflow), including exotic Array `.length` (`elements.OffArrayLength`).
    if !IsPlainRayIcShape(&rec) {
        return
    }
    if rec.instance_type == shape.InstanceArray && atom == names.length {
        if rec.internal_words >= 1 {
            var ent := ic.EmptyPropIcEntry
            ent.kind = ic.PropKindOwnInline
            ent.shape_id = sid
            ent.cell_size = Trunc[u32](cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap)))
            ent.byte_off = Trunc[u32](elements.OffArrayLength)
            // Keep `writable = false` so `FastSetNamedHit` / `FastMegaSet` never bypass `ArraySetLength`.
            ent.writable = false
            AttachRayPropEntry(ss, mut jobs.ray_ic, slot, fn_index, pc, atom, rid, ent)
            jobs.ray_ic.StoreMegaProp(ic.MegaPropEntry(
                shape_id: sid, key_atom: atom, realm_id: rid, kind: ent.kind,
                writable: false, cell_size: ent.cell_size, byte_off: ent.byte_off, overflow_idx: 0,
            ))
        }
        return
    }
    if found := ss.LookupOwn(sid, &rec, k.Index(), k.hash).found {
        if (found.attrs & shape.AttrAccessor) != 0 {
            return
        }
        loc := shape.ResolveSlot(&rec, found.slot)
        var ent := ic.EmptyPropIcEntry
        ent.shape_id = sid
        ent.cell_size = Trunc[u32](cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap)))
        ent.writable = (found.attrs & shape.AttrWritable) != 0
        if loc.is_inline {
            ent.kind = ic.PropKindOwnInline
            ent.byte_off = Trunc[u32](loc.inline_byte_offset)
        } else {
            ent.kind = ic.PropKindOwnOverflow
            ent.overflow_idx = loc.overflow_slot_index
        }
        AttachRayPropEntry(ss, mut jobs.ray_ic, slot, fn_index, pc, atom, rid, ent)
        if atom != names.prototype && rec.instance_type != cell.InstanceGlobalObject {
            jobs.ray_ic.StoreMegaProp(ic.MegaPropEntry(
                shape_id: sid, key_atom: atom, realm_id: rid, kind: ent.kind,
                writable: ent.writable, cell_size: ent.cell_size, byte_off: ent.byte_off, overflow_idx: ent.overflow_idx,
            ))
        }
        return
    }

    // 4. Prototype-chain data property (`1..MaxRayProtoHops`) or absent-property negative IC (`PropKindAbsent`).
    if rec.instance_type == cell.InstanceGlobalObject || (rec.instance_type == shape.InstanceFunction && atom == names.prototype) {
        return
    }
    var proto_shapes: [ic.MaxRayProtoHops]u32 = [0; ic.MaxRayProtoHops]
    var cur_rec := rec
    var hop: int = 0
    for hop <= ic.MaxRayProtoHops {
        p := ResolveProtoParts(&*r, &*jobs, &cur_rec) else {
            return
        }
        if word.IsNull(p) {
            var ent := ic.EmptyPropIcEntry
            ent.kind = ic.PropKindAbsent
            ent.shape_id = sid
            ent.chain_len = Trunc[u8](hop)
            ent.proto_version = r.ProtoVersion()
            ent.proto_shapes = proto_shapes
            if hop == 1 && rec.realm_subspace == r.Subspace() && cur_rec.prototype == realm.ProtoNull {
                if intr := realm.DecodeIntrinsicProto(rec.prototype) {
                    ent.proto_intrinsic = Trunc[u16](realm.IntrinsicIndex(intr)) +% 1
                }
            }
            AttachRayPropEntry(ss, mut jobs.ray_ic, slot, fn_index, pc, atom, rid, ent)
            return
        }
        if !word.IsObject(p) || hop >= ic.MaxRayProtoHops {
            return
        }
        p_idx := word.RefIndex(p)
        if !HasValidRayHeader(cells.bt, p_idx) {
            return
        }
        p_sid := cells.bt.CellLoadShapeId(cells.c, p_idx, cage.ObjectHeaderBytes)
        p_rec := ss.GetShape(p_sid)
        if !IsPlainRayIcShape(&p_rec) || p_rec.instance_type == cell.InstanceGlobalObject {
            return
        }
        proto_shapes[hop] = p_sid
        hop = hop + 1
        if p_rec.instance_type == shape.InstanceArray && atom == names.length {
            return
        }
        if found := ss.LookupOwn(p_sid, &p_rec, k.Index(), k.hash).found {
            if (found.attrs & shape.AttrAccessor) != 0 {
                TryAttachBrandSlotProto(
                    cells, ss, r, jobs, slot, fn_index, pc, atom, rid,
                    sid, &rec, p_idx, &p_rec, found.slot, hop, proto_shapes, false,
                )
                return
            }
            if chain_cell := r.EnsureProtoChainCell() {
                r.StoreProtoCache(sid, k.Index(), chain_cell, Trunc[u16](hop), Trunc[u16](found.slot), true)
            }
            loc := shape.ResolveSlot(&p_rec, found.slot)
            var ent := ic.EmptyPropIcEntry
            ent.shape_id = sid
            ent.holder_hops = Trunc[u8](hop)
            ent.cell_size = Trunc[u32](cell.ObjectCellSize(u32(p_rec.internal_words), u32(p_rec.inline_cap)))
            ent.proto_version = r.ProtoVersion()
            ent.proto_shapes = proto_shapes
            if loc.is_inline {
                ent.kind = ic.PropKindProtoInline
                ent.byte_off = Trunc[u32](loc.inline_byte_offset)
            } else {
                ent.kind = ic.PropKindProtoOverflow
                ent.overflow_idx = loc.overflow_slot_index
            }
            AttachRayPropEntry(ss, mut jobs.ray_ic, slot, fn_index, pc, atom, rid, ent)
            return
        }
        cur_rec = p_rec
    }
}

/// Rooted slow-path miss for `GetNamed` / `GetNamedOpt`: caller MUST have flushed `regs` to `env.vs` at `fp`.
export RayEnvOps.MissGetNamed(
    env: mut Env,
    fp: u64,
    fn_index: u32,
    pc: u32,
    consts: []u8,
    k_idx: u32,
    o_reg: u32,
    optional: bool,
): word.Value {
    atom := ConstField(consts, k_idx, lumen.ConstTag.Atom)
    return RayEnvOps.MissGetNamedAtom(env, fp, fn_index, pc, atom, o_reg, optional)
}

/// Records an observed property count against the most recent unsettled `NewObject` `SlackTracker` site.
ObserveSlackProps(jobs: mut JobQueue, prop_count: u16) {
    if !jobs.ray_ic.has_last_alloc {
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

/// Zero-allocation fast-hit path for `SetNamed` inside `$pnone` Ray.
/// Returns `true` on IC hit; `false` on miss. Never caches `SharedStruct`/`SharedArray` (`A13`).
export RayEnvOps.FastSetNamedHit(
    env: mut Env,
    fn_index: u32,
    pc: u32,
    obj_val: word.Value,
    val: word.Value,
): bool {
    if !word.IsObject(obj_val) {
        return false
    }
    sites := env.jobs.ray_ic.props.Items()
    if sites.Len() == 0 {
        return false
    }
    slot := InlineSlot(fn_index, pc, Trunc[u32](sites.Len() - 1))
    site := sites[slot]
    if site.fn_index != fn_index || site.pc != pc || site.realm_id != env.realm.Id() {
        return false
    }
    if site.megamorphic {
        return FastMegaSet(env.s.c, mut *env.s.bt, mut *env.s.bctx, mut *env.s.agent_cx, mut env.jobs.ray_ic, env.realm.Id(), obj_val, site.key_atom, val)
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
            ov := cells.bt.CellLoadRef32(cells.c, obj, cage.ObjectHeaderBytes, cage.OffOverflow)
            if ov == 0 {
                return false
            }
            ov_cap := cells.bt.CellLoadRef32(cells.c, ov, cell.OverflowHeaderBytes, cell.OffOverflowCap)
            if e.overflow_idx >= ov_cap {
                return false
            }
            if !barrier.WriteBarrierValue(env.s.c, mut *env.s.bt, mut *env.s.bctx, mut *env.s.agent_cx, ov, cell.OverflowCellSize(ov_cap), cell.OverflowSlotOffset(e.overflow_idx), val) {
                return false
            }
            env.jobs.ray_ic.prop_hits = env.jobs.ray_ic.prop_hits +% 1
            return true
        }
        if e.kind == ic.PropKindAddInline && e.writable {
            if e.proto_version != env.realm.ProtoVersion() {
                return false
            }
            if shape.ShapeStress(env.s.agent_cx.stress) {
                return false
            }
            if !VerifyAbsentProtoChain(&*env, sid, Cast[int](e.chain_len), &e.proto_shapes) {
                return false
            }
            // Write slot BEFORE publishing target shape id (O2 release store).
            if !barrier.WriteBarrierValue(env.s.c, mut *env.s.bt, mut *env.s.bctx, mut *env.s.agent_cx, obj, u64(e.cell_size), u64(e.byte_off), val) ||
                !env.s.bt.CellStoreShapeId(env.s.c, obj, cage.ObjectHeaderBytes, e.target_shape_id) {
                return false
            }
            trec := env.ss.GetShape(e.target_shape_id)
            ObserveSlackProps(mut *env.jobs, trec.prop_count)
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
TryAttachRaySetNamed(env: mut Env, fn_index: u32, pc: u32, obj_val: word.Value, atom: u32, before_sid: u32) {
    if !word.IsObject(obj_val) || atom == NoAtom || atom == 0 {
        return
    }
    slot := env.jobs.ray_ic.PropSlot(fn_index, pc)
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
    ObserveSlackProps(mut *env.jobs, after_rec.prop_count)

    // Case A: Adding a new inline data property (`before_sid -> after_sid` along `EdgeAddData`).
    if before_sid != 0 &&
        before_sid != after_sid &&
        after_rec.parent == before_sid &&
        after_rec.transition_kind == shape.EdgeAddData &&
        after_rec.transition_key == u64(atom) &&
        (after_rec.flags & shape.ShapeFlagIsPrototype) == 0 {
        before_rec := env.ss.GetShape(before_sid)
        subspace := env.realm.Subspace()
        if IsPlainAddInlineProtoShape(&before_rec, subspace) && (before_rec.flags & shape.ShapeFlagExtensible) != 0 && (before_rec.flags & shape.ShapeFlagIsPrototype) == 0 {
            prop_slot := u32(before_rec.prop_count)
            loc := shape.ResolveSlot(&before_rec, prop_slot)
            if loc.is_inline {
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
                    ent.kind = ic.PropKindAddInline
                    ent.shape_id = before_sid
                    ent.target_shape_id = after_sid
                    ent.cell_size = Trunc[u32](cell.ObjectCellSize(u32(before_rec.internal_words), u32(before_rec.inline_cap)))
                    ent.byte_off = Trunc[u32](loc.inline_byte_offset)
                    ent.chain_len = Trunc[u8](chain_len)
                    ent.writable = true
                    ent.proto_version = env.realm.ProtoVersion()
                    ent.proto_shapes = proto_shapes
                    AttachRayPropEntry(env.ss, mut env.jobs.ray_ic, slot, fn_index, pc, atom, rid, ent)
                    return
                }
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
    res := GenericSetNamed(env, obj_val, atom, env.vs.ReadReg(fp, v_reg), strict)
    if word.IsSentinel(res) {
        return res
    }
    ok_bool := res == word.True
    TryAttachRaySetNamed(env, fn_index, pc, env.vs.ReadReg(fp, o_reg), atom, before_sid)
    return word.BoxBool(ok_bool)
}

/// Rooted slow-path miss for `SetNamed`: caller MUST have flushed `regs` to `env.vs` at `fp`.
export RayEnvOps.MissSetNamed(env: mut Env, fp: u64, fn_index: u32, pc: u32, consts: []u8, k_idx: u32, strict: bool, o_reg: u32, v_reg: u32): word.Value {
    atom := ConstField(consts, k_idx, lumen.ConstTag.Atom)
    return RayEnvOps.MissSetNamedAtom(env, fp, fn_index, pc, atom, strict, o_reg, v_reg)
}

/// Rooted slow-path miss for `GetNamed` / `GetNamedOpt` with pre-decoded `atom`.
export RayEnvOps.MissGetNamedAtom(env: mut Env, fp: u64, fn_index: u32, pc: u32, atom: u32, o_reg: u32, optional: bool): word.Value {
    runtime.Cold()
    env.jobs.ray_ic.prop_misses = env.jobs.ray_ic.prop_misses +% 1
    obj_val := env.vs.ReadReg(fp, o_reg)
    if optional && (obj_val == word.Undefined || obj_val == word.Null) {
        return word.Undefined
    }
    res := GenericGetNamed(env, obj_val, atom)
    if !word.IsSentinel(res) {
        TryAttachRayGetNamed(env.s.Cells(), env.ss, mut *env.realm, &env.names, mut *env.jobs, fn_index, pc, env.vs.ReadReg(fp, o_reg), atom)
    }
    return res
}

/// Zero-allocation fast-hit path for `DefineNamed` (`CreateDataProperty`, ignores prototype setters, `O12B`).
export RayEnvOps.FastDefineNamedHit(env: mut Env, fn_index: u32, pc: u32, obj_val: word.Value, val: word.Value): bool {
    if !word.IsObject(obj_val) || shape.ShapeStress(env.s.agent_cx.stress) {
        return false
    }
    sites := env.jobs.ray_ic.props.Items()
    if sites.Len() == 0 {
        return false
    }
    site := sites[InlineSlot(fn_index, pc, Trunc[u32](sites.Len() - 1))]
    if site.count == 0 || site.megamorphic || site.fn_index != fn_index || site.pc != pc || site.realm_id != env.realm.Id() {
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
        ObserveSlackProps(mut *env.jobs, env.ss.GetShape(e.target_shape_id).prop_count)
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
                ObserveSlackProps(mut *env.jobs, after_rec.prop_count)
                if before_sid != 0 && before_sid != after_sid &&
                    after_rec.parent == before_sid && after_rec.transition_kind == shape.EdgeAddData &&
                    after_rec.transition_key == u64(atom) && after_rec.transition_attrs == shape.AttrDefaultData &&
                    (after_rec.flags & shape.ShapeFlagIsPrototype) == 0 {
                    before_rec := env.ss.GetShape(before_sid)
                    if before_rec.instance_type == shape.InstanceOrdinary && IsPlainRayIcShape(&before_rec) &&
                        (before_rec.flags & shape.ShapeFlagExtensible) != 0 && (before_rec.flags & shape.ShapeFlagIsPrototype) == 0 {
                        loc := shape.ResolveSlot(&before_rec, u32(before_rec.prop_count))
                        slot := env.jobs.ray_ic.PropSlot(fn_index, pc)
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
