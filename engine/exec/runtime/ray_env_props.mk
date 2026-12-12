// Why: Named reads must preserve prototype, proxy, and realm semantics.
// What: Shared property guards and Ray GetNamed inline-cache operations.
// How: Handle supported kinds without collecting and fall back to
// GenericGetNamed before attaching a new shape to the site.

import ic
import oct_front.lumen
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
    slot := ic.LookupPropSlot(sites, fn_index, pc, env.realm.Id(), 0)
    if slot < 0 { return false }
    site := &sites[slot]
    if site.megamorphic {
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
    return IsPlainRayIcType(rec.instance_type, rec.flags)
}

IsPlainRayIcType(t: u16, flags: u16): bool {
    if t == 0 || (flags & (shape.ShapeFlagDictionary | shape.ShapeFlagExoticGet | shape.ShapeFlagUnstable)) != 0 {
        return false
    }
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

// Object and null prototypes live directly in the shape. An intrinsic
// still needs the owning subspace, including a secondary realm's mapping.
GuardedPrototype(env: &Env, sid: u32): ?word.Value {
    proto := env.ss.Table().Ref(sid).PrototypeWord()
    if realm.IsObjectProto(proto) { return some(proto) }
    if proto == realm.ProtoNull { return some(word.Null) }
    rec := env.ss.GetShape(sid)
    return some(ResolveProtoIn(env, &rec) else { return none })
}

// A validated holder stays usable until the first safepoint. These reads
// do not allocate, run script or retain an address in feedback.
struct GuardedHolder {
    idx: u32
    reader: trusted.CellReader
}

WalkGuardedProtos(env: &Env, recv_sid: u32, hops: int, proto_shapes: &[ic.MaxRayProtoHops]u32): ?GuardedHolder {
    if hops <= 0 || hops > ic.MaxRayProtoHops { return none }
    cells := env.s.Cells()
    var cur_sid := recv_sid
    var holder := GuardedHolder(idx: 0, reader: trusted.NoCellReader)
    for h in 0..hops {
        p := GuardedPrototype(env, cur_sid) else { return none }
        if !word.IsObject(p) { return none }
        idx := word.RefIndex(p)
        reader := cells.bt.ReadCell(cells.c, idx, cage.ObjectHeaderBytes) else { return none }
        cur_sid = reader.U32(cage.OffShapeId)
        if cur_sid != proto_shapes[h] { return none }
        holder = GuardedHolder(idx: idx, reader: reader)
    }
    return some(holder)
}

// A shape fixes the prototype link. When the last link is a same-realm
// intrinsic ending at null, guard its current shape and, for a two-hop
// chain, the shape of the direct prototype that names it.
VerifyAbsentProtoChain(env: &Env, sid: u32, e: &ic.PropIcEntry): bool {
    n := Cast[int](e.chain_len)
    if n == 0 { return env.ss.Table().Ref(sid).PrototypeWord() == realm.ProtoNull }
    if (n == 1 || n == 2) && e.proto_intrinsic != 0 {
        cells := env.s.Cells()
        if n == 2 {
            direct := env.ss.Table().Ref(sid).PrototypeWord()
            if !realm.IsObjectProto(direct) { return false }
            first := cells.bt.ReadCell(cells.c, word.RefIndex(direct), cage.ObjectHeaderBytes) else { return false }
            if first.U32(cage.OffShapeId) != e.proto_shapes[0] { return false }
        }
        id := realm.IntrinsicFromIndex(u32(e.proto_intrinsic) -% 1) else { return false }
        p := env.realm.GetIntrinsic(id)
        if !word.IsObject(p) { return false }
        holder := cells.bt.ReadCell(cells.c, word.RefIndex(p), cage.ObjectHeaderBytes) else { return false }
        return holder.U32(cage.OffShapeId) == e.proto_shapes[n - 1]
    }
    return ChainEndsAtNull(env, sid, n, &e.proto_shapes)
}

ChainEndsAtNull(env: &Env, sid: u32, n: int, protos: &[ic.MaxRayProtoHops]u32): bool {
    _ = WalkGuardedProtos(env, sid, n, protos) else { return false }
    p := GuardedPrototype(env, protos[n - 1]) else { return false }
    return word.IsNull(p)
}

ReadGuardedSlot(cells: string.Cells, obj: &trusted.CellReader, e: &ic.PropIcEntry): ?word.Value {
    if e.kind == ic.PropKindOwnInline || e.kind == ic.PropKindProtoInline {
        full := obj.Resize(u64(e.cell_size)) else { return none }
        return some(full.Value(u64(e.byte_off)))
    }
    return ReadGuardedOverflow(cells, obj, e.overflow_idx)
}

// An array or regexp normally names its realm's intrinsic directly.
// Re-read the holder and shape on each lookup. A changed data value
// need not change shape, so never cache a method or its cage index.
GuardDataHolder(env: &Env, sid: u32, e: &ic.PropIcEntry): ?GuardedHolder {
    if e.holder_hops != 1 || e.proto_intrinsic == 0 {
        return WalkGuardedProtos(env, sid, Cast[int](e.holder_hops), &e.proto_shapes)
    }
    id := realm.IntrinsicFromIndex(u32(e.proto_intrinsic) -% 1) else { return none }
    proto := env.realm.GetIntrinsic(id)
    if !word.IsObject(proto) { return none }
    idx := word.RefIndex(proto)
    reader := env.s.bt.ReadCell(env.s.c, idx, cage.ObjectHeaderBytes) else { return none }
    if reader.U32(cage.OffShapeId) != e.proto_shapes[0] { return none }
    return some(GuardedHolder(idx: idx, reader: reader))
}

ReadGuardedOverflow(cells: string.Cells, obj: &trusted.CellReader, index: u32): ?word.Value {
    ov := obj.U32(cage.OffOverflow)
    if ov == 0 { return none }
    hdr := cells.bt.ReadCell(cells.c, ov, cell.OverflowHeaderBytes) else { return none }
    cap := hdr.U32(cell.OffOverflowCap)
    if index >= cap { return none }
    store := hdr.Resize(cell.OverflowCellSize(cap)) else { return none }
    return some(store.Value(cell.OverflowSlotOffset(index)))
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
    return RayGetPropertyHit(env, fn_index, pc, obj_val, 0)
}

// Named operations have a fixed atom at this PC. A computed property must
// match the current atom as well, even if two keys share a table slot.
RayGetPropertyHit(env: mut Env, fn_index: u32, pc: u32, obj_val: word.Value, dynamic_key: u32): ?word.Value {
    sites := env.jobs.ray_ic.props.Items()
    slot := ic.LookupPropSlot(sites, fn_index, pc, env.realm.Id(), dynamic_key)
    if slot < 0 { return none }
    site := &sites[slot]
    // A monomorphic data property needs one checked cell and one
    // shape comparison. Keep getters and lazy prototypes on the
    // shared path, including when a cached shape no longer matches.
    if site.count == 1 && !site.megamorphic && word.IsObject(obj_val) &&
        site.entries[0].kind == ic.PropKindOwnInline && site.key_atom != env.names.prototype {
        e := &site.entries[0]
        reader := env.s.bt.ReadCell(env.s.c, word.RefIndex(obj_val), u64(e.cell_size)) else { return none }
        if reader.U32(cage.OffShapeId) != e.shape_id { return none }
        result := reader.Value(u64(e.byte_off))
        env.jobs.ray_ic.prop_hits = env.jobs.ray_ic.prop_hits +% 1
        return some(result)
    }
    return ReadPropSite(env, obj_val, slot)
}

ReadPropSite(env: mut Env, obj_val: word.Value, slot: int): ?word.Value {
    site := &env.jobs.ray_ic.props.Items()[slot]
    if word.IsString(obj_val) {
        if !site.megamorphic {
            for i in 0..Cast[int](site.count) {
                if site.entries[i].kind == ic.PropKindStringLength {
                    env.jobs.ray_ic.prop_hits = env.jobs.ray_ic.prop_hits +% 1
                    return some(word.BoxInt32(Trunc[i32](env.s.Cells().Units(word.RefIndex(obj_val)))))
                }
                e := &site.entries[i]
                if e.kind == ic.PropKindStringProto {
                    proto := env.realm.GetIntrinsic(realm.IntrinsicId.StringProto)
                    if !word.IsObject(proto) { return none }
                    holder := word.RefIndex(proto)
                    cells := env.s.Cells()
                    read := cells.bt.ReadCell(cells.c, holder, cage.ObjectHeaderBytes) else { return none }
                    if read.U32(cage.OffShapeId) != e.proto_shapes[0] { return none }
                    full := read.Resize(u64(e.cell_size)) else { return none }
                    val := full.Value(u64(e.byte_off))
                    env.jobs.ray_ic.prop_hits = env.jobs.ray_ic.prop_hits +% 1
                    return some(val)
                }
            }
        }
        return none
    }
    if !word.IsObject(obj_val) {
        return none
    }
    if site.megamorphic {
        atom := site.key_atom
        return FastMegaGet(env.s.Cells(), mut env.jobs.ray_ic, env.realm.Id(), obj_val, atom)
    }
    if site.count == 0 || (site.count == 1 && GetterArm(site.entries[0].kind)) {
        // Calling a getter requires a rooted frame.
        return none
    }
    obj := word.RefIndex(obj_val)
    cells := env.s.Cells()
    receiver := cells.bt.ReadCell(cells.c, obj, cage.ObjectHeaderBytes) else { return none }
    sid := receiver.U32(cage.OffShapeId)
    n := Cast[int](site.count)
    for i in 0..n {
        e := &site.entries[i]
        if e.shape_id != sid {
            continue
        }
        if e.kind == ic.PropKindOwnInline || e.kind == ic.PropKindOwnOverflow {
            if runtime.Unlikely(site.key_atom == env.names.prototype) {
                srec := env.ss.GetShape(sid)
                if IsLazyPrototype(cells, obj, &srec) { return none }
            }
            val := ReadGuardedSlot(cells, &receiver, e) else { return none }
            env.jobs.ray_ic.prop_hits = env.jobs.ray_ic.prop_hits +% 1
            return some(val)
        }
        if e.kind == ic.PropKindProtoInline || e.kind == ic.PropKindProtoOverflow {
            if e.proto_version != env.realm.ProtoVersion() { return none }
            holder := GuardDataHolder(&*env, sid, e) else { return none }
            if runtime.Unlikely(site.key_atom == env.names.prototype) {
                hrec := env.ss.GetShape(holder.reader.U32(cage.OffShapeId))
                if IsLazyPrototype(cells, holder.idx, &hrec) { return none }
            }
            val := ReadGuardedSlot(cells, &holder.reader, e) else { return none }
            env.jobs.ray_ic.prop_hits = env.jobs.ray_ic.prop_hits +% 1
            return some(val)
        }
        if e.kind == ic.PropKindBrandSlot {
            ent := *e
            return FastBrandSlotGetHit(env, obj, &ent)
        }
        if e.kind == ic.PropKindCollectionSize {
            result := FastCollectionSize(&*env, &receiver, e) else { return none }
            env.jobs.ray_ic.prop_hits = env.jobs.ray_ic.prop_hits +% 1
            return some(result)
        }
        if e.kind == ic.PropKindViewGetter {
            result := FastViewGetter(&*env, obj, site.key_atom, e) else { return none }
            env.jobs.ray_ic.prop_hits = env.jobs.ray_ic.prop_hits +% 1
            return some(result)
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
            if e.chain_len == 0 || VerifyAbsentProtoChain(&*env, sid, e) {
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
    computed: bool,
) {
    if atom == NoAtom || atom == 0 {
        return
    }
    slot := jobs.ray_ic.ReservePropSlot(fn_index, pc, r.Id(), if computed { atom } else { 0 })
    if slot < 0 {
        return
    }
    if word.IsString(obj_val) {
        if atom == names.length {
            var ent := ic.EmptyPropIcEntry
            ent.kind = ic.PropKindStringLength
            jobs.ray_ic.AttachPropEntry(slot, fn_index, pc, atom, r.Id(), ent)
            return
        }
        // A primitive's only own keys are length and string indices. Record
        // non-index data properties, leaving getters and inherited keys alone.
        key := match prop.AtomPropertyKey(cells, atom) {
            .Named(k) { k }
            .Index(i: _) { return }
        }
        proto := r.GetIntrinsic(realm.IntrinsicId.StringProto)
        if !word.IsObject(proto) { return }
        holder := word.RefIndex(proto)
        if !HasValidRayHeader(cells.bt, holder) { return }
        sid := cells.bt.CellLoadShapeId(cells.c, holder, cage.ObjectHeaderBytes)
        rec := ss.GetShape(sid)
        if !rec.IsValid() || rec.instance_type != cell.InstanceStringWrapper ||
            (rec.flags & (shape.ShapeFlagDictionary | shape.ShapeFlagUnstable)) != 0 {
            return
        }
        found := ss.LookupOwn(sid, &rec, key.Index(), key.hash).found else { return }
        if (found.attrs & shape.AttrAccessor) != 0 { return }
        loc := shape.ResolveSlot(&rec, found.slot)
        if !loc.is_inline { return }
        var ent := ic.EmptyPropIcEntry
        ent.kind = ic.PropKindStringProto
        ent.proto_shapes[0] = sid
        ent.proto_intrinsic = Trunc[u16](realm.IntrinsicIndex(realm.IntrinsicId.StringProto)) +% 1
        ent.cell_size = Trunc[u32](cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap)))
        ent.byte_off = Trunc[u32](loc.inline_byte_offset)
        jobs.ray_ic.AttachPropEntry(slot, fn_index, pc, atom, r.Id(), ent)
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
    is_view := cell.IsTypedArrayType(rec.instance_type)
    if is_view {
        if !rec.IsValid() || rec.realm_subspace != r.Subspace() ||
            (rec.flags & (shape.ShapeFlagDictionary | shape.ShapeFlagUnstable)) != 0 ||
            ViewGetterId(&*jobs, names, atom).IsNone() {
            return
        }
    } else if !IsPlainRayIcShape(&rec) {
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
        if is_view { return }
        if (found.attrs & shape.AttrAccessor) != 0 {
            if rec.instance_type == shape.InstanceOrdinary && rec.realm_subspace == r.Subspace() {
                ent := GetterEntry(sid, &rec, found.slot)
                AttachRayPropEntry(ss, mut jobs.ray_ic, slot, fn_index, pc, atom, rid, ent)
            }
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
            if is_view { return }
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
        if is_view && p_rec.realm_subspace != r.Subspace() { return }
        proto_shapes[hop] = p_sid
        hop = hop + 1
        if p_rec.instance_type == shape.InstanceArray && atom == names.length {
            return
        }
        if found := ss.LookupOwn(p_sid, &p_rec, k.Index(), k.hash).found {
            is_size := hop == 1 && (found.attrs & shape.AttrAccessor) != 0 &&
                (rec.instance_type == cell.InstanceMap || rec.instance_type == cell.InstanceSet) &&
                rec.realm_subspace == r.Subspace() && p_rec.realm_subspace == r.Subspace()
            if is_view || is_size {
                want := if is_view {
                    ViewGetterId(&*jobs, names, atom)
                } else { SizeGetterId(&*jobs, rec.instance_type) }
                expected := want else { return }
                if (found.attrs & shape.AttrAccessor) == 0 ||
                    !MatchesIntrinsicGetter(cells, ss, p_idx, &p_rec, found.slot, expected) {
                    return
                }
                var ent := ic.EmptyPropIcEntry
                ent.kind = if is_view { ic.PropKindViewGetter } else { ic.PropKindCollectionSize }
                if is_view && atom == names.length {
                    // Helios guards this shape before reading the buffer flags.
                    buf := cells.bt.CellLoadValue(cells.c, obj, TypedArrayCellBytes, OffTaBuffer)
                    if word.IsObject(buf) && HasValidRayHeader(cells.bt, word.RefIndex(buf)) {
                        ent.target_shape_id = cells.bt.CellLoadShapeId(cells.c, word.RefIndex(buf), cage.ObjectHeaderBytes)
                    }
                }
                ent.shape_id = sid
                ent.overflow_idx = found.slot
                ent.holder_hops = Trunc[u8](hop)
                ent.proto_version = r.ProtoVersion()
                ent.proto_shapes = proto_shapes
                jobs.ray_ic.AttachPropEntry(slot, fn_index, pc, atom, rid, ent)
                return
            }
            if (found.attrs & shape.AttrAccessor) != 0 {
                if rec.instance_type == shape.InstanceOrdinary && p_rec.instance_type == shape.InstanceOrdinary &&
                    rec.realm_subspace == r.Subspace() && p_rec.realm_subspace == r.Subspace() {
                    var ent := GetterEntry(sid, &p_rec, found.slot)
                    ent.holder_hops = Trunc[u8](hop)
                    ent.proto_version = r.ProtoVersion()
                    ent.proto_shapes = proto_shapes
                    AttachRayPropEntry(ss, mut jobs.ray_ic, slot, fn_index, pc, atom, rid, ent)
                    return
                }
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
            if hop == 1 && rec.realm_subspace == r.Subspace() && p_rec.realm_subspace == r.Subspace() {
                if id := realm.DecodeIntrinsicProto(rec.prototype) {
                    ent.proto_intrinsic = Trunc[u16](realm.IntrinsicIndex(id)) +% 1
                }
            }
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

/// Rooted slow-path miss for `GetNamed` / `GetNamedOpt` with pre-decoded `atom`.
export RayEnvOps.MissGetNamedAtom(env: mut Env, fp: u64, fn_index: u32, pc: u32, atom: u32, o_reg: u32, optional: bool): word.Value {
    runtime.Cold()
    obj_val := env.vs.ReadReg(fp, o_reg)
    if optional && (obj_val == word.Undefined || obj_val == word.Null) {
        return word.Undefined
    }
    if value := TryCallGetter(env, fn_index, pc, obj_val, atom, false) { return value }
    env.jobs.ray_ic.prop_misses = env.jobs.ray_ic.prop_misses +% 1
    res := GenericGetNamed(env, env.vs.ReadReg(fp, o_reg), atom)
    if !word.IsSentinel(res) {
        TryAttachRayGetNamed(env.s.Cells(), env.ss, mut *env.realm, &env.names, mut *env.jobs, fn_index, pc, env.vs.ReadReg(fp, o_reg), atom, false)
    }
    return res
}
