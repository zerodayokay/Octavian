// Why: sharing values across agents requires an all-or-nothing pre-pass that validates graphs, flattens strings, and plans frozen cluster shapes before publishing.
// What: ShareStats, ShareAllocFault, PublicRef, FreezePlan, H7PrePass, Pass1CheckAndPrepare, and rope/DFS helper structures.
// How: walks the subgraph with an explicit worklist and zero heap mutations on failure, throwing a TypeError with the failing property path if any node is unshareable.

import oct_heap.barrier
import oct_heap.cage
import oct_heap.halo
import oct_heap.word
import oct_object.cell
import oct_object.elements
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_object.symbol
import oct_object.tuning
import runtime

/// Result telemetry returned by `ShareValueWithStats`.
export struct ShareStats {
    export visited_cells: u64
    export step3: halo.PublishOutcome
    export committed_cells: u32
}

/// Deterministic allocation-failure injector for `A6` Mode 2 testing (`ShareValueWithAllocFault`):
/// when `enabled` is true and `countdown == 0`, the next allocation step fails with a catchable error and increments `triggered`.
export struct ShareAllocFault {
    export enabled: bool
    export countdown: i64
    export checks: u64
    export triggered: u64
}

CheckAllocFault(fault: mut ShareAllocFault): bool {
    if !fault.enabled {
        return true
    }
    fault.checks = fault.checks +% 1
    if fault.countdown == 0 {
        fault.triggered = fault.triggered +% 1
        fault.countdown = -1
        return false
    }
    if fault.countdown > 0 {
        fault.countdown = fault.countdown -% 1
    }
    return true
}

/// Reference to a cluster-public heap cell (`GcPublic`), constructible ONLY by the publish path.
/// Private fields prevent direct construction outside `oct_exec.agents`, and only `PublishToPublicRef` constructs it
/// after Pass 1 + Pass 2 confirm `GcPublic`.
export struct PublicRef {
    tag: u16
    idx: u32
}

/// Returns the 32-bit cage cell index of this published reference.
export PublicRef.Index(&self): u32 {
    return self.idx
}

/// Returns the NaN-box 16-bit tag (`TagObject..TagBigInt`) of this published reference.
export PublicRef.Tag(&self): u16 {
    return self.tag
}

/// True iff this published reference names a public `String` cell.
export PublicRef.IsString(&self): bool {
    return self.tag == word.TagString
}

/// True iff this published reference names a public `Symbol` cell.
export PublicRef.IsSymbol(&self): bool {
    return self.tag == word.TagSymbol
}

/// True iff this published reference names a public `BigInt` cell.
export PublicRef.IsBigInt(&self): bool {
    return self.tag == word.TagBigInt
}

/// True iff this published reference names a public `Object` cell.
export PublicRef.IsObject(&self): bool {
    return self.tag == word.TagObject
}

/// Decodes this `PublicRef` back into its NaN-boxed `word.Value` for use on a receiving agent.
export PublicRef.ToValue(&self): word.Value {
    if v := word.EncodeRef(self.tag, self.idx) {
        return v
    }
    return word.Undefined
}

/// Pre-planned frozen shape change prepared in Pass 1 (`04 3.1`) and committed in reverse discovery order in Pass 2.
export struct FreezePlan {
    export idx: u32
    export size_bytes: u64
    export frozen_sid: u32
}

/// Edge-patch kind recording where a flattened rope or unthinned string sits inside its holder object/store.
enum PatchKind: u8 {
    FastSlot
    DictProp
    DictPropKey
    LatticeElem
    DictElem
    SymDesc
}

/// Deferred write replacing a rope/thin reference inside a checked holder after Sub-step 1b flattens strings.
struct RopePatch {
    holder_node: u32
    kind: PatchKind
    slot_or_index: u32
}

/// Pending edge discovered during Sub-step 1a DFS walk (`CT1.8` explicit worklist).
struct DfsEdge {
    val: word.Value
    parent_frame: int
    edge_key: word.Value
    edge_index: u32
    has_index: bool
}

/// Node info recorded per non-public discovered JS cell during Sub-step 1a.
struct DiscoveredMeta {
    is_string: bool
    is_symbol: bool
    is_bigint: bool
    is_object: bool
    is_sab: bool
    is_dictionary: bool
    needs_freeze: bool
    orig_sid: u32
    frozen_sid: u32
}

/// Slots in the `runtime.Temps` frame reserved by `ShareValueWithStats` / `PublishValue`.
const SlotRoot: u64 = 0
const SlotNodes: u64 = 1
const SlotHolderScratch: u64 = 2
const SlotStrScratch: u64 = 3
const ShareTempSlots: u64 = 4

/// Formats a `TypeError` path message from the failing DFS parent chain (`x.a[3].b: <reason>`).
ThrowShareTypeError(env: mut runtime.Env, frames: []DfsEdge, at_idx: int, reason: str): word.Value {
    var msg := List[u8].New(env.scratch)
    var chain := List[int].New(env.scratch)
    var cur := at_idx
    for cur >= 0 {
        chain.Push(cur) else {
            break
        }
        if cur >= frames.Len() {
            break
        }
        cur = frames[cur].parent_frame
    }
    _ = msg.Extend("x".AsBytes()) else {}
    cl := env.s.Cells()
    var k := chain.Items().Len() - 1
    if k > 0 {
        k -= 1
        for k >= 0 {
            f := frames[chain.Items()[k]]
            if f.has_index {
                _ = msg.Extend("[".AsBytes()) else {}
                AppendU32Decimal(mut msg, f.edge_index)
                _ = msg.Extend("]".AsBytes()) else {}
            } else if word.IsString(f.edge_key) {
                _ = msg.Extend(".".AsBytes()) else {}
                AppendStringPreview(cl, word.RefIndex(f.edge_key), mut msg)
            } else {
                _ = msg.Extend(".[symbol]".AsBytes()) else {}
            }
            if k == 0 {
                break
            }
            k -= 1
        }
    }
    _ = msg.Extend(": ".AsBytes()) else {}
    _ = msg.Extend(reason.AsBytes()) else {}
    s := str.From(msg.Items()) else { "share: unshareable value" }
    return runtime.ThrowIn(env, runtime.ErrorKind.TypeError, s)
}

AppendU32Decimal(buf: mut List[u8], v: u32) {
    if v == 0 {
        buf.Push(0x30) else {}
        return
    }
    var tmp: [12]u8 = [0; 12]
    var n := 0
    var x := v
    for x != 0 {
        tmp[n] = Trunc[u8](0x30 +% (x % 10))
        x = x / 10
        n += 1
    }
    for n > 0 {
        n -= 1
        buf.Push(tmp[n]) else {}
    }
}

AppendStringPreview(cl: string.Cells, sidx: u32, buf: mut List[u8]) {
    res := cl.Resolve(sidx)
    if span := cl.SpanIn(res) {
        if bytes := cl.SpanBytes(span) {
            cap := if bytes.Len() > 48 { 48 } else { bytes.Len() }
            _ = buf.Extend(bytes[0..cap]) else {}
            return
        }
    }
    _ = buf.Extend("key".AsBytes()) else {}
}

/// Checks if `proto` is an allowed public prototype for shareable ordinary objects, arrays, or SharedArrayBuffers
/// (`%Object.prototype%`, `%Array.prototype%`, `%SharedArrayBuffer.prototype%`, or `null`).
IsAllowedShareProto(inst: u16, proto: u64): bool {
    if proto == realm.ProtoNull {
        return true
    }
    id := realm.DecodeIntrinsicProto(proto) else {
        return false
    }
    if inst == cell.InstanceOrdinary {
        return id == realm.IntrinsicId.ObjectProto
    }
    if inst == cell.InstanceArray {
        return id == realm.IntrinsicId.ArrayProto
    }
    if inst == cell.InstanceSharedArrayBuffer {
        return id == realm.IntrinsicId.SharedArrayBufferProto
    }
    return false
}

/// Publish pre-pass: prepares a string or symbol reachable from `v` without changing visibility bits
/// or throwing on non-OOM checks. Returns `v` (with flattened string if `v` was a rope/thin string), or `word.Exc`.
export H7PrePass(env: mut runtime.Env, v: word.Value): word.Value {
    if !word.IsReference(v) {
        return v
    }
    if word.IsString(v) {
        idx := word.RefIndex(v)
        prep := env.s.PrepareForPublish(idx) else {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Out of memory during publish pre-pass")
        }
        return word.EncodeStringUnchecked(prep)
    }
    if word.IsSymbol(v) {
        pt := runtime.ReserveTopWith(env, [v][..]) else {
            return word.Exc
        }
        defer runtime.Release(env, pt)
        idx := word.RefIndex(pt.Load(&*env.vs, 0))
        symbol.PrepareSymbolForPublish(mut *env.s, idx) else {
            return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "Out of memory during symbol publish pre-pass")
        }
        return pt.Load(&*env.vs, 0)
    }
    return v
}

/// Rewrites entry `entry_i`'s value word inside table cell `tbl` through BR1's `WriteBarrierValue`.
UpdateTableEntryValue(s: mut string.StrHeap, tbl: u32, size: u64, ecap: u32, entry_i: u32, val: word.Value): bool {
    slot := 3 +% (2 *% ecap) +% (3 *% entry_i) +% 1
    off := cage.ObjectHeaderBytes +% (8 *% u64(slot))
    return barrier.WriteBarrierValue(s.c, mut *s.bt, mut *s.bctx, mut *s.agent_cx, tbl, size, off, val)
}

/// Helper: writes a newly prepared flat/slice string back into a holder cell slot or element through write barriers.
ApplyRopePatch(
    env: mut runtime.Env,
    t: &runtime.Temps,
    p: RopePatch,
    holder_slot: u64,
    str_slot: u64,
): bool {
    if p.kind == PatchKind.FastSlot {
        var oh := runtime.HeapOf(mut *env.s)
        h_idx := word.RefIndex(t.Load(&*env.vs, holder_slot))
        sid := oh.ShapeId(h_idx)
        rec := env.ss.GetShape(sid)
        size := cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))
        loc := shape.ResolveSlot(&rec, p.slot_or_index)
        if loc.is_inline {
            return oh.StoreValue(h_idx, size, loc.inline_byte_offset, t.Load(&*env.vs, str_slot))
        }
        ov := oh.LoadU32(h_idx, cage.ObjectHeaderBytes, cage.OffOverflow)
        if ov == 0 {
            return false
        }
        ov_size := cell.OverflowCellSize(oh.LoadU32(ov, cell.OverflowHeaderBytes, cell.OffOverflowCap))
        return oh.StoreValue(ov, ov_size, cell.OverflowSlotOffset(loc.overflow_slot_index), t.Load(&*env.vs, str_slot))
    }
    if p.kind == PatchKind.DictProp {
        var oh := runtime.HeapOf(mut *env.s)
        h_idx := word.RefIndex(t.Load(&*env.vs, holder_slot))
        ov := oh.LoadU32(h_idx, cage.ObjectHeaderBytes, cage.OffOverflow)
        if ov == 0 {
            return false
        }
        tv := elements.ViewTable(&oh, ov)
        return UpdateTableEntryValue(mut *env.s, ov, tv.size, tv.cap, p.slot_or_index, t.Load(&*env.vs, str_slot))
    }
    if p.kind == PatchKind.DictPropKey {
        var oh := runtime.HeapOf(mut *env.s)
        h_idx := word.RefIndex(t.Load(&*env.vs, holder_slot))
        ov := oh.LoadU32(h_idx, cage.ObjectHeaderBytes, cage.OffOverflow)
        if ov == 0 {
            return false
        }
        tv := elements.ViewTable(&oh, ov)
        slot := 3 +% (2 *% tv.cap) +% (3 *% p.slot_or_index)
        off := cage.ObjectHeaderBytes +% (8 *% u64(slot))
        return barrier.WriteBarrierValue(env.s.c, mut *env.s.bt, mut *env.s.bctx, mut *env.s.agent_cx, ov, tv.size, off, t.Load(&*env.vs, str_slot))
    }
    if p.kind == PatchKind.SymDesc {
        sym_idx := word.RefIndex(t.Load(&*env.vs, holder_slot))
        if (env.s.bt.CellLoadGc(env.s.c, sym_idx, symbol.SymbolCellBytes) & cage.GcPublic) != 0 {
            return true
        }
        return barrier.WriteBarrierValue(env.s.c, mut *env.s.bt, mut *env.s.bctx, mut *env.s.agent_cx, sym_idx, symbol.SymbolCellBytes, 16, t.Load(&*env.vs, str_slot))
    }
    if p.kind == PatchKind.DictElem {
        var oh := runtime.HeapOf(mut *env.s)
        h_idx := word.RefIndex(t.Load(&*env.vs, holder_slot))
        sv := elements.ReadStore(&oh, h_idx)
        if sv.idx == 0 {
            return false
        }
        tv := elements.ViewTable(&oh, sv.idx)
        return UpdateTableEntryValue(mut *env.s, sv.idx, tv.size, tv.cap, p.slot_or_index, t.Load(&*env.vs, str_slot))
    }
    var oh := runtime.HeapOf(mut *env.s)
    h_idx := word.RefIndex(t.Load(&*env.vs, holder_slot))
    elements.SetElement(mut oh, h_idx, p.slot_or_index, t.Load(&*env.vs, str_slot)) else {
        return false
    }
    return true
}

/// Helper: reads the current value of a recorded holder slot (`PatchKind`) without mutating anything.
ReadHolderPatchValue(env: mut runtime.Env, holder_idx: u32, p: RopePatch): word.Value {
    oh := runtime.HeapOf(mut *env.s)
    if p.kind == PatchKind.FastSlot {
        rec := env.ss.GetShape(oh.ShapeId(holder_idx))
        size := cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))
        loc := shape.ResolveSlot(&rec, p.slot_or_index)
        if loc.is_inline {
            return oh.LoadValue(holder_idx, size, loc.inline_byte_offset)
        }
        ov := oh.LoadU32(holder_idx, cage.ObjectHeaderBytes, cage.OffOverflow)
        if ov == 0 {
            return word.Undefined
        }
        ov_size := cell.OverflowCellSize(oh.LoadU32(ov, cell.OverflowHeaderBytes, cell.OffOverflowCap))
        return oh.LoadValue(ov, ov_size, cell.OverflowSlotOffset(loc.overflow_slot_index))
    }
    if p.kind == PatchKind.DictProp {
        ov := oh.LoadU32(holder_idx, cage.ObjectHeaderBytes, cage.OffOverflow)
        if ov == 0 {
            return word.Undefined
        }
        tv := elements.ViewTable(&oh, ov)
        te := elements.TableEntryAt(&oh, &tv, p.slot_or_index) else {
            return word.Undefined
        }
        return te.prop.value
    }
    if p.kind == PatchKind.DictPropKey {
        ov := oh.LoadU32(holder_idx, cage.ObjectHeaderBytes, cage.OffOverflow)
        if ov == 0 {
            return word.Undefined
        }
        tv := elements.ViewTable(&oh, ov)
        te := elements.TableEntryAt(&oh, &tv, p.slot_or_index) else {
            return word.Undefined
        }
        return te.key
    }
    if p.kind == PatchKind.SymDesc {
        return symbol.Description(env.s.Cells(), holder_idx)
    }
    if p.kind == PatchKind.DictElem {
        sv := elements.ReadStore(&oh, holder_idx)
        if sv.idx == 0 {
            return word.Undefined
        }
        tv := elements.ViewTable(&oh, sv.idx)
        te := elements.TableEntryAt(&oh, &tv, p.slot_or_index) else {
            return word.Undefined
        }
        return te.prop.value
    }
    return elements.GetElement(&oh, holder_idx, p.slot_or_index) else { word.Undefined }
}

/// Pass 1 validation and preparation:
/// Sub-step 1a walks the entire subgraph rooted at `t[SlotRoot]` using an explicit worklist with zero
/// heap allocations and checks every shareability/visibility rule. If ANY check fails, throws `TypeError`
/// naming the full JS path (`x.a[3].b: <reason>`) with nothing modified in the heap or shape table.
/// Sub-step 1b (after all checks succeed) prepares all strings, patches ropes in holders,
/// prepares all symbols, looks up/creates frozen cluster shapes, and builds `OwnKeyTable`s.
Pass1CheckAndPrepare(
    env: mut runtime.Env,
    a: &Arena,
    t: &runtime.Temps,
    metas: mut List[DiscoveredMeta],
    fault: mut ShareAllocFault,
    stats: mut ShareStats,
): bool {
    root_val := t.Load(&*env.vs, SlotRoot)
    if !word.IsReference(root_val) {
        stats.visited_cells = 1
        return true
    }
    root_idx := word.RefIndex(root_val)
    if (env.s.bt.CellLoadGc(env.s.c, root_idx, cage.CellHeaderBytes) & cage.GcPublic) != 0 {
        stats.visited_cells = 1
        return true
    }
    if !CheckAllocFault(mut *fault) {
        _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "memory limit exceeded during share")
        return false
    }
    if !runtime.NewListIn(env, t, SlotNodes) {
        return false
    }

    var seen := Map[u32, u32].New(a)
    var patches := List[RopePatch].New(a)
    defer {
        _ = patches.Done()
    }
    var work := List[DfsEdge].New(a)
    defer {
        _ = work.Done()
    }
    var frames := List[DfsEdge].New(a)
    defer {
        _ = frames.Done()
    }

    work.Push(DfsEdge(val: t.Load(&*env.vs, SlotRoot), parent_frame: -1, edge_key: word.Undefined, edge_index: 0, has_index: false)) else {
        _ = runtime.InternalIn(env)
        return false
    }

    // --- Sub-step 1a: pure checking & discovery walk (ZERO cage allocations -> NO cell can move) ---
    var poll_tick: u32 = 0
    for work.Items().Len() > 0 {
        poll_tick = poll_tick +% 1
        if (poll_tick & 1023) == 0 && runtime.TermPending(&*env) {
            _ = runtime.ThrowIn(env, runtime.ErrorKind.Internal, "Interrupted during share check")
            return false
        }
        cur := work.Pop() else {
            break
        }
        frame_id := frames.Items().Len()
        frames.Push(cur) else {
            _ = runtime.InternalIn(env)
            return false
        }
        if !word.IsReference(cur.val) {
            continue
        }
        idx := word.RefIndex(cur.val)
        gc := env.s.bt.CellLoadGc(env.s.c, idx, cage.CellHeaderBytes)
        if (gc & cage.GcPublic) != 0 {
            continue
        }
        if seen.Has(&idx) {
            continue
        }
        node_i := Trunc[u32](metas.Items().Len())
        stats.visited_cells = stats.visited_cells +% 1

        if word.IsString(cur.val) {
            seen.Set(idx, node_i) else {
                _ = runtime.InternalIn(env)
                return false
            }
            if !runtime.SetItemIn(env, t, SlotNodes, node_i, cur.val) {
                return false
            }
            metas.Push(DiscoveredMeta(is_string: true, is_symbol: false, is_bigint: false, is_object: false, is_sab: false, is_dictionary: false, needs_freeze: false, orig_sid: 0, frozen_sid: 0)) else {
                _ = runtime.InternalIn(env)
                return false
            }
            continue
        }
        if word.IsSymbol(cur.val) {
            seen.Set(idx, node_i) else {
                _ = runtime.InternalIn(env)
                return false
            }
            if !runtime.SetItemIn(env, t, SlotNodes, node_i, cur.val) {
                return false
            }
            metas.Push(DiscoveredMeta(is_string: false, is_symbol: true, is_bigint: false, is_object: false, is_sab: false, is_dictionary: false, needs_freeze: false, orig_sid: 0, frozen_sid: 0)) else {
                _ = runtime.InternalIn(env)
                return false
            }
            desc := symbol.Description(env.s.Cells(), idx)
            if word.IsString(desc) {
                work.Push(DfsEdge(val: desc, parent_frame: frame_id, edge_key: word.Undefined, edge_index: 0, has_index: false)) else {
                    _ = runtime.InternalIn(env)
                    return false
                }
                patches.Push(RopePatch(holder_node: node_i, kind: PatchKind.SymDesc, slot_or_index: 0)) else {
                    _ = runtime.InternalIn(env)
                    return false
                }
            }
            continue
        }
        if word.IsBigInt(cur.val) {
            seen.Set(idx, node_i) else {
                _ = runtime.InternalIn(env)
                return false
            }
            if !runtime.SetItemIn(env, t, SlotNodes, node_i, cur.val) {
                return false
            }
            metas.Push(DiscoveredMeta(is_string: false, is_symbol: false, is_bigint: true, is_object: false, is_sab: false, is_dictionary: false, needs_freeze: false, orig_sid: 0, frozen_sid: 0)) else {
                _ = runtime.InternalIn(env)
                return false
            }
            continue
        }
        if !word.IsObject(cur.val) {
            _ = ThrowShareTypeError(env, frames.Items(), frame_id, "unsupported value tag")
            return false
        }

        // Check shareability rules for Object cells.
        var oh := runtime.HeapOf(mut *env.s)
        sid := oh.ShapeId(idx)
        rec := env.ss.GetShape(sid)
        if rec.realm_subspace != 0 {
            _ = ThrowShareTypeError(env, frames.Items(), frame_id, "object created in secondary realm subspace")
            return false
        }
        if (rec.flags & shape.ShapeFlagHasPrivate) != 0 {
            _ = ThrowShareTypeError(env, frames.Items(), frame_id, "object has private elements")
            return false
        }
        if (rec.flags & (shape.ShapeFlagExoticGet | shape.ShapeFlagIntegerIndexed | shape.ShapeFlagIsHtmlDda)) != 0 {
            _ = ThrowShareTypeError(env, frames.Items(), frame_id, "exotic object is not shareable")
            return false
        }
        inst := rec.instance_type
        is_sab := inst == cell.InstanceSharedArrayBuffer
        is_shared_struct := shape.IsSharedImmutableType(inst)
        if inst == cell.InstanceProxy {
            _ = ThrowShareTypeError(env, frames.Items(), frame_id, "Proxy is not shareable")
            return false
        }
        if cell.IsFunctionType(inst) {
            _ = ThrowShareTypeError(env, frames.Items(), frame_id, "non-isolated function is not shareable")
            return false
        }
        if inst != cell.InstanceOrdinary && inst != cell.InstanceArray && !is_sab && !is_shared_struct {
            _ = ThrowShareTypeError(env, frames.Items(), frame_id, "object type is not shareable")
            return false
        }
        if !is_shared_struct && !IsAllowedShareProto(inst, rec.prototype) {
            _ = ThrowShareTypeError(env, frames.Items(), frame_id, "object has non-intrinsic prototype")
            return false
        }
        is_frozen := (rec.flags & shape.ShapeFlagFrozen) != 0
        is_extensible := (rec.flags & shape.ShapeFlagExtensible) != 0
        if !is_shared_struct && !is_frozen && !is_extensible {
            _ = ThrowShareTypeError(env, frames.Items(), frame_id, "non-extensible object is not frozen")
            return false
        }
        is_dict := (rec.flags & shape.ShapeFlagDictionary) != 0
        sv := elements.ReadStore(&oh, idx)

        // SharedArrayBuffer: must have NO own properties or elements (`04 3.1`).
        if is_sab {
            if rec.prop_count != 0 {
                _ = ThrowShareTypeError(env, frames.Items(), frame_id, "SharedArrayBuffer has own properties")
                return false
            }
            if is_dict {
                ov := oh.LoadU32(idx, cage.ObjectHeaderBytes, cage.OffOverflow)
                if ov != 0 && elements.TableLive(&oh, &elements.ViewTable(&oh, ov)) != 0 {
                    _ = ThrowShareTypeError(env, frames.Items(), frame_id, "SharedArrayBuffer has own properties")
                    return false
                }
            }
            has_dict_elems := sv.idx != 0 && sv.kind == elements.KindDictionary && elements.TableLive(&oh, &elements.ViewTable(&oh, sv.idx)) != 0
            if (sv.idx != 0 && sv.len != 0) || has_dict_elems {
                _ = ThrowShareTypeError(env, frames.Items(), frame_id, "SharedArrayBuffer has own elements")
                return false
            }
        }

        // Check elements store before accepting node.
        if sv.idx != 0 {
            if elements.IsLatticeKind(sv.kind) {
                var ei: u32 = 0
                for ei < sv.len {
                    if pv := elements.GetElement(&oh, idx, ei) {
                        if word.IsString(pv) {
                            patches.Push(RopePatch(holder_node: node_i, kind: PatchKind.LatticeElem, slot_or_index: ei)) else {
                                _ = runtime.InternalIn(env)
                                return false
                            }
                        }
                        work.Push(DfsEdge(val: pv, parent_frame: frame_id, edge_key: word.Undefined, edge_index: ei, has_index: true)) else {
                            _ = runtime.InternalIn(env)
                            return false
                        }
                    }
                    ei = ei +% 1
                }
            } else if sv.kind == elements.KindDictionary {
                tv := elements.ViewTable(&oh, sv.idx)
                used := elements.TableUsed(&oh, &tv)
                var ei: u32 = 0
                for ei < used {
                    if te := elements.TableEntryAt(&oh, &tv, ei) {
                        elem_index := Trunc[u32](te.key)
                        if (te.prop.attrs & shape.AttrAccessor) != 0 {
                            ef := frames.Items().Len()
                            frames.Push(DfsEdge(val: te.prop.value, parent_frame: frame_id, edge_key: word.Undefined, edge_index: elem_index, has_index: true)) else {
                                _ = runtime.InternalIn(env)
                                return false
                            }
                            _ = ThrowShareTypeError(env, frames.Items(), ef, "accessor element is not shareable")
                            return false
                        }
                        if word.IsString(te.prop.value) {
                            patches.Push(RopePatch(holder_node: node_i, kind: PatchKind.DictElem, slot_or_index: ei)) else {
                                _ = runtime.InternalIn(env)
                                return false
                            }
                        }
                        work.Push(DfsEdge(val: te.prop.value, parent_frame: frame_id, edge_key: te.key, edge_index: elem_index, has_index: true)) else {
                            _ = runtime.InternalIn(env)
                            return false
                        }
                    }
                    ei = ei +% 1
                }
            } else {
                _ = ThrowShareTypeError(env, frames.Items(), frame_id, "exotic elements kind is not shareable")
                return false
            }
        }

        // Check own named/symbol properties: fast descriptors or property dictionary (`04 3`).
        if is_dict {
            ov := oh.LoadU32(idx, cage.ObjectHeaderBytes, cage.OffOverflow)
            if ov != 0 {
                tv := elements.ViewTable(&oh, ov)
                used := elements.TableUsed(&oh, &tv)
                var pi: u32 = 0
                for pi < used {
                    if te := elements.TableEntryAt(&oh, &tv, pi) {
                        if (te.prop.attrs & shape.AttrAccessor) != 0 {
                            ef := frames.Items().Len()
                            frames.Push(DfsEdge(val: te.prop.value, parent_frame: frame_id, edge_key: te.key, edge_index: 0, has_index: false)) else {
                                _ = runtime.InternalIn(env)
                                return false
                            }
                            _ = ThrowShareTypeError(env, frames.Items(), ef, "accessor property is not shareable")
                            return false
                        }
                        if word.IsString(te.key) {
                            patches.Push(RopePatch(holder_node: node_i, kind: PatchKind.DictPropKey, slot_or_index: pi)) else {
                                _ = runtime.InternalIn(env)
                                return false
                            }
                        }
                        work.Push(DfsEdge(val: te.key, parent_frame: frame_id, edge_key: te.key, edge_index: 0, has_index: false)) else {
                            _ = runtime.InternalIn(env)
                            return false
                        }
                        if word.IsString(te.prop.value) {
                            patches.Push(RopePatch(holder_node: node_i, kind: PatchKind.DictProp, slot_or_index: pi)) else {
                                _ = runtime.InternalIn(env)
                                return false
                            }
                        }
                        work.Push(DfsEdge(val: te.prop.value, parent_frame: frame_id, edge_key: te.key, edge_index: 0, has_index: false)) else {
                            _ = runtime.InternalIn(env)
                            return false
                        }
                    }
                    pi = pi +% 1
                }
            }
        } else {
            size := cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))
            var ov_size: u64 = 0
            ov := oh.LoadU32(idx, cage.ObjectHeaderBytes, cage.OffOverflow)
            if ov != 0 {
                ov_size = cell.OverflowCellSize(oh.LoadU32(ov, cell.OverflowHeaderBytes, cell.OffOverflowCap))
            }
            var di: u32 = 0
            for di < u32(rec.prop_count) {
                d := rec.descriptors.At(di)
                attrs := shape.DescriptorAttrs(d)
                key_idx := shape.DescriptorKey(d)
                key_val := prop.CellKeys(secret: oh.Secret()).Word(prop.CellsOf(&oh), key_idx)
                if (attrs & shape.AttrAccessor) != 0 {
                    ef := frames.Items().Len()
                    frames.Push(DfsEdge(val: word.Undefined, parent_frame: frame_id, edge_key: key_val, edge_index: 0, has_index: false)) else {
                        _ = runtime.InternalIn(env)
                        return false
                    }
                    _ = ThrowShareTypeError(env, frames.Items(), ef, "accessor property is not shareable")
                    return false
                }
                work.Push(DfsEdge(val: key_val, parent_frame: frame_id, edge_key: key_val, edge_index: 0, has_index: false)) else {
                    _ = runtime.InternalIn(env)
                    return false
                }
                slot := shape.DescriptorSlot(d)
                loc := shape.ResolveSlot(&rec, slot)
                slot_val := if loc.is_inline {
                    oh.LoadValue(idx, size, loc.inline_byte_offset)
                } else {
                    oh.LoadValue(ov, ov_size, cell.OverflowSlotOffset(loc.overflow_slot_index))
                }
                if word.IsString(slot_val) {
                    patches.Push(RopePatch(holder_node: node_i, kind: PatchKind.FastSlot, slot_or_index: slot)) else {
                        _ = runtime.InternalIn(env)
                        return false
                    }
                }
                edge_k := prop.CellKeys(secret: oh.Secret()).Word(prop.CellsOf(&oh), shape.DescriptorKey(d))
                work.Push(DfsEdge(val: slot_val, parent_frame: frame_id, edge_key: edge_k, edge_index: 0, has_index: false)) else {
                    _ = runtime.InternalIn(env)
                    return false
                }
                di = di +% 1
            }
        }

        // Record this validated non-public object in `seen` and `t[SlotNodes]`.
        seen.Set(idx, node_i) else {
            _ = runtime.InternalIn(env)
            return false
        }
        if !runtime.SetItemIn(env, t, SlotNodes, node_i, cur.val) {
            return false
        }
        metas.Push(DiscoveredMeta(
            is_string: false,
            is_symbol: false,
            is_bigint: false,
            is_object: true,
            is_sab: is_sab,
            is_dictionary: is_dict,
            needs_freeze: !is_shared_struct && !is_frozen,
            orig_sid: sid,
            frozen_sid: sid,
        )) else {
            _ = runtime.InternalIn(env)
            return false
        }
    }

    // --- Sub-step 1b: all checks passed! Allocate/prepare strings, patch ropes, prepare symbols, freeze shapes ---
    count := Cast[u32](metas.Items().Len())
    var i: u32 = 0
    for i < count {
        if metas.Items()[Cast[int](i)].is_string {
            s_cur := word.RefIndex(runtime.ItemIn(env, t, SlotNodes, i))
            if !env.s.Cells().IsPreparedForPublish(s_cur) {
                if !CheckAllocFault(mut *fault) {
                    _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "memory limit exceeded preparing string")
                    return false
                }
            }
            prep := env.s.PrepareForPublish(s_cur) else {
                _ = runtime.InternalIn(env)
                return false
            }
            if !runtime.SetItemIn(env, t, SlotNodes, i, word.EncodeStringUnchecked(prep)) {
                return false
            }
        }
        i = i +% 1
    }

    for p in patches.Items() {
        holder_idx := word.RefIndex(runtime.ItemIn(env, t, SlotNodes, p.holder_node))
        cur_val := ReadHolderPatchValue(env, holder_idx, p)
        if word.IsString(cur_val) {
            sidx := word.RefIndex(cur_val)
            cl := env.s.Cells()
            res := cl.Resolve(sidx)
            if res.idx != sidx || !cl.IsPreparedForPublish(res.idx) {
                if !CheckAllocFault(mut *fault) {
                    _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "memory limit exceeded flattening rope")
                    return false
                }
                prep := env.s.PrepareForPublish(res.idx) else {
                    _ = runtime.InternalIn(env)
                    return false
                }
                t.Store(mut *env.vs, SlotStrScratch, word.EncodeStringUnchecked(prep))
                t.Store(mut *env.vs, SlotHolderScratch, runtime.ItemIn(env, t, SlotNodes, p.holder_node))
                _ = ApplyRopePatch(env, t, p, SlotHolderScratch, SlotStrScratch)
            }
        }
    }

    i = 0
    for i < count {
        if metas.Items()[Cast[int](i)].is_symbol {
            if !CheckAllocFault(mut *fault) {
                _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "memory limit exceeded preparing symbol")
                return false
            }
            sym_idx := word.RefIndex(runtime.ItemIn(env, t, SlotNodes, i))
            symbol.PrepareSymbolForPublish(mut *env.s, sym_idx) else {
                _ = runtime.InternalIn(env)
                return false
            }
        }
        i = i +% 1
    }

    m_items := metas.ItemsMut()
    i = 0
    for i < count {
        if m_items[Cast[int](i)].is_object {
            if m_items[Cast[int](i)].needs_freeze || env.ss.GetShape(m_items[Cast[int](i)].orig_sid).owner != 0 {
                if !CheckAllocFault(mut *fault) {
                    _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "memory limit exceeded preparing frozen shape")
                    return false
                }
            }
            target_sid := BuildClusterFrozenShape(env, m_items[Cast[int](i)].orig_sid, m_items[Cast[int](i)].is_dictionary, m_items[Cast[int](i)].needs_freeze) else {
                _ = runtime.InternalIn(env)
                return false
            }
            m_items[Cast[int](i)].frozen_sid = target_sid
            trec := env.ss.GetShape(target_sid)
            if trec.prop_count > tuning.ShapeLinearLookupLimit && !env.ss.HasOwnKeyTable(target_sid) {
                if !CheckAllocFault(mut *fault) {
                    _ = runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "memory limit exceeded building own key table")
                    return false
                }
                var hashes := List[u32].New(a)
                defer {
                    _ = hashes.Done()
                }
                cl := env.s.Cells()
                ks := prop.CellKeys(secret: env.s.secret)
                var d: u32 = 0
                for d < u32(trec.prop_count) {
                    pk := ks.Key(cl, shape.DescriptorKey(trec.descriptors.At(d)))
                    hashes.Push(pk.hash) else {
                        _ = runtime.InternalIn(env)
                        return false
                    }
                    d = d +% 1
                }
                _ = env.ss.BuildOwnKeyTable(target_sid, hashes.Items()) else {
                    _ = runtime.InternalIn(env)
                    return false
                }
            }
        }
        i = i +% 1
    }
    return true
}

/// Returns a frozen cluster shape (`owner == 0`, `01 S12`) for `orig_sid`. When `orig_sid` was agent-local
/// (`owner != 0`, e.g. from unregistered Symbol property keys), clones onto the cluster root (`owner = 0`) so no
/// `GcPublic` object ever holds an agent-local shape id.
