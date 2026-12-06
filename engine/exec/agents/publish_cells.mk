// Why: once Pass 1 prepares a shareable subgraph, the engine must collect publish entries, freeze shapes without allocating, commit public GC bits, and verify public-closure invariants.
// What: SharePass2, SharePass2WithOptions, ShareValue, IsShared, VerifyPublicClosureWith, VerifyPublicClosure, ShareValueWithStats, ShareValueWithAllocFault, ShareValueRecorded, PublishIsolatedCell, PublishToPublicRef, and VerifyClusterPublicFromSvc.
// How: Pass 2 takes &roots.Heap only so the type system prevents allocation or GC while switching objects to frozen cluster shapes in reverse discovery order and committing GcPublic | GcPinned.

import oct_heap.cage
import oct_heap.cx
import oct_heap.halo
import oct_heap.roots
import oct_heap.trusted
import oct_heap.verify
import oct_heap.word
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_object.symbol
import oct_platform.vm
import runtime

BuildClusterFrozenShape(env: mut runtime.Env, orig_sid: u32, is_dictionary: bool, needs_freeze: bool): vm.Error!u32 {
    rec := env.ss.GetShape(orig_sid)
    if rec.owner == 0 {
        if !needs_freeze {
            return orig_sid
        }
        if is_dictionary {
            return try env.ss.DictionaryIntegrityShape(none, orig_sid, shape.EdgeFreeze)
        }
        return try env.ss.Transition(none, orig_sid, trusted.ShapeEdge(kind: shape.EdgeFreeze, attrs: 0, key: 0), false)
    }
    var csid := try env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(rec.instance_type, rec.prototype, rec.inline_cap, rec.internal_words, rec.realm_subspace, 0))
    if (rec.flags & shape.ShapeFlagLengthReadOnly) != 0 && rec.instance_type == cell.InstanceArray {
        csid = try env.ss.Transition(none, csid, trusted.ShapeEdge(kind: shape.EdgeLengthReadOnly, attrs: 0, key: 0), false)
    }
    if is_dictionary {
        return try env.ss.DictionaryIntegrityShape(none, csid, shape.EdgeFreeze)
    }
    var d: u32 = 0
    for d < u32(rec.prop_count) {
        desc := rec.descriptors.At(d)
        attrs := shape.DescriptorAttrs(desc)
        key := shape.DescriptorKey(desc)
        csid = try env.ss.Transition(none, csid, trusted.ShapeEdge(kind: shape.EdgeAddData, attrs: attrs, key: u64(key)), false)
        d = d +% 1
    }
    return try env.ss.Transition(none, csid, trusted.ShapeEdge(kind: shape.EdgeFreeze, attrs: 0, key: 0), false)
}

/// Helper adding flat/slice/crumbs entries and internal string `PublishRefSlot` edges cleanly once per cell.
AddStringPublishEntries(
    c: &cage.Cage,
    bt: &trusted.BlockTable,
    cl: string.Cells,
    idx: u32,
    added: mut Map[u32, bool],
    entries: mut List[halo.PublishEntry],
    ref_slots: mut List[halo.PublishRefSlot],
): int {
    if (cl.Gc(idx) & cage.GcPublic) != 0 {
        return -1
    }
    form := cl.Form(idx)
    sz := cl.CellSize(idx)
    if form == string.FormSlice {
        par := cl.SliceParent(idx) else { 0 }
        if par != 0 && (cl.Gc(par) & cage.GcPublic) == 0 {
            psz := cl.CellSize(par)
            if !added.Has(&par) {
                added.Set(par, true) else { return -2 }
                entries.Push(halo.PublishEntry(idx: par, size_bytes: psz, is_string: true, is_slice: false, slice_parent: 0)) else { return -2 }
            }
            if crumbs := cl.FlatCrumbs(par) {
                if (cl.Gc(crumbs) & cage.GcPublic) == 0 && !added.Has(&crumbs) {
                    added.Set(crumbs, true) else { return -2 }
                    csz := u64(bt.CellLoadRef32(c, crumbs, string.FixedCellBytes, 8)) *% 8 +% 16
                    entries.Push(halo.PublishEntry(idx: crumbs, size_bytes: csz, is_string: false, is_slice: false, slice_parent: 0)) else { return -2 }
                }
                if (cl.Gc(crumbs) & cage.GcPublic) == 0 {
                    ref_slots.Push(halo.PublishRefSlot(holder: par, holder_bytes: psz, offset: 20, is_ref32: true, is_bigint: false, target: crumbs)) else { return -2 }
                }
            }
            ref_slots.Push(halo.PublishRefSlot(holder: idx, holder_bytes: sz, offset: 20, is_ref32: true, is_bigint: false, target: par)) else { return -2 }
        }
        if !added.Has(&idx) {
            pos := entries.Items().Len()
            added.Set(idx, true) else { return -2 }
            entries.Push(halo.PublishEntry(idx: idx, size_bytes: sz, is_string: true, is_slice: true, slice_parent: par)) else { return -2 }
            return pos
        }
        return -1
    }
    var pos := -1
    if !added.Has(&idx) {
        pos = entries.Items().Len()
        added.Set(idx, true) else { return -2 }
        entries.Push(halo.PublishEntry(idx: idx, size_bytes: sz, is_string: true, is_slice: false, slice_parent: 0)) else { return -2 }
    }
    if crumbs := cl.FlatCrumbs(idx) {
        if (cl.Gc(crumbs) & cage.GcPublic) == 0 && !added.Has(&crumbs) {
            added.Set(crumbs, true) else { return -2 }
            csz := u64(bt.CellLoadRef32(c, crumbs, string.FixedCellBytes, 8)) *% 8 +% 16
            entries.Push(halo.PublishEntry(idx: crumbs, size_bytes: csz, is_string: false, is_slice: false, slice_parent: 0)) else { return -2 }
        }
        if (cl.Gc(crumbs) & cage.GcPublic) == 0 {
            ref_slots.Push(halo.PublishRefSlot(holder: idx, holder_bytes: sz, offset: 20, is_ref32: true, is_bigint: false, target: crumbs)) else { return -2 }
        }
    }
    return pos
}

/// Step 2 output builder: reads `t[SlotNodes]` (after Sub-step 1b finished any allocations),
/// populates `entries`, `ref_slots` (for Step 3's string shortcut and large relocation), and `freeze_plans` (for Pass 2),
/// and stores the root's entry index in `root_entry_idx` (`-1` if the root already became public in Sub-step 1b).
BuildPublishList(
    env: mut runtime.Env,
    a: &Arena,
    t: &runtime.Temps,
    metas: []DiscoveredMeta,
    entries: mut List[halo.PublishEntry],
    ref_slots: mut List[halo.PublishRefSlot],
    freeze_plans: mut List[FreezePlan],
    root_entry_idx: mut int,
): bool {
    *root_entry_idx = -1
    var added := Map[u32, bool].New(a)
    for i in 0..metas.Len() {
        m := metas[i]
        node_val := runtime.ItemIn(env, t, SlotNodes, Trunc[u32](i))
        idx := word.RefIndex(node_val)
        cl := env.s.Cells()
        if (cl.Gc(idx) & cage.GcPublic) != 0 {
            continue
        }
        if m.is_string {
            pos := AddStringPublishEntries(env.s.c, &*env.s.bt, cl, idx, mut added, mut *entries, mut *ref_slots)
            if pos == -2 {
                return false
            }
            if i == 0 && pos >= 0 {
                *root_entry_idx = pos
            }
            continue
        }
        if m.is_symbol {
            if !added.Has(&idx) {
                if i == 0 {
                    *root_entry_idx = entries.Items().Len()
                }
                added.Set(idx, true) else { return false }
                entries.Push(halo.PublishEntry(idx: idx, size_bytes: symbol.SymbolCellBytes, is_string: false, is_slice: false, slice_parent: 0)) else { return false }
            }
            desc := symbol.Description(cl, idx)
            if word.IsString(desc) {
                d_idx := word.RefIndex(desc)
                if (cl.Gc(d_idx) & cage.GcPublic) == 0 {
                    if AddStringPublishEntries(env.s.c, &*env.s.bt, cl, d_idx, mut added, mut *entries, mut *ref_slots) == -2 {
                        return false
                    }
                    ref_slots.Push(halo.PublishRefSlot(holder: idx, holder_bytes: symbol.SymbolCellBytes, offset: 16, is_ref32: false, is_bigint: false, target: d_idx)) else { return false }
                }
            }
            continue
        }
        if m.is_bigint {
            if !added.Has(&idx) {
                if i == 0 {
                    *root_entry_idx = entries.Items().Len()
                }
                added.Set(idx, true) else { return false }
                limbs := env.s.bt.CellLoadRef32(env.s.c, idx, 16, 8)
                bsz := u64(16) +% (u64(limbs) << 3)
                entries.Push(halo.PublishEntry(idx: idx, size_bytes: bsz, is_string: false, is_slice: false, slice_parent: 0)) else { return false }
            }
            continue
        }
        // Object (`m.is_object`)
        rec := env.ss.GetShape(m.orig_sid)
        osz := cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))
        if !added.Has(&idx) {
            if i == 0 {
                *root_entry_idx = entries.Items().Len()
            }
            added.Set(idx, true) else { return false }
            entries.Push(halo.PublishEntry(idx: idx, size_bytes: osz, is_string: false, is_slice: false, slice_parent: 0)) else { return false }
        }
        if m.frozen_sid != m.orig_sid {
            freeze_plans.Push(FreezePlan(idx: idx, size_bytes: osz, frozen_sid: m.frozen_sid)) else { return false }
        }
        var oh := runtime.HeapOf(mut *env.s)
        ov := oh.LoadU32(idx, cage.ObjectHeaderBytes, cage.OffOverflow)
        var ov_size: u64 = 0
        if ov != 0 {
            ov_size = cell.OverflowCellSize(oh.LoadU32(ov, cell.OverflowHeaderBytes, cell.OffOverflowCap))
            if (oh.Blocks().CellLoadGc(oh.Cage(), ov, cage.CellHeaderBytes) & cage.GcPublic) == 0 {
                if !added.Has(&ov) {
                    added.Set(ov, true) else { return false }
                    entries.Push(halo.PublishEntry(idx: ov, size_bytes: ov_size, is_string: false, is_slice: false, slice_parent: 0)) else { return false }
                }
                ref_slots.Push(halo.PublishRefSlot(holder: idx, holder_bytes: osz, offset: cage.OffOverflow, is_ref32: true, is_bigint: false, target: ov)) else { return false }
            }
        }
        sv := elements.ReadStore(&oh, idx)
        if sv.idx != 0 && (oh.Blocks().CellLoadGc(oh.Cage(), sv.idx, cage.CellHeaderBytes) & cage.GcPublic) == 0 {
            if !added.Has(&sv.idx) {
                added.Set(sv.idx, true) else { return false }
                entries.Push(halo.PublishEntry(idx: sv.idx, size_bytes: sv.size, is_string: false, is_slice: false, slice_parent: 0)) else { return false }
            }
            ref_slots.Push(halo.PublishRefSlot(holder: idx, holder_bytes: osz, offset: cage.OffElements, is_ref32: true, is_bigint: false, target: sv.idx)) else { return false }
        }
        // Record any non-public string or BigInt property/element slots on this object for Step 3 rewriting.
        if (rec.flags & shape.ShapeFlagDictionary) != 0 {
            if ov != 0 {
                tv := elements.ViewTable(&oh, ov)
                used := elements.TableUsed(&oh, &tv)
                var pi: u32 = 0
                for pi < used {
                    if te := elements.TableEntryAt(&oh, &tv, pi) {
                        if word.IsString(te.key) {
                            t_key := word.RefIndex(te.key)
                            if (oh.Blocks().CellLoadGc(oh.Cage(), t_key, cage.CellHeaderBytes) & cage.GcPublic) == 0 {
                                kslot := 3 +% (2 *% tv.cap) +% (3 *% pi)
                                koff := cage.ObjectHeaderBytes +% (8 *% u64(kslot))
                                ref_slots.Push(halo.PublishRefSlot(holder: ov, holder_bytes: tv.size, offset: koff, is_ref32: false, is_bigint: false, target: t_key)) else { return false }
                            }
                        }
                        if word.IsString(te.prop.value) || word.IsBigInt(te.prop.value) {
                            t_ref := word.RefIndex(te.prop.value)
                            if (oh.Blocks().CellLoadGc(oh.Cage(), t_ref, cage.CellHeaderBytes) & cage.GcPublic) == 0 {
                                slot := 3 +% (2 *% tv.cap) +% (3 *% pi) +% 1
                                off := cage.ObjectHeaderBytes +% (8 *% u64(slot))
                                ref_slots.Push(halo.PublishRefSlot(holder: ov, holder_bytes: tv.size, offset: off, is_ref32: false, is_bigint: word.IsBigInt(te.prop.value), target: t_ref)) else { return false }
                            }
                        }
                    }
                    pi = pi +% 1
                }
            }
        } else {
            var di: u32 = 0
            for di < u32(rec.prop_count) {
                d := rec.descriptors.At(di)
                if (shape.DescriptorAttrs(d) & shape.AttrAccessor) == 0 {
                    slot := shape.DescriptorSlot(d)
                    loc := shape.ResolveSlot(&rec, slot)
                    val := if loc.is_inline {
                        oh.LoadValue(idx, osz, loc.inline_byte_offset)
                    } else {
                        oh.LoadValue(ov, ov_size, cell.OverflowSlotOffset(loc.overflow_slot_index))
                    }
                    if word.IsString(val) || word.IsBigInt(val) {
                        t_ref := word.RefIndex(val)
                        if (oh.Blocks().CellLoadGc(oh.Cage(), t_ref, cage.CellHeaderBytes) & cage.GcPublic) == 0 {
                            h_cell := if loc.is_inline { idx } else { ov }
                            h_bytes := if loc.is_inline { osz } else { ov_size }
                            h_off := if loc.is_inline { loc.inline_byte_offset } else { cell.OverflowSlotOffset(loc.overflow_slot_index) }
                            ref_slots.Push(halo.PublishRefSlot(holder: h_cell, holder_bytes: h_bytes, offset: h_off, is_ref32: false, is_bigint: word.IsBigInt(val), target: t_ref)) else { return false }
                        }
                    }
                }
                di = di +% 1
            }
        }
        if sv.idx != 0 {
            if sv.kind == elements.KindPackedAny || sv.kind == elements.KindHoleyAny {
                var ei: u32 = 0
                for ei < sv.len {
                    if pv := elements.GetElement(&oh, idx, ei) {
                        if word.IsString(pv) || word.IsBigInt(pv) {
                            t_ref := word.RefIndex(pv)
                            if (oh.Blocks().CellLoadGc(oh.Cage(), t_ref, cage.CellHeaderBytes) & cage.GcPublic) == 0 {
                                off := elements.StoreHeaderBytes +% (8 *% u64(sv.start +% ei))
                                ref_slots.Push(halo.PublishRefSlot(holder: sv.idx, holder_bytes: sv.size, offset: off, is_ref32: false, is_bigint: word.IsBigInt(pv), target: t_ref)) else { return false }
                            }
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
                        if word.IsString(te.prop.value) || word.IsBigInt(te.prop.value) {
                            t_ref := word.RefIndex(te.prop.value)
                            if (oh.Blocks().CellLoadGc(oh.Cage(), t_ref, cage.CellHeaderBytes) & cage.GcPublic) == 0 {
                                slot := 3 +% (2 *% tv.cap) +% (3 *% ei) +% 1
                                off := cage.ObjectHeaderBytes +% (8 *% u64(slot))
                                ref_slots.Push(halo.PublishRefSlot(holder: sv.idx, holder_bytes: tv.size, offset: off, is_ref32: false, is_bigint: word.IsBigInt(te.prop.value), target: t_ref)) else { return false }
                            }
                        }
                    }
                    ei = ei +% 1
                }
            }
        }
    }
    return true
}

/// Step 3 driver over `runtime.Env` (preserving `Env.root_scope` and `Env.global_object`).
RunShareStep3(
    env: mut runtime.Env,
    sc: &Arena,
    entries: mut List[halo.PublishEntry],
    ref_slots: []halo.PublishRefSlot,
): halo.CannotCollect!halo.PublishOutcome {
    return try runtime.RunPublishStep3(sc, env, mut *entries, ref_slots)
}

/// Pass 2 (takes `&roots.Heap` ONLY — Mk's type system prevents any allocation or collection):
/// In reverse discovery order (leaves first), transitions each object to its pre-prepared frozen shape, then commits
/// `GcPublic | GcPinned` and `OldPrivate -> Mixed` + release fence via `halo.CommitPublishBits`.
export SharePass2(
    hp: &roots.Heap,
    c: &cage.Cage,
    bt: mut trusted.BlockTable,
    pub_starts: mut halo.PublicStarts,
    freeze_plans: []FreezePlan,
    entries: []halo.PublishEntry,
): u32 {
    return SharePass2WithOptions(hp, c, mut *bt, mut *pub_starts, freeze_plans, entries, false, none, 0)
}

/// Pass 2 with explicit cluster visibility `backstop` (`H9`) and optional `PublicGC` (`PC2`/`PC7`).
export SharePass2WithOptions(
    hp: &roots.Heap,
    c: &cage.Cage,
    bt: mut trusted.BlockTable,
    pub_starts: mut halo.PublicStarts,
    freeze_plans: []FreezePlan,
    entries: []halo.PublishEntry,
    backstop: bool,
    pub_gc: ?&halo.PublicGC,
    pub_cycle: u32,
): u32 {
    var k := freeze_plans.Len()
    for k > 0 {
        k -= 1
        fp := freeze_plans[k]
        _ = bt.CellStoreShapeId(c, fp.idx, fp.size_bytes, fp.frozen_sid)
    }
    return halo.CommitPublishBitsInCycle(hp, c, mut *bt, mut *pub_starts, entries, backstop, pub_gc, pub_cycle)
}

/// `share(x)`: makes the reachable graph from `x` deeply frozen and public,
/// returning `x` (or `word.Exc` with `TypeError` naming the path and reason on check failure, leaving all shapes/gc
/// bits untouched).
export ShareValue(env: mut runtime.Env, x: word.Value): word.Value {
    var stats := ShareStats(
        visited_cells: 0,
        step3: halo.PublishOutcome(collections: 0, copied_to_public: 0, thin_created: 0),
        committed_cells: 0,
    )
    return ShareValueWithStats(env, x, mut stats)
}

/// `isShared(x)`: true for value-word primitives and cluster-public cells (`GcPublic`).
export IsShared(env: &runtime.Env, x: word.Value): bool {
    if word.IsSentinel(x) {
        return false
    }
    if !word.IsReference(x) {
        return true
    }
    idx := word.RefIndex(x)
    if idx == 0 {
        return false
    }
    return (env.s.bt.CellLoadGc(env.s.c, idx, cage.CellHeaderBytes) & cage.GcPublic) != 0
}

/// Verifies iteratively that every cell reachable from `root` is public
/// (`GcPublic | GcPinned`, not `GcRemembered`), sits in a public/mixed block, uses a cluster shape (`owner == 0`),
/// and satisfies public-closure invariants.
export VerifyPublicClosureWith(env: mut runtime.Env, a: &Arena, root: word.Value): bool {
    if word.IsSentinel(root) {
        return false
    }
    if !word.IsReference(root) {
        return true
    }
    t := runtime.ReserveTopWith(env, [root][..]) else {
        return false
    }
    defer runtime.Release(env, t)
    var work := List[word.Value].New(a)
    var seen := Map[u32, bool].New(a)
    work.Push(t.Load(&*env.vs, 0)) else {
        _ = work.Done()
        return false
    }
    defer {
        _ = work.Done()
    }
    for work.Items().Len() > 0 {
        v := work.Pop() else {
            break
        }
        if word.IsSentinel(v) {
            return false
        }
        if !word.IsReference(v) {
            continue
        }
        idx := word.RefIndex(v)
        if idx == 0 {
            return false
        }
        if seen.Has(&idx) {
            continue
        }
        seen.Set(idx, true) else {
            return false
        }
        gc := env.s.bt.CellLoadGc(env.s.c, idx, cage.CellHeaderBytes)
        if (gc & (cage.GcPublic | cage.GcPinned)) != (cage.GcPublic | cage.GcPinned) || (gc & cage.GcRemembered) != 0 {
            return false
        }
        st := env.s.bt.LoadState(idx >> 12)
        if st != trusted.BlockStatePublic && st != trusted.BlockStateMixed {
            return false
        }
        if word.IsString(v) {
            cl := env.s.Cells()
            form := cl.Form(idx)
            if form != string.FormFlat && form != string.FormSlice {
                return false
            }
            if !cl.IsPreparedForPublish(idx) {
                return false
            }
            if form == string.FormSlice {
                par := cl.SliceParent(idx) else { 0 }
                if par == 0 {
                    return false
                }
                work.Push(word.EncodeStringUnchecked(par)) else {
                    return false
                }
            }
            if crumbs := cl.FlatCrumbs(idx) {
                cgc := env.s.bt.CellLoadGc(env.s.c, crumbs, cage.CellHeaderBytes)
                cst := env.s.bt.LoadState(crumbs >> 12)
                if (cgc & (cage.GcPublic | cage.GcPinned)) != (cage.GcPublic | cage.GcPinned) || (cgc & cage.GcRemembered) != 0 {
                    return false
                }
                if cst != trusted.BlockStatePublic && cst != trusted.BlockStateMixed {
                    return false
                }
            }
            continue
        }
        if word.IsSymbol(v) {
            desc := symbol.Description(env.s.Cells(), idx)
            if word.IsString(desc) {
                work.Push(desc) else {
                    return false
                }
            }
            continue
        }
        if word.IsBigInt(v) {
            continue
        }
        if !word.IsObject(v) {
            return false
        }
        var oh := runtime.HeapOf(mut *env.s)
        sid := oh.ShapeId(idx)
        rec := env.ss.GetShape(sid)
        if rec.realm_subspace != 0 || rec.owner != 0 || (rec.flags & shape.ShapeFlagHasPrivate) != 0 {
            return false
        }
        if realm.IsObjectProto(rec.prototype) {
            return false
        }
        ov := oh.LoadU32(idx, cage.ObjectHeaderBytes, cage.OffOverflow)
        var ov_size: u64 = 0
        if ov != 0 {
            ov_gc := oh.Blocks().CellLoadGc(oh.Cage(), ov, cage.CellHeaderBytes)
            ov_st := oh.Blocks().LoadState(ov >> 12)
            if (ov_gc & (cage.GcPublic | cage.GcPinned)) != (cage.GcPublic | cage.GcPinned) || (ov_gc & cage.GcRemembered) != 0 {
                return false
            }
            if ov_st != trusted.BlockStatePublic && ov_st != trusted.BlockStateMixed {
                return false
            }
            ov_size = cell.OverflowCellSize(oh.LoadU32(ov, cell.OverflowHeaderBytes, cell.OffOverflowCap))
        }
        if (rec.flags & shape.ShapeFlagDictionary) != 0 {
            if ov != 0 {
                tv := elements.ViewTable(&oh, ov)
                used := elements.TableUsed(&oh, &tv)
                var pi: u32 = 0
                for pi < used {
                    if te := elements.TableEntryAt(&oh, &tv, pi) {
                        if (te.prop.attrs & shape.AttrAccessor) != 0 {
                            return false
                        }
                        work.Push(te.key) else { return false }
                        work.Push(te.prop.value) else { return false }
                    }
                    pi = pi +% 1
                }
            }
        } else {
            osz := cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))
            var di: u32 = 0
            for di < u32(rec.prop_count) {
                d := rec.descriptors.At(di)
                if (shape.DescriptorAttrs(d) & shape.AttrAccessor) != 0 {
                    return false
                }
                key_val := prop.CellKeys(secret: oh.Secret()).Word(prop.CellsOf(&oh), shape.DescriptorKey(d))
                work.Push(key_val) else { return false }
                loc := shape.ResolveSlot(&rec, shape.DescriptorSlot(d))
                val := if loc.is_inline {
                    oh.LoadValue(idx, osz, loc.inline_byte_offset)
                } else {
                    oh.LoadValue(ov, ov_size, cell.OverflowSlotOffset(loc.overflow_slot_index))
                }
                work.Push(val) else { return false }
                di = di +% 1
            }
        }
        sv := elements.ReadStore(&oh, idx)
        if sv.idx != 0 {
            sgc := oh.Blocks().CellLoadGc(oh.Cage(), sv.idx, cage.CellHeaderBytes)
            sst := oh.Blocks().LoadState(sv.idx >> 12)
            if (sgc & (cage.GcPublic | cage.GcPinned)) != (cage.GcPublic | cage.GcPinned) || (sgc & cage.GcRemembered) != 0 {
                return false
            }
            if sst != trusted.BlockStatePublic && sst != trusted.BlockStateMixed {
                return false
            }
            if elements.IsLatticeKind(sv.kind) {
                var ei: u32 = 0
                for ei < sv.len {
                    if pv := elements.GetElement(&oh, idx, ei) {
                        work.Push(pv) else { return false }
                    }
                    ei = ei +% 1
                }
            } else if sv.kind == elements.KindDictionary {
                tv := elements.ViewTable(&oh, sv.idx)
                used := elements.TableUsed(&oh, &tv)
                var ei: u32 = 0
                for ei < used {
                    if te := elements.TableEntryAt(&oh, &tv, ei) {
                        if (te.prop.attrs & shape.AttrAccessor) != 0 {
                            return false
                        }
                        work.Push(te.prop.value) else { return false }
                    }
                    ei = ei +% 1
                }
            } else {
                return false
            }
        }
        if cell.IsFunctionType(rec.instance_type) {
            home := closure.HomeObject(&oh, idx)
            work.Push(home) else { return false }
            k := closure.CaptureCount(&oh, idx)
            var cj: u32 = 0
            for cj < k {
                cap_w := closure.LoadCapture(&oh, idx, k, cj)
                work.Push(cap_w) else { return false }
                cj = cj +% 1
            }
        }
    }
    return true
}

/// Convenience wrapper for `VerifyPublicClosureWith` using a sub-arena of `env.scratch`.
export VerifyPublicClosure(env: mut runtime.Env, root: word.Value): bool {
    var sc := env.scratch.Sub() else {
        return false
    }
    defer sc.Free()
    return VerifyPublicClosureWith(env, &sc, root)
}

/// `ShareValue` returning `ShareStats` (used by A8 O(1)-on-already-public tests and H7 step verification).
export ShareValueWithStats(
    env: mut runtime.Env,
    x: word.Value,
    stats: mut ShareStats,
): word.Value {
    if !word.IsReference(x) {
        stats.visited_cells = 1
        return x
    }
    x_idx := word.RefIndex(x)
    if (env.s.bt.CellLoadGc(env.s.c, x_idx, cage.CellHeaderBytes) & cage.GcPublic) != 0 {
        stats.visited_cells = 1
        return x
    }
    pt := runtime.ReserveTopWith(env, [x][..]) else {
        return word.Exc
    }
    defer runtime.Release(env, pt)
    var unused := verify.PublicChecksums.New(env.scratch)
    defer unused.Done()
    var no_fault := ShareAllocFault(enabled: false, countdown: 0, checks: 0, triggered: 0)
    return ShareValueImpl(env, pt.Load(&*env.vs, 0), false, mut unused, mut no_fault, mut *stats)
}

/// `ShareValue` with deterministic allocation-failure injection (`A6` Mode 2 testing).
export ShareValueWithAllocFault(
    env: mut runtime.Env,
    x: word.Value,
    fault: mut ShareAllocFault,
    stats: mut ShareStats,
): word.Value {
    pt := runtime.ReserveTopWith(env, [x][..]) else {
        return word.Exc
    }
    defer runtime.Release(env, pt)
    var unused := verify.PublicChecksums.New(env.scratch)
    defer unused.Done()
    return ShareValueImpl(env, pt.Load(&*env.vs, 0), false, mut unused, mut *fault, mut *stats)
}

/// Runs `ShareValueWithStats` and records publication checksums (`HV1`) for all newly published cells into `pub_sums`.
export ShareValueRecorded(
    env: mut runtime.Env,
    x: word.Value,
    pub_sums: mut verify.PublicChecksums,
    stats: mut ShareStats,
): word.Value {
    var no_fault := ShareAllocFault(enabled: false, countdown: 0, checks: 0, triggered: 0)
    return ShareValueImpl(env, x, true, mut *pub_sums, mut no_fault, mut *stats)
}

/// Publishes a newly constructed `isolated` function cell (`f_iso`) whose captures, `HomeObject`, and own properties
/// (`length`, `name`, `prototype`) are already primitives or `GcPublic` references, and whose shape is already frozen
/// with `owner == 0` and `realm_subspace == 0`.
export PublishIsolatedCell(env: mut runtime.Env, f_iso: word.Value): word.Value {
    if !word.IsObject(f_iso) {
        return runtime.InternalIn(env)
    }
    t := runtime.ReserveTopWith(env, [f_iso][..]) else {
        return word.Exc
    }
    defer runtime.Release(env, t)

    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()

    idx0 := word.RefIndex(t.Load(&*env.vs, 0))
    sid := env.s.bt.CellLoadShapeId(env.s.c, idx0, cage.ObjectHeaderBytes)
    rec := env.ss.GetShape(sid)
    osz := cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))
    var entries := List[halo.PublishEntry].New(&sc)
    entries.Push(halo.PublishEntry(idx: idx0, size_bytes: osz, is_string: false, is_slice: false, slice_parent: 0)) else {
        _ = entries.Done()
        return runtime.InternalIn(env)
    }
    defer {
        _ = entries.Done()
    }
    no_slots: [0]halo.PublishRefSlot = []
    _ = RunShareStep3(env, &sc, mut entries, no_slots[..]) else {
        return runtime.InternalIn(env)
    }
    for e in entries.Items() {
        blk := e.idx >> 12
        st := env.s.bt.LoadState(blk)
        if st == trusted.BlockStateOldPrivate || st == trusted.BlockStateMixed {
            if !env.cycle.pub_starts.EnsureBlock(blk) {
                return runtime.InternalIn(env)
            }
        }
    }
    backstop := env.s.bctx.BackstopEnabled()
    pub_cycle := env.cycle.ActivePublicCycle()
    hp := roots.Heap.New(mut *env.s.agent_cx, env.pk) else {
        return runtime.InternalIn(env)
    }
    pub_gc := env.cycle.pub_gc
    no_plans: [0]FreezePlan = []
    _ = SharePass2WithOptions(&hp, env.s.c, mut *env.s.bt, mut env.cycle.pub_starts, no_plans[..], entries.Items(), backstop, pub_gc, pub_cycle)
    if (env.s.agent_cx.flags & cx.FlagChecking) != 0 && !VerifyPublicClosure(env, t.Load(&*env.vs, 0)) {
        return runtime.InternalIn(env)
    }
    return t.Load(&*env.vs, 0)
}

ShareValueImpl(
    env: mut runtime.Env,
    x: word.Value,
    record_checksums: bool,
    pub_sums: mut verify.PublicChecksums,
    fault: mut ShareAllocFault,
    stats: mut ShareStats,
): word.Value {
    // A8 fast path: primitive or already-public cell -> O(1), 1 cell visited, 0 allocations.
    if !word.IsReference(x) {
        stats.visited_cells = 1
        return x
    }
    x_idx := word.RefIndex(x)
    if (env.s.bt.CellLoadGc(env.s.c, x_idx, cage.CellHeaderBytes) & cage.GcPublic) != 0 {
        stats.visited_cells = 1
        return x
    }

    t := runtime.ReserveTopWith(env, [x, word.Undefined, word.Undefined, word.Undefined][..]) else {
        return word.Exc
    }
    defer runtime.Release(env, t)

    var sc := env.scratch.Sub() else {
        return runtime.InternalIn(env)
    }
    defer sc.Free()

    var metas := List[DiscoveredMeta].New(&sc)
    defer {
        _ = metas.Done()
    }
    if !Pass1CheckAndPrepare(env, &sc, &t, mut metas, mut *fault, mut *stats) {
        return word.Exc
    }

    if !CheckAllocFault(mut *fault) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "memory limit exceeded building publish list")
    }
    var entries := List[halo.PublishEntry].New(&sc)
    defer {
        _ = entries.Done()
    }
    var ref_slots := List[halo.PublishRefSlot].New(&sc)
    defer {
        _ = ref_slots.Done()
    }
    var freeze_plans := List[FreezePlan].New(&sc)
    defer {
        _ = freeze_plans.Done()
    }
    var root_entry_idx := -1
    if !BuildPublishList(env, &sc, &t, metas.Items(), mut entries, mut ref_slots, mut freeze_plans, mut root_entry_idx) {
        return runtime.InternalIn(env)
    }

    // Step 3: copy nursery cells into PC2 public blocks (or string shortcut with 0 collections), plus GcLarge relocation.
    if !CheckAllocFault(mut *fault) {
        return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "memory limit exceeded during public copy")
    }
    out3 := RunShareStep3(env, &sc, mut entries, ref_slots.Items()) else {
        return runtime.InternalIn(env)
    }
    stats.step3 = out3

    // Refresh `freeze_plans` cell indexes in case Step 3's nursery collection moved any objects to PC2 public blocks.
    if out3.collections > 0 {
        freeze_plans.Clear()
        for mi in 0..metas.Items().Len() {
            m := metas.Items()[mi]
            if m.is_object && m.frozen_sid != m.orig_sid {
                nval := runtime.ItemIn(env, &t, SlotNodes, Trunc[u32](mi))
                nidx := word.RefIndex(nval)
                rec := env.ss.GetShape(m.orig_sid)
                osz := cell.ObjectCellSize(u32(rec.internal_words), u32(rec.inline_cap))
                freeze_plans.Push(FreezePlan(idx: nidx, size_bytes: osz, frozen_sid: m.frozen_sid)) else {
                    return runtime.InternalIn(env)
                }
            }
        }
    }

    // Pre-reserve any `OldPrivate` / `Mixed` blocks in `pub_starts` before Pass 2 (`&roots.Heap`), so Pass 2 never
    // needs to allocate Arena storage while setting `GcPublic | GcPinned`.
    for e in entries.Items() {
        blk := e.idx >> 12
        st := env.s.bt.LoadState(blk)
        if st == trusted.BlockStateOldPrivate || st == trusted.BlockStateMixed {
            if !CheckAllocFault(mut *fault) {
                return runtime.ThrowIn(env, runtime.ErrorKind.RangeError, "memory limit exceeded reserving mixed starts")
            }
            if !env.cycle.pub_starts.EnsureBlock(blk) {
                return runtime.InternalIn(env)
            }
        }
    }

    // Pass 2: mint `&roots.Heap` and commit frozen shapes + `GcPublic | GcPinned` + release fence with NO allocation.
    backstop := env.s.bctx.BackstopEnabled()
    pub_cycle := env.cycle.ActivePublicCycle()
    hp := roots.Heap.New(mut *env.s.agent_cx, env.pk) else {
        return runtime.InternalIn(env)
    }
    pub_gc := env.cycle.pub_gc
    stats.committed_cells = SharePass2WithOptions(&hp, env.s.c, mut *env.s.bt, mut env.cycle.pub_starts, freeze_plans.Items(), entries.Items(), backstop, pub_gc, pub_cycle)

    if record_checksums {
        for e in entries.Items() {
            _ = pub_sums.RecordCell(env.s.c, &*env.s.bt, env.ss.Table(), env.types, e.idx)
        }
    }

    var res := t.Load(&*env.vs, SlotRoot)
    if metas.Items().Len() > 0 {
        m0 := metas.Items()[0]
        if m0.is_string {
            if root_entry_idx >= 0 {
                res = word.EncodeStringUnchecked(entries.Items()[root_entry_idx].idx)
            } else {
                res = runtime.ItemIn(env, &t, SlotNodes, 0)
            }
        } else if m0.is_bigint && root_entry_idx >= 0 {
            res = word.EncodeBigIntUnchecked(entries.Items()[root_entry_idx].idx)
        }
    }
    t.Store(mut *env.vs, SlotRoot, res)
    if (env.s.agent_cx.flags & cx.FlagChecking) != 0 && !VerifyPublicClosure(env, t.Load(&*env.vs, SlotRoot)) {
        return runtime.InternalIn(env)
    }
    return t.Load(&*env.vs, SlotRoot)
}

/// Publishes `x` via `ShareValue` and returns a `PublicRef` if `x` is a shareable
/// heap reference (`Object`, `String`, `Symbol`, `BigInt`) whose cell now carries `GcPublic`.
/// Returns `none` for primitives, non-references, or unshareable graphs (leaving `TypeError` pending on `env`).
/// This is the ONLY exported constructor of `PublicRef`.
export PublishToPublicRef(env: mut runtime.Env, x: word.Value): ?PublicRef {
    if !word.IsReference(x) {
        return none
    }
    pub := ShareValue(env, x)
    if word.IsSentinel(pub) || !word.IsReference(pub) {
        return none
    }
    p_idx := word.RefIndex(pub)
    if p_idx == 0 {
        return none
    }
    if (env.s.bt.CellLoadGc(env.s.c, p_idx, cage.CellHeaderBytes) & cage.GcPublic) == 0 {
        return none
    }
    p_tag := Trunc[u16](pub >> 48)
    if p_tag < word.TagObject || p_tag > word.TagBigInt {
        return none
    }
    return some(PublicRef(tag: p_tag, idx: p_idx))
}

/// Validates a same-cluster NaN-boxed public reference word against `ClusterBlockMeta` and wraps it as `PublicRef` (`A27`).
/// Used when forwarding `PublishToPublicRef`-produced words across an agent's internal `SvcPipe`.
export VerifyClusterPublicFromSvc(cm: &trusted.ClusterBlockMeta, raw_word: u64): ?PublicRef {
    if !word.IsReference(raw_word) {
        return none
    }
    p_idx := word.RefIndex(raw_word)
    if p_idx < Trunc[u32](cage.NullRegionSize >> 3) {
        return none
    }
    p_tag := Trunc[u16](raw_word >> 48)
    if p_tag < word.TagObject || p_tag > word.TagBigInt {
        return none
    }
    st := cm.LoadState(p_idx >> 12)
    if st != trusted.BlockStatePublic && st != trusted.BlockStateMixed && st != trusted.BlockStateImage {
        return none
    }
    return some(PublicRef(tag: p_tag, idx: p_idx))
}
