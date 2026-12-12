// Why: ephemeron chains, WeakMap/WeakSet/WeakRef/FinalizationRegistry clearing, and nursery/public weak interactions must converge and clear dead entries reliably.
// What: unit tests covering 1,000-deep forward/reverse WeakMap chains against an oracle, old-space and nursery clearing, SATB obsolete tables, and public weak clearing.
// How: builds deep WeakMap graphs, obsolete tables, and mixed private/public targets and checks fixed-point survival and dead-slot clearing.

import barrier
import cage
import cx
import oct_base.bits
import oct_base.sync
import oct_platform.vm
import stack
import trusted
import word

// Halo unit tests for WK1-WK4 and WK6:
// - WK1/WK2: 1,000-deep WeakMap ephemeron chains in BOTH forward and reverse insertion order
//   (exceeding the 4-round linear budget and exercising the O(entries + edges) key-indexed algorithm),
//   verified against a naive fixed-point oracle.
// - WK3: old-space clearing of WeakMap, WeakSet, WeakRef, FinalizationRegistry, private vs public symbols,
//   and EvacSlots rewriting across evacuation slices.
// - WK4: nursery collection clearing and 1,000-deep reverse ephemeron chain in from-space.

const TestSymLayout: u16 = 136

struct WeakTestShapes {
    ord: u32
    wm: u32
    ws: u32
    wr: u32
    fr: u32
}

view struct WeakHaloSource {
    roots: List[word.Value]
}

impl RootSource for WeakHaloSource {
    RangeCount(&self): u32 {
        return 1
    }

    RangeLen(&self, r: u32): u32 {
        return if r == 0 { Trunc[u32](self.roots.Len()) } else { 0 }
    }

    RangeKind(&self, r: u32): RootKind {
        _ = r
        return RootKind.Globals
    }

    LoadRoot(&self, n: u32): word.Value {
        i := Cast[int](RootIndex(n))
        return if i < self.roots.Len() { self.roots.Items()[i] } else { word.Undefined }
    }

    StoreRoot(mut self, n: u32, w: word.Value) {
        i := Cast[int](RootIndex(n))
        if i < self.roots.Len() {
            self.roots.ItemsMut()[i] = w
        }
    }

    RewriteIndexes(mut self, fw: &Forwarding) {
        _ = fw
    }
}

AllocWeakTestShape(shapes: mut trusted.ShapeTable, inst: u16, internal_words: u8, inline_cap: u8): ?u32 {
    var rec := trusted.InvalidShapeRecord
    rec.instance_type = inst
    rec.internal_words = internal_words
    rec.inline_cap = inline_cap
    rec.prototype = word.Null
    sid := shapes.AllocShape(rec) else {
        return none
    }
    return some(sid)
}

RegisterWeakHaloTypes(shapes: mut trusted.ShapeTable, types: mut trusted.InstanceTypeTable): ?WeakTestShapes {
    val := trusted.FieldKindValue
    raw_k := trusted.FieldKindRaw
    types.Register(trusted.InstanceTypeDesc(
        instance_type: 1,
        fixed_internal_words: 0,
        flags: 0,
        var_count_offset: 0,
        has_word1_refs: 1,
        var_unit: 0,
        var_kind: trusted.VarNone,
        field_kinds: [0; 8],
    )) else { return none }
    types.Register(trusted.InstanceTypeDesc(
        instance_type: WeakMapType,
        fixed_internal_words: 1,
        flags: 0,
        var_count_offset: 0,
        has_word1_refs: 1,
        var_unit: 0,
        var_kind: trusted.VarNone,
        field_kinds: [raw_k, 0, 0, 0, 0, 0, 0, 0],
    )) else { return none }
    types.Register(trusted.InstanceTypeDesc(
        instance_type: WeakSetType,
        fixed_internal_words: 1,
        flags: 0,
        var_count_offset: 0,
        has_word1_refs: 1,
        var_unit: 0,
        var_kind: trusted.VarNone,
        field_kinds: [raw_k, 0, 0, 0, 0, 0, 0, 0],
    )) else { return none }
    types.Register(trusted.InstanceTypeDesc(
        instance_type: WeakRefType,
        fixed_internal_words: 1,
        flags: 0,
        var_count_offset: 0,
        has_word1_refs: 1,
        var_unit: 0,
        var_kind: trusted.VarNone,
        field_kinds: [val, 0, 0, 0, 0, 0, 0, 0],
    )) else { return none }
    types.Register(trusted.InstanceTypeDesc(
        instance_type: FinalizationRegistryType,
        fixed_internal_words: 2,
        flags: 0,
        var_count_offset: 0,
        has_word1_refs: 1,
        var_unit: 0,
        var_kind: trusted.VarNone,
        field_kinds: [val, raw_k, 0, 0, 0, 0, 0, 0],
    )) else { return none }
    types.Register(trusted.InstanceTypeDesc(
        instance_type: Trunc[u16](AnyStoreLayout),
        fixed_internal_words: 2,
        flags: trusted.InstFlagInternalLayout | trusted.InstFlagNoWord1,
        var_count_offset: Trunc[u8](OffStoreCapacity),
        has_word1_refs: 0,
        var_unit: 8,
        var_kind: trusted.VarElements,
        field_kinds: [raw_k, raw_k, 0, 0, 0, 0, 0, 0],
    )) else { return none }
    types.Register(trusted.InstanceTypeDesc(
        instance_type: TestSymLayout,
        fixed_internal_words: 2,
        flags: trusted.InstFlagInternalLayout | trusted.InstFlagNoWord1,
        var_count_offset: 0,
        has_word1_refs: 0,
        var_unit: 0,
        var_kind: trusted.VarNone,
        field_kinds: [raw_k, val, 0, 0, 0, 0, 0, 0],
    )) else { return none }

    ord := AllocWeakTestShape(mut *shapes, 1, 0, 1) else { return none }
    wm := AllocWeakTestShape(mut *shapes, WeakMapType, 1, 0) else { return none }
    ws := AllocWeakTestShape(mut *shapes, WeakSetType, 1, 0) else { return none }
    wr := AllocWeakTestShape(mut *shapes, WeakRefType, 1, 0) else { return none }
    fr := AllocWeakTestShape(mut *shapes, FinalizationRegistryType, 2, 0) else { return none }
    return some(WeakTestShapes(ord: ord, wm: wm, ws: ws, wr: wr, fr: fr))
}

AllocOldObj(c: &cage.Cage, tbl: &vm.ReservationTable, pool: &trusted.TrustedPool, bt: mut trusted.BlockTable, chunks: mut ChunkPool, old: mut OldAllocator, agent_cx: &cx.Cx, shape: u32, bytes: u64): u32 {
    idx := old.AllocOld(c, tbl, pool, mut *bt, mut *chunks, agent_cx, bytes, shape, 0, none) else { return 0 }
    _ = bt.CellStoreRef32(c, idx, bytes, cage.OffElements, 0)
    _ = bt.CellStoreRef32(c, idx, bytes, cage.OffOverflow, 0)
    var off := cage.ObjectHeaderBytes
    for off < bytes {
        _ = bt.CellStoreValue(c, idx, bytes, off, word.Undefined)
        off = off +% 8
    }
    return idx
}

AllocNurseryObj(n: mut Nursery, c: &cage.Cage, tbl: &vm.ReservationTable, pool: &trusted.TrustedPool, bt: mut trusted.BlockTable, chunks: mut ChunkPool, agent_cx: mut cx.Cx, shape: u32, bytes: u64): u32 {
    idx := n.AllocCell(c, tbl, pool, mut *bt, mut *chunks, mut *agent_cx, bytes, shape, 0, 0, none) else { return 0 }
    _ = bt.CellStoreRef32(c, idx, bytes, cage.OffElements, 0)
    _ = bt.CellStoreRef32(c, idx, bytes, cage.OffOverflow, 0)
    var off := cage.ObjectHeaderBytes
    for off < bytes {
        _ = bt.CellStoreValue(c, idx, bytes, off, word.Undefined)
        off = off +% 8
    }
    return idx
}

BuildOldWeakTable(
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    pool: &trusted.TrustedPool,
    bt: mut trusted.BlockTable,
    chunks: mut ChunkPool,
    old: mut OldAllocator,
    large: mut LargeAllocator,
    agent_cx: &cx.Cx,
    owner: u32,
    kind_tag: u8,
    ecap: u32,
    stride: u32,
): u32 {
    slots := WSlotBuckets +% (2 *% ecap) +% (stride *% ecap)
    bytes := StoreHeaderBytes +% (u64(slots) << 3)
    t_idx: u32 = if ClassifySize(bytes) == SizeClass.Large {
        large.AllocLarge(c, tbl, pool, mut *bt, mut *chunks, agent_cx, bytes, AnyStoreLayout, kind_tag, false, none) else { return 0 }
    } else {
        old.AllocOld(c, tbl, pool, mut *bt, mut *chunks, agent_cx, bytes, AnyStoreLayout, kind_tag, none) else { return 0 }
    }
    _ = bt.CellStoreRef32(c, t_idx, bytes, 8, slots)
    _ = bt.CellStoreRef32(c, t_idx, bytes, OffStoreCapacity, slots)
    _ = bt.CellStoreRef32(c, t_idx, bytes, 16, 0)
    _ = bt.CellStoreRef32(c, t_idx, bytes, OffTableOwner, owner)
    var s: u32 = 0
    first_entry := WeakEntrySlot(ecap, stride, 0)
    for s < slots {
        v := if s < WSlotBuckets { word.BoxInt32(0) } else if s < first_entry { word.BoxInt32(WEmptyBucket) } else { word.Undefined }
        _ = bt.CellStoreValue(c, t_idx, bytes, WeakSlotOff(s), v)
        s = s +% 1
    }
    _ = bt.CellStoreRef32(c, owner, cage.ObjectHeaderBytes, cage.OffElements, t_idx)
    return t_idx
}

BuildNurseryWeakTable(
    n: mut Nursery,
    c: &cage.Cage,
    tbl: &vm.ReservationTable,
    pool: &trusted.TrustedPool,
    bt: mut trusted.BlockTable,
    chunks: mut ChunkPool,
    agent_cx: mut cx.Cx,
    owner: u32,
    kind_tag: u8,
    ecap: u32,
    stride: u32,
): u32 {
    slots := WSlotBuckets +% (2 *% ecap) +% (stride *% ecap)
    bytes := StoreHeaderBytes +% (u64(slots) << 3)
    t_idx := n.AllocCell(c, tbl, pool, mut *bt, mut *chunks, mut *agent_cx, bytes, AnyStoreLayout, kind_tag, 0, none) else { return 0 }
    _ = bt.CellStoreRef32(c, t_idx, bytes, 8, slots)
    _ = bt.CellStoreRef32(c, t_idx, bytes, OffStoreCapacity, slots)
    _ = bt.CellStoreRef32(c, t_idx, bytes, 16, 0)
    _ = bt.CellStoreRef32(c, t_idx, bytes, OffTableOwner, owner)
    var s: u32 = 0
    first_entry := WeakEntrySlot(ecap, stride, 0)
    for s < slots {
        v := if s < WSlotBuckets { word.BoxInt32(0) } else if s < first_entry { word.BoxInt32(WEmptyBucket) } else { word.Undefined }
        _ = bt.CellStoreValue(c, t_idx, bytes, WeakSlotOff(s), v)
        s = s +% 1
    }
    _ = bt.CellStoreRef32(c, owner, cage.ObjectHeaderBytes, cage.OffElements, t_idx)
    return t_idx
}

SetWeakMapEntryAt(c: &cage.Cage, bt: &trusted.BlockTable, tbl: u32, ecap: u32, slot_i: u32, key: word.Value, val: word.Value, key_hash: u32) {
    slots := WSlotBuckets +% (2 *% ecap) +% (WStrideMap *% ecap)
    bytes := StoreHeaderBytes +% (u64(slots) << 3)
    es := WeakEntrySlot(ecap, WStrideMap, slot_i)
    _ = bt.CellStoreValue(c, tbl, bytes, WeakSlotOff(es), key)
    _ = bt.CellStoreValue(c, tbl, bytes, WeakSlotOff(es +% 1), val)
    _ = bt.CellStoreValue(c, tbl, bytes, WeakSlotOff(es +% 2), word.BoxInt32(bits.U32AsI32(key_hash)))
    mask := ecap *% 2 -% 1
    var b := key_hash & mask
    for _ in 0..Cast[int](ecap *% 2) {
        bw := bt.CellLoadValue(c, tbl, bytes, WeakSlotOff(WSlotBuckets +% b))
        if word.IsInt32(bw) && word.UnboxInt32(bw) == WEmptyBucket {
            _ = bt.CellStoreValue(c, tbl, bytes, WeakSlotOff(WSlotBuckets +% b), word.BoxInt32(Trunc[i32](u64(slot_i))))
            break
        }
        b = (b +% 1) & mask
    }
    cur_used := bt.CellLoadValue(c, tbl, bytes, WeakSlotOff(WSlotUsed))
    cur_live := bt.CellLoadValue(c, tbl, bytes, WeakSlotOff(WSlotLive))
    u := if word.IsInt32(cur_used) { Cast[u32](word.UnboxInt32(cur_used)) } else { 0 }
    l := if word.IsInt32(cur_live) { Cast[u32](word.UnboxInt32(cur_live)) } else { 0 }
    if slot_i + 1 > u {
        _ = bt.CellStoreValue(c, tbl, bytes, WeakSlotOff(WSlotUsed), word.BoxInt32(Trunc[i32](u64(slot_i + 1))))
    }
    _ = bt.CellStoreValue(c, tbl, bytes, WeakSlotOff(WSlotLive), word.BoxInt32(Trunc[i32](u64(l + 1))))
}

test "WK2: 1000-deep ephemeron chain in both forward and reverse order matches naive oracle" (sys: &System) {
    for reverse in [false, true] {
        var tbl := vm.ReservationTable.New(sys.arena)
        defer tbl.Close()
        var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
        defer c.Release(mut tbl)
        var ts := try trusted.TrustedSpace.New(sys.arena, mut tbl, 1, 16_777_216)
        defer { _ = ts.Teardown(mut tbl) }
        var pool := trusted.TrustedPool.New(mut ts, &tbl)
        defer pool.Close()
        var bt := try trusted.BlockTable.New(4096, 256)
        defer bt.Release(&pool)
        var chunks := ChunkPool.New(sys.arena, &c)
        defer chunks.Close()
        var shapes := try trusted.ShapeTable.New(4096, 16)
        defer shapes.Release()
        var types := try trusted.InstanceTypeTable.NewDefault()
        defer types.Release()
        ts_shapes := RegisterWeakHaloTypes(mut shapes, mut types) else {
            Assert(false)
            return
        }

        var agent_cx := cx.NewCx()
        agent_cx.agent_id = 1
        agent_cx.cage_base = c.ObjBase()
        var bctx := try barrier.BarrierContext.New(sys.arena, &pool, mut agent_cx)
        defer bctx.Release()
        var old := OldAllocator.New(sys.arena, 1, 1)
        defer old.Close()
        var large := LargeAllocator.New(sys.arena, 1, 1)
        defer large.Close()
        var cycle := try OldCycle.New(sys.arena, &pool, 1, 1, trusted.DefaultMarkWorklistEntries)
        defer cycle.Release()
        cycle.SetEvacBudget(0)
        var n := Nursery.New(sys.arena, 1)
        defer n.Forget()
        var vs := try stack.VmStack.New(65_536, 65_536)
        defer vs.Release()
        var ct := try trusted.CodeTable.New(64, 16)
        defer ct.Release()
        var trem := TrustedRemembered.New(sys.arena)
        defer trem.Close()

        // Create WeakMap + 1000 chain nodes + 50 dead-chain nodes.
        wm := AllocOldObj(&c, &tbl, &pool, mut bt, mut chunks, mut old, &agent_cx, ts_shapes.wm, 24)
        ecap: u32 = 2048
        w_tbl := BuildOldWeakTable(&c, &tbl, &pool, mut bt, mut chunks, mut old, mut large, &agent_cx, wm, WeakTableKindMap, ecap, WStrideMap)
        Assert(wm != 0 && w_tbl != 0)

        chain_len := 1000
        var nodes := List[u32].New(sys.arena)
        for _ in 0..(chain_len + 1) {
            obj := AllocOldObj(&c, &tbl, &pool, mut bt, mut chunks, mut old, &agent_cx, ts_shapes.ord, 24)
            Assert(obj != 0)
            try nodes.Push(obj)
        }
        var dead_nodes := List[u32].New(sys.arena)
        for _ in 0..50 {
            obj := AllocOldObj(&c, &tbl, &pool, mut bt, mut chunks, mut old, &agent_cx, ts_shapes.ord, 24)
            Assert(obj != 0)
            try dead_nodes.Push(obj)
        }

        // Insert live chain edges (k[i] -> k[i+1]) in either forward or reverse order.
        var slot: u32 = 0
        for step in 0..chain_len {
            i := if reverse { chain_len - 1 - step } else { step }
            SetWeakMapEntryAt(&c, &bt, w_tbl, ecap, slot, word.EncodeObjectUnchecked(nodes.Items()[i]), word.EncodeObjectUnchecked(nodes.Items()[i + 1]), Trunc[u32](Cast[u64](i + 1)))
            slot = slot +% 1
        }
        // Insert dead chain edges (unreachable dead_nodes[0]).
        for i in 0..49 {
            SetWeakMapEntryAt(&c, &bt, w_tbl, ecap, slot, word.EncodeObjectUnchecked(dead_nodes.Items()[i]), word.EncodeObjectUnchecked(dead_nodes.Items()[i + 1]), Trunc[u32](Cast[u64](5000 + i)))
            slot = slot +% 1
        }

        // Root only `wm` and `nodes[0]`.
        var src := WeakHaloSource(roots: List[word.Value].New(sys.arena))
        try src.roots.Push(word.EncodeObjectUnchecked(wm))
        try src.roots.Push(word.EncodeObjectUnchecked(nodes.Items()[0]))

        var parts := NurseryParts(
            c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, old: mut old,
            bctx: mut bctx, agent_cx: mut agent_cx, layouts: Layouts(shapes: &shapes, types: &types),
            state: none, cycle: mut cycle, large: mut large,
        )
        var roots := NurseryRoots[WeakHaloSource](vs: mut vs, code_table: &ct, source: mut src, trusted_rem: mut trem)
        Assert(n.StartMarking(sys.arena, mut parts, mut roots))
        Assert(MarkStep(mut parts, Unbounded))
        Assert(FinishMarking(mut parts))

        // Naive fixed-point oracle: starting from {wm, nodes[0]}, only nodes[0..1000] are reachable, dead_nodes are not.
        for i in 0..(chain_len + 1) {
            Assert(parts.bt.HasMarkBit(nodes.Items()[i]))
        }
        for i in 0..50 {
            Assert(!parts.bt.HasMarkBit(dead_nodes.Items()[i]))
        }
        // Dead entries must have been cleared by WK3 before sweep!
        td := ReadWeakTableDesc(&c, &*parts.bt, w_tbl, WStrideMap, OldLimit(&*parts.bt, w_tbl)) else {
            Assert(false)
            return
        }
        Assert(WeakLiveCount(&c, &*parts.bt, &td) == Trunc[u32](Cast[u64](chain_len)))
        FinishSweep(mut parts)
    }
}

test "WK3 & WK6: old-space WeakRef, WeakSet, FinalizationRegistry, private vs public Symbol, and EvacSlots" (sys: &System) {
    var tbl := vm.ReservationTable.New(sys.arena)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(sys.arena, mut tbl, 1, 16_777_216)
    defer { _ = ts.Teardown(mut tbl) }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(4096, 256)
    defer bt.Release(&pool)
    var chunks := ChunkPool.New(sys.arena, &c)
    defer chunks.Close()
    var shapes := try trusted.ShapeTable.New(4096, 16)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    ts_shapes := RegisterWeakHaloTypes(mut shapes, mut types) else {
        Assert(false)
        return
    }

    var agent_cx := cx.NewCx()
    agent_cx.agent_id = 1
    agent_cx.cage_base = c.ObjBase()
    var bctx := try barrier.BarrierContext.New(sys.arena, &pool, mut agent_cx)
    defer bctx.Release()
    var old := OldAllocator.New(sys.arena, 1, 1)
    defer old.Close()
    var large := LargeAllocator.New(sys.arena, 1, 1)
    defer large.Close()
    var cycle := try OldCycle.New(sys.arena, &pool, 1, 1, trusted.DefaultMarkWorklistEntries)
    defer cycle.Release()
    var n := Nursery.New(sys.arena, 1)
    defer n.Forget()
    var vs := try stack.VmStack.New(65_536, 65_536)
    defer vs.Release()
    var ct := try trusted.CodeTable.New(64, 16)
    defer ct.Release()
    var trem := TrustedRemembered.New(sys.arena)
    defer trem.Close()

    live_target := AllocOldObj(&c, &tbl, &pool, mut bt, mut chunks, mut old, &agent_cx, ts_shapes.ord, 24)
    dead_target := AllocOldObj(&c, &tbl, &pool, mut bt, mut chunks, mut old, &agent_cx, ts_shapes.ord, 24)
    held_obj := AllocOldObj(&c, &tbl, &pool, mut bt, mut chunks, mut old, &agent_cx, ts_shapes.ord, 24)
    cb_obj := AllocOldObj(&c, &tbl, &pool, mut bt, mut chunks, mut old, &agent_cx, ts_shapes.ord, 24)

    // Private pinned symbol (BlockFlagPinnedOnly) and public pinned symbol (BlockStatePublic).
    var pin_alloc := PinnedSymbolAllocator.New(sys.arena, 1, 1)
    defer pin_alloc.Close()
    priv_sym_dead := try pin_alloc.AllocPinned(&c, &tbl, &pool, mut bt, mut chunks, mut old.pinned_credit, &agent_cx, 24, u32(TestSymLayout), 0, none)
    _ = bt.CellStoreValue(&c, priv_sym_dead, 24, 16, word.Undefined)
    var pub_alloc := PublicBlockAllocator.New(sys.arena, 1)
    defer pub_alloc.Close()
    pub_sym := try pub_alloc.AllocPublic(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 24, u32(TestSymLayout), 0, true, none)
    _ = bt.CellStoreValue(&c, pub_sym, 24, 16, word.Undefined)

    wr_live := AllocOldObj(&c, &tbl, &pool, mut bt, mut chunks, mut old, &agent_cx, ts_shapes.wr, 24)
    _ = bt.CellStoreValue(&c, wr_live, WeakRefMinBytes, OffWeakRefTarget, word.EncodeObjectUnchecked(live_target))
    wr_dead := AllocOldObj(&c, &tbl, &pool, mut bt, mut chunks, mut old, &agent_cx, ts_shapes.wr, 24)
    _ = bt.CellStoreValue(&c, wr_dead, WeakRefMinBytes, OffWeakRefTarget, word.EncodeObjectUnchecked(dead_target))
    wr_pub := AllocOldObj(&c, &tbl, &pool, mut bt, mut chunks, mut old, &agent_cx, ts_shapes.wr, 24)
    _ = bt.CellStoreValue(&c, wr_pub, WeakRefMinBytes, OffWeakRefTarget, word.EncodeSymbolUnchecked(pub_sym))
    wr_priv := AllocOldObj(&c, &tbl, &pool, mut bt, mut chunks, mut old, &agent_cx, ts_shapes.wr, 24)
    _ = bt.CellStoreValue(&c, wr_priv, WeakRefMinBytes, OffWeakRefTarget, word.EncodeSymbolUnchecked(priv_sym_dead))

    fr := AllocOldObj(&c, &tbl, &pool, mut bt, mut chunks, mut old, &agent_cx, ts_shapes.fr, FrMinBytes)
    _ = bt.CellStoreValue(&c, fr, FrMinBytes, OffFrCallback, word.EncodeObjectUnchecked(cb_obj))
    _ = bt.CellStoreValue(&c, fr, FrMinBytes, OffFrMeta, 0)
    fr_slots := FrSlotEntries +% (FrStride *% 4)
    fr_bytes := StoreHeaderBytes +% (u64(fr_slots) << 3)
    fr_tbl := old.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, fr_bytes, AnyStoreLayout, WeakTableKindFr, none) else {
        Assert(false)
        return
    }
    _ = bt.CellStoreRef32(&c, fr_tbl, fr_bytes, 8, fr_slots)
    _ = bt.CellStoreRef32(&c, fr_tbl, fr_bytes, OffStoreCapacity, fr_slots)
    _ = bt.CellStoreRef32(&c, fr_tbl, fr_bytes, 16, 0)
    _ = bt.CellStoreRef32(&c, fr_tbl, fr_bytes, OffTableOwner, fr)
    _ = bt.CellStoreRef32(&c, fr, cage.ObjectHeaderBytes, cage.OffElements, fr_tbl)
    _ = bt.CellStoreValue(&c, fr_tbl, fr_bytes, WeakSlotOff(FrSlotUsed), word.BoxInt32(1))
    _ = bt.CellStoreValue(&c, fr_tbl, fr_bytes, WeakSlotOff(FrSlotActive), word.BoxInt32(1))
    es := FrEntrySlot(0)
    _ = bt.CellStoreValue(&c, fr_tbl, fr_bytes, WeakSlotOff(es), word.EncodeObjectUnchecked(dead_target))
    _ = bt.CellStoreValue(&c, fr_tbl, fr_bytes, WeakSlotOff(es +% 1), word.EncodeObjectUnchecked(held_obj))
    _ = bt.CellStoreValue(&c, fr_tbl, fr_bytes, WeakSlotOff(es +% 2), word.EncodeSymbolUnchecked(priv_sym_dead))
    _ = bt.CellStoreValue(&c, fr_tbl, fr_bytes, WeakSlotOff(es +% 3), word.BoxInt32(FrStateLive))
    for s in 1..4 {
        es_f := FrEntrySlot(Trunc[u32](Cast[u64](s)))
        _ = bt.CellStoreValue(&c, fr_tbl, fr_bytes, WeakSlotOff(es_f), word.Undefined)
        _ = bt.CellStoreValue(&c, fr_tbl, fr_bytes, WeakSlotOff(es_f +% 1), word.Undefined)
        _ = bt.CellStoreValue(&c, fr_tbl, fr_bytes, WeakSlotOff(es_f +% 2), word.Undefined)
        _ = bt.CellStoreValue(&c, fr_tbl, fr_bytes, WeakSlotOff(es_f +% 3), word.BoxInt32(FrStateFree))
    }

    var src := WeakHaloSource(roots: List[word.Value].New(sys.arena))
    try src.roots.Push(word.EncodeObjectUnchecked(live_target))
    try src.roots.Push(word.EncodeObjectUnchecked(wr_live))
    try src.roots.Push(word.EncodeObjectUnchecked(wr_dead))
    try src.roots.Push(word.EncodeObjectUnchecked(wr_pub))
    try src.roots.Push(word.EncodeObjectUnchecked(wr_priv))
    try src.roots.Push(word.EncodeObjectUnchecked(fr))

    // Run full evacuation cycle (`evacuate-all`) as well so surviving WeakRef / FR heldValue slots get rewritten!
    agent_cx.stress = StressEvacuateAll
    var parts := NurseryParts(
        c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, old: mut old,
        bctx: mut bctx, agent_cx: mut agent_cx, layouts: Layouts(shapes: &shapes, types: &types),
        state: none, cycle: mut cycle, large: mut large,
    )
    var roots := NurseryRoots[WeakHaloSource](vs: mut vs, code_table: &ct, source: mut src, trusted_rem: mut trem)
    Assert(n.RunOldCycle(sys.arena, mut parts, mut roots))

    // Verify dead_target & priv_sym_dead WeakRefs were cleared, while live_target & public symbol WeakRefs survived!
    new_wr_live := word.RefIndex(src.roots.Items()[1])
    new_wr_dead := word.RefIndex(src.roots.Items()[2])
    new_wr_pub := word.RefIndex(src.roots.Items()[3])
    new_wr_priv := word.RefIndex(src.roots.Items()[4])
    new_live_target := word.RefIndex(src.roots.Items()[0])
    new_fr := word.RefIndex(src.roots.Items()[5])

    Assert(parts.bt.CellLoadValue(&c, new_wr_live, WeakRefMinBytes, OffWeakRefTarget) == word.EncodeObjectUnchecked(new_live_target))
    Assert(parts.bt.CellLoadValue(&c, new_wr_dead, WeakRefMinBytes, OffWeakRefTarget) == word.Undefined)
    Assert(parts.bt.CellLoadValue(&c, new_wr_pub, WeakRefMinBytes, OffWeakRefTarget) == word.EncodeSymbolUnchecked(pub_sym))
    Assert(parts.bt.CellLoadValue(&c, new_wr_priv, WeakRefMinBytes, OffWeakRefTarget) == word.Undefined)

    // Verify FinalizationRegistry transitioned dead_target to FrStatePending, retained moved held_obj, cleared dead token, and queued cleanup!
    meta := parts.bt.CellLoadValue(&c, new_fr, FrMinBytes, OffFrMeta)
    Assert(Trunc[u32](meta & FrPendingMask) == 1 && (meta & FrQueuedBit) != 0)
    Assert(parts.cycle.PendingCleanupCount() == 1)
    var cleanups := List[u32].New(sys.arena)
    parts.cycle.TakePendingCleanups(mut cleanups)
    Assert(cleanups.Len() == 1 && cleanups.Items()[0] == new_fr)
    new_fr_tbl := parts.bt.CellLoadRef32(&c, new_fr, cage.ObjectHeaderBytes, cage.OffElements)
    Assert(parts.bt.CellLoadRef32(&c, new_fr_tbl, fr_bytes, OffTableOwner) == new_fr)
    Assert(parts.bt.CellLoadValue(&c, new_fr_tbl, fr_bytes, WeakSlotOff(es)) == word.Undefined)
    Assert(parts.bt.CellLoadValue(&c, new_fr_tbl, fr_bytes, WeakSlotOff(es +% 2)) == word.Undefined)
    Assert(parts.bt.CellLoadValue(&c, new_fr_tbl, fr_bytes, WeakSlotOff(es +% 3)) == word.BoxInt32(FrStatePending))
    new_held := parts.bt.CellLoadValue(&c, new_fr_tbl, fr_bytes, WeakSlotOff(es +% 1))
    Assert(word.IsObject(new_held) && word.RefIndex(new_held) != held_obj && parts.bt.HasStartBit(word.RefIndex(new_held)))
}

test "WK4: nursery 80-deep reverse ephemeron chain converges in key-indexed mode and clears dead chain" (sys: &System) {
    var tbl := vm.ReservationTable.New(sys.arena)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(sys.arena, mut tbl, 1, 16_777_216)
    defer { _ = ts.Teardown(mut tbl) }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(4096, 256)
    defer bt.Release(&pool)
    var chunks := ChunkPool.New(sys.arena, &c)
    defer chunks.Close()
    var shapes := try trusted.ShapeTable.New(4096, 16)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    ts_shapes := RegisterWeakHaloTypes(mut shapes, mut types) else {
        Assert(false)
        return
    }

    var agent_cx := cx.NewCx()
    agent_cx.agent_id = 1
    agent_cx.cage_base = c.ObjBase()
    var bctx := try barrier.BarrierContext.New(sys.arena, &pool, mut agent_cx)
    defer bctx.Release()
    var old := OldAllocator.New(sys.arena, 1, 1)
    defer old.Close()
    var large := LargeAllocator.New(sys.arena, 1, 1)
    defer large.Close()
    var cycle := try OldCycle.New(sys.arena, &pool, 1, 1, trusted.DefaultMarkWorklistEntries)
    defer cycle.Release()
    var n := Nursery.New(sys.arena, 1)
    defer n.Forget()
    var vs := try stack.VmStack.New(65_536, 65_536)
    defer vs.Release()
    var ct := try trusted.CodeTable.New(64, 16)
    defer ct.Release()
    var trem := TrustedRemembered.New(sys.arena)
    defer trem.Close()

    wm := AllocNurseryObj(mut n, &c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, ts_shapes.wm, 24)
    ecap: u32 = 128
    w_tbl := BuildNurseryWeakTable(mut n, &c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, wm, WeakTableKindMap, ecap, WStrideMap)
    Assert(wm != 0 && w_tbl != 0)

    chain_len := 80
    var nodes := List[u32].New(sys.arena)
    for _ in 0..(chain_len + 1) {
        obj := AllocNurseryObj(mut n, &c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, ts_shapes.ord, 24)
        Assert(obj != 0)
        try nodes.Push(obj)
    }
    dead0 := AllocNurseryObj(mut n, &c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, ts_shapes.ord, 24)
    dead1 := AllocNurseryObj(mut n, &c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, ts_shapes.ord, 24)
    var slot: u32 = 0
    for step in 0..chain_len {
        i := chain_len - 1 - step
        SetWeakMapEntryAt(&c, &bt, w_tbl, ecap, slot, word.EncodeObjectUnchecked(nodes.Items()[i]), word.EncodeObjectUnchecked(nodes.Items()[i + 1]), Trunc[u32](Cast[u64](i + 1)))
        slot = slot +% 1
    }
    SetWeakMapEntryAt(&c, &bt, w_tbl, ecap, slot, word.EncodeObjectUnchecked(dead0), word.EncodeObjectUnchecked(dead1), 9999)

    var src := WeakHaloSource(roots: List[word.Value].New(sys.arena))
    try src.roots.Push(word.EncodeObjectUnchecked(wm))
    try src.roots.Push(word.EncodeObjectUnchecked(nodes.Items()[0]))

    var parts := NurseryParts(
        c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, old: mut old,
        bctx: mut bctx, agent_cx: mut agent_cx, layouts: Layouts(shapes: &shapes, types: &types),
        state: none, cycle: mut cycle, large: mut large,
    )
    var roots := NurseryRoots[WeakHaloSource](vs: mut vs, code_table: &ct, source: mut src, trusted_rem: mut trem)
    _ = try n.Collect(sys.arena, mut parts, mut roots)

    new_wm := word.RefIndex(src.roots.Items()[0])
    new_tbl := parts.bt.CellLoadRef32(&c, new_wm, cage.ObjectHeaderBytes, cage.OffElements)
    Assert(new_wm != wm && new_tbl != w_tbl)
    td := ReadWeakTableDesc(&c, &*parts.bt, new_tbl, WStrideMap, (new_tbl | (trusted.GranulesPerBlock -% 1)) +% 1) else {
        Assert(false)
        return
    }
    Assert(WeakLiveCount(&c, &*parts.bt, &td) == Trunc[u32](Cast[u64](chain_len)))
}

test "WK2/WK3 regression: SATB-discovered obsolete weak table ignores dead entries and records budgeted EvacSlots" (sys: &System) {
    var tbl := vm.ReservationTable.New(sys.arena)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(sys.arena, mut tbl, 1, 16_777_216)
    defer { _ = ts.Teardown(mut tbl) }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(4096, 256)
    defer bt.Release(&pool)
    var chunks := ChunkPool.New(sys.arena, &c)
    defer chunks.Close()
    var shapes := try trusted.ShapeTable.New(4096, 16)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    ts_shapes := RegisterWeakHaloTypes(mut shapes, mut types) else {
        Assert(false)
        return
    }

    var agent_cx := cx.NewCx()
    agent_cx.agent_id = 1
    agent_cx.cage_base = c.ObjBase()
    var bctx := try barrier.BarrierContext.New(sys.arena, &pool, mut agent_cx)
    defer bctx.Release()
    var old := OldAllocator.New(sys.arena, 1, 1)
    defer old.Close()
    var large := LargeAllocator.New(sys.arena, 1, 1)
    defer large.Close()
    var cycle := try OldCycle.New(sys.arena, &pool, 1, 1, trusted.DefaultMarkWorklistEntries)
    defer cycle.Release()
    var n := Nursery.New(sys.arena, 1)
    defer n.Forget()
    var vs := try stack.VmStack.New(65_536, 65_536)
    defer vs.Release()
    var ct := try trusted.CodeTable.New(64, 16)
    defer ct.Release()
    var trem := TrustedRemembered.New(sys.arena)
    defer trem.Close()

    wm := AllocOldObj(&c, &tbl, &pool, mut bt, mut chunks, mut old, &agent_cx, ts_shapes.wm, 24)
    old_ecap: u32 = 32
    old_tbl := BuildOldWeakTable(&c, &tbl, &pool, mut bt, mut chunks, mut old, mut large, &agent_cx, wm, WeakTableKindMap, old_ecap, WStrideMap)
    new_tbl := BuildOldWeakTable(&c, &tbl, &pool, mut bt, mut chunks, mut old, mut large, &agent_cx, wm, WeakTableKindMap, 32, WStrideMap)
    live_k := AllocOldObj(&c, &tbl, &pool, mut bt, mut chunks, mut old, &agent_cx, ts_shapes.ord, 24)
    dead_k := AllocOldObj(&c, &tbl, &pool, mut bt, mut chunks, mut old, &agent_cx, ts_shapes.ord, 24)
    dead_v := AllocOldObj(&c, &tbl, &pool, mut bt, mut chunks, mut old, &agent_cx, ts_shapes.ord, 24)
    Assert(wm != 0 && old_tbl != 0 && new_tbl != 0 && live_k != 0 && dead_k != 0 && dead_v != 0)

    var src := WeakHaloSource(roots: List[word.Value].New(sys.arena))
    try src.roots.Push(word.EncodeObjectUnchecked(wm))
    try src.roots.Push(word.EncodeObjectUnchecked(live_k))

    // Fill the current old block past EvacLiveMaxBytes so `old_tbl` stays non-candidate and the next block becomes sparse.
    b0 := old_tbl >> 12
    var evac_target: u32 = 0
    for _ in 0..2000 {
        obj := AllocOldObj(&c, &tbl, &pool, mut bt, mut chunks, mut old, &agent_cx, ts_shapes.ord, 24)
        Assert(obj != 0)
        if (obj >> 12) != b0 {
            evac_target = obj
            break
        }
        try src.roots.Push(word.EncodeObjectUnchecked(obj))
    }
    Assert(evac_target != 0 && (evac_target >> 12) != b0)
    try src.roots.Push(word.EncodeObjectUnchecked(evac_target))

    SetWeakMapEntryAt(&c, &bt, old_tbl, old_ecap, 0, word.EncodeObjectUnchecked(dead_k), word.EncodeObjectUnchecked(dead_v), 11)
    SetWeakMapEntryAt(&c, &bt, old_tbl, old_ecap, 1, word.EncodeObjectUnchecked(live_k), word.EncodeObjectUnchecked(evac_target), 22)

    var parts := NurseryParts(
        c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, old: mut old,
        bctx: mut bctx, agent_cx: mut agent_cx, layouts: Layouts(shapes: &shapes, types: &types),
        state: none, cycle: mut cycle, large: mut large,
    )
    var roots := NurseryRoots[WeakHaloSource](vs: mut vs, code_table: &ct, source: mut src, trusted_rem: mut trem)
    Assert(n.StartMarking(sys.arena, mut parts, mut roots))
    Assert((parts.bt.LoadStateFlags(evac_target >> 12).flags & trusted.BlockFlagEvacCandidate) != 0)

    // Simulate SATB logging `old_tbl` when WeakGrowTable overwrote `wm.OffElements` during active marking.
    barrier.SatbLogValue(&c, mut *parts.bt, mut *parts.bctx, mut *parts.agent_cx, word.EncodeObjectUnchecked(old_tbl))
    Assert(MarkStep(mut parts, Unbounded))
    Assert(FinishMarking(mut parts))

    Assert(!parts.bt.HasMarkBit(dead_k) && !parts.bt.HasMarkBit(dead_v))
    td := ReadWeakTableDesc(&c, &*parts.bt, old_tbl, WStrideMap, OldLimit(&*parts.bt, old_tbl)) else {
        Assert(false)
        return
    }
    s0 := WeakEntrySlot(td.ecap, WStrideMap, 0)
    s1 := WeakEntrySlot(td.ecap, WStrideMap, 1)
    Assert(word.IsUndefined(LoadWeakSlot(&c, &*parts.bt, &td, s0)) && word.IsUndefined(LoadWeakSlot(&c, &*parts.bt, &td, s0 +% 1)))

    // Budgeted evacuation (RewriteBySlots): `evac_target` moves and `old_tbl`'s surviving slot must be rewritten!
    n.FinishEvacuation(sys.arena, mut parts, mut roots)
    Assert((parts.agent_cx.flags & cx.FlagIntegrity) == 0)
    FinishSweep(mut parts)

    new_evac := word.RefIndex(src.roots.Items()[src.roots.Len() - 1])
    Assert(new_evac != evac_target && parts.bt.HasStartBit(new_evac))
    rewritten_v := LoadWeakSlot(&c, &*parts.bt, &td, s1 +% 1)
    Assert(word.IsReference(rewritten_v) && word.RefIndex(rewritten_v) == new_evac)
}

test "WK4 regression: nursery key-indexed loop visits old remembered WeakMap table whose from-space owner survives via ephemeron" (sys: &System) {
    var tbl := vm.ReservationTable.New(sys.arena)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(sys.arena, mut tbl, 1, 16_777_216)
    defer { _ = ts.Teardown(mut tbl) }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(4096, 256)
    defer bt.Release(&pool)
    var chunks := ChunkPool.New(sys.arena, &c)
    defer chunks.Close()
    var shapes := try trusted.ShapeTable.New(4096, 16)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    ts_shapes := RegisterWeakHaloTypes(mut shapes, mut types) else {
        Assert(false)
        return
    }

    var agent_cx := cx.NewCx()
    agent_cx.agent_id = 1
    agent_cx.cage_base = c.ObjBase()
    var bctx := try barrier.BarrierContext.New(sys.arena, &pool, mut agent_cx)
    defer bctx.Release()
    var old := OldAllocator.New(sys.arena, 1, 1)
    defer old.Close()
    var large := LargeAllocator.New(sys.arena, 1, 1)
    defer large.Close()
    var cycle := try OldCycle.New(sys.arena, &pool, 1, 1, trusted.DefaultMarkWorklistEntries)
    defer cycle.Release()
    var n := Nursery.New(sys.arena, 1)
    defer n.Forget()
    var vs := try stack.VmStack.New(65_536, 65_536)
    defer vs.Release()
    var ct := try trusted.CodeTable.New(64, 16)
    defer ct.Release()
    var trem := TrustedRemembered.New(sys.arena)
    defer trem.Close()

    wm1 := AllocNurseryObj(mut n, &c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, ts_shapes.wm, 24)
    ecap1: u32 = 32
    w_tbl1 := BuildNurseryWeakTable(mut n, &c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, wm1, WeakTableKindMap, ecap1, WStrideMap)
    wm2 := AllocNurseryObj(mut n, &c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, ts_shapes.wm, 24)
    ecap2: u32 = 16
    w_tbl2 := BuildOldWeakTable(&c, &tbl, &pool, mut bt, mut chunks, mut old, mut large, &agent_cx, wm2, WeakTableKindMap, ecap2, WStrideMap)
    Assert(wm1 != 0 && w_tbl1 != 0 && wm2 != 0 && w_tbl2 != 0)

    var nodes := List[u32].New(sys.arena)
    for _ in 0..7 {
        obj := AllocNurseryObj(mut n, &c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, ts_shapes.ord, 24)
        Assert(obj != 0)
        try nodes.Push(obj)
    }
    target_young := AllocNurseryObj(mut n, &c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, ts_shapes.ord, 24)
    Assert(target_young != 0)

    // Reverse 6-hop chain unlocks `wm2` and `nodes[6]` only in key-indexed mode (after 4 linear rounds).
    var slot: u32 = 0
    SetWeakMapEntryAt(&c, &bt, w_tbl1, ecap1, slot, word.EncodeObjectUnchecked(nodes.Items()[5]), word.EncodeObjectUnchecked(wm2), 60)
    slot = slot +% 1
    SetWeakMapEntryAt(&c, &bt, w_tbl1, ecap1, slot, word.EncodeObjectUnchecked(nodes.Items()[5]), word.EncodeObjectUnchecked(nodes.Items()[6]), 61)
    slot = slot +% 1
    for step in 0..5 {
        i := 4 - step
        SetWeakMapEntryAt(&c, &bt, w_tbl1, ecap1, slot, word.EncodeObjectUnchecked(nodes.Items()[i]), word.EncodeObjectUnchecked(nodes.Items()[i + 1]), Trunc[u32](Cast[u64](i + 1)))
        slot = slot +% 1
    }

    // Old remembered `w_tbl2` (owned by `from`-space `wm2`) maps `nodes[6] -> target_young`.
    slots2 := WSlotBuckets +% (2 *% ecap2) +% (WStrideMap *% ecap2)
    bytes2 := StoreHeaderBytes +% (u64(slots2) << 3)
    _ = bt.CellFetchOrGc(&c, w_tbl2, bytes2, cage.GcBarrier)
    SetWeakMapEntryAt(&c, &bt, w_tbl2, ecap2, 0, word.EncodeObjectUnchecked(nodes.Items()[6]), word.EncodeObjectUnchecked(target_young), 70)
    es2 := WeakEntrySlot(ecap2, WStrideMap, 0)
    _ = barrier.WriteBarrierValue(&c, mut bt, mut bctx, mut agent_cx, w_tbl2, bytes2, WeakSlotOff(es2), word.EncodeObjectUnchecked(nodes.Items()[6]))
    _ = barrier.WriteBarrierValue(&c, mut bt, mut bctx, mut agent_cx, w_tbl2, bytes2, WeakSlotOff(es2 +% 1), word.EncodeObjectUnchecked(target_young))
    Assert(bctx.RememberedLen() > 0)

    var src := WeakHaloSource(roots: List[word.Value].New(sys.arena))
    try src.roots.Push(word.EncodeObjectUnchecked(wm1))
    try src.roots.Push(word.EncodeObjectUnchecked(nodes.Items()[0]))

    var parts := NurseryParts(
        c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, old: mut old,
        bctx: mut bctx, agent_cx: mut agent_cx, layouts: Layouts(shapes: &shapes, types: &types),
        state: none, cycle: mut cycle, large: mut large,
    )
    var roots := NurseryRoots[WeakHaloSource](vs: mut vs, code_table: &ct, source: mut src, trusted_rem: mut trem)
    _ = try n.Collect(sys.arena, mut parts, mut roots)

    new_wm2 := parts.bt.CellLoadRef32(&c, w_tbl2, StoreHeaderBytes, OffTableOwner)
    Assert(new_wm2 != 0 && new_wm2 != wm2 && parts.bt.LoadState(new_wm2 >> 12) == trusted.BlockStateNursery)
    Assert(parts.bt.CellLoadRef32(&c, new_wm2, cage.ObjectHeaderBytes, cage.OffElements) == w_tbl2)
    td2 := ReadWeakTableDesc(&c, &*parts.bt, w_tbl2, WStrideMap, OldLimit(&*parts.bt, w_tbl2)) else {
        Assert(false)
        return
    }
    Assert(WeakLiveCount(&c, &*parts.bt, &td2) == 1)
    k_slot := LoadWeakSlot(&c, &*parts.bt, &td2, es2)
    v_slot := LoadWeakSlot(&c, &*parts.bt, &td2, es2 +% 1)
    Assert(word.IsReference(k_slot) && word.IsReference(v_slot))
    new_k6 := word.RefIndex(k_slot)
    new_target := word.RefIndex(v_slot)
    Assert(new_k6 != nodes.Items()[6] && new_target != target_young)
    Assert(parts.bt.LoadState(new_k6 >> 12) == trusted.BlockStateNursery && parts.bt.LoadState(new_target >> 12) == trusted.BlockStateNursery)
}

test "O03: DiscoverNurseryWeakObjects handles empty freshly-opened block boundary cleanly" (sys: &System) {
    var tbl := vm.ReservationTable.New(sys.arena)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(sys.arena, mut tbl, 1, 16_777_216)
    defer { _ = ts.Teardown(mut tbl) }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(4096, 256)
    defer bt.Release(&pool)
    var chunks := ChunkPool.New(sys.arena, &c)
    defer chunks.Close()
    var shapes := try trusted.ShapeTable.New(4096, 16)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    ts_shapes := RegisterWeakHaloTypes(mut shapes, mut types) else {
        Assert(false)
        return
    }

    var agent_cx := cx.NewCx()
    agent_cx.agent_id = 1
    agent_cx.cage_base = c.ObjBase()
    var bctx := try barrier.BarrierContext.New(sys.arena, &pool, mut agent_cx)
    defer bctx.Release()
    var old := OldAllocator.New(sys.arena, 1, 1)
    defer old.Close()
    var large := LargeAllocator.New(sys.arena, 1, 1)
    defer large.Close()
    var cycle := try OldCycle.New(sys.arena, &pool, 1, 1, trusted.DefaultMarkWorklistEntries)
    defer cycle.Release()
    var n := Nursery.New(sys.arena, 1)
    defer n.Forget()
    var vs := try stack.VmStack.New(65_536, 65_536)
    defer vs.Release()
    var ct := try trusted.CodeTable.New(64, 16)
    defer ct.Release()
    var trem := TrustedRemembered.New(sys.arena)
    defer trem.Close()

    // Allocate WeakRef + dead target in block 0, then fill block 0 and open a fresh empty open block
    // where alloc_top == block_start < alloc_limit.
    dead_t := AllocNurseryObj(mut n, &c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, ts_shapes.ord, 24)
    wr := AllocNurseryObj(mut n, &c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, ts_shapes.wr, WeakRefMinBytes)
    Assert(dead_t != 0 && wr != 0)
    _ = bt.CellStoreValue(&c, wr, WeakRefMinBytes, OffWeakRefTarget, word.EncodeObjectUnchecked(dead_t))
    b0 := wr >> 12
    // Refill directly to create an empty open block (`alloc_top == open_block_start < alloc_limit`).
    try n.Refill(&c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, none)
    Assert(n.BlockCount() == 2 && n.OpenBlock() != b0)
    Assert(NurseryOpenBoundary(&agent_cx, c.ObjUsableSize()).open_top == n.OpenBlock() *% trusted.GranulesPerBlock)

    var src := WeakHaloSource(roots: List[word.Value].New(sys.arena))
    try src.roots.Push(word.EncodeObjectUnchecked(wr))
    var parts := NurseryParts(
        c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, old: mut old,
        bctx: mut bctx, agent_cx: mut agent_cx, layouts: Layouts(shapes: &shapes, types: &types),
        state: none, cycle: mut cycle, large: mut large,
    )
    var roots := NurseryRoots[WeakHaloSource](vs: mut vs, code_table: &ct, source: mut src, trusted_rem: mut trem)
    _ = try n.Collect(sys.arena, mut parts, mut roots)
    Assert((parts.agent_cx.flags & cx.FlagIntegrity) == 0)
    new_wr := word.RefIndex(src.roots.Items()[0])
    Assert(new_wr != 0 && word.IsUndefined(parts.bt.CellLoadValue(&c, new_wr, WeakRefMinBytes, OffWeakRefTarget)))
}

test "O03: ClearDeadPublicWeakInHeap clears dead public entries in obsolete tracked_list tables and WK7 bloom+hash dedups O(1)" (sys: &System) {
    var tbl := vm.ReservationTable.New(sys.arena)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(sys.arena, mut tbl, 1, 16_777_216)
    defer { _ = ts.Teardown(mut tbl) }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(4096, 256)
    defer bt.Release(&pool)
    var chunks := ChunkPool.New(sys.arena, &c)
    defer chunks.Close()
    var shapes := try trusted.ShapeTable.New(4096, 16)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    ts_shapes := RegisterWeakHaloTypes(mut shapes, mut types) else {
        Assert(false)
        return
    }
    var pub_pool := try PublicBlockPool.New()
    defer pub_pool.Release()
    var pub_gc := try PublicGC.New(&pub_pool, 1024)
    defer pub_gc.Release()
    var pub_alloc := PublicBlockAllocator.NewWithPool(sys.arena, 1, &pub_pool)
    defer pub_alloc.Close()

    var agent_cx := cx.NewCx()
    agent_cx.agent_id = 1
    agent_cx.cage_base = c.ObjBase()
    var old := OldAllocator.New(sys.arena, 1, 1)
    defer old.Close()
    var large := LargeAllocator.New(sys.arena, 1, 1)
    defer large.Close()
    var wl := WeakLists.New(sys.arena)
    defer wl.Done()

    // 1. O(1) WK7 deferred edge dedup at scale: 1500 unique + 1500 duplicate edges.
    for i in 1..1501 {
        u := Trunc[u32](i)
        wl.RecordWk7Deferred(100, u, word.BoxInt32(Cast[i32](i)))
        wl.RecordWk7Deferred(100, u, word.BoxInt32(Cast[i32](i)))
    }
    Assert(wl.wk7_pending.Len() == 1500)

    // 2. Obsolete old WeakMap backing table in tracked_list holding a dead public key must be cleared in final clear.
    wm := AllocOldObj(&c, &tbl, &pool, mut bt, mut chunks, mut old, &agent_cx, ts_shapes.wm, 24)
    old_tbl := BuildOldWeakTable(&c, &tbl, &pool, mut bt, mut chunks, mut old, mut large, &agent_cx, wm, WeakTableKindMap, 16, WStrideMap)
    new_tbl := BuildOldWeakTable(&c, &tbl, &pool, mut bt, mut chunks, mut old, mut large, &agent_cx, wm, WeakTableKindMap, 16, WStrideMap)
    Assert(wm != 0 && old_tbl != 0 && new_tbl != 0 && old_tbl != new_tbl)
    dead_pub_k := try pub_alloc.AllocPublic(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 24, ts_shapes.ord, 0, false, none)
    priv_v := AllocOldObj(&c, &tbl, &pool, mut bt, mut chunks, mut old, &agent_cx, ts_shapes.ord, 24)
    SetWeakMapEntryAt(&c, &bt, old_tbl, 16, 0, word.EncodeObjectUnchecked(dead_pub_k), word.EncodeObjectUnchecked(priv_v), 9)
    // Register obsolete `old_tbl` in `wl.tracked_list` (simulating SATB-tracked pre-grow table).
    wl.RecordTrackedTable(old_tbl)

    layouts := Layouts(shapes: &shapes, types: &types)
    c1 := pub_gc.BeginPublicCycle(&c, &bt, layouts)
    Assert(c1 != 0)
    // dead_pub_k is unmarked -> ClearDeadPublicWeakInHeap must clear its entry inside obsolete `old_tbl`!
    cleared := ClearDeadPublicWeakInHeap(&c, &bt, layouts, &agent_cx, mut wl, 1, &pub_gc, c1, true)
    Assert(cleared >= 1)
    td := ReadWeakTableDesc(&c, &bt, old_tbl, WStrideMap, OldLimit(&bt, old_tbl)) else {
        Assert(false)
        return
    }
    es0 := WeakEntrySlot(td.ecap, WStrideMap, 0)
    Assert(word.IsUndefined(LoadWeakSlot(&c, &bt, &td, es0)))
    Assert(word.IsUndefined(LoadWeakSlot(&c, &bt, &td, es0 +% 1)))
    var s := sync.EngineSync.New()
    pub_gc.proto.FinishCycle(mut s)
    pub_alloc.FlushBuffer(&c, mut bt)
}
