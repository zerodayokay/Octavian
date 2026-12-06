// Why: verifies `HeapWalk` and `HeapWalkWithIds` root census parity, byte-identical heap preservation, stable node IDs across evacuation, and hook labeling.
// What: tests for `HeapWalk`, `HeapWalkWithIds`, `WalkGraph`, `DescribeCellFn`/`DescribeEdgeFn` hooks, `WeakMap` ephemerons, large cells, and UTF-8 label truncation.
// How: builds diverse multi-root heaps, walks before and after `StressEvacuateAll`, and compares node/edge sets against `TakeCensus`.

import barrier
import cage
import cx
import halo
import oct_platform.vm
import stack
import trusted
import word

const HwTCustomObj: u16 = 1
const HwTArr: u16 = 2
const HwTFn: u16 = 3
const HwTWeakMap: u16 = 24
const HwTWeakRef: u16 = 26
const HwTDynEnv: u16 = 128
const HwTClosureCell: u16 = 129
const HwTOverflow: u16 = 130
const HwTStrFlat: u16 = 132
const HwTStrRope: u16 = 133
const HwTElems: u16 = 250

HwTypeDesc(t: u16, fixed: u8, flags: u8, word1: u8, kinds: [8]u8): trusted.InstanceTypeDesc {
    return trusted.InstanceTypeDesc(
        instance_type: t,
        fixed_internal_words: fixed,
        flags: flags,
        var_count_offset: 0,
        has_word1_refs: word1,
        var_unit: 0,
        var_kind: trusted.VarNone,
        field_kinds: kinds,
    )
}

HwVarDesc(d: trusted.InstanceTypeDesc, off: u8, unit: u8, kind: u8): trusted.InstanceTypeDesc {
    var v := d
    v.var_count_offset = off
    v.var_unit = unit
    v.var_kind = kind
    return v
}

RegisterHwTypes(types: mut trusted.InstanceTypeTable): vm.Error!void {
    raw_k := trusted.FieldKindRaw
    val := trusted.FieldKindValue
    internal := trusted.InstFlagInternalLayout | trusted.InstFlagNoWord1
    counted: [8]u8 = [raw_k, 0, 0, 0, 0, 0, 0, 0]
    try types.Register(HwTypeDesc(HwTCustomObj, 0, 0, 1, [0; 8]))
    try types.Register(HwTypeDesc(HwTArr, 1, 0, 1, [raw_k, 0, 0, 0, 0, 0, 0, 0]))
    try types.Register(HwVarDesc(HwTypeDesc(HwTFn, 3, 0, 1, [raw_k, raw_k, val, 0, 0, 0, 0, 0]), 24, 8, trusted.VarCaptures))
    try types.Register(HwTypeDesc(HwTWeakMap, 1, 0, 1, [raw_k, 0, 0, 0, 0, 0, 0, 0]))
    try types.Register(HwTypeDesc(HwTWeakRef, 1, 0, 1, [val, 0, 0, 0, 0, 0, 0, 0]))
    try types.Register(HwVarDesc(HwTypeDesc(HwTDynEnv, 3, internal, 0, [raw_k, val, val, 0, 0, 0, 0, 0]), 8, 8, trusted.VarCaptures))
    try types.Register(HwTypeDesc(HwTClosureCell, 1, internal, 0, [val, 0, 0, 0, 0, 0, 0, 0]))
    try types.Register(HwVarDesc(HwTypeDesc(HwTOverflow, 1, internal, 0, counted), 8, 8, trusted.VarSlots))
    try types.Register(HwVarDesc(HwTypeDesc(HwTStrFlat, 2, internal, 0, [raw_k, raw_k, 0, 0, 0, 0, 0, 0]), 16, 1, trusted.VarRaw))
    try types.Register(HwTypeDesc(HwTStrRope, 3, internal, 0, [raw_k, val, val, 0, 0, 0, 0, 0]))
    try types.Register(HwVarDesc(HwTypeDesc(HwTElems, 1, internal, 0, counted), 8, 8, trusted.VarElements))
    try types.Register(trusted.InstanceTypeDesc(
        instance_type: Trunc[u16](halo.AnyStoreLayout),
        fixed_internal_words: 2,
        flags: internal,
        var_count_offset: Trunc[u8](halo.OffStoreCapacity),
        has_word1_refs: 0,
        var_unit: 8,
        var_kind: trusted.VarElements,
        field_kinds: [raw_k, raw_k, 0, 0, 0, 0, 0, 0],
    ))
}

HwShapeOf(shapes: mut trusted.ShapeTable, t: u16, internal_words: u8, cap: u8): vm.Error!u32 {
    var rec := trusted.InvalidShapeRecord
    rec.instance_type = t
    rec.internal_words = internal_words
    rec.inline_cap = cap
    rec.prototype = word.Null
    return try shapes.AllocShape(rec)
}

HwWriteStrBytes(c: &cage.Cage, bt: &trusted.BlockTable, idx: u32, size: u64, s: str): bool {
    src := s.AsBytes()
    _ = bt.CellStoreValue(c, idx, size, 16, Trunc[u64](Cast[uint](src.Len())))
    return bt.CellWriteBytes(c, idx, size, 24, src)
}

struct MultiRootSource {
    handles: List[word.Value]
    globals: List[word.Value]
    realm: List[word.Value]
    pending: List[word.Value]
    trusted_r: List[word.Value]
}

impl halo.RootSource for MultiRootSource {
    RangeCount(&self): u32 {
        return 5
    }

    RangeKind(&self, r: u32): halo.RootKind {
        if r == 0 {
            return halo.RootKind.Handles
        }
        if r == 1 {
            return halo.RootKind.Globals
        }
        if r == 2 {
            return halo.RootKind.Realm
        }
        if r == 3 {
            return halo.RootKind.Pending
        }
        return halo.RootKind.Trusted
    }

    RangeLen(&self, r: u32): u32 {
        if r == 0 {
            return Trunc[u32](Cast[u64](self.handles.Len()))
        }
        if r == 1 {
            return Trunc[u32](Cast[u64](self.globals.Len()))
        }
        if r == 2 {
            return Trunc[u32](Cast[u64](self.realm.Len()))
        }
        if r == 3 {
            return Trunc[u32](Cast[u64](self.pending.Len()))
        }
        return Trunc[u32](Cast[u64](self.trusted_r.Len()))
    }

    LoadRoot(&self, n: u32): word.Value {
        rk := halo.RootRange(n)
        idx := Cast[int](halo.RootIndex(n))
        if rk == 0 && idx < self.handles.Len() {
            return self.handles.Items()[idx]
        }
        if rk == 1 && idx < self.globals.Len() {
            return self.globals.Items()[idx]
        }
        if rk == 2 && idx < self.realm.Len() {
            return self.realm.Items()[idx]
        }
        if rk == 3 && idx < self.pending.Len() {
            return self.pending.Items()[idx]
        }
        if rk == 4 && idx < self.trusted_r.Len() {
            return self.trusted_r.Items()[idx]
        }
        return word.Undefined
    }

    StoreRoot(mut self, n: u32, w: word.Value) {
        rk := halo.RootRange(n)
        idx := Cast[int](halo.RootIndex(n))
        if rk == 0 && idx < self.handles.Len() {
            self.handles.ItemsMut()[idx] = w
        } else if rk == 1 && idx < self.globals.Len() {
            self.globals.ItemsMut()[idx] = w
        } else if rk == 2 && idx < self.realm.Len() {
            self.realm.ItemsMut()[idx] = w
        } else if rk == 3 && idx < self.pending.Len() {
            self.pending.ItemsMut()[idx] = w
        } else if rk == 4 && idx < self.trusted_r.Len() {
            self.trusted_r.ItemsMut()[idx] = w
        }
    }

    RewriteIndexes(mut self, fw: &halo.Forwarding) {
        _ = fw
    }
}

const TestWidgetShapeMarker: u32 = 901

TestDescribeCell(c: &cx.Cx, ctx: uint, cell_idx: u32, out: mut CellDescription) {
    _ = c
    _ = cell_idx
    if ctx != 0xC1A5_5E57 {
        return
    }
    if out.instance_type == HwTCustomObj && out.shape_id != 0 {
        out.name.Set("CustomWidget")
        out.external_size = 256
    } else if out.instance_type >= HwTFn && out.instance_type <= 9 {
        out.fn_name.Set("renderWidget")
        out.source_url.Set("widget.ts")
        out.source_line = 42
        out.source_col = 7
        out.has_source_pos = true
    }
}

TestDescribeEdge(c: &cx.Cx, ctx: uint, holder_idx: u32, q: &EdgeQuery, out: mut EdgeDescription) {
    _ = c
    _ = holder_idx
    if ctx != 0xC1A5_5E57 {
        return
    }
    if q.edge_kind == EdgeKind.Property {
        if q.prop_key_id == TestWidgetShapeMarker {
            out.name.Set("widgetName")
        } else if q.field_off >= cage.CellHeaderBytes && q.prop_key_id == 0 {
            out.name.Set("extraProp")
        }
    } else if q.edge_kind == EdgeKind.Context && q.slot_or_index == 0 {
        out.name.Set("capturedSecret")
    }
}

NameEquals(nb: &NameBuf, want: str): bool {
    return nb.AsStr().Eq(&want)
}

test "L8-04 HW1, HW3 & 02-sec-15: diverse heap census parity, byte-identical heap, zero allocs, and all edge/CL8 naming" (sys: &System) {
    var tbl := vm.ReservationTable.New(sys.arena)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(sys.arena, mut tbl, 1, 16_777_216)
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(4096, 256)
    defer bt.Release(&pool)
    var chunks := halo.ChunkPool.New(sys.arena, &c)
    defer chunks.Close()
    var shapes := try trusted.ShapeTable.New(4096, 32)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    try RegisterHwTypes(mut types)

    // Register shapes, including a child shape with inline property key `TestWidgetShapeMarker` at slot 0.
    var cta := trusted.ClusterTrustedAlloc.New(&pool, 4_194_304)
    defer {
        _ = cta.Release()
    }
    store := trusted.ShapeStore.New(&cta)
    da := try trusted.DescArray.NewCopy(&store, 1, trusted.NoDescArray, 0)
    Assert(da.TryAppend(0, u64(TestWidgetShapeMarker)))
    var child_rec := trusted.InvalidShapeRecord
    child_rec.instance_type = HwTCustomObj
    child_rec.internal_words = 0
    child_rec.inline_cap = 1
    child_rec.prop_count = 1
    child_rec.prototype = word.Null
    child_rec.descriptors = da
    s_obj_root := try HwShapeOf(mut shapes, HwTCustomObj, 0, 1)
    s_obj_child := try shapes.AllocShape(child_rec)
    s_arr := try HwShapeOf(mut shapes, HwTArr, 1, 0)
    s_fn := try HwShapeOf(mut shapes, HwTFn, 4, 0)
    s_wm := try HwShapeOf(mut shapes, HwTWeakMap, 1, 0)
    s_wr := try HwShapeOf(mut shapes, HwTWeakRef, 1, 0)
    s_dynenv := u32(HwTDynEnv)
    s_cc := u32(HwTClosureCell)
    s_overflow := u32(HwTOverflow)
    s_str_flat := u32(HwTStrFlat)
    s_str_rope := u32(HwTStrRope)
    s_elems := u32(HwTElems)

    var agent_cx := cx.NewCx()
    agent_cx.agent_id = 1
    agent_cx.cage_base = c.ObjBase()
    var old := halo.OldAllocator.New(sys.arena, 1, 1)
    defer old.Close()
    var n := halo.Nursery.New(sys.arena, 1)
    defer {
        _ = n.Release(&c, &tbl, mut bt, mut chunks, mut agent_cx, none)
    }
    var vs := try stack.VmStack.New(65_536, 65_536)
    defer vs.Release()
    var ct := try trusted.CodeTable.New(64, 16)
    defer ct.Release()
    ray_fn := try ct.AllocRayFunction(1, 2)

    // Place a diverse set of cells in nursery and old space.
    // 1. Two flat UTF-8 strings (`"hello_oct_heap"` = 14B -> 40B aligned; `"_tail"` = 5B -> 32B aligned) + rope string (40B).
    str_flat_bytes: u64 = 40
    str_flat := try n.AllocCell(&c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, str_flat_bytes, s_str_flat, 1, 0, none)
    Assert(HwWriteStrBytes(&c, &bt, str_flat, str_flat_bytes, "hello_oct_heap"))

    str_tail_bytes: u64 = 32
    str_tail := try n.AllocCell(&c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, str_tail_bytes, s_str_flat, 1, 0, none)
    Assert(HwWriteStrBytes(&c, &bt, str_tail, str_tail_bytes, "_tail"))

    str_rope_bytes: u64 = 32
    str_rope := try n.AllocCell(&c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, str_rope_bytes, s_str_rope, 0, 0, none)
    _ = bt.CellStoreValue(&c, str_rope, str_rope_bytes, 8, 19)
    _ = bt.CellStoreValue(&c, str_rope, str_rope_bytes, 16, word.EncodeStringUnchecked(str_flat))
    _ = bt.CellStoreValue(&c, str_rope, str_rope_bytes, 24, word.EncodeStringUnchecked(str_tail))

    // 2. Elements stores (for object and array) + Overflow store (for object).
    arr_elems_bytes: u64 = 32
    arr_elems := try n.AllocCell(&c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, arr_elems_bytes, s_elems, 0, 0, none)
    _ = bt.CellStoreValue(&c, arr_elems, arr_elems_bytes, 8, 2)
    _ = bt.CellStoreValue(&c, arr_elems, arr_elems_bytes, 16, word.BoxInt32(101))
    _ = bt.CellStoreValue(&c, arr_elems, arr_elems_bytes, 24, word.EncodeStringUnchecked(str_rope))

    obj_elems_bytes: u64 = 24
    obj_elems := try n.AllocCell(&c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, obj_elems_bytes, s_elems, 0, 0, none)
    _ = bt.CellStoreValue(&c, obj_elems, obj_elems_bytes, 8, 1)
    _ = bt.CellStoreValue(&c, obj_elems, obj_elems_bytes, 16, word.EncodeStringUnchecked(str_flat))

    obj_ov_bytes: u64 = 24
    obj_ov := try n.AllocCell(&c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, obj_ov_bytes, s_overflow, 0, 0, none)
    _ = bt.CellStoreValue(&c, obj_ov, obj_ov_bytes, 8, 1)
    _ = bt.CellStoreValue(&c, obj_ov, obj_ov_bytes, 16, word.EncodeStringUnchecked(str_tail))

    // 3. Array (`arr`) in old space, Custom Object (`widget`) in nursery with inline slot 0 -> `arr`, elements, overflow.
    arr_bytes: u64 = 24
    arr := try old.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, arr_bytes, s_arr, 0, none)
    _ = bt.CellStoreRef32(&c, arr, arr_bytes, cage.OffElements, arr_elems)
    _ = bt.CellStoreValue(&c, arr, arr_bytes, 16, 2)

    widget_bytes: u64 = 24
    widget := try n.AllocCell(&c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, widget_bytes, s_obj_child, 0, 0, none)
    _ = bt.CellStoreRef32(&c, widget, widget_bytes, cage.OffElements, obj_elems)
    _ = bt.CellStoreRef32(&c, widget, widget_bytes, cage.OffOverflow, obj_ov)
    _ = bt.CellStoreValue(&c, widget, widget_bytes, 16, word.EncodeObjectUnchecked(arr))

    // 4. Closure chain: JsFunction (`fn_cell`) -> 1 capture `cc` (`ClosureCell`) -> `dyn_env` -> 1 VarCaptures -> `widget`.
    dyn_bytes: u64 = 40
    dyn_env := try old.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, dyn_bytes, s_dynenv, 0, none)
    _ = bt.CellStoreValue(&c, dyn_env, dyn_bytes, 8, 1)
    _ = bt.CellStoreValue(&c, dyn_env, dyn_bytes, 16, word.Undefined)
    _ = bt.CellStoreValue(&c, dyn_env, dyn_bytes, 24, word.Undefined)
    _ = bt.CellStoreValue(&c, dyn_env, dyn_bytes, 32, word.EncodeObjectUnchecked(widget))

    cc_bytes: u64 = 16
    cc := try n.AllocCell(&c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, cc_bytes, s_cc, 0, 0, none)
    _ = bt.CellStoreValue(&c, cc, cc_bytes, 8, word.EncodeObjectUnchecked(dyn_env))

    fn_bytes: u64 = 48
    fn_cell := try n.AllocCell(&c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, fn_bytes, s_fn, 0, 0, none)
    _ = bt.CellStoreRef32(&c, fn_cell, fn_bytes, 16, ray_fn)
    _ = bt.CellStoreValue(&c, fn_cell, fn_bytes, 24, 1)
    _ = bt.CellStoreValue(&c, fn_cell, fn_bytes, 32, word.EncodeObjectUnchecked(widget))
    _ = bt.CellStoreValue(&c, fn_cell, fn_bytes, 40, word.EncodeObjectUnchecked(cc))

    // 5. WeakRef -> `widget` + WeakMap (`wm`) with 1 live entry (`widget` -> `arr`) and 1 dead entry (`dead_k` -> `dead_v`).
    dead_orphan_bytes: u64 = 24
    dead_orphan := try old.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, dead_orphan_bytes, s_obj_root, 0, none)
    dead_k := try old.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 24, s_obj_root, 0, none)
    dead_v := try old.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 24, s_obj_root, 0, none)

    wr_bytes: u64 = halo.WeakRefMinBytes
    wr := try n.AllocCell(&c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, wr_bytes, s_wr, 0, 0, none)
    _ = bt.CellStoreValue(&c, wr, wr_bytes, halo.OffWeakRefTarget, word.EncodeObjectUnchecked(widget))

    wm_slots := halo.WeakEntrySlot(4, halo.WStrideMap, 4)
    wm_tbl_bytes := halo.StoreHeaderBytes +% (u64(wm_slots) << 3)
    wm_tbl := try old.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, wm_tbl_bytes, halo.AnyStoreLayout, halo.WeakTableKindMap, none)
    wm_bytes: u64 = 24
    wm := try old.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, wm_bytes, s_wm, 0, none)
    _ = bt.CellStoreRef32(&c, wm_tbl, wm_tbl_bytes, 8, wm_slots)
    _ = bt.CellStoreRef32(&c, wm_tbl, wm_tbl_bytes, halo.OffStoreCapacity, wm_slots)
    _ = bt.CellStoreRef32(&c, wm_tbl, wm_tbl_bytes, 16, 0)
    _ = bt.CellStoreRef32(&c, wm_tbl, wm_tbl_bytes, halo.OffTableOwner, wm)
    var ws_i: u32 = 0
    for ws_i < wm_slots {
        _ = bt.CellStoreValue(&c, wm_tbl, wm_tbl_bytes, halo.WeakSlotOff(ws_i), word.Undefined)
        ws_i = ws_i +% 1
    }
    _ = bt.CellStoreRef32(&c, wm, cage.ObjectHeaderBytes, cage.OffElements, wm_tbl)
    _ = bt.CellStoreValue(&c, wm_tbl, wm_tbl_bytes, halo.WeakSlotOff(1), word.BoxInt32(2))
    _ = bt.CellStoreValue(&c, wm_tbl, wm_tbl_bytes, halo.WeakSlotOff(0), word.BoxInt32(2))
    es0 := halo.WeakEntrySlot(4, halo.WStrideMap, 0)
    _ = bt.CellStoreValue(&c, wm_tbl, wm_tbl_bytes, halo.WeakSlotOff(es0), word.EncodeObjectUnchecked(widget))
    _ = bt.CellStoreValue(&c, wm_tbl, wm_tbl_bytes, halo.WeakSlotOff(es0 +% 1), word.EncodeObjectUnchecked(arr))
    es1 := halo.WeakEntrySlot(4, halo.WStrideMap, 1)
    _ = bt.CellStoreValue(&c, wm_tbl, wm_tbl_bytes, halo.WeakSlotOff(es1), word.EncodeObjectUnchecked(dead_k))
    _ = bt.CellStoreValue(&c, wm_tbl, wm_tbl_bytes, halo.WeakSlotOff(es1 +% 1), word.EncodeObjectUnchecked(dead_v))

    // 6. Root the graph via VM stack frame (`fn_cell`, `arr`) + MultiRootSource (Handles, Globals, Realm, Pending, Trusted).
    fp := vs.Base()
    fbytes := stack.LumenFrameBytes(1, 2, 1)
    vs.WriteFrameHeader(fp, stack.LumenFrameHeader(
        caller_vm_sp: 0,
        code_cell: stack.EncodeLumenCodeCell(ray_fn, true),
        return_state: 0,
        argc: 1,
        caller_realm: 0,
    ))
    vs.WriteFrameCell(fp, stack.CellCallee, word.EncodeObjectUnchecked(fn_cell))
    vs.WriteFrameCell(fp, stack.CellArgsBase, word.EncodeObjectUnchecked(arr))
    vs.ClearFrameArgsOnly(fp)
    agent_cx.vm_sp = fp +% fbytes
    agent_cx.lumen_fp = fp

    var src := MultiRootSource(
        handles: List[word.Value].New(sys.arena),
        globals: List[word.Value].New(sys.arena),
        realm: List[word.Value].New(sys.arena),
        pending: List[word.Value].New(sys.arena),
        trusted_r: List[word.Value].New(sys.arena),
    )
    try src.handles.Push(word.EncodeObjectUnchecked(widget))
    try src.globals.Push(word.EncodeObjectUnchecked(wr))
    try src.realm.Push(word.EncodeObjectUnchecked(wm))

    live_count_want: u64 = 14
    expected_dead_cells: u64 = 3
    expected_live_bytes := str_flat_bytes +% str_tail_bytes +% str_rope_bytes +% arr_elems_bytes +% obj_elems_bytes +% obj_ov_bytes +% arr_bytes +% widget_bytes +% dyn_bytes +% cc_bytes +% fn_bytes +% wr_bytes +% wm_tbl_bytes +% wm_bytes

    // HV1 linear Walk census across committed nursery + old blocks.
    open_top := n.OpenTop(&agent_cx)
    hv := HeapView(c: &c, bt: &bt, shapes: &shapes, types: &types, open_top: open_top, open_block: n.OpenBlock())
    rep := try Walk(sys.arena, &hv, &cx.NoVerifyHooks)
    Assert(rep.Ok())
    Assert(rep.cells == Trunc[u32](live_count_want +% expected_dead_cells))

    // HW3 snapshot: capture EVERY byte of every committed block and allocator counters BEFORE HeapWalk.
    // Find all blocks in Bt that are Nursery or OldPrivate (blocks 1..255).
    var snap_blocks := List[u32].New(sys.arena)
    defer {
        _ = snap_blocks.Done()
    }
    var snap_bytes := List[u8].New(sys.arena)
    defer {
        _ = snap_bytes.Done()
    }
    for bi in 1..256 {
        b := Trunc[u32](Cast[u64](bi))
        st := bt.LoadState(b)
        if st == trusted.BlockStateNursery || st == trusted.BlockStateOldPrivate {
            try snap_blocks.Push(b)
            base_off := u64(b) *% cage.BlockSize
            var k: u64 = 0
            for k < cage.BlockSize {
                try snap_bytes.Push(c.ReadObjectByte(base_off +% k))
                k = k +% 1
            }
        }
    }
    pre_alloc_top := agent_cx.alloc_top
    pre_alloc_limit := agent_cx.alloc_limit
    pre_old_bytes := old.AllocatedBytes()
    pre_nursery_blocks := n.BlockCount()
    pre_open_top := n.OpenTop(&agent_cx)

    // Run HeapWalk with TestDescribeCell + TestDescribeEdge into WalkGraph.
    hooks := HeapWalkHooks(ctx: 0xC1A5_5E57, describe_cell: some(TestDescribeCell), describe_edge: some(TestDescribeEdge))
    var graph := WalkGraph.New(sys.arena)
    defer graph.Close()
    var input := HeapWalkInput[MultiRootSource](
        c: &c,
        bt: &bt,
        shapes: &shapes,
        types: &types,
        agent_cx: mut agent_cx,
        vs: mut vs,
        code_table: &ct,
        source: mut src,
        open_top: open_top,
        open_block: n.OpenBlock(),
        include_public: false,
    )
    summary := try HeapWalk(sys.arena, mut input, &hooks, mut graph)

    // Assert HW3: ZERO JS-heap allocations and ZERO bytes changed in walked JS heap!
    Assert(input.agent_cx.alloc_top == pre_alloc_top)
    Assert(input.agent_cx.alloc_limit == pre_alloc_limit)
    Assert(old.AllocatedBytes() == pre_old_bytes)
    Assert(n.BlockCount() == pre_nursery_blocks)
    Assert(n.OpenTop(&*input.agent_cx) == pre_open_top)
    var byte_cursor := 0
    for b in snap_blocks.Items() {
        base_off := u64(b) *% cage.BlockSize
        var k: u64 = 0
        for k < cage.BlockSize {
            Assert(c.ReadObjectByte(base_off +% k) == snap_bytes.Items()[byte_cursor])
            byte_cursor += 1
            k = k +% 1
        }
    }
    Assert(!bt.HasMarkBit(widget) && !bt.HasMarkBit(dead_orphan))

    // Assert 02-sec-15 / HV1 live census equality.
    Assert(summary.unsized == 0 && !summary.broken_stack)
    Assert(graph.FindNodeByCell(str_flat).IsSome())
    Assert(graph.FindNodeByCell(str_tail).IsSome())
    Assert(graph.FindNodeByCell(str_rope).IsSome())
    Assert(graph.FindNodeByCell(arr_elems).IsSome())
    Assert(graph.FindNodeByCell(obj_elems).IsSome())
    Assert(graph.FindNodeByCell(obj_ov).IsSome())
    Assert(graph.FindNodeByCell(arr).IsSome())
    Assert(graph.FindNodeByCell(widget).IsSome())
    Assert(graph.FindNodeByCell(dyn_env).IsSome())
    Assert(graph.FindNodeByCell(cc).IsSome())
    Assert(graph.FindNodeByCell(fn_cell).IsSome())
    Assert(graph.FindNodeByCell(wr).IsSome())
    Assert(graph.FindNodeByCell(wm_tbl).IsSome())
    Assert(graph.FindNodeByCell(wm).IsSome())
    Assert(summary.cell_nodes <= Trunc[u32](live_count_want))
    Assert(summary.cell_nodes == Trunc[u32](live_count_want))
    Assert(summary.total_self_bytes == expected_live_bytes)
    Assert(summary.node_count == summary.synthetic_nodes +% summary.cell_nodes)
    Assert(summary.edge_count == summary.hub_edges +% summary.root_edges +% summary.cell_edges)
    Assert(summary.weak_edges >= 2)
    Assert(graph.FindNodeByCell(dead_orphan).IsNone())
    Assert(graph.FindNodeByCell(dead_k).IsNone())
    Assert(graph.FindNodeByCell(dead_v).IsNone())

    // Verify per-node edge_count matches emitted edges 1-to-1.
    for node in graph.nodes.Items() {
        Assert(Cast[int](node.edge_count) == graph.EdgeCountFrom(node.id))
    }

    // Verify HW1 & CL8 node/edge naming for every required kind!
    wn_widget := graph.FindNodeByCell(widget).Must()
    Assert(NameEquals(&wn_widget.name, "CustomWidget") && wn_widget.external_size == 256)

    wn_fn := graph.FindNodeByCell(fn_cell).Must()
    Assert(wn_fn.kind == NodeKind.Function)
    Assert(NameEquals(&wn_fn.fn_name, "renderWidget") && NameEquals(&wn_fn.source_url, "widget.ts"))
    Assert(wn_fn.has_source_pos && wn_fn.source_line == 42 && wn_fn.source_col == 7)

    wn_str := graph.FindNodeByCell(str_flat).Must()
    Assert(wn_str.kind == NodeKind.String && NameEquals(&wn_str.string_prefix, "hello_oct_heap"))

    var widget_edges := List[WalkEdge].New(sys.arena)
    defer {
        _ = widget_edges.Done()
    }
    try graph.EdgesFrom(wn_widget.id, mut widget_edges)
    var saw_prop := false
    var saw_elem_store := false
    var saw_ov_store := false
    for e in widget_edges.Items() {
        if e.kind == EdgeKind.Property && NameEquals(&e.name, "widgetName") {
            saw_prop = true
        } else if e.kind == EdgeKind.Internal && NameEquals(&e.name, "elements") {
            saw_elem_store = true
        } else if e.kind == EdgeKind.Internal && NameEquals(&e.name, "overflow") {
            saw_ov_store = true
        }
    }
    Assert(saw_prop && saw_elem_store && saw_ov_store)

    wn_ov := graph.FindNodeByCell(obj_ov).Must()
    var ov_edges := List[WalkEdge].New(sys.arena)
    defer {
        _ = ov_edges.Done()
    }
    try graph.EdgesFrom(wn_ov.id, mut ov_edges)
    Assert(ov_edges.Len() == 1 && ov_edges.Items()[0].kind == EdgeKind.Property && NameEquals(&ov_edges.Items()[0].name, "extraProp"))

    wn_arr_elems := graph.FindNodeByCell(arr_elems).Must()
    var elem_edges := List[WalkEdge].New(sys.arena)
    defer {
        _ = elem_edges.Done()
    }
    try graph.EdgesFrom(wn_arr_elems.id, mut elem_edges)
    Assert(elem_edges.Len() == 1 && elem_edges.Items()[0].kind == EdgeKind.Element && elem_edges.Items()[0].has_index && elem_edges.Items()[0].index == 1 && NameEquals(&elem_edges.Items()[0].name, "1"))

    wn_dyn := graph.FindNodeByCell(dyn_env).Must()
    var dyn_edges := List[WalkEdge].New(sys.arena)
    defer {
        _ = dyn_edges.Done()
    }
    try graph.EdgesFrom(wn_dyn.id, mut dyn_edges)
    var saw_cl8_ctx := false
    for e in dyn_edges.Items() {
        if e.kind == EdgeKind.Context && NameEquals(&e.name, "capturedSecret") {
            saw_cl8_ctx = true
        }
    }
    Assert(saw_cl8_ctx)

    wn_wr := graph.FindNodeByCell(wr).Must()
    var wr_edges := List[WalkEdge].New(sys.arena)
    defer {
        _ = wr_edges.Done()
    }
    try graph.EdgesFrom(wn_wr.id, mut wr_edges)
    Assert(wr_edges.Len() == 1 && wr_edges.Items()[0].kind == EdgeKind.Weak)
}

test "L8-04 HW2 end-to-end HeapWalkWithIds keeps surviving node IDs identical across StressEvacuateAll" (sys: &System) {
    var tbl := vm.ReservationTable.New(sys.arena)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(sys.arena, mut tbl, 1, 16_777_216)
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(4096, 256)
    defer bt.Release(&pool)
    var chunks := halo.ChunkPool.New(sys.arena, &c)
    defer chunks.Close()
    var shapes := try trusted.ShapeTable.New(4096, 16)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    try RegisterHwTypes(mut types)
    s_obj := try HwShapeOf(mut shapes, HwTCustomObj, 0, 1)

    var agent_cx := cx.NewCx()
    agent_cx.agent_id = 1
    agent_cx.cage_base = c.ObjBase()
    var bctx := try barrier.BarrierContext.New(sys.arena, &pool, mut agent_cx)
    defer bctx.Release()
    var old := halo.OldAllocator.New(sys.arena, 1, 1)
    defer old.Close()
    var large := halo.LargeAllocator.New(sys.arena, 1, 1)
    defer large.Close()
    var cycle := try halo.OldCycle.New(sys.arena, &pool, 1, 1, trusted.DefaultMarkWorklistEntries)
    defer cycle.Release()
    var n := halo.Nursery.New(sys.arena, 1)
    defer {
        _ = n.Release(&c, &tbl, mut bt, mut chunks, mut agent_cx, none)
    }
    var vs := try stack.VmStack.New(65_536, 65_536)
    defer vs.Release()
    var ct := try trusted.CodeTable.New(64, 16)
    defer ct.Release()
    var trem := halo.TrustedRemembered.New(sys.arena)
    defer trem.Close()

    cycle.AttachWalkIds()

    // Nursery object `obj_a` pointing to old object `obj_b`, plus unreferenced `obj_dead`.
    obj_b := try old.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 24, s_obj, 0, none)
    _ = bt.CellStoreValue(&c, obj_b, 24, 16, word.BoxInt32(77))
    obj_a := try n.AllocCell(&c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, 24, s_obj, 0, 0, none)
    _ = bt.CellStoreValue(&c, obj_a, 24, 16, word.EncodeObjectUnchecked(obj_b))
    obj_dead := try old.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 24, s_obj, 0, none)

    var src := MultiRootSource(
        handles: List[word.Value].New(sys.arena),
        globals: List[word.Value].New(sys.arena),
        realm: List[word.Value].New(sys.arena),
        pending: List[word.Value].New(sys.arena),
        trusted_r: List[word.Value].New(sys.arena),
    )
    try src.handles.Push(word.EncodeObjectUnchecked(obj_a))

    // Walk pass 1 with stable IDs attached.
    var g1 := WalkGraph.New(sys.arena)
    defer g1.Close()
    op1 := n.OpenTop(&agent_cx)
    var in1 := HeapWalkInput[MultiRootSource](
        c: &c, bt: &bt, shapes: &shapes, types: &types,
        agent_cx: mut agent_cx, vs: mut vs, code_table: &ct, source: mut src,
        open_top: op1, open_block: n.OpenBlock(), include_public: false,
    )
    sum1 := try HeapWalkWithIds(sys.arena, mut in1, &NoHeapWalkHooks, cycle.WalkIdsMut(), mut g1)
    Assert(sum1.cell_nodes == 2 && g1.FindNodeByCell(obj_dead).IsNone())
    id_a := g1.FindNodeByCell(obj_a).Must().id
    id_b := g1.FindNodeByCell(obj_b).Must().id
    Assert(id_a != id_b && (id_a & 1) == 1 && (id_b & 1) == 1)

    // Evacuate both nursery and old space (`StressEvacuateAll`).
    in1.agent_cx.stress = halo.StressEvacuateAll
    var parts := halo.NurseryParts(
        c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, old: mut old,
        bctx: mut bctx, agent_cx: mut agent_cx, layouts: halo.Layouts(shapes: &shapes, types: &types),
        state: none, cycle: mut cycle, large: mut large,
    )
    var nroots := halo.NurseryRoots[MultiRootSource](vs: mut vs, code_table: &ct, source: mut src, trusted_rem: mut trem)
    _ = try n.Collect(sys.arena, mut parts, mut nroots)
    Assert(n.RunOldCycle(sys.arena, mut parts, mut nroots))

    new_a := word.RefIndex(nroots.source.handles.Items()[0])
    Assert(new_a != obj_a)
    new_b := word.RefIndex(parts.bt.CellLoadValue(&c, new_a, 24, 16))
    Assert(new_b != obj_b)

    // Walk pass 2 with the same attached WalkIdTable: IDs must match pass 1 identically!
    var g2 := WalkGraph.New(sys.arena)
    defer g2.Close()
    op2 := n.OpenTop(&*parts.agent_cx)
    var in2 := HeapWalkInput[MultiRootSource](
        c: &c, bt: &*parts.bt, shapes: &shapes, types: &types,
        agent_cx: mut *parts.agent_cx, vs: mut *nroots.vs, code_table: &ct, source: mut *nroots.source,
        open_top: op2, open_block: n.OpenBlock(), include_public: false,
    )
    sum2 := try HeapWalkWithIds(sys.arena, mut in2, &NoHeapWalkHooks, parts.cycle.WalkIdsMut(), mut g2)
    Assert(sum2.cell_nodes == 2 && parts.cycle.WalkIds().Len() == 2)
    Assert(g2.FindNodeByCell(new_a).Must().id == id_a)
    Assert(g2.FindNodeByCell(new_b).Must().id == id_b)
    if new_a != obj_a && new_b != obj_a {
        Assert(g2.FindNodeByCell(obj_a).IsNone())
    }
    if new_a != obj_b && new_b != obj_b {
        Assert(g2.FindNodeByCell(obj_b).IsNone())
    }
    if new_a != obj_dead && new_b != obj_dead {
        Assert(g2.FindNodeByCell(obj_dead).IsNone())
    }
}

test "L8-04 HW1/HW3/G1 regression: >32KiB large cells, !include_public zero unsized + WeakMap public keys, UTF-8 prefix truncation, corrupt G1" (sys: &System) {
    var tbl := vm.ReservationTable.New(sys.arena)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(sys.arena, mut tbl, 1, 8_388_608)
    defer {
        _ = ts.Teardown(mut tbl)
    }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(4096, 512)
    defer bt.Release(&pool)
    var chunks := halo.ChunkPool.New(sys.arena, &c)
    defer chunks.Close()
    var shapes := try trusted.ShapeTable.New(4096, 16)
    defer shapes.Release()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    try RegisterHwTypes(mut types)

    s_obj := try HwShapeOf(mut shapes, HwTCustomObj, 0, 1)
    s_wm := try HwShapeOf(mut shapes, HwTWeakMap, 1, 0)
    s_str := u32(HwTStrFlat)

    var agent_cx := cx.NewCx()
    agent_cx.agent_id = 1
    agent_cx.cage_base = c.ObjBase()
    var old := halo.OldAllocator.New(sys.arena, 1, 1)
    defer old.Close()
    var n := halo.Nursery.New(sys.arena, 1)
    defer {
        _ = n.Release(&c, &tbl, mut bt, mut chunks, mut agent_cx, none)
    }
    var large := halo.LargeAllocator.New(sys.arena, 1, 1)
    defer large.Close()
    var pub := halo.PublicBlockAllocator.New(sys.arena, 1)
    defer pub.Close()
    var vs := try stack.VmStack.New(65_536, 65_536)
    defer vs.Release()
    var ct := try trusted.CodeTable.New(64, 16)
    defer ct.Release()

    // 1. >32 KiB large object (40,960B) + cross-block-boundary large object (32,768B starting on non-zero page 7).
    lg_pad := try large.AllocLarge(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 28_672, s_str, 1, false, none)
    _ = lg_pad
    lg_cross_sz: u64 = 32_768
    lg_cross := try large.AllocLarge(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, lg_cross_sz, s_str, 1, false, none)
    _ = bt.CellStoreValue(&c, lg_cross, lg_cross_sz, 16, lg_cross_sz -% 24)
    lg_big_sz: u64 = 40_960
    lg_big := try large.AllocLarge(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, lg_big_sz, s_str, 1, false, none)
    _ = bt.CellStoreValue(&c, lg_big, lg_big_sz, 16, lg_big_sz -% 24)

    // 2. Public cell referenced directly AND used as a WeakMap key for a private value (`!include_public` test).
    pub_key := try pub.AllocPublic(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 24, s_obj, 0, true, none)
    holder := try n.AllocCell(&c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, 24, s_obj, 0, 0, none)
    _ = bt.CellStoreValue(&c, holder, 24, 16, word.EncodeObjectUnchecked(pub_key))

    wm_priv_val := try n.AllocCell(&c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, 24, s_obj, 0, 0, none)
    wm_slots := halo.WeakEntrySlot(4, halo.WStrideMap, 4)
    wm_tbl_bytes := halo.StoreHeaderBytes +% (u64(wm_slots) << 3)
    wm_tbl := try old.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, wm_tbl_bytes, halo.AnyStoreLayout, halo.WeakTableKindMap, none)
    wm := try old.AllocOld(&c, &tbl, &pool, mut bt, mut chunks, &agent_cx, 24, s_wm, 0, none)
    _ = bt.CellStoreRef32(&c, wm_tbl, wm_tbl_bytes, 8, wm_slots)
    _ = bt.CellStoreRef32(&c, wm_tbl, wm_tbl_bytes, halo.OffStoreCapacity, wm_slots)
    _ = bt.CellStoreRef32(&c, wm_tbl, wm_tbl_bytes, halo.OffTableOwner, wm)
    var ws_i: u32 = 0
    for ws_i < wm_slots {
        _ = bt.CellStoreValue(&c, wm_tbl, wm_tbl_bytes, halo.WeakSlotOff(ws_i), word.Undefined)
        ws_i = ws_i +% 1
    }
    _ = bt.CellStoreRef32(&c, wm, cage.ObjectHeaderBytes, cage.OffElements, wm_tbl)
    _ = bt.CellStoreValue(&c, wm_tbl, wm_tbl_bytes, halo.WeakSlotOff(1), word.BoxInt32(1))
    _ = bt.CellStoreValue(&c, wm_tbl, wm_tbl_bytes, halo.WeakSlotOff(0), word.BoxInt32(1))
    es0 := halo.WeakEntrySlot(4, halo.WStrideMap, 0)
    _ = bt.CellStoreValue(&c, wm_tbl, wm_tbl_bytes, halo.WeakSlotOff(es0), word.EncodeObjectUnchecked(pub_key))
    _ = bt.CellStoreValue(&c, wm_tbl, wm_tbl_bytes, halo.WeakSlotOff(es0 +% 1), word.EncodeObjectUnchecked(wm_priv_val))

    // 3. Two >64B flat UTF-8 strings testing UTF-8 boundary truncation at byte 64:
    //    (a) 2-byte UTF-8 char straddling bytes 63..64 -> prefix must keep 63 valid ASCII bytes (not "").
    //    (b) 3-byte UTF-8 char completing exactly at bytes 61..63 + 'a' at 64 -> prefix must keep all 64 bytes.
    var sbuf1: [70]u8 = [0x61; 70]
    sbuf1[63] = 0xC3
    sbuf1[64] = 0xA9
    str_split := try n.AllocCell(&c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, 96, s_str, 1, 0, none)
    _ = bt.CellStoreValue(&c, str_split, 96, 16, 70)
    Assert(bt.CellWriteBytes(&c, str_split, 96, 24, sbuf1[..]))

    var sbuf2: [70]u8 = [0x62; 70]
    sbuf2[61] = 0xE2
    sbuf2[62] = 0x82
    sbuf2[63] = 0xAC
    str_exact := try n.AllocCell(&c, &tbl, &pool, mut bt, mut chunks, mut agent_cx, 96, s_str, 1, 0, none)
    _ = bt.CellStoreValue(&c, str_exact, 96, 16, 70)
    Assert(bt.CellWriteBytes(&c, str_exact, 96, 24, sbuf2[..]))

    var src := MultiRootSource(
        handles: List[word.Value].New(sys.arena),
        globals: List[word.Value].New(sys.arena),
        realm: List[word.Value].New(sys.arena),
        pending: List[word.Value].New(sys.arena),
        trusted_r: List[word.Value].New(sys.arena),
    )
    try src.handles.Push(word.EncodeObjectUnchecked(lg_cross))
    try src.handles.Push(word.EncodeObjectUnchecked(lg_big))
    try src.handles.Push(word.EncodeObjectUnchecked(holder))
    try src.handles.Push(word.EncodeObjectUnchecked(wm))
    try src.handles.Push(word.EncodeStringUnchecked(str_split))
    try src.handles.Push(word.EncodeStringUnchecked(str_exact))

    var g := WalkGraph.New(sys.arena)
    defer g.Close()
    op := n.OpenTop(&agent_cx)
    var input := HeapWalkInput[MultiRootSource](
        c: &c, bt: &bt, shapes: &shapes, types: &types,
        agent_cx: mut agent_cx, vs: mut vs, code_table: &ct, source: mut src,
        open_top: op, open_block: n.OpenBlock(), include_public: false,
    )
    summary := try HeapWalk(sys.arena, mut input, &NoHeapWalkHooks, mut g)

    // Excluding public references must report unsized == 0 while still retaining WeakMap values keyed by public cells.
    Assert(summary.unsized == 0)
    Assert(g.FindNodeByCell(pub_key).IsNone())
    Assert(g.FindNodeByCell(wm_priv_val).IsSome())
    Assert(g.FindNodeByCell(lg_cross).Must().self_size == lg_cross_sz)
    Assert(g.FindNodeByCell(lg_big).Must().self_size == lg_big_sz)
    Assert(g.FindNodeByCell(str_split).Must().string_prefix.Len() == 63)
    Assert(g.FindNodeByCell(str_exact).Must().string_prefix.Len() == 64)

    // 4. Corrupt/out-of-range root target triggers `unsized` accounting with zero panic (`G1`).
    try input.source.handles.Push(word.EncodeObjectUnchecked(0x00FF_FFFF))
    var g_bad := WalkGraph.New(sys.arena)
    defer g_bad.Close()
    sum_bad := try HeapWalk(sys.arena, mut input, &NoHeapWalkHooks, mut g_bad)
    Assert(sum_bad.unsized == 1 && sum_bad.cell_nodes == summary.cell_nodes)
}
