// Why: heap snapshots and inspector graphs need single-pass streaming emission of nodes and labeled edges with stable IDs and zero JS-heap allocation.
// What: `HeapWalk` and `HeapWalkWithIds`.
// How: drives `WalkMarkState` root/BFS/ephemeron marking, then emits root/synthetic nodes and per-cell edges in one pass using a per-shape inline-slot key cache and `HeapWalkHooks`.

import cage
import cx
import halo
import trusted
import word

LookupNodeId(idx: u32, ids: &halo.WalkIdTable, ephemeral: &Map[u32, u64]): u64 {
    if ids.IsAttached() {
        return ids.Get(idx)
    }
    if existing := ephemeral.Get(&idx) {
        return *existing
    }
    return 0
}

// Instance type classification constants mirroring `oct_object.cell`.
const InstOrdinary: u16 = 1
const InstArray: u16 = 2
const InstFnFirst: u16 = 3
const InstFnLast: u16 = 9
const InstBoundFn: u16 = 10
const InstProxy: u16 = 11
const InstDate: u16 = 19
const InstRegExp: u16 = 20
const InstError: u16 = 21
const InstMap: u16 = 22
const InstSet: u16 = 23
const InstWeakMap: u16 = 24
const InstWeakSet: u16 = 25
const InstWeakRef: u16 = 26
const InstFinalizationRegistry: u16 = 27
const InstArrayBuffer: u16 = 28
const InstSharedArrayBuffer: u16 = 29
const InstDataView: u16 = 30
const InstTypedArrayFirst: u16 = 31
const InstTypedArrayLast: u16 = 42
const InstPromise: u16 = 43
const InstGenerator: u16 = 44
const InstModuleNs: u16 = 45
const InstGlobalObj: u16 = 46
const InstWindowProxy: u16 = 47
const InstNativeClass: u16 = 48
const InstSharedStruct: u16 = 49
const InstSharedArray: u16 = 50
const InstDynEnv: u16 = 128
const InstClosureCell: u16 = 129
const InstOverflow: u16 = 130
const InstAccessorPair: u16 = 131
const InstStringFlat: u16 = 132
const InstStringRope: u16 = 133
const InstStringSlice: u16 = 134
const InstStringThin: u16 = 135
const InstSymbol: u16 = 136
const InstBigInt: u16 = 137
const InstStoreFirst: u16 = 250
const InstStoreLast: u16 = 255

DefaultNodeKind(inst: u16): NodeKind {
    if inst == InstArray || inst == InstSharedArray {
        return NodeKind.Array
    }
    if (inst >= InstFnFirst && inst <= InstFnLast) || inst == InstBoundFn {
        return NodeKind.Function
    }
    if inst >= InstStringFlat && inst <= InstStringThin {
        return NodeKind.String
    }
    if inst == InstSymbol {
        return NodeKind.Symbol
    }
    if inst == InstBigInt {
        return NodeKind.BigInt
    }
    if inst == InstClosureCell {
        return NodeKind.ClosureCell
    }
    if inst == InstDynEnv {
        return NodeKind.DynEnv
    }
    if inst == InstOverflow || (inst >= InstStoreFirst && inst <= InstStoreLast) {
        return NodeKind.Store
    }
    if inst == InstAccessorPair {
        return NodeKind.AccessorPair
    }
    if inst == InstNativeClass {
        return NodeKind.NativeClass
    }
    if inst >= 128 {
        return NodeKind.Internal
    }
    return NodeKind.Object
}

DefaultTypeName(inst: u16): str {
    if inst == InstOrdinary { return "Object" }
    if inst == InstArray { return "Array" }
    if inst >= InstFnFirst && inst <= InstFnLast { return "Function" }
    if inst == InstBoundFn { return "BoundFunction" }
    if inst == InstProxy { return "Proxy" }
    if inst == InstDate { return "Date" }
    if inst == InstRegExp { return "RegExp" }
    if inst == InstError { return "Error" }
    if inst == InstMap { return "Map" }
    if inst == InstSet { return "Set" }
    if inst == InstWeakMap { return "WeakMap" }
    if inst == InstWeakSet { return "WeakSet" }
    if inst == InstWeakRef { return "WeakRef" }
    if inst == InstFinalizationRegistry { return "FinalizationRegistry" }
    if inst == InstArrayBuffer { return "ArrayBuffer" }
    if inst == InstSharedArrayBuffer { return "SharedArrayBuffer" }
    if inst == InstDataView { return "DataView" }
    if inst >= InstTypedArrayFirst && inst <= InstTypedArrayLast { return "TypedArray" }
    if inst == InstPromise { return "Promise" }
    if inst == InstGenerator { return "Generator" }
    if inst == InstModuleNs { return "ModuleNamespace" }
    if inst == InstGlobalObj { return "global" }
    if inst == InstWindowProxy { return "WindowProxy" }
    if inst == InstNativeClass { return "NativeClass" }
    if inst == InstSharedStruct { return "SharedStruct" }
    if inst == InstSharedArray { return "SharedArray" }
    if inst == InstDynEnv { return "DynEnv" }
    if inst == InstClosureCell { return "ClosureCell" }
    if inst == InstOverflow { return "OverflowStore" }
    if inst == InstAccessorPair { return "AccessorPair" }
    if inst >= InstStringFlat && inst <= InstStringThin { return "String" }
    if inst == InstSymbol { return "Symbol" }
    if inst == InstBigInt { return "BigInt" }
    if inst >= InstStoreFirst && inst <= InstStoreLast { return "ElementsStore" }
    return "Cell"
}

BuildDefaultCellDesc(
    c: &cage.Cage,
    bt: &trusted.BlockTable,
    idx: u32,
    hdr: &trusted.CellReader,
    cell: &trusted.CellReader,
    plan: &halo.CellPlan,
): CellDescription {
    sid := hdr.U32(cage.OffShapeId)
    inst := plan.instance_type
    var desc := CellDescription(
        kind: DefaultNodeKind(inst),
        instance_type: inst,
        shape_id: sid,
        self_size: plan.bytes,
        external_size: 0,
        name: NameBuf.FromStr(DefaultTypeName(inst)),
        string_prefix: EmptyNameBuf,
        fn_name: EmptyNameBuf,
        source_url: EmptyNameBuf,
        source_line: 0,
        source_col: 0,
        has_source_pos: false,
    )
    // For flat UTF-8/ASCII strings, extract up to 64 prefix bytes without flattening or mutating anything (HW3).
    if sid == u32(InstStringFlat) && plan.bytes >= 24 {
        aux := hdr.U8(cage.OffAux8)
        if (aux & 0x03) != 0 {
            blen := u64(cell.U32(16))
            if blen > 0 && blen <= plan.bytes -% 24 {
                take := if blen > 65 { u64(65) } else { blen }
                if bytes := bt.CellBytes(c, idx, plan.bytes, 24, take) {
                    _ = desc.string_prefix.SetUtf8Prefix(bytes, 64)
                }
            }
        }
    }
    return desc
}

/// Reusable O(1) inline-slot -> property-key cache for the current shape (eliminates O(P^2) descriptor scans).
linear view struct InlineSlotKeyCache {
    cached_sid: u32
    keys: List[u32]
}

InlineSlotKeyCache.New(a: &Arena): InlineSlotKeyCache from a {
    return InlineSlotKeyCache(cached_sid: 0, keys: List[u32].New(a))
}

InlineSlotKeyCache.Prepare(mut self, shapes: &trusted.ShapeTable, sid: u32) {
    if sid == self.cached_sid {
        return
    }
    self.cached_sid = sid
    self.keys.Clear()
    if sid < trusted.FirstDynamicShapeId {
        return
    }
    sr := shapes.RefExact(sid) else {
        return
    }
    rec := sr.LookupView()
    n := u32(rec.prop_count)
    if n == 0 {
        return
    }
    // Single O(P) forward pass: later descriptors overwrite earlier ones for the same slot,
    // matching exact reverse-scan last-descriptor-wins semantics.
    var i: u32 = 0
    for i < n {
        d := rec.descriptors.At(i)
        slot := Trunc[u32](d >> DescSlotShift)
        key_id := Trunc[u32](d)
        slot_i := Cast[int](slot)
        if slot_i >= self.keys.Len() {
            self.keys.Resize(slot_i + 1, 0) else {
                self.cached_sid = 0
                return
            }
        }
        self.keys.ItemsMut()[slot_i] = key_id
        i = i +% 1
    }
}

InlineSlotKeyCache.Lookup(&self, shapes: &trusted.ShapeTable, sid: u32, slot: u32): u32 {
    if sid < trusted.FirstDynamicShapeId {
        return 0
    }
    if sid == self.cached_sid {
        si := Cast[int](slot)
        if si >= 0 && si < self.keys.Len() {
            return self.keys.Items()[si]
        }
        return 0
    }
    // Fallback if Resize failed on OOM.
    sr := shapes.RefExact(sid) else {
        return 0
    }
    rec := sr.LookupView()
    var i := u32(rec.prop_count)
    for i > 0 {
        i = i -% 1
        d := rec.descriptors.At(i)
        if Trunc[u32](d >> DescSlotShift) == slot {
            return Trunc[u32](d)
        }
    }
    return 0
}

InlineSlotKeyCache.Close(self) {
    InlineSlotKeyCache(cached_sid, keys) := self
    _ = cached_sid
    _ = keys.Done()
}

DefaultEdgeLabel(inst: u16, section: u8, index: u32, var_kind: u8, prop_key_id: u32): EdgeDescription {
    if section == halo.FieldSecWord1 {
        lbl := if index == 0 { "elements" } else { "overflow" }
        return EdgeDescription(kind: EdgeKind.Internal, name: NameBuf.FromStr(lbl), index: 0, has_index: false)
    }
    if section == halo.FieldSecFixed {
        var name := EmptyNameBuf
        if inst == InstClosureCell && index == 0 {
            name.Set("value")
        } else if inst == InstAccessorPair {
            name.Set(if index == 0 { "get" } else { "set" })
        } else if inst == InstDynEnv {
            if index == 1 { name.Set("outer") } else if index == 2 { name.Set("bindings") } else { name.SetIndexed("internal_", index) }
        } else if inst >= InstFnFirst && inst <= InstFnLast && index == 2 {
            name.Set("home_object")
        } else if inst == InstStringRope {
            name.Set(if index == 1 { "left" } else if index == 2 { "right" } else { "internal" })
        } else if inst == InstStringSlice && index == 1 {
            name.Set("parent")
        } else if inst == InstSymbol && index == 1 {
            name.Set("description")
        } else {
            name.SetIndexed("internal_", index)
        }
        return EdgeDescription(kind: EdgeKind.Internal, name: name, index: 0, has_index: false)
    }
    if section == halo.FieldSecVar {
        if var_kind == trusted.VarCaptures {
            var name := EmptyNameBuf
            name.SetIndexed("capture_", index)
            return EdgeDescription(kind: EdgeKind.Context, name: name, index: index, has_index: true)
        }
        if var_kind == trusted.VarSlots {
            var name := EmptyNameBuf
            name.SetIndexed("slot_", index)
            return EdgeDescription(kind: EdgeKind.Property, name: name, index: index, has_index: true)
        }
        var name := EmptyNameBuf
        name.SetU32(index)
        return EdgeDescription(kind: EdgeKind.Element, name: name, index: index, has_index: true)
    }
    var name := EmptyNameBuf
    if prop_key_id != 0 {
        name.SetIndexed("key#", prop_key_id)
    } else {
        name.SetIndexed("prop_", index)
    }
    return EdgeDescription(kind: EdgeKind.Property, name: name, index: index, has_index: true)
}

/// Single-pass per-cell edge collector: buffers outgoing edges for ONE cell into an arena scratch `List[WalkEdge]`
/// so `OnNode` receives exact `edge_count` and `halo.TraceCellWith` runs ONCE per cell instead of twice.
view struct WalkEdgeCollector {
    c: &cage.Cage
    bt: &trusted.BlockTable
    shapes: &trusted.ShapeTable
    cell: &trusted.CellReader
    agent_cx: &cx.Cx
    hooks: &HeapWalkHooks
    seen: &Map[u32, bool]
    ids: &halo.WalkIdTable
    ephemeral: &Map[u32, u64]
    slot_cache: &InlineSlotKeyCache
    idx: u32
    from_id: u64
    sid: u32
    fn_index: u32
    plan: &halo.CellPlan
    open_top: u32
    open_block: u32
    out: mut List[WalkEdge]
    weak_emitted: u32
    oom: bool
}

WalkEdgeCollector.PushTarget(mut self, target_idx: u32, off: u64, ed: EdgeDescription) {
    if target_idx == 0 || !self.seen.Has(&target_idx) {
        return
    }
    to_id := LookupNodeId(target_idx, self.ids, self.ephemeral)
    if to_id == 0 {
        return
    }
    _ = off
    edge := WalkEdge(
        from_id: self.from_id,
        to_id: to_id,
        from_idx: self.idx,
        to_idx: target_idx,
        kind: ed.kind,
        name: ed.name,
        index: ed.index,
        has_index: ed.has_index,
    )
    self.out.Push(edge) else {
        self.oom = true
        return
    }
    if ed.kind == EdgeKind.Weak {
        self.weak_emitted = self.weak_emitted +% 1
    }
}

WalkEdgeCollector.PushStrongField(mut self, target_idx: u32, off: u64) {
    if target_idx == 0 || !self.seen.Has(&target_idx) {
        return
    }
    sec := self.plan.FieldSection(off)
    prop_key := if sec.section == halo.FieldSecInlineSlot {
        self.slot_cache.Lookup(self.shapes, self.sid, sec.index)
    } else {
        u32(0)
    }
    var ed := DefaultEdgeLabel(self.plan.instance_type, sec.section, sec.index, sec.var_kind, prop_key)
    if cb := self.hooks.describe_edge {
        q := EdgeQuery(
            edge_kind: ed.kind,
            field_off: off,
            slot_or_index: sec.index,
            prop_key_id: prop_key,
            target_idx: target_idx,
            fn_index: self.fn_index,
        )
        cb(self.agent_cx, self.hooks.ctx, self.idx, &q, mut ed)
    }
    self.PushTarget(target_idx, off, ed)
}

impl halo.FieldVisitor for WalkEdgeCollector {
    ValueField(mut self, off: u64) {
        w := self.cell.Value(off)
        if word.IsReference(w) {
            self.PushStrongField(word.RefIndex(w), off)
        }
    }

    Ref32Field(mut self, off: u64) {
        t := self.cell.U32(off)
        if t != 0 {
            self.PushStrongField(t, off)
        }
    }
}

impl halo.CellTracer for WalkEdgeCollector {
    StrongRange(mut self, plan: &halo.CellPlan, from: u64, to: u64) {
        plan.Fields(from, to, mut *self)
    }

    WeakRefCell(mut self, idx: u32) {
        if idx == self.idx && self.plan.bytes >= halo.WeakRefMinBytes {
            w := self.cell.Value(halo.OffWeakRefTarget)
            if word.IsReference(w) {
                ed := EdgeDescription(
                    kind: EdgeKind.Weak,
                    name: NameBuf.FromStr("[[WeakRefTarget]]"),
                    index: 0,
                    has_index: false,
                )
                self.PushTarget(word.RefIndex(w), halo.OffWeakRefTarget, ed)
            }
        }
    }

    WeakCollectionCell(mut self, inst: u16, idx: u32, tbl: u32, is_fr: bool) {
        _ = inst
        _ = idx
        _ = is_fr
        if tbl != 0 {
            ed := EdgeDescription(
                kind: EdgeKind.Hidden,
                name: NameBuf.FromStr("table"),
                index: 0,
                has_index: false,
            )
            self.PushTarget(tbl, cage.OffElements, ed)
        }
    }

    WeakTableCell(mut self, idx: u32, kind: u8) {
        limit := WalkCellLimit(self.bt, idx, self.open_top, self.open_block)
        if kind == halo.WeakTableKindMap || kind == halo.WeakTableKindSet {
            stride := if kind == halo.WeakTableKindMap { halo.WStrideMap } else { halo.WStrideSet }
            td := halo.ReadWeakTableDesc(self.c, self.bt, idx, stride, limit) else {
                return
            }
            used := halo.WeakUsedCount(self.c, self.bt, &td)
            var ei: u32 = 0
            for ei < used {
                es := halo.WeakEntrySlot(td.ecap, stride, ei)
                ek := halo.LoadWeakSlot(self.c, self.bt, &td, es)
                if word.IsReference(ek) {
                    var kname := EmptyNameBuf
                    kname.SetIndexed("weak_key_", ei)
                    self.PushTarget(word.RefIndex(ek), halo.WeakSlotOff(es), EdgeDescription(kind: EdgeKind.Weak, name: kname, index: ei, has_index: true))
                }
                if stride == halo.WStrideMap {
                    ev := halo.LoadWeakSlot(self.c, self.bt, &td, es +% 1)
                    if word.IsReference(ev) {
                        var vname := EmptyNameBuf
                        vname.SetIndexed("weak_value_", ei)
                        self.PushTarget(word.RefIndex(ev), halo.WeakSlotOff(es +% 1), EdgeDescription(kind: EdgeKind.Internal, name: vname, index: ei, has_index: true))
                    }
                }
                ei = ei +% 1
            }
            return
        }
        if kind == halo.WeakTableKindFr {
            td := halo.ReadFrTableDesc(self.c, self.bt, idx, limit) else {
                return
            }
            used := halo.FrUsedCount(self.c, self.bt, &td)
            var i: u32 = 0
            for i < used {
                if halo.FrStateAt(self.c, self.bt, &td, i) != halo.FrStateFree {
                    es := halo.FrEntrySlot(i)
                    wt := halo.LoadFrSlot(self.c, self.bt, &td, es)
                    if word.IsReference(wt) {
                        self.PushTarget(word.RefIndex(wt), halo.WeakSlotOff(es), EdgeDescription(kind: EdgeKind.Weak, name: NameBuf.FromStr("target"), index: i, has_index: true))
                    }
                    wh := halo.LoadFrSlot(self.c, self.bt, &td, es +% 1)
                    if word.IsReference(wh) {
                        self.PushTarget(word.RefIndex(wh), halo.WeakSlotOff(es +% 1), EdgeDescription(kind: EdgeKind.Internal, name: NameBuf.FromStr("held_value"), index: i, has_index: true))
                    }
                    wk := halo.LoadFrSlot(self.c, self.bt, &td, es +% 2)
                    if word.IsReference(wk) {
                        self.PushTarget(word.RefIndex(wk), halo.WeakSlotOff(es +% 2), EdgeDescription(kind: EdgeKind.Weak, name: NameBuf.FromStr("unregister_token"), index: i, has_index: true))
                    }
                }
                i = i +% 1
            }
        }
    }
}

/// Runs a safepoint heap walk over `input` (HW1, HW2, HW3) with ephemeral node IDs.
export HeapWalk[S: halo.RootSource, V: HeapWalkVisitor](
    a: &Arena,
    input: mut HeapWalkInput[S],
    hooks: &HeapWalkHooks,
    visitor: mut V,
): OutOfMemory!WalkSummary {
    var detached := halo.WalkIdTable.New(a)
    defer detached.Close()
    return try HeapWalkWithIds(a, mut *input, hooks, mut detached, mut *visitor)
}

/// Runs a safepoint heap walk over `input` (HW1, HW2, HW3) using `ids` when attached (HW2 stable node IDs),
/// reporting synthetic root nodes, reachable heap cells, and edges in O(N + E) single-pass emission without
/// allocating in or mutating the walked JS heap.
export HeapWalkWithIds[S: halo.RootSource, V: HeapWalkVisitor](
    a: &Arena,
    input: mut HeapWalkInput[S],
    hooks: &HeapWalkHooks,
    ids: mut halo.WalkIdTable,
    visitor: mut V,
): OutOfMemory!WalkSummary {
    hv := HeapView(
        c: input.c,
        bt: input.bt,
        shapes: input.shapes,
        types: input.types,
        open_top: input.open_top,
        open_block: input.open_block,
    )
    var nursery := NurseryIndex.New(a)
    defer nursery.Close()
    try nursery.Build(&hv)

    var seen := Map[u32, bool].New(a)
    var queue := List[u32].New(a)
    defer {
        _ = queue.Done()
    }
    var order := List[u32].New(a)
    defer {
        _ = order.Done()
    }
    var root_targets := List[RootEdgeRec].New(a)
    defer {
        _ = root_targets.Done()
    }
    var frames := List[FrameGroup].New(a)
    defer {
        _ = frames.Done()
    }
    var gl1 := List[u32].New(a)
    var gl2 := List[u32].New(a)
    var gl3 := List[u32].New(a)
    var gl4 := List[u32].New(a)
    var gl5 := List[u32].New(a)
    var gl6 := List[u32].New(a)
    defer {
        _ = gl1.Done()
        _ = gl2.Done()
        _ = gl3.Done()
        _ = gl4.Done()
        _ = gl5.Done()
        _ = gl6.Done()
    }

    var rc := WalkRootCollector(
        c: input.c,
        bt: input.bt,
        shapes: input.shapes,
        types: input.types,
        nursery: &nursery,
        open_top: input.open_top,
        open_block: input.open_block,
        include_public: input.include_public,
        seen: mut seen,
        queue: mut queue,
        order: mut order,
        root_targets: mut root_targets,
        frames: mut frames,
        gl_handles: mut gl1,
        gl_globals: mut gl2,
        gl_pending: mut gl3,
        gl_realm: mut gl4,
        gl_trusted: mut gl5,
        gl_marking: mut gl6,
        unsized: 0,
        oom: false,
    )

    var broken_stack := false
    _ = halo.ScanVmStack(&*input.agent_cx, mut *input.vs, input.code_table, mut rc) else {
        broken_stack = true
    }
    _ = halo.ScanPending(mut *input.agent_cx, mut rc)
    _ = halo.ScanSource(mut *input.source, halo.ScanScope.Full, mut rc)
    if rc.oom {
        fail OutOfMemory
    }

    var weak_maps := List[u32].New(a)
    defer {
        _ = weak_maps.Done()
    }
    var weak_refs := List[u32].New(a)
    defer {
        _ = weak_refs.Done()
    }
    var weak_sets := List[u32].New(a)
    defer {
        _ = weak_sets.Done()
    }
    var frs := List[u32].New(a)
    defer {
        _ = frs.Done()
    }
    var eph := WalkEphemeronIndex.New(a)
    defer eph.Close()

    var ms := WalkMarkState(
        c: input.c,
        bt: input.bt,
        shapes: input.shapes,
        types: input.types,
        nursery: &nursery,
        open_top: input.open_top,
        open_block: input.open_block,
        include_public: input.include_public,
        seen: mut *rc.seen,
        queue: mut *rc.queue,
        order: mut *rc.order,
        weak_maps: mut weak_maps,
        weak_refs: mut weak_refs,
        weak_sets: mut weak_sets,
        frs: mut frs,
        eph: mut eph,
        unsized: rc.unsized,
        oom: false,
    )
    DrainWalkMark(mut ms)
    if ms.oom {
        fail OutOfMemory
    }

    // Phase 3a: Prune stale non-nursery IDs, then assign node IDs for every reachable cell before emitting edges.
    var ephemeral := Map[u32, u64].New(a)
    var next_ephemeral: u64 = halo.FirstCellNodeId
    use_stable := ids.IsAttached()
    if use_stable {
        ids.PruneDead(input.bt)
    }
    for idx in ms.order.Items() {
        if use_stable {
            _ = try ids.GetOrAssign(idx)
            continue
        }
        if !ephemeral.Has(&idx) {
            try ephemeral.Set(idx, next_ephemeral)
            next_ephemeral = next_ephemeral +% 2
        }
    }

    var summary := WalkSummary(
        node_count: 0,
        edge_count: 0,
        synthetic_nodes: 0,
        cell_nodes: 0,
        hub_edges: 0,
        root_edges: 0,
        cell_edges: 0,
        weak_edges: 0,
        total_self_bytes: 0,
        unsized: ms.unsized,
        broken_stack: broken_stack,
    )

    // Phase 3b: Emit synthetic RootHub + VM stack frame nodes + root category nodes & root edges.
    cat_kinds: [6]halo.RootKind = [
        halo.RootKind.Handles,
        halo.RootKind.Globals,
        halo.RootKind.Pending,
        halo.RootKind.Realm,
        halo.RootKind.Trusted,
        halo.RootKind.MarkingOnly,
    ]
    cat_lists: [6]&List[u32] = [
        &*rc.gl_handles,
        &*rc.gl_globals,
        &*rc.gl_pending,
        &*rc.gl_realm,
        &*rc.gl_trusted,
        &*rc.gl_marking,
    ]
    var active_cats: u32 = 0
    for ci in 0..6 {
        if cat_lists[ci].Len() > 0 {
            active_cats = active_cats +% 1
        }
    }
    hub_edges := Trunc[u32](Cast[u64](rc.frames.Len())) +% active_cats
    EmitSyntheticNode(mut *visitor, RootIdHub, SyntheticRootKind.RootHub, 0, hub_edges, NameBuf.FromStr("(GC roots)"))
    summary.synthetic_nodes = summary.synthetic_nodes +% 1

    for fg in rc.frames.Items() {
        var fname := EmptyNameBuf
        fname.SetIndexed("frame_", fg.frame_index)
        EmitSyntheticNode(mut *visitor, fg.id, SyntheticRootKind.VmStackFrame, fg.frame_index, Trunc[u32](Cast[u64](fg.len)), fname)
        summary.synthetic_nodes = summary.synthetic_nodes +% 1
        EmitHubEdge(mut *visitor, RootIdHub, fg.id, fname)
        summary.hub_edges = summary.hub_edges +% 1
        for off in 0..fg.len {
            t := rc.root_targets.Items()[fg.start + off].target_idx
            to_id := LookupNodeId(t, &*ids, &ephemeral)
            if to_id != 0 {
                var rname := EmptyNameBuf
                rname.SetIndexed("local_", Trunc[u32](Cast[u64](off)))
                edge := WalkEdge(
                    from_id: fg.id,
                    to_id: to_id,
                    from_idx: 0,
                    to_idx: t,
                    kind: EdgeKind.Internal,
                    name: rname,
                    index: Trunc[u32](Cast[u64](off)),
                    has_index: true,
                )
                visitor.OnEdge(&edge)
                summary.root_edges = summary.root_edges +% 1
            }
        }
    }

    for ci in 0..6 {
        gl := cat_lists[ci]
        if gl.Len() == 0 {
            continue
        }
        sk := SyntheticKindToEnum(cat_kinds[ci])
        sid := SyntheticKindToId(cat_kinds[ci])
        sname := NameBuf.FromStr(SyntheticKindName(sk))
        EmitSyntheticNode(mut *visitor, sid, sk, 0, Trunc[u32](Cast[u64](gl.Len())), sname)
        summary.synthetic_nodes = summary.synthetic_nodes +% 1
        EmitHubEdge(mut *visitor, RootIdHub, sid, sname)
        summary.hub_edges = summary.hub_edges +% 1
        for k in 0..gl.Len() {
            t := gl.Items()[k]
            to_id := LookupNodeId(t, &*ids, &ephemeral)
            if to_id != 0 {
                var rname := EmptyNameBuf
                rname.SetIndexed("root_", Trunc[u32](Cast[u64](k)))
                edge := WalkEdge(
                    from_id: sid,
                    to_id: to_id,
                    from_idx: 0,
                    to_idx: t,
                    kind: EdgeKind.Internal,
                    name: rname,
                    index: Trunc[u32](Cast[u64](k)),
                    has_index: true,
                )
                visitor.OnEdge(&edge)
                summary.root_edges = summary.root_edges +% 1
            }
        }
    }

    // Phase 3c: Single-pass O(N + E) emission of every reachable heap cell node and its outgoing edges.
    layouts := halo.Layouts(shapes: input.shapes, types: input.types)
    var slot_cache := InlineSlotKeyCache.New(a)
    defer slot_cache.Close()
    var cell_edges := List[WalkEdge].New(a)
    defer {
        _ = cell_edges.Done()
    }
    for idx in ms.order.Items() {
        limit := WalkCellLimit(input.bt, idx, input.open_top, input.open_block)
        hdr := input.bt.ReadCell(input.c, idx, cage.CellHeaderBytes) else {
            continue
        }
        plan := layouts.Plan(&hdr, idx, limit) else {
            continue
        }
        cell := hdr.Resize(plan.bytes) else {
            continue
        }
        node_id := LookupNodeId(idx, &*ids, &ephemeral)
        if node_id == 0 {
            continue
        }

        var desc := BuildDefaultCellDesc(input.c, input.bt, idx, &hdr, &cell, &plan)
        if cb := hooks.describe_cell {
            cb(&*input.agent_cx, hooks.ctx, idx, mut desc)
        }
        slot_cache.Prepare(input.shapes, desc.shape_id)
        fn_idx: u32 = if plan.instance_type >= InstFnFirst && plan.instance_type <= InstFnLast && plan.bytes >= 24 {
            cell.U32(cage.ObjectHeaderBytes)
        } else {
            0
        }

        cell_edges.Clear()
        var ec := WalkEdgeCollector(
            c: input.c,
            bt: input.bt,
            shapes: input.shapes,
            cell: &cell,
            agent_cx: &*input.agent_cx,
            hooks: hooks,
            seen: &*ms.seen,
            ids: &*ids,
            ephemeral: &ephemeral,
            slot_cache: &slot_cache,
            idx: idx,
            from_id: node_id,
            sid: desc.shape_id,
            fn_index: fn_idx,
            plan: &plan,
            open_top: input.open_top,
            open_block: input.open_block,
            out: mut cell_edges,
            weak_emitted: 0,
            oom: false,
        )
        halo.TraceCellWith(&plan, &hdr, &cell, idx, mut ec)
        if ec.oom {
            fail OutOfMemory
        }
        weak_n := ec.weak_emitted
        edge_n := Trunc[u32](Cast[u64](cell_edges.Len()))
        node := WalkNode(
            id: node_id,
            cell_idx: idx,
            is_synthetic: false,
            synthetic_kind: SyntheticRootKind.RootHub,
            frame_index: 0,
            kind: desc.kind,
            instance_type: desc.instance_type,
            shape_id: desc.shape_id,
            self_size: desc.self_size,
            external_size: desc.external_size,
            edge_count: edge_n,
            name: desc.name,
            string_prefix: desc.string_prefix,
            fn_name: desc.fn_name,
            source_url: desc.source_url,
            source_line: desc.source_line,
            source_col: desc.source_col,
            has_source_pos: desc.has_source_pos,
        )
        visitor.OnNode(&node)
        summary.cell_nodes = summary.cell_nodes +% 1
        summary.total_self_bytes = summary.total_self_bytes +% desc.self_size

        for ei in 0..cell_edges.Len() {
            edge := cell_edges.Items()[ei]
            visitor.OnEdge(&edge)
        }
        summary.cell_edges = summary.cell_edges +% edge_n
        summary.weak_edges = summary.weak_edges +% weak_n
    }

    summary.node_count = summary.synthetic_nodes +% summary.cell_nodes
    summary.edge_count = summary.hub_edges +% summary.root_edges +% summary.cell_edges
    return summary
}

EmitSyntheticNode[V: HeapWalkVisitor](
    visitor: mut V,
    id: u64,
    sk: SyntheticRootKind,
    frame_index: u32,
    edge_count: u32,
    name: NameBuf,
) {
    node := WalkNode(
        id: id,
        cell_idx: 0,
        is_synthetic: true,
        synthetic_kind: sk,
        frame_index: frame_index,
        kind: NodeKind.SyntheticRoot,
        instance_type: 0,
        shape_id: 0,
        self_size: 0,
        external_size: 0,
        edge_count: edge_count,
        name: name,
        string_prefix: EmptyNameBuf,
        fn_name: EmptyNameBuf,
        source_url: EmptyNameBuf,
        source_line: 0,
        source_col: 0,
        has_source_pos: false,
    )
    visitor.OnNode(&node)
}

EmitHubEdge[V: HeapWalkVisitor](visitor: mut V, hub_id: u64, target_id: u64, name: NameBuf) {
    edge := WalkEdge(
        from_id: hub_id,
        to_id: target_id,
        from_idx: 0,
        to_idx: 0,
        kind: EdgeKind.Hidden,
        name: name,
        index: 0,
        has_index: false,
    )
    visitor.OnEdge(&edge)
}
