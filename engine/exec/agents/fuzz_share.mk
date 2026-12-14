// Why: arbitrary graphs passed to share(x) must never panic, must roll back cleanly on failure/OOM, and must satisfy public-closure invariants on success.
// What: FuzzShare, the fuzz target driving valid graphs, planted unshareable values, and allocation fault injection.
// How: builds randomized object/array/string/symbol/BigInt graphs inside a 1 MiB FixedHeap and checks node snapshots and VerifyPublicClosure across three fuzz modes.

import oct_base.hash
import oct_heap.cage
import oct_heap.cx
import oct_heap.halo
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object_bigint = oct_object.bigint
import oct_object.cell
import oct_object.closure
import oct_object.elements
import oct_object.exotic
import oct_object.prop
import oct_object.realm
import oct_object.shape
import oct_object.string
import runtime
import std.mem

// Corpus lives in `engine/exec/testdata/fuzz/share/`.

const ShareFuzzHeapBytes: int = 1 << 20
const ShareFuzzSecret: hash.Secret = hash.Secret(k0: 0x5348_4152_4546_555A, k1: 0x4C36_5F30_395F_4136)
const ShareFuzzAgent: u32 = 1

struct NodeSnap {
    slot: u32
    idx: u32
    shape_id: u32
    gc: u8
}

/// Fuzz target entry point for `share(x)`.
/// Drives three modes across random iterative object/array/string/symbol/BigInt graphs:
/// - mode 0: valid shareable graph -> `ShareValue` succeeds, passes `VerifyPublicClosure`, and a second call
///   visits 1 cell.
/// - mode 1: unshareable value planted at a random node -> throws `TypeError`, leaving every node's `shape_id` & `gc`
///   byte unchanged.
/// - mode 2: `ShareAllocFault` injects catchable OOM at each allocation checkpoint in turn -> throws without modifying
///   any node's `shape_id` or `gc` byte until the non-faulted run succeeds.
export FuzzShare(data: []u8) {
    held := ShareOnFixedHeap(data) else {
        return
    }
    // INVARIANT A6-fuzz: share(x) never panics, is all-or-nothing on error/OOM, and satisfies A7/A8 on success.
    Assert(held)
}

ShareOnFixedHeap(data: []u8): string.HeapError!bool {
    var scratch: [ShareFuzzHeapBytes]u8 = [0; ShareFuzzHeapBytes]
    fh := mem.FixedHeap.New(mut scratch[0..ShareFuzzHeapBytes])
    var a := Arena.NewIn(fh.Alloc()) else {
        return true
    }
    defer a.Free()
    var ck := string.Checks.New()
    try string.RunOnHeap(&a, data, ShareFuzzSecret, ShareHeapBody, mut ck)
    return ck.AllHeld()
}

ShareHeapBody(data: []u8, a: &Arena, str_heap: mut string.StrHeap, henv: &string.HeapEnv, ck: mut string.Checks): string.HeapError!void {
    str_heap.agent_cx.flags = str_heap.agent_cx.flags | cx.FlagChecking
    var ss_store := trusted.ClusterTrustedAlloc.New(henv.pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = ss_store.Release()
    }
    var ss := try shape.ShapeSpace.New(henv.pool, &ss_store, 2048, 64, cx.NoChecksHooks)
    defer {
        _ = ss.Release()
    }
    var talloc := trusted.AgentTrustedAlloc.New(henv.pool, 524_288)
    defer {
        _ = talloc.Release()
    }
    var agent_shapes := try shape.AgentShapes.New(&talloc, str_heap.state, ShareFuzzAgent)
    defer agent_shapes.Release()
    var cyc := try halo.OldCycle.New(a, henv.pool, ShareFuzzAgent, str_heap.old.SweepEpoch(), 256)
    defer cyc.Release()
    var r1 := try realm.Realm.New(a, &ss, none, 1, 0, ShareFuzzAgent, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), ShareFuzzSecret)
    defer r1.Release()
    names := try runtime.InternNames(mut *str_heap, henv.atoms)

    var vs := try stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes)
    defer vs.Release()
    var ct := try trusted.CodeTable.New(64, 64)
    defer ct.Release()
    if !runtime.StartAgentLimits(mut *str_heap.agent_cx, henv.pk, &vs) {
        return
    }
    no_fns: [0]runtime.NativeFn = []
    natives := try runtime.RegisterNatives(mut ct, &no_fns)
    var out := List[u8].New(a)
    var embed_buf := List[u8].New(a)
    defer {
        _ = out.Done()
    }
    var trem := halo.TrustedRemembered.New(a)
    defer trem.Close()

    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    try cell.PopulateInstanceTypeTable(mut types)
    try closure.RegisterClosureTypes(mut types)
    try exotic.RegisterExoticTypes(mut types)
    try string.RegisterTypes(mut types)
    try oct_object_bigint.RegisterTypes(mut types)
    try elements.RegisterStoreTypes(mut types)

    var jobs := runtime.JobQueue.New(a)
    var env := runtime.Env(
        s: str_heap,
        pk: henv.pk,
        cycle: mut cyc,
        ss: &ss,
        agent: some(&agent_shapes),
        atoms: henv.atoms,
        realm: mut r1,
        names: names,
        call: runtime.Call,
        vs: mut vs,
        code: mut ct,
        ray: none,
        tier: none,
        first_glint_budget: none,
        natives: natives,
        out: mut out,
        embed_buf: mut embed_buf,
        script: none,
        scratch: a,
        jobs: mut jobs,
        trusted_rem: mut trem,
        types: &types,
        after_collect: none,
        proxy: none,
        clock: none,
        symbol_reg: none,
        hash_gen: none,
        pinned_syms: none,
        random_state: runtime.RandomState.Default(),
        global_object: word.Undefined,
        root_scope: none,
        interrupt_hooks: trusted.NoInterruptHooks,
        host_event_loop: none,
        module_hooks: none,
    )
    if !FuzzInstallIntrinsics(mut env) {
        return
    }
    FuzzShareBody(mut env, a, henv.hasher, data, ck)
}

FuzzInstallIntrinsics(env: mut runtime.Env): bool {
    op_sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, realm.ProtoNull, 0, 0, 0, 0)) else { return false }
    op_rec := env.ss.GetShape(op_sid)
    var h := runtime.HeapOf(mut *env.s)
    op := closure.NewObjectCell(mut h, op_sid, &op_rec, elements.KindPackedInt32, &closure.NoSlots) else { return false }
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.ObjectProto, word.EncodeObjectUnchecked(op.idx))
    env.trusted_rem.Add(runtime.RangeIntrinsics, realm.IntrinsicIndex(realm.IntrinsicId.ObjectProto))

    ap_sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceArray, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), 0, 1, 0, 0)) else { return false }
    ap_rec := env.ss.GetShape(ap_sid)
    var h2 := runtime.HeapOf(mut *env.s)
    ap := exotic.ArrayCreate(mut h2, ap_sid, &ap_rec, 0) else { return false }
    _ = env.realm.SetIntrinsic(realm.IntrinsicId.ArrayProto, word.EncodeObjectUnchecked(ap))
    env.trusted_rem.Add(runtime.RangeIntrinsics, realm.IntrinsicIndex(realm.IntrinsicId.ArrayProto))
    return true
}

FuzzByte(data: []u8, pos: int): u8 {
    if data.Len() == 0 {
        return 0
    }
    return data[pos % data.Len()]
}

FuzzNewPlainObj(env: mut runtime.Env, subspace: u16, proto: u64): word.Value {
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, proto, 4, 0, subspace, 0)) else { return word.Exc }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    o := closure.NewObjectCell(mut h, sid, &rec, elements.KindPackedInt32, &closure.NoSlots) else { return word.Exc }
    return word.EncodeObject(o.idx) else { word.Exc }
}

FuzzNewPlainArr(env: mut runtime.Env): word.Value {
    sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceArray, realm.EncodeIntrinsicProto(realm.IntrinsicId.ArrayProto), 0, 1, 0, 0)) else { return word.Exc }
    rec := env.ss.GetShape(sid)
    var h := runtime.HeapOf(mut *env.s)
    a := exotic.ArrayCreate(mut h, sid, &rec, 0) else { return word.Exc }
    return word.EncodeObject(a) else { word.Exc }
}

FuzzSetProp(env: mut runtime.Env, obj: word.Value, key_name: str, val: word.Value): bool {
    t := runtime.ReserveTopWith(env, &[obj, val]) else { return false }
    defer runtime.Release(env, t)
    atom := env.s.InternBytes(env.atoms, key_name.AsBytes()) else { return false }
    pk := prop.PropertyKey.Named(k: prop.PropKey(word: word.EncodeStringUnchecked(atom), hash: env.s.Cells().CachedInfo(atom, env.s.Cells().Flags(atom)).Key(ShareFuzzSecret), private_cell: false))
    res := runtime.DefineOwnProperty(env, word.RefIndex(t.Load(&*env.vs, 0)), pk, &runtime.DataDescriptor(t.Load(&*env.vs, 1), shape.AttrDefaultData))
    return !word.IsSentinel(res)
}

FuzzSetElem(env: mut runtime.Env, arr: word.Value, i: u32, val: word.Value): bool {
    t := runtime.ReserveTopWith(env, &[arr, val]) else { return false }
    defer runtime.Release(env, t)
    res := runtime.DefineOwnProperty(env, word.RefIndex(t.Load(&*env.vs, 0)), prop.PropertyKey.Index(i: i), &runtime.DataDescriptor(t.Load(&*env.vs, 1), shape.AttrDefaultData))
    return !word.IsSentinel(res)
}

FuzzSnapshotNodes(env: mut runtime.Env, t: &runtime.Temps, nodes_slot: u64, n: u32, out: mut List[NodeSnap]): bool {
    out.Clear()
    for i in 0..n {
        w := runtime.ItemIn(env, t, nodes_slot, i)
        if word.IsObject(w) {
            idx := word.RefIndex(w)
            sid := env.s.bt.CellLoadShapeId(env.s.c, idx, cage.ObjectHeaderBytes)
            gc := env.s.bt.CellLoadGc(env.s.c, idx, cage.CellHeaderBytes)
            out.Push(NodeSnap(slot: i, idx: idx, shape_id: sid, gc: gc)) else { return false }
        }
    }
    return true
}

FuzzAssertUnchanged(env: mut runtime.Env, t: &runtime.Temps, nodes_slot: u64, snaps: []NodeSnap): bool {
    for s in snaps {
        w := runtime.ItemIn(env, t, nodes_slot, s.slot)
        if !word.IsObject(w) {
            return false
        }
        idx := word.RefIndex(w)
        if idx != s.idx {
            return false
        }
        sid := env.s.bt.CellLoadShapeId(env.s.c, idx, cage.ObjectHeaderBytes)
        gc := env.s.bt.CellLoadGc(env.s.c, idx, cage.CellHeaderBytes)
        if sid != s.shape_id || gc != s.gc {
            return false
        }
    }
    return true
}

FuzzPlantUnshareable(env: mut runtime.Env, t: &runtime.Temps, target_slot: u32, kind_byte: u8): bool {
    target := runtime.ItemIn(env, t, 0, target_slot)
    if !word.IsObject(target) {
        return false
    }
    k := kind_byte % 5
    if k == 0 {
        // Accessor getter on target
        bad_sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceFunction, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), 0, Trunc[u8](closure.FunctionInternalWords(0)), 0, 0)) else { return false }
        rec := env.ss.GetShape(bad_sid)
        var h := runtime.HeapOf(mut *env.s)
        fn_idx := closure.NewFunction(mut h, bad_sid, &rec, 0, word.Undefined, &closure.NoSlots) else { return false }
        fn_w := word.EncodeObject(fn_idx) else { return false }
        t2 := runtime.ReserveTopWith(env, &[fn_w]) else { return false }
        defer runtime.Release(env, t2)
        atom := env.s.InternBytes(env.atoms, "bad_get".AsBytes()) else { return false }
        t_cur := runtime.ItemIn(env, t, 0, target_slot)
        pk := prop.PropertyKey.Named(k: prop.PropKey(word: word.EncodeStringUnchecked(atom), hash: env.s.Cells().CachedInfo(atom, env.s.Cells().Flags(atom)).Key(ShareFuzzSecret), private_cell: false))
        res := runtime.DefineOwnProperty(env, word.RefIndex(t_cur), pk, &runtime.AccessorDescriptor(t2.Load(&*env.vs, 0), word.Undefined, shape.AttrConfigurable | shape.AttrEnumerable))
        return !word.IsSentinel(res)
    }
    if k == 1 {
        // Non-isolated private function
        bad_sid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceFunction, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), 0, Trunc[u8](closure.FunctionInternalWords(0)), 0, 0)) else { return false }
        rec := env.ss.GetShape(bad_sid)
        var h := runtime.HeapOf(mut *env.s)
        fn_idx := closure.NewFunction(mut h, bad_sid, &rec, 0, word.Undefined, &closure.NoSlots) else { return false }
        fn_w := word.EncodeObject(fn_idx) else { return false }
        return FuzzSetProp(env, runtime.ItemIn(env, t, 0, target_slot), "bad_fn", fn_w)
    }
    if k == 2 {
        // Proxy
        psid := env.ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceProxy, realm.ProtoNull, 0, 2, 0, 0)) else { return false }
        prec := env.ss.GetShape(psid)
        var h := runtime.HeapOf(mut *env.s)
        pcell := closure.NewObjectCell(mut h, psid, &prec, elements.KindPackedInt32, &closure.NoSlots) else { return false }
        pw := word.EncodeObject(pcell.idx) else { return false }
        return FuzzSetProp(env, runtime.ItemIn(env, t, 0, target_slot), "bad_proxy", pw)
    }
    if k == 3 {
        // Object in nonzero realm subspace
        sub_obj := FuzzNewPlainObj(env, 1, realm.ProtoNull)
        if word.IsSentinel(sub_obj) {
            return false
        }
        return FuzzSetProp(env, runtime.ItemIn(env, t, 0, target_slot), "bad_subspace", sub_obj)
    }
    // Non-intrinsic custom prototype
    proto_obj := FuzzNewPlainObj(env, 0, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto))
    if word.IsSentinel(proto_obj) {
        return false
    }
    t2 := runtime.ReserveTopWith(env, &[proto_obj]) else { return false }
    defer runtime.Release(env, t2)
    child_obj := FuzzNewPlainObj(env, 0, realm.EncodeObjectProto(word.RefIndex(t2.Load(&*env.vs, 0))))
    if word.IsSentinel(child_obj) {
        return false
    }
    return FuzzSetProp(env, runtime.ItemIn(env, t, 0, target_slot), "bad_proto", child_obj)
}

FuzzChildKey(i: u32): str {
    return match i % 20 {
        0 { "e0" }
        1 { "e1" }
        2 { "e2" }
        3 { "e3" }
        4 { "e4" }
        5 { "e5" }
        6 { "e6" }
        7 { "e7" }
        8 { "e8" }
        9 { "e9" }
        10 { "e10" }
        11 { "e11" }
        12 { "e12" }
        13 { "e13" }
        14 { "e14" }
        15 { "e15" }
        16 { "e16" }
        17 { "e17" }
        18 { "e18" }
        _ { "e19" }
    }
}

FuzzShareBody(env: mut runtime.Env, a: &Arena, hasher: &cell.AgentHashGen, data: []u8, ck: mut string.Checks) {
    _ = hasher
    t := runtime.ReserveTop(env, 3) else {
        ck.That(false)
        return
    }
    defer runtime.Release(env, t)
    if !runtime.NewListIn(env, &t, 0) {
        ck.That(false)
        return
    }

    node_count := 1 +% (u32(FuzzByte(data, 3)) % 20)
    var i: u32 = 0
    for i < node_count {
        is_arr := (FuzzByte(data, 4 +% Cast[int](i)) & 1) != 0
        proto := if (FuzzByte(data, 5 +% Cast[int](i)) & 3) == 0 { realm.ProtoNull } else { realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto) }
        node := if is_arr { FuzzNewPlainArr(env) } else { FuzzNewPlainObj(env, 0, proto) }
        if word.IsSentinel(node) {
            ck.That(false)
            return
        }
        if !runtime.SetItemIn(env, &t, 0, i, node) {
            ck.That(false)
            return
        }
        // Attach a mix of primitives, ropes, and BigInts.
        tag := FuzzByte(data, 6 +% Cast[int](i)) % 4
        if tag == 0 {
            _ = FuzzSetProp(env, runtime.ItemIn(env, &t, 0, i), "num", word.BoxInt32(Cast[i32](i)))
        } else if tag == 1 {
            s1 := env.s.NewFlat("p_".AsBytes()) else { continue }
            t.Store(mut *env.vs, 1, word.EncodeStringUnchecked(s1))
            s2 := env.s.NewFlat("fuzz".AsBytes()) else { continue }
            t.Store(mut *env.vs, 2, word.EncodeStringUnchecked(s2))
            rp := env.s.Concat(word.RefIndex(t.Load(&*env.vs, 1)), word.RefIndex(t.Load(&*env.vs, 2))) else { continue }
            _ = FuzzSetProp(env, runtime.ItemIn(env, &t, 0, i), "txt", word.EncodeStringUnchecked(rp))
        } else if tag == 2 {
            var h := runtime.HeapOf(mut *env.s)
            bi := oct_object_bigint.NewBigInt(mut h, false, &[u64(i +% 1)]) else { continue }
            _ = FuzzSetProp(env, runtime.ItemIn(env, &t, 0, i), "bi", word.EncodeBigIntUnchecked(bi))
        }
        if is_arr {
            _ = FuzzSetElem(env, runtime.ItemIn(env, &t, 0, i), 0, word.BoxInt32(Cast[i32](i)))
        }
        i = i +% 1
    }

    // Wire graph edges (tree + optional cycle / diamond cross edges) with unique keys so every node 0..node_count-1 stays reachable.
    i = 1
    for i < node_count {
        par := u32(FuzzByte(data, 10 +% Cast[int](i))) % i
        _ = FuzzSetProp(env, runtime.ItemIn(env, &t, 0, par), FuzzChildKey(i), runtime.ItemIn(env, &t, 0, i))
        i = i +% 1
    }
    if node_count >= 3 && (FuzzByte(data, 7) & 1) != 0 {
        _ = FuzzSetProp(env, runtime.ItemIn(env, &t, 0, node_count -% 1), "back", runtime.ItemIn(env, &t, 0, 0))
    }

    var snaps := List[NodeSnap].New(a)
    defer {
        _ = snaps.Done()
    }
    mode := FuzzByte(data, 0) % 3
    if mode == 1 {
        target := u32(FuzzByte(data, 2)) % node_count
        if !FuzzPlantUnshareable(env, &t, target, FuzzByte(data, 1)) {
            ck.That(false)
            return
        }
        ck.That(FuzzSnapshotNodes(env, &t, 0, node_count, mut snaps))
        env.s.agent_cx.pending = word.Undefined
        res := ShareValue(env, runtime.ItemIn(env, &t, 0, 0))
        ck.That(word.IsSentinel(res) && !word.IsUndefined(env.s.agent_cx.pending))
        env.s.agent_cx.pending = word.Undefined
        ck.That(FuzzAssertUnchanged(env, &t, 0, snaps.Items()))
        return
    }
    if mode == 2 {
        ck.That(FuzzSnapshotNodes(env, &t, 0, node_count, mut snaps))
        var step: i64 = 0
        for step < 64 {
            var fault := ShareAllocFault(enabled: true, countdown: step, checks: 0, triggered: 0)
            var stats := ShareStats(visited_cells: 0, step3: halo.PublishOutcome(collections: 0, copied_to_public: 0, thin_created: 0), committed_cells: 0)
            env.s.agent_cx.pending = word.Undefined
            res := ShareValueWithAllocFault(env, runtime.ItemIn(env, &t, 0, 0), mut fault, mut stats)
            t.Store(mut *env.vs, 1, res)
            if fault.triggered > 0 {
                ck.That(word.IsSentinel(t.Load(&*env.vs, 1)))
                env.s.agent_cx.pending = word.Undefined
                ck.That(FuzzAssertUnchanged(env, &t, 0, snaps.Items()))
                step += 1
                continue
            }
            ck.That(!word.IsSentinel(t.Load(&*env.vs, 1)) && IsShared(&*env, t.Load(&*env.vs, 1)) && VerifyPublicClosure(env, t.Load(&*env.vs, 1)))
            break
        }
        return
    }

    // Mode 0: valid shareable graph -> A7 VerifyPublicClosure + A8 O(1) second call.
    res0 := ShareValue(env, runtime.ItemIn(env, &t, 0, 0))
    t.Store(mut *env.vs, 1, res0)
    ck.That(!word.IsSentinel(t.Load(&*env.vs, 1)) && IsShared(&*env, t.Load(&*env.vs, 1)) && VerifyPublicClosure(env, t.Load(&*env.vs, 1)))
    var stats2 := ShareStats(visited_cells: 0, step3: halo.PublishOutcome(collections: 0, copied_to_public: 0, thin_created: 0), committed_cells: 0)
    res2 := ShareValueWithStats(env, t.Load(&*env.vs, 1), mut stats2)
    ck.That(res2 == t.Load(&*env.vs, 1) && stats2.visited_cells == 1 && stats2.committed_cells == 0)
}
