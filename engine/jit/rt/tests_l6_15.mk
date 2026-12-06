// Why: Multi-agent Helios execution needs end-to-end runtime tests for CheckShape ledger ownership, agent-local overlays, CodeGC, and concurrent Realms.
// What: Tests for foreign agent-local CheckShape suppression, CallJs overlay isolation and CodeGC reclamation, 8-agent concurrent Helios O1, and concurrent Realm index block growth.
// How: Spawns multi-agent tasks with isolated overlays and agent-local shape segments, triggers moving GC across exits, and verifies safepoint epoch reclamation.

import glint
import helios
import helios_ir
import layout
import oct_base.hash
import oct_exec.runtime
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
import oct_object.protector
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_platform.cpu
import oct_platform.vm
import std.atomic
import std.raw
import std.sync
import stdrt = std.runtime

struct L615ShapeSlot {
    rec: trusted.ShapeRecord
    pad0: u64
    pad1: u64
}

const L615FreeShapeSlot: L615ShapeSlot = L615ShapeSlot(rec: trusted.InvalidShapeRecord, pad0: 0, pad1: 0)
const L615RjeMarkerBytes: u64 = stack.NativeMarkerCells * stack.VmStackCellBytes
const L615BaseAgentShapeId: u32 = trusted.ShapeSegmentSize
const L615BlindingSeed: u64 = 0x5A5A_1234_ABCD_9877

L615AfterCollectTierProbe(env: mut runtime.Env) {
    // Regression: LiveExitIn must release state_lock across nursery GC so after_collect can query env.tier without deadlock.
    if st := LiveTierStatsOf(&*env) {
        if st.exit_calls > 0 {
            _ = LiveTierLedgerWord(&*env, 0, 0)
            env.out.Push(1) else {}
        }
    }
}

L615TestRayFrame(
    h: mut roots.Heap,
    vs: mut stack.VmStack,
    fp: u64,
    code: []u8,
    cpool: []u8,
    pc: u32,
    out_pc: mut u32,
): word.Value {
    _ = h
    _ = vs
    _ = fp
    _ = code
    _ = cpool
    _ = pc
    *out_pc = 0
    return word.BoxInt32(99)
}

L615TestRayStep(
    fl: runtime.FrameLoop,
    h: mut roots.Heap,
    vs: mut stack.VmStack,
    ct: &trusted.CodeTable,
    ih: &trusted.InterruptHooks,
    base: u64,
    fp: u64,
    pc: u32,
    exc: word.Value,
    ex: mut runtime.EnvExit,
): word.Value {
    _ = fl
    _ = h
    _ = vs
    _ = ct
    _ = ih
    _ = base
    _ = fp
    _ = pc
    _ = ex
    if word.IsSentinel(exc) {
        return exc
    }
    return word.BoxInt32(99)
}

L615MakeClosure(
    a: &Arena,
    s: mut string.StrHeap,
    ss: &shape.ShapeSpace,
    names: &runtime.Names,
    subspace: u16,
    fn_idx: u32,
): vm.Error!word.Value {
    _ = a
    var h := elements.ObjectHeap.New(
        s.c,
        s.tbl,
        s.pool,
        mut *s.bt,
        mut *s.chunks,
        mut *s.old,
        mut *s.nursery,
        mut *s.large,
        mut *s.bctx,
        mut *s.agent_cx,
        s.secret,
    )
    return try runtime.NewBuiltinFunctionOn(mut h, ss, subspace, names, fn_idx, names.name, 0, true)
}

L615MakeOrdinary(
    s: mut string.StrHeap,
    ss: &shape.ShapeSpace,
    shape_id: u32,
): vm.Error!word.Value {
    var h := elements.ObjectHeap.New(
        s.c,
        s.tbl,
        s.pool,
        mut *s.bt,
        mut *s.chunks,
        mut *s.old,
        mut *s.nursery,
        mut *s.large,
        mut *s.bctx,
        mut *s.agent_cx,
        s.secret,
    )
    rec := ss.GetShape(shape_id)
    o := try closure.NewObjectCell(mut h, shape_id, &rec, elements.KindPackedInt32, closure.NoSlots[..])
    return word.EncodeObject(o.idx) else { fail vm.RangeError }
}

L615EnterJitAddr(
    env: mut runtime.Env,
    fn_index: u32,
    arity: u16,
    regs: u16,
    target: word.Value,
    this: word.Value,
    args: []word.Value,
    entry_addr: u64,
): word.Value {
    hooks := env.tier else { return runtime.InternalIn(env) }
    argc := Cast[u64](args.Len())
    marker := env.s.agent_cx.vm_sp
    caller_fp := env.s.agent_cx.lumen_fp
    caller_pc := env.s.agent_cx.lumen_pc
    caller_realm := env.s.agent_cx.realm
    bytes := stack.LumenFrameBytes(arity, regs, argc)
    env.vs.WriteNativeMarker(marker, caller_fp, 0)
    env.s.agent_cx.lumen_fp = marker
    fp := marker +% L615RjeMarkerBytes
    env.vs.WriteFrameHeader(fp, stack.LumenFrameHeader(
        caller_vm_sp: marker,
        code_cell: stack.EncodeLumenCodeCell(fn_index, true),
        return_state: u64(caller_pc),
        argc: argc,
        caller_realm: u64(caller_realm),
    ))
    env.vs.WriteFrameCell(fp, stack.CellCallee, target)
    env.vs.WriteFrameCell(fp, stack.CellNewTarget, word.Undefined)
    env.vs.WriteFrameCell(fp, stack.CellThis, this)
    env.s.agent_cx.vm_sp = fp +% bytes
    env.s.agent_cx.lumen_fp = fp
    for i in 0..args.Len() {
        env.vs.WriteFrameCell(fp, stack.CellArgsBase +% Cast[u64](i), args[i])
    }
    res := hooks.Enter(env, Trunc[uint](entry_addr), fp)
    env.s.agent_cx.vm_sp = marker
    env.s.agent_cx.lumen_fp = caller_fp
    env.s.agent_cx.lumen_pc = caller_pc
    env.s.agent_cx.realm = caller_realm
    return res
}

L615MakeFrameState(
    a: &Arena,
    g: mut helios_ir.Graph,
    b0: helios_ir.BlockId,
    arity: u16,
    regs: u16,
    head: []helios_ir.NodeId,
): layout.CompileError!helios_ir.FrameStateId {
    _ = b0
    total := 4 + int(arity) + int(regs)
    var vals := a.Slice[helios_ir.NodeId](total) else {
        fail layout.CompileError(kind: layout.CompileErrorKind.Limit)
    }
    vals.Fill(helios_ir.NoNode)
    n := if head.Len() < total { head.Len() } else { total }
    for i in 0..n {
        vals[i] = head[i]
    }
    return try g.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, vals[..])
}

L615BuildA22GuardGraph(a: &Arena, g: mut helios_ir.Graph, arity: u16, regs: u16): layout.CompileError!void {
    b0 := try g.AddBlock()
    p0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    argc := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArgc, helios_ir.NoInputs)
    nt := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamNewTarget, helios_ir.NoInputs)
    th := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamThis, helios_ir.NoInputs)
    recv1 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    recv2 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    fs0 := try L615MakeFrameState(a, g, b0, arity, regs, [p0, argc, nt, th, recv1, recv2][..])

    r1_idx := try g.Add(b0, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [recv1][..])
    s1 := try g.AddExtra([L615BaseAgentShapeId][..])
    c1 := try g.AddImm(b0, helios_ir.Op.CheckShape, helios_ir.Rep.None, s1, [r1_idx][..])
    try g.SetCheckKind(c1, helios_ir.CheckKind.Shape)
    try g.SetFrameState(c1, fs0)
    try g.SetSite(c1, 0, 0)

    r2_idx := try g.Add(b0, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [recv2][..])
    s2 := try g.AddExtra([L615BaseAgentShapeId][..])
    c2 := try g.AddImm(b0, helios_ir.Op.CheckShape, helios_ir.Rep.None, s2, [r2_idx][..])
    try g.SetCheckKind(c2, helios_ir.CheckKind.Shape)
    try g.SetFrameState(c2, fs0)
    try g.SetSite(c2, 0, 3)

    ok_val := try g.AddImm(b0, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.BoxInt32(42), helios_ir.NoInputs)
    _ = try g.SetReturn(b0, ok_val)
}

L615BuildConstGraph(a: &Arena, g: mut helios_ir.Graph, arity: u16, regs: u16, ret_i32: i32): layout.CompileError!void {
    b0 := try g.AddBlock()
    p0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    argc := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArgc, helios_ir.NoInputs)
    nt := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamNewTarget, helios_ir.NoInputs)
    th := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamThis, helios_ir.NoInputs)
    fs0 := try L615MakeFrameState(a, g, b0, arity, regs, [p0, argc, nt, th][..])
    arg_i32 := try g.Add(b0, helios_ir.Op.Word64ToInt32, helios_ir.Rep.Int32, [argc][..])
    zero := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    cond := try g.Add(b0, helios_ir.Op.Int32Le, helios_ir.Rep.Bit, [zero, arg_i32][..])
    chk := try g.Add(b0, helios_ir.Op.Guard, helios_ir.Rep.None, [cond][..])
    try g.SetCheckKind(chk, helios_ir.CheckKind.Int32)
    try g.SetFrameState(chk, fs0)
    try g.SetSite(chk, 0, 0)
    c := try g.AddImm(b0, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.BoxInt32(ret_i32), helios_ir.NoInputs)
    _ = try g.SetReturn(b0, c)
}

L615BuildConst101(a: &Arena, g: mut helios_ir.Graph, arity: u16, regs: u16): layout.CompileError!void {
    try L615BuildConstGraph(a, g, arity, regs, 101)
}

L615BuildConst200(a: &Arena, g: mut helios_ir.Graph, arity: u16, regs: u16): layout.CompileError!void {
    try L615BuildConstGraph(a, g, arity, regs, 200)
}

L615BuildConst202(a: &Arena, g: mut helios_ir.Graph, arity: u16, regs: u16): layout.CompileError!void {
    try L615BuildConstGraph(a, g, arity, regs, 202)
}

L615BuildCallJsTrampoline(a: &Arena, g: mut helios_ir.Graph, arity: u16, regs: u16): layout.CompileError!void {
    b0 := try g.AddBlock()
    p0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    argc := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArgc, helios_ir.NoInputs)
    nt := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamNewTarget, helios_ir.NoInputs)
    th := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamThis, helios_ir.NoInputs)
    callee := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    arg0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    fs0 := try L615MakeFrameState(a, g, b0, arity, regs, [p0, argc, nt, th, callee, arg0][..])
    arg_i32 := try g.Add(b0, helios_ir.Op.Word64ToInt32, helios_ir.Rep.Int32, [argc][..])
    zero := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    cond := try g.Add(b0, helios_ir.Op.Int32Le, helios_ir.Rep.Bit, [zero, arg_i32][..])
    chk := try g.Add(b0, helios_ir.Op.Guard, helios_ir.Rep.None, [cond][..])
    try g.SetCheckKind(chk, helios_ir.CheckKind.Int32)
    try g.SetFrameState(chk, fs0)
    try g.SetSite(chk, 0, 0)
    res := try g.Add(b0, helios_ir.Op.CallJs, helios_ir.Rep.Tagged, [callee, th, arg0][..])
    try g.SetFrameState(res, fs0)
    _ = try g.SetReturn(b0, res)
}

L615BuildS12GraphFor(a: &Arena, g: mut helios_ir.Graph, arity: u16, regs: u16, fn_index: u32): layout.CompileError!void {
    expected_shape := fn_index *% trusted.ShapeSegmentSize
    b0 := try g.AddBlock()
    p0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    argc := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArgc, helios_ir.NoInputs)
    nt := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamNewTarget, helios_ir.NoInputs)
    th := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamThis, helios_ir.NoInputs)
    recv := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    fs0 := try L615MakeFrameState(a, g, b0, arity, regs, [p0, argc, nt, th, recv][..])
    r_idx := try g.Add(b0, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [recv][..])
    s1 := try g.AddExtra([expected_shape][..])
    chk := try g.AddImm(b0, helios_ir.Op.CheckShape, helios_ir.Rep.None, s1, [r_idx][..])
    try g.SetCheckKind(chk, helios_ir.CheckKind.Shape)
    try g.SetFrameState(chk, fs0)
    try g.SetSite(chk, 0, 0)
    ret_v := try g.AddImm(b0, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.BoxInt32(42 + Trunc[i32](fn_index)), helios_ir.NoInputs)
    _ = try g.SetReturn(b0, ret_v)
}

L615BuildS12Agent1(a: &Arena, g: mut helios_ir.Graph, arity: u16, regs: u16): layout.CompileError!void {
    try L615BuildS12GraphFor(a, g, arity, regs, 1)
}
L615BuildS12Agent2(a: &Arena, g: mut helios_ir.Graph, arity: u16, regs: u16): layout.CompileError!void {
    try L615BuildS12GraphFor(a, g, arity, regs, 2)
}
L615BuildS12Agent3(a: &Arena, g: mut helios_ir.Graph, arity: u16, regs: u16): layout.CompileError!void {
    try L615BuildS12GraphFor(a, g, arity, regs, 3)
}
L615BuildS12Agent4(a: &Arena, g: mut helios_ir.Graph, arity: u16, regs: u16): layout.CompileError!void {
    try L615BuildS12GraphFor(a, g, arity, regs, 4)
}
L615BuildS12Agent5(a: &Arena, g: mut helios_ir.Graph, arity: u16, regs: u16): layout.CompileError!void {
    try L615BuildS12GraphFor(a, g, arity, regs, 5)
}
L615BuildS12Agent6(a: &Arena, g: mut helios_ir.Graph, arity: u16, regs: u16): layout.CompileError!void {
    try L615BuildS12GraphFor(a, g, arity, regs, 6)
}
L615BuildS12Agent7(a: &Arena, g: mut helios_ir.Graph, arity: u16, regs: u16): layout.CompileError!void {
    try L615BuildS12GraphFor(a, g, arity, regs, 7)
}
L615BuildS12Agent8(a: &Arena, g: mut helios_ir.Graph, arity: u16, regs: u16): layout.CompileError!void {
    try L615BuildS12GraphFor(a, g, arity, regs, 8)
}

L615S12BuilderFor(idx: int): LiveGraphBuildFn {
    return match idx {
        0 { L615BuildS12Agent1 }
        1 { L615BuildS12Agent2 }
        2 { L615BuildS12Agent3 }
        3 { L615BuildS12Agent4 }
        4 { L615BuildS12Agent5 }
        5 { L615BuildS12Agent6 }
        6 { L615BuildS12Agent7 }
        _ { L615BuildS12Agent8 }
    }
}

test "L6-15 A-22 runtime: Helios O1 CheckShape exit compares rec.owner and suppresses only foreign agent-local shapes" (sys: &System) {
    if Target.os != Os.Windows || Target.arch != Arch.X64 || !vm.QuerySupported() {
        return
    }
    a := sys.arena
    secret := hash.Secret.New(13, 19)
    var tbl := vm.ReservationTable.New(a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(a, mut tbl, 1, 16_777_216)
    ts_base := ts.Base()
    defer { _ = ts.Teardown(mut tbl) }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(8192, 8192)
    defer bt.Release(&pool)
    host_first := c.FirstHeapChunk()
    var chunks := halo.ChunkPool.NewRange(a, &c, host_first, host_first +% 2)
    defer chunks.Close()
    var old := halo.OldAllocator.New(a, 1, 1)
    defer old.Close()
    var large := halo.LargeAllocator.New(a, 1, 3)
    defer large.Close()
    var public := halo.PublicBlockAllocator.New(a, 3)
    defer public.Close()

    var blk1 := try trusted.AgentBlock.NewUnpublished()
    defer { _ = blk1.Free() }
    var views1 := blk1.Split()
    pk1 := views1.AgentPoke()
    cx1 := views1.CxMut()
    cx1.cage_base = c.ObjBase()
    cx1.agent_id = 1
    cx1.js_depth_limit = 64
    var nursery1 := halo.Nursery.New(a, 1)
    defer { _ = nursery1.Release(&c, &tbl, mut bt, mut chunks, mut *cx1, none) }
    var talloc1 := trusted.AgentTrustedAlloc.New(&pool, 262_144)
    defer { _ = talloc1.Release() }
    var state1 := try halo.AgentObjectState.New(&talloc1, ts_base, 1, 0, mut *cx1)
    defer state1.Release(mut *cx1)
    var bctx1 := try barrier.BarrierContext.New(a, &pool, mut *cx1)
    defer bctx1.Release()
    var budgets1 := try trusted.TierBudgetTable.New(pk1, 64, 16)
    defer budgets1.Release()
    Assert(budgets1.Install(mut *cx1))
    defer { _ = budgets1.Uninstall(mut *cx1) }

    // Foreign agent 2 state solely for owning a foreign agent-local shape in ShapeSpace.
    var blk2 := try trusted.AgentBlock.NewUnpublished()
    defer { _ = blk2.Free() }
    var views2 := blk2.Split()
    cx2 := views2.CxMut()
    cx2.agent_id = 2
    var talloc2 := trusted.AgentTrustedAlloc.New(&pool, 262_144)
    defer { _ = talloc2.Release() }
    var state2 := try halo.AgentObjectState.New(&talloc2, ts_base, 2, 0, mut *cx2)
    defer state2.Release(mut *cx2)

    var atoms := try string.AtomTable.New(&pool)
    defer atoms.Release(&pool)
    var store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    var ss := shape.ShapeSpace.New(&pool, &store, 8192, 64, cx.NoChecksHooks) else err {
        _ = store.Release()
        fail err
    }
    defer {
        kept := ss.Release()
        Assert(store.Release().Excluding(kept).leaked_blocks == 0)
    }
    var ag_shapes1 := try shape.AgentShapes.New(&talloc1, &state1, 1)
    defer ag_shapes1.Release()
    var ag_shapes2 := try shape.AgentShapes.New(&talloc2, &state2, 2)
    defer ag_shapes2.Release()

    // Claim cluster segment 0 first, then agent 1 gets segment 1 (id 1024) and agent 2 gets segment 2 (id 2048).
    cluster_shape := try ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, word.Null, 4, 0, 0, 0))
    own_shape := try ss.GetOrCreateRootShape(some(&ag_shapes1), shape.MakeRootShapeKey(cell.InstanceOrdinary, word.Null, 4, 0, 0, 1))
    Assert(own_shape == L615BaseAgentShapeId)
    own_shape2 := try ss.GetOrCreateRootShape(some(&ag_shapes1), shape.MakeRootShapeKey(cell.InstanceOrdinary, word.Null, 6, 0, 0, 1))
    foreign_shape := try ss.GetOrCreateRootShape(some(&ag_shapes2), shape.MakeRootShapeKey(cell.InstanceOrdinary, word.Null, 4, 0, 0, 2))
    Assert(ss.GetShape(own_shape).owner == 1 && ss.GetShape(own_shape2).owner == 1 &&
        ss.GetShape(foreign_shape).owner == 2 && ss.GetShape(cluster_shape).owner == 0)

    // Verify both with cx1.shape_table == 0 (live agent default) and with a populated shape_tbl mirror + corrupt cage id.
    cx1.shape_table = 0

    (table: created, cap) := try trusted.CodeTable.NewWithVerifyCap(64, 16)
    var table := created
    defer {
        _ = table.FreeImages(&store)
        table.ReleaseWithVerifyCap(cap)
    }
    fn_img := glint.DrvVerifiedFunction(a, "'use strict'; function guardPair(x, y) { return 99; }").Must()
    fn_idx := lumen.MakeFunction(mut table, &store, a, &fn_img).Must()
    Assert(fn_idx == 0 && FirstGlintTestVerify(a, &table, &cap, fn_idx))
    fn_entry := table.GetFunction(fn_idx).Must()
    ins0 := lumen.DecodeInstruction(fn_img.code.Items(), 0).Must()
    Assert(ins0.len == 3)

    var s := string.StrHeap(
        c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, agent_cx: mut *cx1,
        nursery: mut nursery1, old: mut old, large: mut large, public: mut public,
        bctx: mut bctx1, state: &state1, secret: secret,
    )
    var cycle := try halo.OldCycle.New(a, &pool, 1, s.old.SweepEpoch(), 1024)
    defer cycle.Release()
    var r := try realm.Realm.New(a, &ss, none, 1, 0, 1, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), secret)
    defer r.Release()
    runtime.EnterRealm(mut *s.agent_cx, &r)
    defer { s.agent_cx.realm = 0 }
    names := try runtime.InternNames(mut s, &atoms)
    var vs := try stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes)
    defer vs.Release()
    Assert(runtime.StartAgentLimits(mut *s.agent_cx, pk1, &vs))
    var env_scratch := try a.Sub()
    defer env_scratch.Free()
    fns: [0]runtime.NativeFn = []
    natives := try runtime.RegisterNatives(mut table, fns[..])
    var out := List[u8].New(a)
    var jobs := runtime.JobQueue.New(a)
    var rem := halo.TrustedRemembered.New(a)
    defer rem.Close()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    var live_rt := LiveTierRuntime.New(a, a.Alloc(), pk1, LiveTierConfig(
        features: cpu.Read(),
        cluster_id: c.ClusterId(),
        blinding_seed: L615BlindingSeed,
        step_budget: 0,
        spectre_index_mask: false,
    ))
    hooks := live_rt.Hooks()
    var env := runtime.Env(
        s: mut s, pk: pk1, cycle: mut cycle, ss: &ss, agent: none, atoms: &atoms,
        realm: mut r, names: names, call: runtime.Call, vs: mut vs, code: mut table,
        ray: some(runtime.RayEntry(step: L615TestRayStep, frame: L615TestRayFrame, run_env: none)),
        tier: some(hooks), first_glint_budget: none, natives: natives, out: mut out, script: none,
        scratch: &env_scratch, jobs: mut jobs, trusted_rem: mut rem, types: &types, after_collect: none, proxy: none,
        clock: none, symbol_reg: none, hash_gen: none, pinned_syms: none,
        random_state: runtime.RandomState.Default(), global_object: word.Undefined, root_scope: none,
        interrupt_hooks: trusted.NoInterruptHooks, host_event_loop: none, module_hooks: none,
    )
    defer { live_rt.Close(mut *env.code, mut *env.realm) }

    Assert(LiveTierRegisterAgent(mut env))
    fn_closure := try L615MakeClosure(a, mut *env.s, &ss, &env.names, env.realm.Subspace(), fn_idx)
    obj_own := try L615MakeOrdinary(mut *env.s, &ss, own_shape)
    obj_own2 := try L615MakeOrdinary(mut *env.s, &ss, own_shape2)
    obj_foreign := try L615MakeOrdinary(mut *env.s, &ss, foreign_shape)
    obj_cluster := try L615MakeOrdinary(mut *env.s, &ss, cluster_shape)

    _ = LiveTierUpAgentHeliosGraph(mut env, fn_idx, helios.PipelineMode.O1, L615BuildA22GuardGraph, 0).Must()
    // Cluster entry stays Ray; agent 1's overlay holds the compiled code address.
    Assert(env.code.GetFunction(fn_idx).Must().Kind() == trusted.CodeKindRay)
    overlay_addr := AgentOverlayRead(&*env.s.agent_cx, env.pk, fn_idx)
    Assert(overlay_addr != 0)

    // 1. Both shapes match own_shape -> fast path returns 42, zero exits, zero ledger bits.
    got1 := L615EnterJitAddr(mut env, fn_idx, fn_entry.Arity(), fn_entry.Regs(), fn_closure, word.Undefined, [obj_own, obj_own][..], overlay_addr)
    Assert(got1 == word.BoxInt32(42))
    Assert(LiveTierLedgerWord(&env, fn_idx, 0) == 0)
    Assert(LiveTierLedgerWord(&env, fn_idx, 3) == 0)

    // 2. Site 1 fails on foreign agent-local shape (owner 2 != 1): suppresses ledger record.
    got2 := L615EnterJitAddr(mut env, fn_idx, fn_entry.Arity(), fn_entry.Regs(), fn_closure, word.Undefined, [obj_foreign, obj_own][..], overlay_addr)
    Assert(got2 == word.BoxInt32(99))
    Assert(LiveTierStatsOf(&env).Must().exit_calls == 1 && LiveTierStatsOf(&env).Must().resume_calls == 1)
    Assert(LiveTierLedgerWord(&env, fn_idx, 0) == 0 && LiveTierLedgerWord(&env, fn_idx, 3) == 0)

    // 3. Site 1 passes; Site 2 fails on own_shape2 (owner 1 == 1): records CheckKind.Shape at site (fn_idx, 3), site 1 still 0.
    Assert(L615EnterJitAddr(mut env, fn_idx, fn_entry.Arity(), fn_entry.Regs(), fn_closure, word.Undefined, [obj_own, obj_own2][..], overlay_addr) == word.BoxInt32(99))
    shape_bit := u32(1) << u32(helios_ir.CheckKind.Shape)
    Assert(LiveTierLedgerWord(&env, fn_idx, 0) == 0 && LiveTierLedgerWord(&env, fn_idx, 3) == shape_bit)

    // 4. Site 1 fails on cluster shape (owner 0): not agent-local, so records CheckKind.Shape at site (fn_idx, 0).
    Assert(L615EnterJitAddr(mut env, fn_idx, fn_entry.Arity(), fn_entry.Regs(), fn_closure, word.Undefined, [obj_cluster, obj_own][..], overlay_addr) == word.BoxInt32(99))
    Assert(LiveTierLedgerWord(&env, fn_idx, 0) == shape_bit && LiveTierLedgerWord(&env, fn_idx, 3) == shape_bit)

    // 5. Corrupted cage ObjShapeId (0xDEAD_BEEF >= committed ShapeTable) + attached nursery on_exit GC + after_collect lock-freedom.
    obj_corrupt := try L615MakeOrdinary(mut *env.s, &ss, own_shape)
    corrupt_base := u64(word.RefIndex(obj_corrupt)) * 8 + u64(layout.ObjShapeId)
    Assert(c.WriteObjectByte(corrupt_base, 0xEF) &&
        c.WriteObjectByte(corrupt_base + 1, 0xBE) &&
        c.WriteObjectByte(corrupt_base + 2, 0xAD) &&
        c.WriteObjectByte(corrupt_base + 3, 0xDE))
    env.s.nursery.Attach(&c, mut *env.s.agent_cx)
    env.after_collect = some(L615AfterCollectTierProbe)
    Assert(LiveTierSetGcPolicy(&env, LiveTierGcPolicy(on_validate: false, on_exit: true)))
    // Also set non-zero small shape_tbl to prove CheckShape exit stub never reads [cx.shape_table + corrupt_id*64] OOB.
    var small_shape_tbl := try vm.TrustedTable[L615ShapeSlot].New(64, 64, L615FreeShapeSlot)
    defer small_shape_tbl.Release()
    env.s.agent_cx.shape_table = Trunc[uint](small_shape_tbl.EntryAddr(0))
    Assert(L615EnterJitAddr(mut env, fn_idx, fn_entry.Arity(), fn_entry.Regs(), fn_closure, word.Undefined, [obj_corrupt, obj_own][..], overlay_addr) == word.BoxInt32(99))
    stats_corrupt := LiveTierStatsOf(&env).Must()
    Assert(stats_corrupt.exit_calls == 4 && stats_corrupt.resume_calls == 4 &&
        stats_corrupt.gc_collections == 1 && stats_corrupt.collect_ok && stats_corrupt.recon_ok &&
        env.out.Len() == 1)
    _ = LiveTierSetGcPolicy(&env, LiveTierGcPolicy(on_validate: false, on_exit: false))
    env.s.agent_cx.shape_table = 0
    env.after_collect = none
}

test "L6-15 CallJs L-248 overlay isolation and live CodeGC retire/free on clear or agent exit" (sys: &System) {
    if Target.os != Os.Windows || Target.arch != Arch.X64 || !vm.QuerySupported() {
        return
    }
    a := sys.arena
    secret := hash.Secret.New(13, 19)
    var tbl := vm.ReservationTable.New(a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(a, mut tbl, 1, 16_777_216)
    ts_base := ts.Base()
    defer { _ = ts.Teardown(mut tbl) }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(8192, 8192)
    defer bt.Release(&pool)
    host_first := c.FirstHeapChunk()
    var chunks := halo.ChunkPool.NewRange(a, &c, host_first, host_first +% 2)
    defer chunks.Close()
    var old1 := halo.OldAllocator.New(a, 1, 1)
    defer old1.Close()
    var old2 := halo.OldAllocator.New(a, 1, 1)
    defer old2.Close()
    var large1 := halo.LargeAllocator.New(a, 1, 3)
    defer large1.Close()
    var large2 := halo.LargeAllocator.New(a, 1, 3)
    defer large2.Close()
    var public := halo.PublicBlockAllocator.New(a, 3)
    defer public.Close()

    var blk1 := try trusted.AgentBlock.NewUnpublished()
    defer { _ = blk1.Free() }
    var views1 := blk1.Split()
    pk1 := views1.AgentPoke()
    cx1 := views1.CxMut()
    cx1.cage_base = c.ObjBase()
    cx1.agent_id = 1
    cx1.js_depth_limit = 64
    var nursery1 := halo.Nursery.New(a, 1)
    defer { _ = nursery1.Release(&c, &tbl, mut bt, mut chunks, mut *cx1, none) }
    var talloc1 := trusted.AgentTrustedAlloc.New(&pool, 262_144)
    defer { _ = talloc1.Release() }
    var state1 := try halo.AgentObjectState.New(&talloc1, ts_base, 1, 0, mut *cx1)
    defer state1.Release(mut *cx1)
    var bctx1 := try barrier.BarrierContext.New(a, &pool, mut *cx1)
    defer bctx1.Release()
    var budgets1 := try trusted.TierBudgetTable.New(pk1, 64, 16)
    defer budgets1.Release()
    Assert(budgets1.Install(mut *cx1))
    defer { _ = budgets1.Uninstall(mut *cx1) }

    var blk2 := try trusted.AgentBlock.NewUnpublished()
    defer { _ = blk2.Free() }
    var views2 := blk2.Split()
    pk2 := views2.AgentPoke()
    cx2 := views2.CxMut()
    cx2.cage_base = c.ObjBase()
    cx2.agent_id = 2
    cx2.js_depth_limit = 64
    var nursery2 := halo.Nursery.New(a, 1)
    defer { _ = nursery2.Release(&c, &tbl, mut bt, mut chunks, mut *cx2, none) }
    var talloc2 := trusted.AgentTrustedAlloc.New(&pool, 262_144)
    defer { _ = talloc2.Release() }
    var state2 := try halo.AgentObjectState.New(&talloc2, ts_base, 2, 0, mut *cx2)
    defer state2.Release(mut *cx2)
    var bctx2 := try barrier.BarrierContext.New(a, &pool, mut *cx2)
    defer bctx2.Release()
    var budgets2 := try trusted.TierBudgetTable.New(pk2, 64, 16)
    defer budgets2.Release()
    Assert(budgets2.Install(mut *cx2))
    defer { _ = budgets2.Uninstall(mut *cx2) }

    var atoms := try string.AtomTable.New(&pool)
    defer atoms.Release(&pool)
    var store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    var ss := shape.ShapeSpace.New(&pool, &store, 4096, 64, cx.NoChecksHooks) else err {
        _ = store.Release()
        fail err
    }
    defer {
        kept := ss.Release()
        Assert(store.Release().Excluding(kept).leaked_blocks == 0)
    }
    (table: created, cap) := try trusted.CodeTable.NewWithVerifyCap(64, 16)
    var table := created
    defer {
        _ = table.FreeImages(&store)
        table.ReleaseWithVerifyCap(cap)
    }
    img_call := glint.DrvVerifiedFunction(a, "'use strict'; function tramp(f, x) { return f(x); }").Must()
    img_a := glint.DrvVerifiedFunction(a, "'use strict'; function targetA(x) { return 200; }").Must()
    img_b := glint.DrvVerifiedFunction(a, "'use strict'; function targetB(x) { return 99; }").Must()
    fn_call := lumen.MakeFunction(mut table, &store, a, &img_call).Must()
    fn_a := lumen.MakeFunction(mut table, &store, a, &img_a).Must()
    fn_b := lumen.MakeFunction(mut table, &store, a, &img_b).Must()
    Assert(FirstGlintTestVerify(a, &table, &cap, fn_call) &&
        FirstGlintTestVerify(a, &table, &cap, fn_a) &&
        FirstGlintTestVerify(a, &table, &cap, fn_b))

    var bt2_addr := raw.Addr(raw.OfMut(mut bt))
    var chunks2_addr := raw.Addr(raw.OfMut(mut chunks))
    var pub2_addr := raw.Addr(raw.OfMut(mut public))
    var table2_addr := raw.Addr(raw.OfMut(mut table))
    var s1 := string.StrHeap(
        c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, agent_cx: mut *cx1,
        nursery: mut nursery1, old: mut old1, large: mut large1, public: mut public,
        bctx: mut bctx1, state: &state1, secret: secret,
    )
    var cycle1 := try halo.OldCycle.New(a, &pool, 1, s1.old.SweepEpoch(), 1024)
    defer cycle1.Release()
    var cycle2 := try halo.OldCycle.New(a, &pool, 1, old2.SweepEpoch(), 1024)
    defer cycle2.Release()
    var r1 := try realm.Realm.New(a, &ss, none, 1, 0, 1, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), secret)
    defer r1.Release()
    var r2 := try realm.Realm.New(a, &ss, none, 2, 0, 2, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), secret)
    defer r2.Release()
    runtime.EnterRealm(mut *s1.agent_cx, &r1)
    defer { s1.agent_cx.realm = 0 }
    runtime.EnterRealm(mut *cx2, &r2)
    defer { cx2.realm = 0 }
    names1 := try runtime.InternNames(mut s1, &atoms)
    var vs1 := try stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes)
    defer vs1.Release()
    var vs2 := try stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes)
    defer vs2.Release()
    Assert(runtime.StartAgentLimits(mut *s1.agent_cx, pk1, &vs1))
    Assert(runtime.StartAgentLimits(mut *cx2, pk2, &vs2))
    var env_sc1 := try a.Sub()
    defer env_sc1.Free()
    var env_sc2 := try a.Sub()
    defer env_sc2.Free()
    fns: [0]runtime.NativeFn = []
    natives := try runtime.RegisterNatives(mut table, fns[..])
    var out1 := List[u8].New(a)
    var out2 := List[u8].New(a)
    var jobs1 := runtime.JobQueue.New(a)
    var jobs2 := runtime.JobQueue.New(a)
    var rem1 := halo.TrustedRemembered.New(a)
    defer rem1.Close()
    var rem2 := halo.TrustedRemembered.New(a)
    defer rem2.Close()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    var live_rt := LiveTierRuntime.New(a, a.Alloc(), pk1, LiveTierConfig(
        features: cpu.Read(),
        cluster_id: c.ClusterId(),
        blinding_seed: L615BlindingSeed,
        step_budget: 0,
        spectre_index_mask: false,
    ))
    hooks := live_rt.Hooks()
    var env1 := runtime.Env(
        s: mut s1, pk: pk1, cycle: mut cycle1, ss: &ss, agent: none, atoms: &atoms,
        realm: mut r1, names: names1, call: runtime.Call, vs: mut vs1, code: mut table,
        ray: some(runtime.RayEntry(step: L615TestRayStep, frame: L615TestRayFrame, run_env: none)),
        tier: some(hooks), first_glint_budget: none, natives: natives, out: mut out1, script: none,
        scratch: &env_sc1, jobs: mut jobs1, trusted_rem: mut rem1, types: &types, after_collect: none, proxy: none,
        clock: none, symbol_reg: none, hash_gen: none, pinned_syms: none,
        random_state: runtime.RandomState.Default(), global_object: word.Undefined, root_scope: none,
        interrupt_hooks: trusted.NoInterruptHooks, host_event_loop: none, module_hooks: none,
    )
    defer { live_rt.Close(mut *env1.code, mut *env1.realm) }

    unsafe "invariant: bt2/chunks2/pub2/table2 alias the live cluster tables pinned above for this sequential sibling-agent test; established by: L6-15 CallJs test fixture" {
        var s2 := string.StrHeap(
            c: &c, tbl: &tbl, pool: &pool,
            bt: mut *raw.FromAddr[trusted.BlockTable](bt2_addr),
            chunks: mut *raw.FromAddr[halo.ChunkPool](chunks2_addr),
            agent_cx: mut *cx2,
            nursery: mut nursery2, old: mut old2, large: mut large2,
            public: mut *raw.FromAddr[halo.PublicBlockAllocator](pub2_addr),
            bctx: mut bctx2, state: &state2, secret: secret,
        )
        var env2 := runtime.Env(
            s: mut s2, pk: pk2, cycle: mut cycle2, ss: &ss, agent: none, atoms: &atoms,
            realm: mut r2, names: names1, call: runtime.Call, vs: mut vs2,
            code: mut *raw.FromAddr[trusted.CodeTable](table2_addr),
            ray: some(runtime.RayEntry(step: L615TestRayStep, frame: L615TestRayFrame, run_env: none)),
            tier: some(hooks), first_glint_budget: none, natives: natives, out: mut out2, script: none,
            scratch: &env_sc2, jobs: mut jobs2, trusted_rem: mut rem2, types: &types, after_collect: none, proxy: none,
            clock: none, symbol_reg: none, hash_gen: none, pinned_syms: none,
            random_state: runtime.RandomState.Default(), global_object: word.Undefined, root_scope: none,
            interrupt_hooks: trusted.NoInterruptHooks, host_event_loop: none, module_hooks: none,
        )

        Assert(LiveTierRegisterAgent(mut env1) && LiveTierRegisterAgent(mut env2))
        call_cl1 := try L615MakeClosure(a, mut *env1.s, &ss, &env1.names, env1.realm.Subspace(), fn_call)
        a_cl1 := try L615MakeClosure(a, mut *env1.s, &ss, &env1.names, env1.realm.Subspace(), fn_a)
        call_cl2 := try L615MakeClosure(a, mut *env2.s, &ss, &env2.names, env2.realm.Subspace(), fn_call)
        a_cl2 := try L615MakeClosure(a, mut *env2.s, &ss, &env2.names, env2.realm.Subspace(), fn_a)
        b_cl2 := try L615MakeClosure(a, mut *env2.s, &ss, &env2.names, env2.realm.Subspace(), fn_b)

        // Cluster-install cluster baseline (200) for fn_a, then trampoline.
        cluster_a := LiveTierUpHeliosGraph(mut env1, fn_a, helios.PipelineMode.O1, L615BuildConst200, 0).Must()
        _ = LiveTierUpHeliosGraph(mut env1, fn_call, helios.PipelineMode.O1, L615BuildCallJsTrampoline, 0).Must()
        cluster_entry := env1.code.GetFunction(fn_a).Must().EntryAddr()
        Assert(cluster_a != 0 && cluster_entry != 0)

        // Mirror cluster CodeTable entries into cx.code_table for CallJs [r15 + CxCodeTable] lookups.
        var code_mirror := try vm.TrustedTable[trusted.CodeTableEntry].New(64, 64, trusted.CodeTableEntry(kind_word: 0, addr: 0))
        defer code_mirror.Release()
        for ci in 0..u32(4) {
            Assert(code_mirror.Set(ci, env1.code.GetRaw(ci)))
        }
        env1.s.agent_cx.code_table = Trunc[uint](code_mirror.EntryAddr(0))
        env2.s.agent_cx.code_table = Trunc[uint](code_mirror.EntryAddr(0))

        // Agent 1 installs agent-owned Helios O1 (101) for fn_a into agent 1's overlay only.
        code_a1 := LiveTierUpAgentHeliosGraph(mut env1, fn_a, helios.PipelineMode.O1, L615BuildConst101, 0).Must()
        Assert(env1.code.GetFunction(fn_a).Must().EntryAddr() == cluster_entry)
        Assert(AgentOverlayRead(&*env1.s.agent_cx, env1.pk, fn_a) != 0 &&
            AgentOverlayRead(&*env2.s.agent_cx, env2.pk, fn_a) == 0)

        // CallJs sees agent 1's overlay (101) without leaking to sibling agent 2 (cluster fallback 200).
        Assert(runtime.Call(mut env1, call_cl1, word.Undefined, [a_cl1, word.Undefined][..]) == word.BoxInt32(101))
        Assert(runtime.Call(mut env2, call_cl2, word.Undefined, [a_cl2, word.Undefined][..]) == word.BoxInt32(200))

        // Agent 2 installs agent-owned Helios O1 (202) for fn_b while cluster fn_b remains CodeKindRay.
        _ = LiveTierUpAgentHeliosGraph(mut env2, fn_b, helios.PipelineMode.O1, L615BuildConst202, 0).Must()
        Assert(env2.code.GetFunction(fn_b).Must().Kind() == trusted.CodeKindRay)
        Assert(runtime.Call(mut env2, call_cl2, word.Undefined, [b_cl2, word.Undefined][..]) == word.BoxInt32(202))

        // Code GC while both overlays live: nothing reclaimed.
        empty_u32: [0]u32 = []
        Assert(LiveTierCollectCodeGc(mut env1, empty_u32[..]) == 0)

        // Clear agent 1's overlay for fn_a -> retires code_a1 and immediately falls back to cluster entry (200).
        Assert(LiveTierClearAgentOverlay(mut env1, fn_a))
        Assert(AgentOverlayRead(&*env1.s.agent_cx, env1.pk, fn_a) == 0)
        Assert(runtime.Call(mut env1, call_cl1, word.Undefined, [a_cl1, word.Undefined][..]) == word.BoxInt32(200))

        // Only agent 1 passed safepoint -> code_a1 not reclaimed until agent 2 also passes safepoint and stack frame exits.
        Assert(LiveTierSafepoint(mut env1))
        Assert(LiveTierCollectCodeGc(mut env1, empty_u32[..]) == 0)
        Assert(LiveTierSafepoint(mut env2))
        Assert(LiveTierCollectCodeGc(mut env1, [code_a1][..]) == 0)
        Assert(LiveTierCollectCodeGc(mut env1, empty_u32[..]) == 1)

        // Direct AgentOverlayWrite(..., 0) clearing (bypassing LiveTierClearAgentOverlay) must still be observed
        // by LiveTierCollectCodeGc scanning live agents' actual cx.tier_budget overlay words.
        code_b1 := LiveTierUpAgentHeliosGraph(mut env1, fn_b, helios.PipelineMode.O1, L615BuildConst101, 0).Must()
        Assert(code_b1 != 0 && AgentOverlayRead(&*env1.s.agent_cx, env1.pk, fn_b) != 0)
        Assert(LiveTierCollectCodeGc(mut env1, empty_u32[..]) == 0)
        Assert(AgentOverlayWrite(&*env1.s.agent_cx, env1.pk, fn_b, 0))
        // First CollectCodeGc detects missing overlay word in cx.tier_budget and retires code_b1 (pre-epoch: 0 freed).
        Assert(LiveTierCollectCodeGc(mut env1, empty_u32[..]) == 0)
        Assert(LiveTierSafepoint(mut env1) && LiveTierSafepoint(mut env2))
        Assert(LiveTierCollectCodeGc(mut env1, empty_u32[..]) == 1)

        // Clean exit of agent 2 retires code_b2; after remaining agent passes safepoint it reclaims cleanly.
        Assert(LiveTierUnregisterAgent(mut env2) == 1)
        Assert(LiveTierSafepoint(mut env1))
        Assert(LiveTierCollectCodeGc(mut env1, empty_u32[..]) == 1)
    }
}

struct L615S12Shared {
    c: &cage.Cage
    tbl_addr: uint
    pool: &trusted.TrustedPool
    bt_addr: uint
    chunks_addr: uint
    pub_addr: uint
    ss: &shape.ShapeSpace
    atoms: &string.AtomTable
    types: &trusted.InstanceTypeTable
    code_addr: uint
    code_tbl: &vm.TrustedTable[trusted.CodeTableEntry]
    shape_tbl: &vm.TrustedTable[L615ShapeSlot]
    ts_base: u64
    hooks: runtime.TierHooks
    tramp_fn: u32
    fn_indices: [8]u32
    shape_ids: [8]u32
    barrier: &sync.Barrier
    ok_count: &atomic.Atomic[u32]
    secret: hash.Secret
}

L615S12Worker(io: Io, heap: &Heap, shared_cfg: &L615S12Shared, worker_idx: int) {
    var a := Arena.New(heap) else { return }
    defer a.Free()
    agent_id := Trunc[u32](worker_idx + 1)
    fn_idx := shared_cfg.fn_indices[worker_idx]
    own_shape := shared_cfg.shape_ids[worker_idx]

    var blk := trusted.AgentBlock.NewUnpublished() else { return }
    defer { _ = blk.Free() }
    var views := blk.Split()
    pk := views.AgentPoke()
    agent_cx := views.CxMut()
    agent_cx.cage_base = shared_cfg.c.ObjBase()
    agent_cx.agent_id = agent_id
    agent_cx.js_depth_limit = 64
    agent_cx.code_table = Trunc[uint](shared_cfg.code_tbl.EntryAddr(0))
    agent_cx.shape_table = if (worker_idx % 2) == 0 { uint(0) } else { Trunc[uint](shared_cfg.shape_tbl.EntryAddr(0)) }

    var budgets := trusted.TierBudgetTable.New(pk, 64, 16) else { return }
    defer budgets.Release()
    if !budgets.Install(mut *agent_cx) {
        return
    }
    defer { _ = budgets.Uninstall(mut *agent_cx) }

    var talloc := trusted.AgentTrustedAlloc.New(shared_cfg.pool, 262_144)
    defer { _ = talloc.Release() }
    var state := halo.AgentObjectState.New(&talloc, shared_cfg.ts_base, Trunc[u64](agent_id), 0, mut *agent_cx) else { return }
    defer state.Release(mut *agent_cx)
    var bctx := barrier.BarrierContext.New(&a, shared_cfg.pool, mut *agent_cx) else { return }
    defer bctx.Release()

    var old := halo.OldAllocator.New(&a, agent_id, 1)
    defer old.Close()
    var large := halo.LargeAllocator.New(&a, agent_id, 3)
    defer large.Close()

    var vs := stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes) else { return }
    defer vs.Release()
    if !runtime.StartAgentLimits(mut *agent_cx, pk, &vs) {
        return
    }

    var cycle := halo.OldCycle.New(&a, shared_cfg.pool, 1, old.SweepEpoch(), 1024) else { return }
    defer cycle.Release()
    var r := realm.Realm.New(&a, shared_cfg.ss, none, agent_id, 0, agent_id, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), shared_cfg.secret) else { return }
    defer r.Release()
    runtime.EnterRealm(mut *agent_cx, &r)
    defer { agent_cx.realm = 0 }

    unsafe "invariant: shared_cfg holds addresses of cluster reservation/block/chunk/public/code tables pinned for the entire Joined scope of S12 workers; established by: L6-15 S12 test fixture" {
        tbl := &*raw.FromAddr[vm.ReservationTable](shared_cfg.tbl_addr)
        bt := mut *raw.FromAddr[trusted.BlockTable](shared_cfg.bt_addr)
        pub := mut *raw.FromAddr[halo.PublicBlockAllocator](shared_cfg.pub_addr)
        code := mut *raw.FromAddr[trusted.CodeTable](shared_cfg.code_addr)

        var w_chunks := halo.ChunkPool.NewRange(&a, shared_cfg.c, shared_cfg.c.FirstHeapChunk() +% Trunc[u32]((worker_idx + 1) * 2), shared_cfg.c.FirstHeapChunk() +% Trunc[u32]((worker_idx + 2) * 2))
        defer w_chunks.Close()
        var env_scratch := a.Sub() else { return }
        defer env_scratch.Free()
        fns: [0]runtime.NativeFn = []
        natives := runtime.RegisterNatives(code, fns[..]) else { return }
        var nursery := halo.Nursery.New(&a, agent_id)
        var s := string.StrHeap(
            c: shared_cfg.c, tbl: tbl, pool: shared_cfg.pool, bt: mut *bt, chunks: mut w_chunks, agent_cx: mut *agent_cx,
            nursery: mut nursery, old: mut old, large: mut large, public: pub,
            bctx: mut bctx, state: &state, secret: shared_cfg.secret,
        )
        defer { _ = nursery.Release(shared_cfg.c, tbl, mut *raw.FromAddr[trusted.BlockTable](shared_cfg.bt_addr), mut w_chunks, mut *agent_cx, none) }
        names := runtime.InternNames(mut s, shared_cfg.atoms) else { return }
        var out := List[u8].New(&a)
        var jobs := runtime.JobQueue.New(&a)
        var rem := halo.TrustedRemembered.New(&a)
        defer rem.Close()
        var env := runtime.Env(
            s: mut s, pk: pk, cycle: mut cycle, ss: shared_cfg.ss, agent: none, atoms: shared_cfg.atoms,
            realm: mut r, names: names, call: runtime.Call, vs: mut vs, code: code,
            ray: some(runtime.RayEntry(step: L615TestRayStep, frame: L615TestRayFrame, run_env: none)),
            tier: some(shared_cfg.hooks), first_glint_budget: none, natives: natives, out: mut out, script: none,
            scratch: &env_scratch, jobs: mut jobs, trusted_rem: mut rem, types: shared_cfg.types, after_collect: none, proxy: none,
            clock: none, symbol_reg: none, hash_gen: none, pinned_syms: none,
            random_state: runtime.RandomState.Default(), global_object: word.Undefined, root_scope: none,
            interrupt_hooks: trusted.NoInterruptHooks, host_event_loop: none, module_hooks: none,
        )

        _ = shared_cfg.barrier.Wait(io) else { return }
        if !LiveTierRegisterAgent(mut env) {
            return
        }
        tramp_cl := L615MakeClosure(&a, mut *env.s, shared_cfg.ss, &env.names, env.realm.Subspace(), shared_cfg.tramp_fn) else { return }
        target_cl := L615MakeClosure(&a, mut *env.s, shared_cfg.ss, &env.names, env.realm.Subspace(), fn_idx) else { return }
        obj := L615MakeOrdinary(mut *env.s, shared_cfg.ss, own_shape) else { return }

        // Tier up this agent's class-heavy function to Helios O1 purely via its own overlay.
        _ = LiveTierUpAgentHeliosGraph(mut env, fn_idx, helios.PipelineMode.O1, L615S12BuilderFor(worker_idx), 0) else { return }
        if AgentOverlayRead(&*env.s.agent_cx, env.pk, fn_idx) == 0 {
            return
        }
        expected_ret := word.BoxInt32(42 + Trunc[i32](fn_idx))
        var all_ok := true
        for _ in 0..8 {
            got := runtime.Call(mut env, tramp_cl, word.Undefined, [target_cl, obj][..])
            if got != expected_ret {
                all_ok = false
                break
            }
        }
        // Cluster ledger for this function must remain empty; code entry stays Ray.
        fn_entry := env.code.GetFunction(fn_idx) else { return }
        if LiveTierLedgerWord(&env, fn_idx, 0) != 0 ||
            fn_entry.Kind() != trusted.CodeKindRay {
            all_ok = false
        }
        _ = LiveTierUnregisterAgent(mut env)
        if all_ok {
            // Relaxed: joined by scope before main thread checks ok_count.
            _ = shared_cfg.ok_count.FetchAdd(1, atomic.Relaxed)
        }
    }
}

test "L6-15 S12 8-agent: 8 concurrent agents reach Helios O1 via CallJs overlay with empty cluster ledger" (sys: &System) {
    if Target.os != Os.Windows || Target.arch != Arch.X64 || !vm.QuerySupported() {
        return
    }
    a := sys.arena
    secret := hash.Secret.New(13, 19)
    var tbl := vm.ReservationTable.New(a)
    defer tbl.Close()
    var c := try cage.Cage.Reserve(mut tbl, 1, vm.ClusterPreset.Compact, 0)
    defer c.Release(mut tbl)
    var ts := try trusted.TrustedSpace.New(a, mut tbl, 1, 33_554_432)
    ts_base := ts.Base()
    defer { _ = ts.Teardown(mut tbl) }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var bt := try trusted.BlockTable.New(8192, 8192)
    defer bt.Release(&pool)
    host_first := c.FirstHeapChunk()
    var chunks := halo.ChunkPool.NewRange(a, &c, host_first, host_first +% 2)
    defer chunks.Close()
    var public := halo.PublicBlockAllocator.New(a, 3)
    defer public.Close()
    var atoms := try string.AtomTable.New(&pool)
    defer atoms.Release(&pool)
    var store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    var ss := shape.ShapeSpace.New(&pool, &store, 16_384, 64, cx.NoChecksHooks) else err {
        _ = store.Release()
        fail err
    }
    defer {
        kept := ss.Release()
        Assert(store.Release().Excluding(kept).leaked_blocks == 0)
    }

    // Claim cluster segment 0 first, then reserve 8 agent-local shapes deterministically in segments 1..8.
    _ = try ss.GetOrCreateRootShape(none, shape.MakeRootShapeKey(cell.InstanceOrdinary, word.Null, 4, 0, 0, 0))
    var shape_tbl := try vm.TrustedTable[L615ShapeSlot].New(16_384, 16_384, L615FreeShapeSlot)
    defer shape_tbl.Release()
    var shape_ids: [8]u32 = [0; 8]
    for k in 0..8 {
        var blk_s := try trusted.AgentBlock.NewUnpublished()
        defer { _ = blk_s.Free() }
        var vs_s := blk_s.Split()
        cx_s := vs_s.CxMut()
        aid := Trunc[u32](k + 1)
        cx_s.agent_id = aid
        var ta_s := trusted.AgentTrustedAlloc.New(&pool, 65_536)
        defer { _ = ta_s.Release() }
        var st_s := try halo.AgentObjectState.New(&ta_s, ts_base, Trunc[u64](k + 1), 0, mut *cx_s)
        defer st_s.Release(mut *cx_s)
        var ag_s := try shape.AgentShapes.New(&ta_s, &st_s, aid)
        defer ag_s.Release()
        sid := try ss.GetOrCreateRootShape(some(&ag_s), shape.MakeRootShapeKey(cell.InstanceOrdinary, word.Null, 4, 0, 0, aid))
        Assert(sid == (aid *% trusted.ShapeSegmentSize))
        Assert(shape_tbl.Set(sid, L615ShapeSlot(rec: ss.GetShape(sid), pad0: 0, pad1: 0)))
        shape_ids[k] = sid
    }

    (table: created, cap) := try trusted.CodeTable.NewWithVerifyCap(128, 32)
    var table := created
    defer {
        _ = table.FreeImages(&store)
        table.ReleaseWithVerifyCap(cap)
    }
    tramp_img := glint.DrvVerifiedFunction(a, "'use strict'; function s12Tramp(f, x) { return f(x); }").Must()
    tramp_fn := lumen.MakeFunction(mut table, &store, a, &tramp_img).Must()
    Assert(tramp_fn == 0 && FirstGlintTestVerify(a, &table, &cap, tramp_fn))

    var fn_indices: [8]u32 = [0; 8]
    for k in 0..8 {
        img := glint.DrvVerifiedFunction(a, "'use strict'; function agentHot(x) { return 99; }").Must()
        idx := lumen.MakeFunction(mut table, &store, a, &img).Must()
        Assert(idx == Trunc[u32](k + 1) && FirstGlintTestVerify(a, &table, &cap, idx))
        fn_indices[k] = idx
    }

    // Host environment for installing the cluster trampoline & running final CodeGC sweep.
    var blk_h := try trusted.AgentBlock.NewUnpublished()
    defer { _ = blk_h.Free() }
    var vh := blk_h.Split()
    pkh := vh.AgentPoke()
    cxh := vh.CxMut()
    cxh.cage_base = c.ObjBase()
    cxh.agent_id = 0
    var nursery_h := halo.Nursery.New(a, 1)
    defer { _ = nursery_h.Release(&c, &tbl, mut bt, mut chunks, mut *cxh, none) }
    var talloc_h := trusted.AgentTrustedAlloc.New(&pool, 262_144)
    defer { _ = talloc_h.Release() }
    var state_h := try halo.AgentObjectState.New(&talloc_h, ts_base, 9, 0, mut *cxh)
    defer state_h.Release(mut *cxh)
    var bctx_h := try barrier.BarrierContext.New(a, &pool, mut *cxh)
    defer bctx_h.Release()
    var old_h := halo.OldAllocator.New(a, 1, 1)
    defer old_h.Close()
    var large_h := halo.LargeAllocator.New(a, 1, 3)
    defer large_h.Close()
    var s_h := string.StrHeap(
        c: &c, tbl: &tbl, pool: &pool, bt: mut bt, chunks: mut chunks, agent_cx: mut *cxh,
        nursery: mut nursery_h, old: mut old_h, large: mut large_h, public: mut public,
        bctx: mut bctx_h, state: &state_h, secret: secret,
    )
    var cycle_h := try halo.OldCycle.New(a, &pool, 1, s_h.old.SweepEpoch(), 1024)
    defer cycle_h.Release()
    var r_h := try realm.Realm.New(a, &ss, none, 9, 0, 0, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), secret)
    defer r_h.Release()
    runtime.EnterRealm(mut *s_h.agent_cx, &r_h)
    defer { s_h.agent_cx.realm = 0 }
    names_h := try runtime.InternNames(mut s_h, &atoms)
    var vs_h := try stack.VmStack.New(stack.DefaultVmStackReserveBytes, stack.DefaultVmStackInitCommitBytes)
    defer vs_h.Release()
    Assert(runtime.StartAgentLimits(mut *s_h.agent_cx, pkh, &vs_h))
    var env_sc_h := try a.Sub()
    defer env_sc_h.Free()
    fns: [0]runtime.NativeFn = []
    natives_h := try runtime.RegisterNatives(mut table, fns[..])
    var out_h := List[u8].New(a)
    var jobs_h := runtime.JobQueue.New(a)
    var rem_h := halo.TrustedRemembered.New(a)
    defer rem_h.Close()
    var types := try trusted.InstanceTypeTable.NewDefault()
    defer types.Release()
    var live_rt := LiveTierRuntime.New(a, a.Alloc(), pkh, LiveTierConfig(
        features: cpu.Read(),
        cluster_id: c.ClusterId(),
        blinding_seed: L615BlindingSeed,
        step_budget: 0,
        spectre_index_mask: false,
    ))
    hooks := live_rt.Hooks()
    var host_env := runtime.Env(
        s: mut s_h, pk: pkh, cycle: mut cycle_h, ss: &ss, agent: none, atoms: &atoms,
        realm: mut r_h, names: names_h, call: runtime.Call, vs: mut vs_h, code: mut table,
        ray: some(runtime.RayEntry(step: L615TestRayStep, frame: L615TestRayFrame, run_env: none)),
        tier: some(hooks), first_glint_budget: none, natives: natives_h, out: mut out_h, script: none,
        scratch: &env_sc_h, jobs: mut jobs_h, trusted_rem: mut rem_h, types: &types, after_collect: none, proxy: none,
        clock: none, symbol_reg: none, hash_gen: none, pinned_syms: none,
        random_state: runtime.RandomState.Default(), global_object: word.Undefined, root_scope: none,
        interrupt_hooks: trusted.NoInterruptHooks, host_event_loop: none, module_hooks: none,
    )
    defer { live_rt.Close(mut *host_env.code, mut *host_env.realm) }

    _ = LiveTierUpHeliosGraph(mut host_env, tramp_fn, helios.PipelineMode.O1, L615BuildCallJsTrampoline, 0).Must()

    var code_mirror := try vm.TrustedTable[trusted.CodeTableEntry].New(64, 64, trusted.CodeTableEntry(kind_word: 0, addr: 0))
    defer code_mirror.Release()
    for ci in 0..u32(16) {
        Assert(code_mirror.Set(ci, host_env.code.GetRaw(ci)))
    }

    var barrier := sync.Barrier.New(8)
    ok_count := atomic.Atomic[u32].New(0)
    shared_cfg := L615S12Shared(
        c: &c,
        tbl_addr: raw.Addr(raw.Of(&tbl)),
        pool: &pool,
        bt_addr: raw.Addr(raw.OfMut(mut *host_env.s.bt)),
        chunks_addr: raw.Addr(raw.OfMut(mut *host_env.s.chunks)),
        pub_addr: raw.Addr(raw.OfMut(mut *host_env.s.public)),
        ss: &ss,
        atoms: &atoms,
        types: &types,
        code_addr: raw.Addr(raw.OfMut(mut *host_env.code)),
        code_tbl: &code_mirror,
        shape_tbl: &shape_tbl,
        ts_base: ts_base,
        hooks: hooks,
        tramp_fn: tramp_fn,
        fn_indices: fn_indices,
        shape_ids: shape_ids,
        barrier: &barrier,
        ok_count: &ok_count,
        secret: secret,
    )
    scope sc := sys.io.Scope() {
        for k in 0..8 {
            ded := stdrt.Dedicated(sys.io)
            sc.go L615S12Worker(ded, sys.heap, &shared_cfg, k)
        }
    }
    // Relaxed: scope join synchronizes worker writes before this load.
    Assert(ok_count.Load(atomic.Relaxed) == 8)
    empty_u32: [0]u32 = []
    Assert(LiveTierCollectCodeGc(mut host_env, empty_u32[..]) == 8)
    for k in 0..8 {
        Assert(host_env.code.GetFunction(fn_indices[k]).Must().Kind() == trusted.CodeKindRay)
        Assert(LiveTierLedgerWord(&host_env, fn_indices[k], 0) == 0)
    }
}

linear view struct L615J38Registry {
    mu: atomic.Spin[u32]
    realm_addrs: HeapList[uint]
    alloc: &Alloc
    max_block: u32
    hook_calls: u32
    failed: bool
}

L615J38Registry.Release(self) {
    L615J38Registry(mu: _, realm_addrs, alloc, max_block: _, hook_calls: _, failed: _) := self
    var lst := realm_addrs
    lst.Free(alloc)
}

L615J38OnBlock(ctx: uint, block: u32): bool {
    if ctx == 0 {
        return false
    }
    unsafe "invariant: ctx names the stack-pinned L615J38Registry live across the CodeTable test scope; established by: J38 test" {
        reg := mut *raw.FromAddr[L615J38Registry](ctx)
        var g := reg.mu.Lock()
        end_idx := (block +% 1) *% trusted.CodeIndexBlockSize -% 1
        for addr in reg.realm_addrs.Items() {
            rlm := mut *raw.FromAddr[realm.Realm](addr)
            rlm.EnsureCodeDepCommitted(end_idx) else {
                reg.failed = true
                g.Unlock()
                return false
            }
        }
        if block > reg.max_block {
            reg.max_block = block
        }
        reg.hook_calls +%= 1
        g.Unlock()
        return true
    }
}

L615J38CreatorWorker(
    io: Io,
    heap: &Heap,
    ss: &shape.ShapeSpace,
    reg_addr: uint,
    secret: hash.Secret,
    barrier: &sync.Barrier,
    done: &atomic.Atomic[u32],
    worker_id: u32,
) {
    var a := Arena.New(heap) else { return }
    defer a.Free()
    _ = barrier.Wait(io) else { return }
    var ok := true
    for iter in 0..6 {
        rid := worker_id *% 100 +% Trunc[u32](iter) +% 1
        var r := realm.Realm.New(&a, ss, none, rid, 0, worker_id, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), secret) else {
            ok = false
            break
        }
        r_addr := raw.Addr(raw.OfMut(mut r))
        var max_blk_seen: u32 = 0
        unsafe "invariant: reg_addr names the stack-pinned L615J38Registry; established by: J38 test" {
            reg := mut *raw.FromAddr[L615J38Registry](reg_addr)
            var g := reg.mu.Lock()
            end_init := (reg.max_block +% 1) *% trusted.CodeIndexBlockSize -% 1
            r.EnsureCodeDepCommitted(end_init) else { ok = false }
            reg.realm_addrs.Push(reg.alloc, r_addr) else { ok = false }
            g.Unlock()

            var g2 := reg.mu.Lock()
            max_blk_seen = reg.max_block
            total := (max_blk_seen +% 1) *% trusted.CodeIndexBlockSize
            for idx in 0..total {
                if dep := r.ReadCommittedCodeDep(idx) {
                    if dep != protector.DepUnvalidated {
                        ok = false
                        break
                    }
                } else {
                    ok = false
                    break
                }
            }
            for i in 0..reg.realm_addrs.Len() {
                if reg.realm_addrs[i] == r_addr {
                    _ = reg.realm_addrs.Remove(i)
                    break
                }
            }
            g2.Unlock()
        }
        r.Release()
        if !ok {
            break
        }
    }
    if ok {
        // Relaxed: scope join synchronizes this counter.
        _ = done.FetchAdd(1, atomic.Relaxed)
    }
}

test "L6-15 J38 multi-agent: concurrent realm creation across index block boundary reads UNVALIDATED for every byte" (sys: &System) {
    a := sys.arena
    secret := hash.Secret.New(13, 19)
    var tbl := vm.ReservationTable.New(a)
    defer tbl.Close()
    var ts := try trusted.TrustedSpace.New(a, mut tbl, 1, 8_388_608)
    defer { _ = ts.Teardown(mut tbl) }
    var pool := trusted.TrustedPool.New(mut ts, &tbl)
    defer pool.Close()
    var store := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    var ss := shape.ShapeSpace.New(&pool, &store, 4096, 64, cx.NoChecksHooks) else err {
        _ = store.Release()
        fail err
    }
    defer {
        kept := ss.Release()
        Assert(store.Release().Excluding(kept).leaked_blocks == 0)
    }

    var ct := try trusted.CodeTable.New(2048, trusted.CodeIndexBlockSize)
    defer ct.Release()
    var reg := L615J38Registry(
        mu: atomic.Spin[u32].New(0),
        realm_addrs: HeapList[uint].New(a.Alloc()),
        alloc: a.Alloc(),
        max_block: 0,
        hook_calls: 0,
        failed: false,
    )
    reg_addr := raw.Addr(raw.OfMut(mut reg))
    ct.SetBlockHook(some(L615J38OnBlock), reg_addr)

    // Long-lived baseline realm created before any block growth beyond block 0.
    var base_realm := realm.Realm.New(a, &ss, none, 999, 0, 99, realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto), secret) else err {
        ct.SetBlockHook(none, 0)
        reg.Release()
        fail err
    }
    defer base_realm.Release()
    base_realm.EnsureCodeDepCommitted(trusted.CodeIndexBlockSize - 1) else err {
        ct.SetBlockHook(none, 0)
        reg.Release()
        fail err
    }
    unsafe "invariant: reg_addr names stack-pinned L615J38Registry; established by: L6-15 J38 test fixture" {
        var g := reg.mu.Lock()
        reg.realm_addrs.Push(reg.alloc, raw.Addr(raw.OfMut(mut base_realm))).Must()
        g.Unlock()
    }

    var barrier := sync.Barrier.New(5)
    done := atomic.Atomic[u32].New(0)
    scope sc := sys.io.Scope() {
        for w in 0..4 {
            ded := stdrt.Dedicated(sys.io)
            sc.go L615J38CreatorWorker(ded, sys.heap, &ss, reg_addr, secret, &barrier, &done, Trunc[u32](w + 1))
        }
        _ = barrier.Wait(sys.io) else { Assert(false) }
        // Publisher reserves/allocates 4 full index blocks (1024 entries across boundaries 256, 512, 768, 1024).
        for _ in 0..1024 {
            _ = ct.AllocCodeObject(trusted.CodeKindHeliosFn, 0x1000) else err {
                ct.SetBlockHook(none, 0)
                reg.Release()
                fail err
            }
        }
    }
    ct.SetBlockHook(none, 0)
    // Relaxed: scope join synchronizes this load.
    Assert(done.Load(atomic.Relaxed) == 4 && !reg.failed && reg.hook_calls >= 3)
    reg.Release()
    total_committed := ct.CommittedBlocks() * trusted.CodeIndexBlockSize
    for idx in 0..total_committed {
        Assert(base_realm.ReadCommittedCodeDep(idx).Must() == protector.DepUnvalidated)
    }
}
