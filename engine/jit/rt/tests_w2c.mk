// Focused unit tests for Lane runtime, Helios lowering, and x86-64 emitter improvements:
// - `LowEmitGetGlobal` skipping constant-fold and VC7 dep when the same function mutates a non-configurable global
// - `LowEmitStrictEq` fast tagged equality for `Object`/`Symbol`/`Bool`/`Null`/`Undefined` & `FbAny`
// - `LiveRxStackTinyCap == 16` + non-RMW `BumpRxJitRuns` telemetry counter
// - Optimized `PipeEmitStringConcatFast` compilation

import glint
import helios
import helios_ir
import helios_x64
import layout
import oct_base.hash
import oct_exec.ic
import oct_exec.runtime
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.barrier
import oct_heap.cage
import oct_heap.cx
import oct_heap.halo
import oct_heap.stack
import oct_heap.trusted
import oct_heap.word
import oct_object.protector
import oct_object.realm
import oct_object.shape
import oct_object.string
import oct_platform.cpu
import oct_platform.vm
import std.atomic

plain view struct W2cGlobalLow {
    a: &Arena
    src: W2cGlobalSrc
}

impl helios.BuildLowering for W2cGlobalLow {
    Lower[V: helios.ValidityCells](mut self, b: mut helios.Builder, g: mut helios_ir.Graph, cells: &V, ins: &lumen.DecodedInstr): layout.CompileError!helios_ir.NodeId {
        var low := helios.LowSpectrum[W2cGlobalSrc].New(self.a, self.src)
        return try low.Lower(b, g, cells, ins)
    }
}

plain view struct W2cStubLow {
    a: &Arena
}

impl helios.BuildLowering for W2cStubLow {
    Lower[V: helios.ValidityCells](mut self, b: mut helios.Builder, g: mut helios_ir.Graph, cells: &V, ins: &lumen.DecodedInstr): layout.CompileError!helios_ir.NodeId {
        var low := helios.LowSpectrum[helios.LowStubSource].New(self.a, helios.LowStubSource(unused: 0))
        return try low.Lower(b, g, cells, ins)
    }
}

struct W2cGlobalSrc {
    stub: helios.LowStubSource
    mutated_atom: u32
    const_atom: u32
    mutated_cell: u32
    const_cell: u32
}

impl helios.LowSource for W2cGlobalSrc {
    Rows(&self, op: ops.Op): ?helios.LowRows {
        return self.stub.Rows(op)
    }

    Record(&self, kind: u8, index: u32): ic.StubRecord {
        return self.stub.Record(kind, index)
    }

    Exotic(&self, shape: u32): bool {
        _ = shape
        return true
    }

    NativeBase(&self): u32 {
        return helios.LowNoOrdinal
    }

    HostFast(&self, target: u32): ?helios.LowHostFast {
        _ = target
        return none
    }

    HostEntry(&self, entry: u32): ?helios.LowHostFast {
        _ = entry
        return none
    }

    RayPropSite(&self, fn_index: u32, pc: u32, key_atom: u32): ?ic.PropIcSite {
        _ = fn_index
        _ = pc
        _ = key_atom
        return none
    }

    RayKeyedSite(&self, fn_index: u32, pc: u32): ?ic.KeyedIcSite {
        _ = fn_index
        _ = pc
        return none
    }

    PackedPushSite(&self): ?ic.PackedPush {
        return none
    }

    GlobalInfo(&self, fn_index: u32, pc: u32, key_atom: u32): ?helios.LowGlobalInfo {
        _ = fn_index
        _ = pc
        if key_atom == self.mutated_atom {
            return some(helios.LowGlobalInfo(
                slot: 3,
                state: protector.GlobalCellState.Constant,
                value_kind: protector.GlobalValueKind.Int32,
                shape_id: 0,
                validity_cell: self.mutated_cell,
                const_val: word.BoxInt32(0),
                writable: true,
                non_configurable: true,
                is_scope: false,
            ))
        }
        if key_atom == self.const_atom {
            return some(helios.LowGlobalInfo(
                slot: 4,
                state: protector.GlobalCellState.Constant,
                value_kind: protector.GlobalValueKind.Int32,
                shape_id: 0,
                validity_cell: self.const_cell,
                const_val: word.BoxInt32(42),
                writable: true,
                non_configurable: true,
                is_scope: false,
            ))
        }
        return none
    }

    ShapeKind(&self, shape_id: u32): helios.LowShapeKind {
        _ = shape_id
        return helios.LowShapeKind.Unknown
    }

    ObjectBoilerplateShape(&self, blueprint_shape: u32): ?u32 {
        _ = blueprint_shape
        return none
    }

    ViewLength(&self, key_atom: u32, entry: &ic.PropIcEntry): ?helios.LowViewLength {
        _ = key_atom
        _ = entry
        return none
    }

    BrandAccessor(&self, fn_index: u32, pc: u32): ?helios.LowBrandAccessor {
        _ = fn_index
        _ = pc
        return none
    }

    JsFastTarget(&self, target: u32): ?helios.LowJsFast {
        _ = target
        return none
    }

    AtomicsFeedback(&self, fn_index: u32, pc: u32): ?helios.LowAtomicsInfo {
        _ = fn_index
        _ = pc
        return none
    }

    PublicAtom(&self, atom_id: u32): ?u32 {
        _ = atom_id
        return none
    }

    DataBufferFeedback(&self, fn_index: u32, pc: u32): ?helios.LowDataBufferInfo {
        _ = fn_index
        _ = pc
        return none
    }

    IsSharedArrayBufferShape(&self, shape_id: u32): bool {
        _ = shape_id
        return false
    }

    IsArrayBufferShape(&self, shape_id: u32): bool {
        _ = shape_id
        return false
    }

    ClosureDesc(&self, child_fn_index: u32): ?helios.LowClosureDesc from self {
        _ = child_fn_index
        return none
    }

    AddInlineProtoCell(&self, shape_id: u32, key_atom: u32): u32 {
        _ = shape_id
        _ = key_atom
        return helios.BuildNoCell
    }

    WasmInlineSite(&self, fn_index: u32, pc: u32): ?helios.LowWasmInlineBody {
        _ = fn_index
        _ = pc
        return none
    }
}

struct W2cAllValidCells {
    unused: u8
}

impl helios.ValidityCells for W2cAllValidCells {
    Holds(&self, assumption: helios.Assumption): bool {
        _ = assumption
        return true
    }
}

struct W2cNoCallees {
    unused: u8
}

impl helios.InlineCallees for W2cNoCallees {
    Callee(&self, fn_index: u32): ?helios.InlineCallee from self {
        _ = fn_index
        return none
    }
}

W2cProfile(types: u32): helios.SiteProfile {
    return helios.SiteProfile(
        types: types,
        ntargets: 0,
        targets: [0; 4],
        ic_head: helios.BuildNoStub,
        ledger: 0,
    )
}

test "W2C: LowEmitGetGlobal skips constant-folding and VC7 dep for self-mutated non-configurable global" (sys: &System) {
    a := sys.arena
    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 0)
    cb.SetRegisters(0, 3)
    k_mut := try cb.consts.AddAtom(101, "n")
    k_cst := try cb.consts.AddAtom(102, "c")
    sl0 := try cb.AllocSlot(sem.SlotKind.Prop)
    sl1 := try cb.AllocSlot(sem.SlotKind.Prop)
    sl2 := try cb.AllocSlot(sem.SlotKind.Prop)
    // r0 = GetGlobal(mutated); r1 = GetGlobal(const); SetGlobal(mutated, r1); return r0
    _ = try cb.Emit(ops.Op.GetGlobal, &[lumen.OpReg(0), lumen.OpConst(k_mut), lumen.OpSlot(sl0)])
    _ = try cb.Emit(ops.Op.GetGlobal, &[lumen.OpReg(1), lumen.OpConst(k_cst), lumen.OpSlot(sl1)])
    _ = try cb.Emit(ops.Op.SetGlobal, &[lumen.OpConst(k_mut), lumen.OpReg(1), lumen.OpSlot(sl2)])
    _ = try cb.Emit(ops.Op.Return, &[lumen.OpReg(0)])
    rec := try cb.Build()

    var profs: [3]helios.SiteProfile = [W2cProfile(sem.FbAny), W2cProfile(sem.FbAny), W2cProfile(sem.FbAny)]
    input := helios.CompileInput(rec: &rec, profiles: &profs)
    src := W2cGlobalSrc(stub: helios.LowStubSource(unused: 0), mutated_atom: 101, const_atom: 102, mutated_cell: 77, const_cell: 88)
    cells := W2cAllValidCells(unused: 0)
    callees := W2cNoCallees(unused: 0)
    var g := helios_ir.Graph.New(a)
    pipe := try helios.HeliosO1BuildRun(
        a,
        mut g,
        &input,
        W2cGlobalLow(a: a, src: src),
        &callees,
        cells,
        helios_ir.Abi.Win64,
        helios.PipelineLimits.O1(),
        1,
        0,
        helios.DefaultStepBudget,
    )
    // Mutated global lowered to `LoadGlobal(3)` (not constant-folded) and `mutated_cell (77)` was NOT attached as a dep,
    // while unmutated constant global DID attach `const_cell (88)`!
    var has_load_global_3 := false
    for ni in 0..g.NodeCount() {
        nid := Trunc[helios_ir.NodeId](ni)
        if !g.IsDead(nid) && g.Op(nid) == helios_ir.Op.LoadGlobal && g.NodeAt(nid).imm == 3 {
            has_load_global_3 = true
        }
    }
    Assert(has_load_global_3)
    var saw_77 := false
    var saw_88 := false
    for d in pipe.Deps() {
        if !d.cluster && d.cell == 77 {
            saw_77 = true
        }
        if !d.cluster && d.cell == 88 {
            saw_88 = true
        }
    }
    Assert(!saw_77 && saw_88)
}

test "W2C: LowEmitStrictEq emits inline tagged equality for FbAny and compiles cleanly to x86-64" (sys: &System) {
    a := sys.arena
    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 2)
    cb.SetRegisters(0, 4)
    sl := try cb.AllocSlot(sem.SlotKind.Compare)
    _ = try cb.Emit(ops.Op.StrictEq, &[lumen.OpReg(3), lumen.OpReg(1), lumen.OpReg(2), lumen.OpSlot(sl)])
    _ = try cb.Emit(ops.Op.Return, &[lumen.OpReg(3)])
    rec := try cb.Build()

    var prof_any: [1]helios.SiteProfile = [W2cProfile(sem.FbAny)]
    input_any := helios.CompileInput(rec: &rec, profiles: &prof_any)
    src := helios.LowStubSource(unused: 0)
    cells := W2cAllValidCells(unused: 0)
    callees := W2cNoCallees(unused: 0)
    var g := helios_ir.Graph.New(a)
    _ = try helios.HeliosO1BuildRun(
        a,
        mut g,
        &input_any,
        W2cStubLow(a: a),
        &callees,
        cells,
        helios_ir.Abi.Win64,
        helios.PipelineLimits.O1(),
        2,
        0,
        helios.DefaultStepBudget,
    )
    var tagged_eqs := 0
    var tag_tests := 0
    var generic_calls := 0
    for ni in 0..g.NodeCount() {
        nid := Trunc[helios_ir.NodeId](ni)
        if g.IsDead(nid) {
            continue
        }
        if g.Op(nid) == helios_ir.Op.TaggedEq {
            tagged_eqs += 1
        } else if g.Op(nid) == helios_ir.Op.TagTest {
            tag_tests += 1
        } else if g.Op(nid) == helios_ir.Op.CallGeneric {
            generic_calls += 1
        }
    }
    Assert(tagged_eqs >= 2 && tag_tests >= 6 && generic_calls == 1)

    opts := helios_x64.CompilePipelineOptions.Default(helios.PipelineMode.O1, helios_ir.Abi.Win64, 7)
    code := try helios_x64.CompileBytecodePipeline(a, &input_any, src, cells, 0, opts)
    Assert(code.code_len > 0)
}

test "W2C: optimized PipeEmitStringConcatFast compiles cleanly through Helios x86-64 pipeline" (sys: &System) {
    a := sys.arena
    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 2)
    cb.SetRegisters(0, 4)
    sl := try cb.AllocSlot(sem.SlotKind.Arith)
    _ = try cb.Emit(ops.Op.Add, &[lumen.OpReg(3), lumen.OpReg(1), lumen.OpReg(2), lumen.OpSlot(sl)])
    _ = try cb.Emit(ops.Op.Return, &[lumen.OpReg(3)])
    rec := try cb.Build()
    var prof_str: [1]helios.SiteProfile = [W2cProfile(sem.FbString)]
    input := helios.CompileInput(rec: &rec, profiles: &prof_str)
    src := helios.LowStubSource(unused: 0)
    cells := W2cAllValidCells(unused: 0)
    opts := helios_x64.CompilePipelineOptions.Default(helios.PipelineMode.O1, helios_ir.Abi.Win64, 9)
    code := try helios_x64.CompileBytecodePipeline(a, &input, src, cells, 0, opts)
    Assert(code.code_len > 0)
}

test "W2C: LiveRxStackTinyCap == 16 handles URL regex without overflow and BumpRxJitRuns counts accurately" (sys: &System) {
    Assert(LiveRxStackTinyCap == 16)
    if !IsJsJitSupported() {
        return
    }
    a := sys.arena
    var tbl := trusted.CodeTable.New(64, 16).Must()
    defer tbl.Release()
    var blk := trusted.AgentBlock.NewUnpublished().Must()
    defer {
        _ = blk.Free()
    }
    var ag := blk.Split()
    pk := ag.AgentPoke()
    cfg := LiveTierConfig(
        features: cpu.FeatureSet.Baseline,
        cluster_id: 1,
        blinding_seed: 0x2468_1357,
        step_budget: 0,
        spectre_index_mask: false,
    )
    var reservations := vm.ReservationTable.New(a)
    defer reservations.Close()
    var space := trusted.TrustedSpace.New(a, mut reservations, 41, 2 * 1024 * 1024).Must()
    defer {
        _ = space.Teardown(mut reservations)
    }
    var pool := trusted.TrustedPool.New(mut space, &reservations)
    defer pool.Close()
    var alloc := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer {
        _ = alloc.Release()
    }
    var shapes := shape.ShapeSpace.New(&pool, &alloc, 4096, 32, cx.NoChecksHooks).Must()
    defer {
        _ = shapes.Release()
    }
    secret := hash.Secret.New(13, 19)
    proto := realm.EncodeIntrinsicProto(realm.IntrinsicId.ObjectProto)
    var live := realm.Realm.New(a, &shapes, none, 7, 0, 1, proto, secret).Must()
    defer live.Release()

    var rt := LiveTierRuntime.New(a, a.Alloc(), pk, cfg)
    defer rt.Close(mut tbl, mut live)
    hooks := rt.Hooks()

    pat := "(?:https?|ftp):\\/\\/([a-z0-9.-]+)(?::(\\d+))?(\\/[^\\s]*)?"
    subj := "visit https://example.com:8080/a/b/c today"
    var caps: [9]u32 = [0; 9]
    flags := ExecFlagSubjectAscii | ExecFlagReturnCodeHint
    st0 := hooks.ExecRegex(mut tbl, pat.AsBytes(), flags, subj.AsBytes(), 0, false, 0, false, 0, mut caps)
    Assert(st0 == 0 && caps[0] == 6 && caps[1] == 36 && caps[8] != 0)

    hint := caps[8]
    code_idx := hint >> 4
    nregs := hint & 0xF
    hint_flags := ExecFlagSubjectAscii | ExecFlagHasCodeHint | (nregs << 11) | (code_idx << 15)
    for _ in 0..4 {
        st1 := hooks.ExecRegex(mut tbl, "".AsBytes(), hint_flags, subj.AsBytes(), 0, false, 0, false, 0, mut caps[0..8])
        Assert(st1 == 0 && caps[0] == 6 && caps[1] == 36)
    }
    miss_st := hooks.ExecRegex(mut tbl, "".AsBytes(), hint_flags, "no url here".AsBytes(), 0, false, 0, false, 0, mut caps[0..8])
    Assert(miss_st == 1)
    stats := rt.Stats()
    Assert(stats.rx_jit_runs == 6)
}

W2cFindLoopHeaderPc(code_bytes: []u8): u32 {
    var pc: u32 = 0
    for Cast[int](pc) < code_bytes.Len() {
        ins := lumen.DecodeInstruction(code_bytes, pc) else { break }
        if ins.op == ops.Op.Loop && ins.operand_count >= 1 {
            tgt := Cast[i64](pc) + ins.operands[0].val
            if tgt >= 0 && tgt < Cast[i64](code_bytes.Len()) {
                return Trunc[u32](tgt)
            }
        }
        pc = pc +% ins.len
    }
    return 0
}

W2cEnterOsrFrame(
    env: mut runtime.Env,
    fn_index: u32,
    arity: u16,
    regs: u16,
    target: word.Value,
    arg0: word.Value,
    loop_pc: u32,
    osr_addr: uint,
): word.Value {
    hooks := env.tier else { return runtime.InternalIn(env) }
    marker := env.s.agent_cx.vm_sp
    caller_fp := env.s.agent_cx.lumen_fp
    caller_pc := env.s.agent_cx.lumen_pc
    caller_realm := env.s.agent_cx.realm
    bytes := stack.LumenFrameBytes(arity, regs, 1)
    env.vs.WriteNativeMarker(marker, caller_fp, 0)
    env.s.agent_cx.lumen_fp = marker
    fp := marker +% L615RjeMarkerBytes
    env.vs.WriteFrameHeader(fp, stack.LumenFrameHeader(
        caller_vm_sp: marker,
        code_cell: stack.EncodeLumenCodeCell(fn_index, false),
        return_state: u64(caller_pc),
        argc: 1,
        caller_realm: u64(caller_realm),
    ))
    env.vs.WriteFrameCell(fp, stack.CellCallee, target)
    env.vs.WriteFrameCell(fp, stack.CellNewTarget, word.Undefined)
    env.vs.WriteFrameCell(fp, stack.CellThis, word.Undefined)
    env.vs.WriteFrameCell(fp, stack.CellArgsBase, arg0)
    // Initialize all local registers to `0` so OSR loop entry sees valid Int32 `s = 0, i = 0`.
    var ri: u16 = 0
    for ri < regs {
        env.vs.WriteReg(fp, u32(arity) +% u32(ri), word.BoxInt32(0))
        ri = ri +% 1
    }
    env.s.agent_cx.vm_sp = fp +% bytes
    env.s.agent_cx.lumen_fp = fp
    env.s.agent_cx.lumen_pc = loop_pc
    res := hooks.Enter(env, osr_addr, fp)
    env.s.agent_cx.vm_sp = marker
    env.s.agent_cx.lumen_fp = caller_fp
    env.s.agent_cx.lumen_pc = caller_pc
    env.s.agent_cx.realm = caller_realm
    return res
}

test "W2C B1: RetireDepInvalidOsrLocked restores CodeKindFnGlint before Glint OSR so LiveTierEnter succeeds without InternalError" (sys: &System) {
    if !IsJsJitSupported() || !vm.QuerySupported() {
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
    fn_img := glint.DrvVerifiedFunction(a, "'use strict'; function sumLoop(n) { var s = 0; for (var i = 0; i < n; i++) { s = s + 1; } return s; }").Must()
    loop_pc := W2cFindLoopHeaderPc(fn_img.code.Items())
    Assert(loop_pc > 0)
    fn_idx := lumen.MakeFunction(mut table, &store, a, &fn_img).Must()
    Assert(FirstGlintTestVerify(a, &table, &cap, fn_idx))
    fn_entry := table.GetFunction(fn_idx).Must()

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
    natives := try runtime.RegisterNatives(mut table, &fns)
    var out := List[u8].New(a)
    var embed_buf := List[u8].New(a)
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
        tier: some(hooks), first_glint_budget: none, natives: natives, out: mut out, embed_buf: mut embed_buf, script: none,
        scratch: &env_scratch, jobs: mut jobs, trusted_rem: mut rem, types: &types, after_collect: none, proxy: none,
        clock: none, symbol_reg: none, hash_gen: none, pinned_syms: none,
        random_state: runtime.RandomState.Default(), global_object: word.Undefined, root_scope: none,
        interrupt_hooks: trusted.NoInterruptHooks, host_event_loop: none, module_hooks: none,
    )
    defer { live_rt.Close(mut *env.code, mut *env.realm) }
    fn_closure := try L615MakeClosure(a, mut *env.s, &ss, &env.names, env.realm.Subspace(), fn_idx)

    // 1. Install Glint (function entry + OSR; stays live & unretired).
    st := live_rt.StateMut().Must()
    glint_code := try st.TierUpAndInstallGlint(mut env, fn_idx)
    // Match the state installed by LiveTierOnHot on a hot function.
    hi := st.FindOrAddHot(fn_idx).Must()
    st.hot_fns[hi].compiled = true
    Assert(env.code.GetFunction(fn_idx).Must().Kind() == trusted.CodeKindFnGlint)
    glint_osr := hooks.OsrEntry(&*env.s.agent_cx, fn_idx, loop_pc)
    Assert(glint_osr != 0)

    // 2. Case B1-A: Live unretired Glint exists alongside Helios OSR while `CodeTable[fn_idx]` is Helios O2:
    // `RetireDepInvalidOsrLocked` MUST restore `CodeKindFnGlint` BEFORE publishing Glint OSR so
    // `LiveTierOsrEntry -> LiveTierEnter` enters Glint OSR cleanly without `InternalError`.
    hosr_addr := try st.TierUpAndInstallHeliosOsr(mut env, fn_idx, loop_pc, helios.PipelineMode.O2)
    Assert(hosr_addr != 0)
    hosr_ent := st.LookupOsrEntryAtLockFree(fn_idx, loop_pc)
    Assert(hosr_ent.code_index != 0 && hosr_ent.code_index != glint_code && hosr_ent.osr_addr == hosr_addr)
    Assert(env.code.UpdateFunctionTier(fn_idx, trusted.CodeKindFnHeliosO2, hosr_addr +% 16, hosr_ent.code_index))
    Assert(env.code.GetFunction(fn_idx).Must().Kind() == trusted.CodeKindFnHeliosO2)

    dep_cell := env.realm.EnsureProtoChainCell().Must()
    Assert(try env.realm.ValidateCode(hosr_ent.code_index, &[dep_cell]))
    Assert(env.realm.InvalidateAssumption(dep_cell, 1))
    Assert(env.realm.ReadCodeDep(hosr_ent.code_index) == protector.DepInvalid)

    res1 := W2cEnterOsrFrame(mut env, fn_idx, fn_entry.Arity(), fn_entry.Regs(), fn_closure, word.BoxInt32(3), loop_pc, Trunc[uint](hosr_addr))
    Assert(!word.IsSentinel(res1) && env.s.agent_cx.pending == word.Undefined)

    cur_fn := env.code.GetFunction(fn_idx).Must()
    Assert(cur_fn.Kind() == trusted.CodeKindFnGlint && cur_fn.CodeIndex() == glint_code)
    Assert(st.hot_fns[hi].compiled)
    restored_osr := hooks.OsrEntry(&*env.s.agent_cx, fn_idx, loop_pc)
    Assert(restored_osr == glint_osr)

    res2 := W2cEnterOsrFrame(mut env, fn_idx, fn_entry.Arity(), fn_entry.Regs(), fn_closure, word.BoxInt32(4), loop_pc, restored_osr)
    Assert(!word.IsSentinel(res2) && env.s.agent_cx.pending == word.Undefined)

    // 3. Case B1-B: Full `Glint -> Helios OSR + TryInstallHeliosEntryFromOsr` (which retires `glint_fns[0]`) ->
    // `DepInvalid` on both Helios entries clears OSR (never publishes retired Glint!), demotes `CodeTable[fn_idx]`
    // to `CodeKindRay`, and returns `word.Fallback` cleanly with zero `InternalError`.
    hosr2_addr := try st.TierUpAndInstallHeliosOsr(mut env, fn_idx, loop_pc, helios.PipelineMode.O2)
    Assert(hosr2_addr != 0)
    st.TryInstallHeliosEntryFromOsr(mut env, hi, fn_idx, helios.PipelineMode.O2)
    cur_h := env.code.GetFunction(fn_idx).Must()
    Assert(cur_h.Kind() == trusted.CodeKindFnHeliosO2)
    hosr2_ent := st.LookupOsrEntryAtLockFree(fn_idx, loop_pc)
    Assert(hosr2_ent.code_index != 0 && hosr2_ent.osr_addr == hosr2_addr)
    Assert(st.IsCodeRetiredLockFree(glint_code))

    dep_cell2 := env.realm.EnsureProtoChainCell().Must()
    Assert(try env.realm.ValidateCode(hosr2_ent.code_index, &[dep_cell2]))
    Assert(try env.realm.ValidateCode(cur_h.CodeIndex(), &[dep_cell2]))
    Assert(env.realm.InvalidateAssumption(dep_cell2, 2))
    Assert(env.realm.ReadCodeDep(hosr2_ent.code_index) == protector.DepInvalid)
    Assert(env.realm.ReadCodeDep(cur_h.CodeIndex()) == protector.DepInvalid)

    res3 := W2cEnterOsrFrame(mut env, fn_idx, fn_entry.Arity(), fn_entry.Regs(), fn_closure, word.BoxInt32(3), loop_pc, Trunc[uint](hosr2_addr))
    Assert(res3 == word.Fallback && env.s.agent_cx.pending == word.Undefined)
    Assert(env.code.GetFunction(fn_idx).Must().Kind() == trusted.CodeKindRay)
    Assert(hooks.OsrEntry(&*env.s.agent_cx, fn_idx, loop_pc) == 0)

    // A short loop may never reach another backedge poll. Exercise a
    // regular invocation with no loop PC and require a fresh live entry.
    _ = hooks.OnHot(mut env, fn_idx, LiveGlintThresholdDefault, LiveNoLoopPc)
    current := env.code.GetFunction(fn_idx).Must()
    Assert(current.Kind() == trusted.CodeKindFnGlint && current.CodeIndex() != glint_code)
    Assert(st.hot_fns[hi].compiled && !st.IsCodeRetiredLockFree(current.CodeIndex()))
}

test "W2C B2: DepInvalid OSR returns word.Fallback with no Glint and never clobbers newer valid Helios OSR" (sys: &System) {
    if !IsJsJitSupported() || !vm.QuerySupported() {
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
    fn_img := glint.DrvVerifiedFunction(a, "'use strict'; function sumLoop2(n) { var s = 0; for (var i = 0; i < n; i++) { s = s + 1; } return s; }").Must()
    loop_pc := W2cFindLoopHeaderPc(fn_img.code.Items())
    Assert(loop_pc > 0)
    fn_idx := lumen.MakeFunction(mut table, &store, a, &fn_img).Must()
    Assert(FirstGlintTestVerify(a, &table, &cap, fn_idx))
    fn_entry := table.GetFunction(fn_idx).Must()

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
    natives := try runtime.RegisterNatives(mut table, &fns)
    var out := List[u8].New(a)
    var embed_buf := List[u8].New(a)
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
        tier: some(hooks), first_glint_budget: none, natives: natives, out: mut out, embed_buf: mut embed_buf, script: none,
        scratch: &env_scratch, jobs: mut jobs, trusted_rem: mut rem, types: &types, after_collect: none, proxy: none,
        clock: none, symbol_reg: none, hash_gen: none, pinned_syms: none,
        random_state: runtime.RandomState.Default(), global_object: word.Undefined, root_scope: none,
        interrupt_hooks: trusted.NoInterruptHooks, host_event_loop: none, module_hooks: none,
    )
    defer { live_rt.Close(mut *env.code, mut *env.realm) }
    fn_closure := try L615MakeClosure(a, mut *env.s, &ss, &env.names, env.realm.Subspace(), fn_idx)

    // Install Helios O2 OSR WITHOUT Glint -> no live Glint fallback exists!
    st := live_rt.StateMut().Must()
    hosr1_addr := try st.TierUpAndInstallHeliosOsr(mut env, fn_idx, loop_pc, helios.PipelineMode.O2)
    Assert(hosr1_addr != 0)
    hosr1 := st.LookupOsrEntryAtLockFree(fn_idx, loop_pc)
    Assert(hosr1.code_index != 0 && hosr1.osr_addr == hosr1_addr)

    // Mark hosr1 DepInvalid.
    dep_cell := env.realm.EnsureProtoChainCell().Must()
    Assert(try env.realm.ValidateCode(hosr1.code_index, &[dep_cell]))
    Assert(env.realm.InvalidateAssumption(dep_cell, 1))
    Assert(env.realm.ReadCodeDep(hosr1.code_index) == protector.DepInvalid)

    // B2 part A: LiveTierEnter MUST return `word.Fallback` directly without calling `CallWin64Route` on retired Helios code!
    // Temporarily clearing `entry_route_full` proves `CallWin64Route` is never reached (`word.Fallback`, not `word.Exc`).
    // acquire; pairs with the release in InstallBaseStubs and LiveTierRuntime.Close
    saved_route := st.entry_route_full.Load(atomic.Acquire)
    // release; pairs with the acquire in LiveTierEnter
    st.entry_route_full.Store(0, atomic.Release)
    res := W2cEnterOsrFrame(mut env, fn_idx, fn_entry.Arity(), fn_entry.Regs(), fn_closure, word.BoxInt32(3), loop_pc, Trunc[uint](hosr1_addr))
    // release; pairs with the acquire in LiveTierEnter
    st.entry_route_full.Store(saved_route, atomic.Release)
    Assert(res == word.Fallback)
    Assert(st.IsCodeRetiredLockFree(hosr1.code_index))
    Assert(hooks.OsrEntry(&*env.s.agent_cx, fn_idx, loop_pc) == 0)

    // B2 part B: install a newer valid Helios OSR entry (`hosr2`) and prove stale retirement never clobbers it!
    hosr2_addr := try st.TierUpAndInstallHeliosOsr(mut env, fn_idx, loop_pc, helios.PipelineMode.O2)
    Assert(hosr2_addr != 0)
    hosr2 := st.LookupOsrEntryAtLockFree(fn_idx, loop_pc)
    Assert(hosr2.code_index != 0 && hosr2.code_index != hosr1.code_index && hosr2.osr_addr == hosr2_addr)
    Assert(env.realm.ReadCodeDep(hosr2.code_index) != protector.DepInvalid)

    // Case B.1: racing caller passes already-retired `hosr1.code_index` -> no-op, returns 0, `hosr2` intact.
    Assert(RetireDepInvalidOsrLocked(mut env, st, fn_idx, hosr1.code_index) == 0)
    Assert(!st.IsCodeRetiredLockFree(hosr2.code_index))
    Assert(hooks.OsrEntry(&*env.s.agent_cx, fn_idx, loop_pc) == Trunc[uint](hosr2_addr))

    // Case B.2: caller passes a distinct unretired stale code index while OSR slot already points to valid `hosr2` ->
    // returns 0, retires only the stale index, and leaves `hosr2` unretired and published in the OSR slot.
    stale_other := hosr2.code_index +% 1
    Assert(RetireDepInvalidOsrLocked(mut env, st, fn_idx, stale_other) == 0)
    Assert(st.IsCodeRetiredLockFree(stale_other))
    Assert(!st.IsCodeRetiredLockFree(hosr2.code_index))
    Assert(hooks.OsrEntry(&*env.s.agent_cx, fn_idx, loop_pc) == Trunc[uint](hosr2_addr))
}
