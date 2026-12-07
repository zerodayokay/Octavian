// Lane unit tests (`engine/jit/helios`):
// 1. Loop-carried same-shape virtual object phi in PEA (zero allocations in loop, post-loop single escape)
// 2. Soundness guards: identity-observing `TaggedEq(phi, obj)`, mismatched shapes, aliased preheader candidate
// 3. Packed `total_words` bits 32..39 preservation on `AllocObject.imm` across PEA
// 4. `Op.LoadPropPoly` single-block polymorphic lowering + IR interpreter parity (hit & Shape exit)
// 5. `Op.LoadPropMega` two-tier megamorphic lowering (Tier A single-block `LoadPropMega`, Tier B `CallStub`)

import helios_ir
import oct_exec.ic
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.cx
import oct_heap.trusted
import oct_heap.word
import oct_object.shape
import oct_platform.vm

// Loop-carried same-shape virtual object phi (`alloc-object.js` post-peel pattern):
// preheader creates v0 = { x: 0, y: 0 }, loop header merges keep = Phi(v0, v1), tests `keep === null`,
// body creates v1 = { x: i, y: 1 }, exit checks tag/shape and loads `keep.x` -> ZERO allocations!
const W2bLoopVirtualPhi: str = """
    b0:
      v0 = ConstInt32:I32 #0x0
      v1 = ConstInt32:I32 #0x5
      v2 = ConstInt32:I32 #0x1
      v3 = AllocObject:X #0x64
      v4 = StoreField:- v3, v20 #0x10 %0x2 {0x1}
      v5 = StoreField:- v3, v20 #0x18 %0x2 {0x1}
      Jump -> b1
    b1 <- b0, b2:
      v6 = Phi:I32 v2, v14
      v7 = Phi:T v21, v22
      v8 = Int32Lt:B v6, v1
      Branch v8 -> b2, b3
    b2 <- b1:
      v9 = TaggedEq:B v7, v23
      v10 = Select:I32 v9, v0, v2
      v11 = AllocObject:X #0x64
      v12 = StoreField:- v11, v24 #0x10 %0x2 {0x1}
      v13 = StoreField:- v11, v25 #0x18 %0x2 {0x1}
      v14 = Int32Add:I32 v6, v2
      Jump -> b1
    b3 <- b1:
      v15 = CheckTag:- v7 #0x6 !Object @fs0
      v16 = UnboxIndex:X v7
      v17 = CheckShape:- v16 [0x64] !Shape @fs0
      v18 = LoadField:T v16 #0x10 {0x1}
      Return v18
    floating:
      v20 = BoxInt32:T v0
      v21 = BoxIndex:T v3 #0x6
      v22 = BoxIndex:T v11 #0x6
      v23 = ConstTagged:T #0xfffa000000000001
      v24 = BoxInt32:T v6
      v25 = BoxInt32:T v10
    fs0 = 0 0 - - [v20, v20, v20, v20, v7]
    """

test "W2B PEA: loop-carried same-shape virtual object phi eliminates all loop allocations and folds keep === null" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    g1 := try PeaTParse(a, W2bLoopVirtualPhi)
    var g2 := try PeaTParse(a, W2bLoopVirtualPhi)
    fake := PeaTFake(unused: 0)
    _ = try PeaRun(a, mut g2, &fake, 1000)
    Assert(PeaTCount(&g2, helios_ir.Op.AllocObject) == 0)
    Assert(PeaTCount(&g2, helios_ir.Op.StoreField) == 0)
    Assert(PeaTCount(&g2, helios_ir.Op.LoadField) == 0)
    Assert(PeaTCount(&g2, helios_ir.Op.CheckTag) == 0)
    Assert(PeaTCount(&g2, helios_ir.Op.CheckShape) == 0)
    Assert(try PeaTAgree(a, &g1, &g2))
}

// Loop-carried same-shape virtual object phi escaping ONCE after the loop (`Return keep`):
// zero allocations inside loop blocks (b0, b1, b2); exactly one allocation in exit block b3!
const W2bLoopVirtualPhiPostEscape: str = """
    b0:
      v0 = ConstInt32:I32 #0x0
      v1 = ConstInt32:I32 #0x4
      v2 = ConstInt32:I32 #0x1
      v3 = AllocObject:X #0x64
      v4 = StoreField:- v3, v20 #0x10 %0x2 {0x1}
      v5 = StoreField:- v3, v20 #0x18 %0x2 {0x1}
      Jump -> b1
    b1 <- b0, b2:
      v6 = Phi:I32 v2, v14
      v7 = Phi:T v21, v22
      v8 = Int32Lt:B v6, v1
      Branch v8 -> b2, b3
    b2 <- b1:
      v9 = TaggedEq:B v7, v23
      v10 = Select:I32 v9, v0, v2
      v11 = AllocObject:X #0x64
      v12 = StoreField:- v11, v24 #0x10 %0x2 {0x1}
      v13 = StoreField:- v11, v25 #0x18 %0x2 {0x1}
      v14 = Int32Add:I32 v6, v2
      Jump -> b1
    b3 <- b1:
      Return v7
    floating:
      v20 = BoxInt32:T v0
      v21 = BoxIndex:T v3 #0x6
      v22 = BoxIndex:T v11 #0x6
      v23 = ConstTagged:T #0xfffa000000000001
      v24 = BoxInt32:T v6
      v25 = BoxInt32:T v10
    """

test "W2B PEA: loop-carried virtual object phi escaping after loop materializes once outside the loop" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    g1 := try PeaTParse(a, W2bLoopVirtualPhiPostEscape)
    g2 := try PeaTPass(a, W2bLoopVirtualPhiPostEscape, 1000)
    Assert(PeaTCount(&g2, helios_ir.Op.AllocObject) == 1)
    for i in 0..g2.NodeCount() {
        n := Trunc[u32](i)
        if helios_ir.IsLiveNode(&g2, n) && g2.Op(n) == helios_ir.Op.AllocObject {
            Assert(g2.NodeAt(n).block == 3)
        }
    }
    Assert(try PeaTAgree(a, &g1, &g2))
}

// Soundness guard: identity-observing `TaggedEq(keep, param0)` inside loop MUST materialize conservatively.
const W2bLoopPhiIdentityCompare: str = """
    b0:
      v0 = Param:T #0x4
      v1 = ConstInt32:I32 #0x0
      v2 = ConstInt32:I32 #0x3
      v3 = ConstInt32:I32 #0x1
      v4 = AllocObject:X #0x64
      v5 = StoreField:- v4, v20 #0x10 %0x2 {0x1}
      v6 = StoreField:- v4, v20 #0x18 %0x2 {0x1}
      Jump -> b1
    b1 <- b0, b2:
      v7 = Phi:I32 v3, v14
      v8 = Phi:T v21, v22
      v9 = Int32Lt:B v7, v2
      Branch v9 -> b2, b3
    b2 <- b1:
      v10 = TaggedEq:B v8, v0
      v11 = AllocObject:X #0x64
      v12 = StoreField:- v11, v23 #0x10 %0x2 {0x1}
      v13 = StoreField:- v11, v24 #0x18 %0x2 {0x1}
      v14 = Int32Add:I32 v7, v3
      Jump -> b1
    b3 <- b1:
      v15 = UnboxIndex:X v8
      v16 = LoadField:T v15 #0x18 {0x1}
      Return v16
    floating:
      v20 = BoxInt32:T v1
      v21 = BoxIndex:T v4 #0x6
      v22 = BoxIndex:T v11 #0x6
      v23 = BoxInt32:T v7
      v24 = BoxBit:T v10
    """

test "W2B PEA soundness: TaggedEq against unknown object materializes loop-carried object phi conservatively" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    g1 := try PeaTParse(a, W2bLoopPhiIdentityCompare)
    g2 := try PeaTPass(a, W2bLoopPhiIdentityCompare, 1000)
    Assert(PeaTCount(&g2, helios_ir.Op.AllocObject) >= 1)
    Assert(try PeaTAgree(a, &g1, &g2))
}

// Soundness guard: mismatched shapes (`#0x64` vs `#0x66`) MUST materialize conservatively.
const W2bLoopPhiShapeMismatch: str = """
    b0:
      v0 = ConstInt32:I32 #0x0
      v1 = ConstInt32:I32 #0x3
      v2 = ConstInt32:I32 #0x1
      v3 = AllocObject:X #0x64
      v4 = StoreField:- v3, v20 #0x10 %0x2 {0x1}
      v5 = StoreField:- v3, v20 #0x18 %0x2 {0x1}
      Jump -> b1
    b1 <- b0, b2:
      v6 = Phi:I32 v2, v12
      v7 = Phi:T v21, v22
      v8 = Int32Lt:B v6, v1
      Branch v8 -> b2, b3
    b2 <- b1:
      v9 = AllocObject:X #0x66
      v10 = StoreField:- v9, v23 #0x10 %0x2 {0x1}
      v12 = Int32Add:I32 v6, v2
      Jump -> b1
    b3 <- b1:
      v13 = UnboxIndex:X v7
      v14 = LoadField:T v13 #0x10 {0x1}
      Return v14
    floating:
      v20 = BoxInt32:T v0
      v21 = BoxIndex:T v3 #0x6
      v22 = BoxIndex:T v9 #0x6
      v23 = BoxInt32:T v6
    """

test "W2B PEA soundness: loop-carried phi merging mismatched shapes materializes conservatively" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    g1 := try PeaTParse(a, W2bLoopPhiShapeMismatch)
    g2 := try PeaTPass(a, W2bLoopPhiShapeMismatch, 1000)
    Assert(PeaTCount(&g2, helios_ir.Op.AllocObject) == 2)
    Assert(try PeaTAgree(a, &g1, &g2))
}

// Soundness guard: aliased preheader object (`first = v0; keep = Phi(v0, v1); return first === keep`) MUST preserve identity.
const W2bLoopPhiAliasedPreheader: str = """
    b0:
      v0 = ConstInt32:I32 #0x0
      v1 = Param:T #0x4
      v2 = UnboxInt32:I32 v1
      v3 = ConstInt32:I32 #0x1
      v4 = AllocObject:X #0x64
      v5 = StoreField:- v4, v20 #0x10 %0x2 {0x1}
      v6 = StoreField:- v4, v20 #0x18 %0x2 {0x1}
      Jump -> b1
    b1 <- b0, b2:
      v7 = Phi:I32 v0, v13
      v8 = Phi:T v21, v22
      v9 = Int32Lt:B v7, v2
      Branch v9 -> b2, b3
    b2 <- b1:
      v10 = AllocObject:X #0x64
      v11 = StoreField:- v10, v23 #0x10 %0x2 {0x1}
      v12 = StoreField:- v10, v23 #0x18 %0x2 {0x1}
      v13 = Int32Add:I32 v7, v3
      Jump -> b1
    b3 <- b1:
      v14 = TaggedEq:B v21, v8
      v15 = BoxBit:T v14
      Return v15
    floating:
      v20 = BoxInt32:T v0
      v21 = BoxIndex:T v4 #0x6
      v22 = BoxIndex:T v10 #0x6
      v23 = BoxInt32:T v7
    """

test "W2B PEA soundness: aliased preheader object preserves exact identity across loop phi" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    g1 := try PeaTParse(a, W2bLoopPhiAliasedPreheader)
    g2 := try PeaTPass(a, W2bLoopPhiAliasedPreheader, 1000)
    // With param0 = 0 (zero iterations), first === keep MUST be true; with param0 = 1, MUST be false.
    r1_0 := try PeaTRun(a, &g1, PeaTW(0), PeaTW(0))
    r2_0 := try PeaTRun(a, &g2, PeaTW(0), PeaTW(0))
    Assert(r1_0.o.kind == OutcomeKind.Returned && r1_0.o.value == word.True)
    Assert(r2_0.o.kind == OutcomeKind.Returned && r2_0.o.value == word.True)
    r1_1 := try PeaTRun(a, &g1, PeaTW(1), PeaTW(0))
    r2_1 := try PeaTRun(a, &g2, PeaTW(1), PeaTW(0))
    Assert(r1_1.o.kind == OutcomeKind.Returned && r1_1.o.value == word.False)
    Assert(r2_1.o.kind == OutcomeKind.Returned && r2_1.o.value == word.False)
}

test "W2B PEA: preserves packed total_words bits 32..39 on AllocObject.imm" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    p0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    // Pack total_words = 2 into bits 32..39 alongside shape id 100 (0x64).
    packed_imm: u64 = (u64(2) << 32) | 0x64
    obj := try g.AddImm(b0, helios_ir.Op.AllocObject, helios_ir.Rep.Index32, packed_imm, helios_ir.NoInputs)
    st0 := try g.AddImm(b0, helios_ir.Op.StoreField, helios_ir.Rep.None, 16, [obj, p0][..])
    try g.SetLocs(st0, PeaTField)
    st1 := try g.AddImm(b0, helios_ir.Op.StoreField, helios_ir.Rep.None, 24, [obj, p0][..])
    try g.SetLocs(st1, PeaTField)
    box := try g.AddImm(helios_ir.NoBlock, helios_ir.Op.BoxIndex, helios_ir.Rep.Tagged, u64(u8(helios_ir.TagKind.Object)), [obj][..])
    _ = try g.SetReturn(b0, box)
    fake := PeaTFake(unused: 0)
    _ = try PeaRun(a, mut g, &fake, 1000)
    var found := false
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if helios_ir.IsLiveNode(&g, n) && g.Op(n) == helios_ir.Op.AllocObject {
            Assert(g.NodeAt(n).imm == packed_imm)
            found = true
        }
    }
    Assert(found)
}

test "W2B lowering: 4-shape PropKindOwnInline lowers to single-block LoadPropPoly and megamorphic uses Tier A/B" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    var res_tbl := vm.ReservationTable.New(a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(a, mut res_tbl, 1, 1_048_576)
    defer { _ = ts.Teardown(mut res_tbl) }
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    defer pool.Close()
    var talloc := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    defer { _ = talloc.Release() }
    ss := try shape.ShapeSpace.New(&pool, &talloc, 4096, 64, cx.NoChecksHooks)
    defer { _ = ss.Release() }

    r0 := try ss.GetOrCreateRootShape(none, O12aMakeRoot(shape.InstanceOrdinary, 4))
    r1 := try ss.GetOrCreateRootShape(none, O12aMakeRoot(shape.InstanceOrdinary, 6))
    r2 := try ss.GetOrCreateRootShape(none, O12aMakeRoot(shape.InstanceOrdinary, 8))
    r3 := try ss.GetOrCreateRootShape(none, O12aMakeRoot(shape.InstanceOrdinary, 10))
    atom_x: u32 = 101
    atom_y: u32 = 102
    s0 := try ss.AddDataProperty(r0, atom_x, shape.AttrDefaultData)
    s1_a := try ss.AddDataProperty(r1, atom_y, shape.AttrDefaultData)
    s1 := try ss.AddDataProperty(s1_a, atom_x, shape.AttrDefaultData)
    s2 := try ss.AddDataProperty(r2, atom_x, shape.AttrDefaultData)
    s3_a := try ss.AddDataProperty(r3, atom_y, shape.AttrDefaultData)
    s3 := try ss.AddDataProperty(s3_a, atom_x, shape.AttrDefaultData)

    // `function getX(o) { return o.x; }` (reg 0 = param 0 `o`)
    var cb := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 1)
    cb.SetRegisters(3, 3)
    k_x := try cb.consts.AddAtom(atom_x, "x")
    sl_get := try cb.AllocSlot(sem.SlotKind.Prop)
    get_idx := try cb.Emit(ops.Op.GetNamed, [lumen.OpReg(2), lumen.OpReg(0), lumen.OpConst(k_x), lumen.OpSlot(sl_get)][..])
    _ = try cb.Emit(ops.Op.Return, [lumen.OpReg(2)][..])
    rec := try cb.Build()
    pc_get := try O12aInstrPc(&rec, get_idx)

    var ric := ic.RayIcCache.New(a)
    p_slot := ric.PropSlot(0, pc_get)
    Assert(p_slot >= 0)
    // Populate 4 distinct PropKindOwnInline shapes with varying inline offsets (24, 32, 24, 32).
    sids: [4]u32 = [s0, s1, s2, s3]
    offs: [4]u32 = [24, 32, 24, 32]
    for k in 0..4 {
        var ent := ic.EmptyPropIcEntry
        ent.kind = ic.PropKindOwnInline
        ent.shape_id = sids[k]
        ent.byte_off = offs[k]
        ent.cell_size = 64
        ent.writable = true
        ric.AttachPropEntry(p_slot, 0, pc_get, atom_x, 0, ent)
    }

    var profs := [BuildEmptyProfile()]
    profs[0].types = sem.FbInt32
    input := CompileInput(rec: &rec, profiles: profs[..])
    cells := LiveValidityCells(realm_cells: none, cluster_cells: none)
    callees := O12aCallees.Empty()

    // 1. Polymorphic 4-shape GetNamed -> single-block LoadPropPoly (0 Int32Eq branch cascade).
    var src_poly := O12aSrcWithShapes(&ss)
    src_poly.ray_ic = some(&ric)
    var gp := helios_ir.Graph.New(a)
    p_out := try HeliosO1BuildRunWithOptions(
        a, mut gp, &input, LowClusterLive.New(src_poly), &callees, cells,
        helios_ir.Abi.Win64, PipelineLimits.O1(), 0, 0, PipelineOptions.Default(), DefaultStepBudget,
    )
    Assert(p_out.IsDone())
    Assert(PeaTCount(&gp, helios_ir.Op.LoadPropPoly) == 1)
    Assert(PeaTCount(&gp, helios_ir.Op.Int32Eq) == 0)

    // Verify IR interpreter executes LoadPropPoly correctly on hit and exits Shape on miss!
    var m := try Model.New(a, 11, 1000)
    o_idx := m.Alloc()
    try m.Write(ModelClass.Header, u64(o_idx), HeaderShape, helios_ir.LocSet.Unknown(), u64(s1))
    try m.Write(ModelClass.Field, u64(o_idx), 32, helios_ir.LocSet.Unknown(), word.BoxInt32(77))
    ins_hit := [word.Undefined, word.Undefined, 1, PeaTObj(o_idx), PeaTObj(o_idx)]
    out_hit := try Run(a, &gp, ins_hit[..], mut m)
    Assert(out_hit.kind == OutcomeKind.Returned && out_hit.value == word.BoxInt32(77))

    try m.Write(ModelClass.Header, u64(o_idx), HeaderShape, helios_ir.LocSet.Unknown(), u64(9999))
    out_miss := try Run(a, &gp, ins_hit[..], mut m)
    Assert(out_miss.kind == OutcomeKind.Exited && out_miss.check == helios_ir.CheckKind.Shape)

    // 2. Megamorphic GetNamed: attach a 5th shape so site transitions to megamorphic.
    var e5 := ic.EmptyPropIcEntry
    e5.kind = ic.PropKindOwnInline
    e5.shape_id = 7777
    e5.byte_off = 24
    ric.AttachPropEntry(p_slot, 0, pc_get, atom_x, 0, e5)
    Assert(ric.props.Items()[p_slot].megamorphic)

    var src_mega := O12aSrcWithShapes(&ss)
    src_mega.ray_ic = some(&ric)
    // Tier A (default, !SiteHolds(IcMiss) && !SpectreMask) -> single-block Op.LoadPropMega!
    var gm_a := helios_ir.Graph.New(a)
    _ = try HeliosO1BuildRunWithOptions(
        a, mut gm_a, &input, LowClusterLive.New(src_mega), &callees, cells,
        helios_ir.Abi.Win64, PipelineLimits.O1(), 0, 0, PipelineOptions.Default(), DefaultStepBudget,
    )
    Assert(PeaTCount(&gm_a, helios_ir.Op.LoadPropMega) == 1)
    Assert(PeaTCount(&gm_a, helios_ir.Op.CallStub) == 0)
    Assert(PeaTCount(&gm_a, helios_ir.Op.Int32Eq) == 0)

    // Tier B (SpectreMask enabled) -> single-block Op.CallStub (0 Int32Eq branch cascade)!
    var gm_b := helios_ir.Graph.New(a)
    _ = try HeliosO1BuildRunWithOptions(
        a, mut gm_b, &input, LowClusterLive.New(src_mega), &callees, cells,
        helios_ir.Abi.Win64, PipelineLimits.O1(), 0, 0, PipelineOptions(spectre_index_mask: true), DefaultStepBudget,
    )
    Assert(PeaTCount(&gm_b, helios_ir.Op.LoadPropMega) == 0)
    Assert(PeaTCount(&gm_b, helios_ir.Op.CallStub) == 1)
    Assert(PeaTCount(&gm_b, helios_ir.Op.Int32Eq) == 0)
}

// B1 regression: `LoadPropPoly` precedes a hoistable `CheckShape` + `LoadField` on the same invariant receiver while
// an in-loop `StoreField` mutates the poly property. `LoptLicm` MUST NOT hoist `LoadPropPoly` as a collateral check.
const W2bLicmPolyText: str = """
    b0:
      v0 = Param:T #0x4
      v2 = Param:T #0x5
      v3 = UnboxInt32:I32 v2
      v4 = ConstInt32:I32
      v5 = ConstInt32:I32 #0x1
      Jump -> b1
    b1 <- b0, b2:
      v7 = Phi:I32 v4, v10
      v20 = Phi:I32 v4, v24
      v8 = Int32Lt:B v7, v3
      Branch v8 -> b2, b3
    b2 <- b1:
      v30 = Poll:- {0x0} @fs1
      v31 = CheckTag:- v0 #0x6 !Object @fs0
      v11 = LoadPropPoly:T v1 [0x64, 0x18, 0x65, 0x20] !Shape {0x9} @fs0
      v12 = UnboxInt32:I32 v11
      v13 = CheckShape:- v1 [0x64] !Shape @fs0
      v14 = LoadField:T v1 #0x28 {0x20}
      v15 = UnboxInt32:I32 v14
      v23 = Int32Add:I32 v20, v12
      v24 = Int32Add:I32 v23, v15
      v25 = BoxInt32:T v7
      v26 = StoreField:- v1, v25 #0x18 {0x8}
      v10 = Int32Add:I32 v7, v5
      Jump -> b1
    b3 <- b1:
      v27 = BoxInt32:T v20
      Return v27
    floating:
      v1 = UnboxIndex:X v0
    fs0 = 0 4 - - [v0, v0, v0, v0, v7, v20]
    fs1 = 0 2 - - [v0, v0, v0, v0, v7, v20]
    """

// B1 regression: `LoadPropMega` precedes a hoistable `UnboxIndex` + `CheckShape` + `LoadField` on the same invariant
// receiver while an in-loop `StoreField` mutates the receiver. `LoptLicm` MUST NOT hoist `LoadPropMega`.
const W2bLicmMegaText: str = """
    b0:
      v0 = Param:T #0x4
      v2 = Param:T #0x5
      v3 = UnboxInt32:I32 v2
      v4 = ConstInt32:I32
      v5 = ConstInt32:I32 #0x1
      Jump -> b1
    b1 <- b0, b2:
      v7 = Phi:I32 v4, v10
      v20 = Phi:I32 v4, v24
      v8 = Int32Lt:B v7, v3
      Branch v8 -> b2, b3
    b2 <- b1:
      v30 = Poll:- {0x0} @fs1
      v31 = CheckTag:- v0 #0x6 !Object @fs0
      v1 = UnboxIndex:X v0
      v11 = LoadPropMega:T v1 #0x65 !IcMiss {0xfffffffffffffffe} @fs0
      v12 = UnboxInt32:I32 v11
      v13 = CheckShape:- v1 [0x64] !Shape @fs0
      v14 = LoadField:T v1 #0x28 {0x20}
      v15 = UnboxInt32:I32 v14
      v23 = Int32Add:I32 v20, v12
      v24 = Int32Add:I32 v23, v15
      v25 = BoxInt32:T v7
      v26 = StoreField:- v1, v25 #0x18 {0x8}
      v10 = Int32Add:I32 v7, v5
      Jump -> b1
    b3 <- b1:
      v27 = BoxInt32:T v20
      Return v27
    fs0 = 0 4 - - [v0, v0, v0, v0, v7, v20]
    fs1 = 0 2 - - [v0, v0, v0, v0, v7, v20]
    """

test "W2B B1 LICM: LoadPropPoly is never hoisted across in-loop writes as a collateral check" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    var g_poly := RngParse(a, W2bLicmPolyText)
    _ = try LoptRunLicm(a, mut g_poly, DefaultStepBudget)
    Assert(LoptBlockOf(&g_poly, helios_ir.Op.LoadPropPoly) == 2)
    for i in 0..g_poly.NodeCount() {
        n := Trunc[u32](i)
        if helios_ir.IsLiveNode(&g_poly, n) && g_poly.Op(n) == helios_ir.Op.LoadPropPoly {
            Assert(g_poly.NodeAt(n).check == helios_ir.CheckKind.Shape)
        }
    }
}

test "W2B B1 LICM: LoadPropMega is never hoisted across in-loop writes as a collateral check" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    var g_mega := RngParse(a, W2bLicmMegaText)
    _ = try LoptRunLicm(a, mut g_mega, DefaultStepBudget)
    Assert(LoptBlockOf(&g_mega, helios_ir.Op.LoadPropMega) == 2)
    for i in 0..g_mega.NodeCount() {
        n := Trunc[u32](i)
        if helios_ir.IsLiveNode(&g_mega, n) && g_mega.Op(n) == helios_ir.Op.LoadPropMega {
            Assert(g_mega.NodeAt(n).check == helios_ir.CheckKind.IcMiss)
        }
    }
}
