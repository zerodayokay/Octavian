// Lane unit & regression tests (`engine/jit/helios`):
// 1. `PeaPass.FindPhiVirtuals`: loop-carried virtual object phi with live `Guard` and `Poll` FrameStates
// 2. `PeaPass.FindPhiVirtuals`: duplicate identical sibling header phis share one virtual object
// 3. `PeaPass.FindPhiVirtuals`: soundness guard rejects pre-header object referenced in reachable in-loop FrameState
// 4. `PeaPass`: `before_term_test` `exc_block` merge with dead virtual object (`prop-get-mega` pattern) compiles cleanly
// 5. `PeaPass`: `try/catch` live object in catch handler (unpeeled & multi-pred `before_term_test` merge) preserves exact fields
// 6. `LinConstFold`: constant `Select` (0/1/`BitNot`/equal arms) and `UnboxIndex(BoxIndex(x)) -> x`
// 7. `LinRedundancy` & `LowEmitCall`: `TagKind.String` Phi propagation, `StringLength(StringConcat)` fold (with placement
// before call + `a == b` CSE + second-load reuse), and zero `LowFallbackWord` branch for `StringConcat`

import helios_ir
import layout
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.word

// 1. Loop-carried virtual object phi WITH live `Poll` and `Guard` FrameStates referencing the header phi `v8` and body
// object `v22` (`alloc-object.js` real-world O2 pattern). Before , `BuildUseIndex` included `FrameState` users in
// `uses.Users(x)` so `FindPhiVirtuals` rejected every loop with a `Poll` or `Guard`.
const W3dLoopPhiWithFrameStates: str = """
    b0:
      v0 = Param:T #0x4
      v1 = ConstInt32:I32 #0x0
      v2 = ConstInt32:I32 #0x5
      v3 = ConstInt32:I32 #0x1
      v4 = AllocObject:X #0x64
      v5 = StoreField:- v4, v20 #0x10 %0x2 {0x1}
      v6 = StoreField:- v4, v20 #0x18 %0x2 {0x1}
      Jump -> b1
    b1 <- b0, b2:
      v7 = Phi:I32 v3, v17
      v8 = Phi:T v21, v22
      v9 = Int32Lt:B v7, v2
      Branch v9 -> b2, b3
    b2 <- b1:
      v10 = Poll:- %0x1 @fs0
      v11 = TaggedEq:B v8, v23
      v12 = Select:I32 v11, v1, v3
      v13 = AllocObject:X #0x64
      v14 = StoreField:- v13, v24 #0x10 %0x2 {0x1}
      v15 = StoreField:- v13, v25 #0x18 %0x2 {0x1}
      v16 = TagTest:B v0 #0x0
      v18 = Guard:- v16 !Int32 @fs1
      v17 = Int32Add:I32 v7, v3
      Jump -> b1
    b3 <- b1:
      v19 = CheckTag:- v8 #0x6 !Object @fs0
      v26 = UnboxIndex:X v8
      v27 = CheckShape:- v26 [0x64] !Shape @fs0
      v28 = LoadField:T v26 #0x10 {0x1}
      Return v28
    floating:
      v20 = BoxInt32:T v1
      v21 = BoxIndex:T v4 #0x6
      v22 = BoxIndex:T v13 #0x6
      v23 = ConstTagged:T #0xfffa000000000001
      v24 = BoxInt32:T v7
      v25 = BoxInt32:T v12
    fs0 = 0 4 - - [v0, v0, v0, v0, v8]
    fs1 = 0 8 - - [v0, v0, v0, v0, v22]
    """

test "W3D PEA: loop-carried virtual object phi with live Poll and Guard FrameStates eliminates all loop allocs" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    g1 := try PeaTParse(a, W3dLoopPhiWithFrameStates)
    var g2 := try PeaTParse(a, W3dLoopPhiWithFrameStates)
    fake := PeaTFake(unused: 0)
    _ = try PeaRun(a, mut g2, &fake, 1000)
    Assert(PeaTCount(&g2, helios_ir.Op.AllocObject) == 0)
    Assert(PeaTCount(&g2, helios_ir.Op.StoreField) == 0)
    Assert(PeaTCount(&g2, helios_ir.Op.LoadField) == 0)
    Assert(PeaTCount(&g2, helios_ir.Op.CheckTag) == 0)
    Assert(PeaTCount(&g2, helios_ir.Op.CheckShape) == 0)
    Assert(PeaTCount(&g2, helios_ir.Op.RematObject) >= 2)
    // PeaTAgree runs both Int32 (loop completes) and non-Int32 (Guard deopts with RematObject recipe!).
    Assert(try PeaTAgree(a, &g1, &g2))
}

// 2. Duplicate identical sibling header phis (`var o = { x, y }; keep = o;`) share one promoted virtual object:
// both phis fold `TaggedEq(ph1, ph2) -> 1`, `TaggedEq(ph2, null) -> 0`, and eliminate all loop allocations.
const W3dDuplicateSiblingPhis: str = """
    b0:
      v0 = Param:T #0x4
      v1 = ConstInt32:I32 #0x0
      v2 = ConstInt32:I32 #0x4
      v3 = ConstInt32:I32 #0x1
      v4 = AllocObject:X #0x64
      v5 = StoreField:- v4, v20 #0x10 %0x2 {0x1}
      v6 = StoreField:- v4, v20 #0x18 %0x2 {0x1}
      Jump -> b1
    b1 <- b0, b2:
      v7 = Phi:I32 v3, v17
      v8 = Phi:T v21, v22
      v9 = Phi:T v21, v22
      v10 = Int32Lt:B v7, v2
      Branch v10 -> b2, b3
    b2 <- b1:
      v11 = Poll:- %0x1 @fs0
      v12 = TaggedEq:B v8, v9
      v13 = TaggedEq:B v9, v23
      v14 = BitAnd:B v12, v13
      v15 = Select:I32 v14, v1, v3
      v16 = AllocObject:X #0x64
      v26 = StoreField:- v16, v24 #0x10 %0x2 {0x1}
      v27 = StoreField:- v16, v25 #0x18 %0x2 {0x1}
      v17 = Int32Add:I32 v7, v3
      Jump -> b1
    b3 <- b1:
      v28 = UnboxIndex:X v8
      v29 = UnboxIndex:X v9
      v30 = LoadField:T v28 #0x10 {0x1}
      v31 = LoadField:T v29 #0x18 {0x1}
      v32 = UnboxInt32:I32 v30
      v33 = UnboxInt32:I32 v31
      v34 = Int32Add:I32 v32, v33
      v35 = BoxInt32:T v34
      Return v35
    floating:
      v20 = BoxInt32:T v1
      v21 = BoxIndex:T v4 #0x6
      v22 = BoxIndex:T v16 #0x6
      v23 = ConstTagged:T #0xfffa000000000001
      v24 = BoxInt32:T v7
      v25 = BoxInt32:T v15
    fs0 = 0 4 - - [v0, v0, v0, v0, v8, v9]
    """

test "W3D PEA: duplicate identical sibling header phis share one virtual object with zero loop allocs" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    g1 := try PeaTParse(a, W3dDuplicateSiblingPhis)
    var g2 := try PeaTParse(a, W3dDuplicateSiblingPhis)
    fake := PeaTFake(unused: 0)
    _ = try PeaRun(a, mut g2, &fake, 1000)
    Assert(PeaTCount(&g2, helios_ir.Op.AllocObject) == 0)
    Assert(PeaTCount(&g2, helios_ir.Op.StoreField) == 0)
    Assert(PeaTCount(&g2, helios_ir.Op.LoadField) == 0)
    Assert(try PeaTAgree(a, &g1, &g2))
}

// 3. Soundness guard: pre-header `v21` (`box0`) is directly referenced by an in-loop `Guard` FrameState reachable from
// header `b1` (after `v8 = Phi(v21, v22)` redefines the phi slot). `FindPhiVirtuals` MUST NOT promote `v8`!
const W3dPreheaderLiveInLoopFs: str = """
    b0:
      v0 = Param:T #0x4
      v1 = ConstInt32:I32 #0x0
      v2 = ConstInt32:I32 #0x4
      v3 = ConstInt32:I32 #0x1
      v4 = AllocObject:X #0x64
      v5 = StoreField:- v4, v20 #0x10 %0x2 {0x1}
      v6 = StoreField:- v4, v20 #0x18 %0x2 {0x1}
      Jump -> b1
    b1 <- b0, b2:
      v7 = Phi:I32 v3, v17
      v8 = Phi:T v21, v22
      v9 = Int32Lt:B v7, v2
      Branch v9 -> b2, b3
    b2 <- b1:
      v10 = TagTest:B v0 #0x0
      v11 = Guard:- v10 !Int32 @fs0
      v12 = AllocObject:X #0x64
      v13 = StoreField:- v12, v24 #0x10 %0x2 {0x1}
      v14 = StoreField:- v12, v20 #0x18 %0x2 {0x1}
      v17 = Int32Add:I32 v7, v3
      Jump -> b1
    b3 <- b1:
      v18 = UnboxIndex:X v8
      v19 = LoadField:T v18 #0x10 {0x1}
      Return v19
    floating:
      v20 = BoxInt32:T v1
      v21 = BoxIndex:T v4 #0x6
      v22 = BoxIndex:T v12 #0x6
      v24 = BoxInt32:T v7
    fs0 = 0 6 - - [v0, v0, v0, v0, v21]
    """

test "W3D PEA: pre-header object referenced in reachable in-loop FrameState is not phi-promoted" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    g1 := try PeaTParse(a, W3dPreheaderLiveInLoopFs)
    var g2 := try PeaTParse(a, W3dPreheaderLiveInLoopFs)
    fake := PeaTFake(unused: 0)
    _ = try PeaRun(a, mut g2, &fake, 1000)
    // Header phi `v8` was NOT folded away: `AllocObject` remains so `v21` keeps its exact pre-header value!
    Assert(PeaTCount(&g2, helios_ir.Op.AllocObject) >= 1)
    Assert(try PeaTAgree(a, &g1, &g2))
}

// Helper: builds a multi-pred `before_term_test` sentinel merge graph (matching post-peel `prop-get-mega` when
// `live_in_catch == false`, or a peeled `try/catch` loop when `live_in_catch == true`).
// b0: `o = { x: 42 }`; `c1 = CallRuntime("StringConcat", s, s)` (`o` still virtual!); sentinel edge 0 -> `b_out`
// b1: escapes `o` via `CallJs` (`o` materialized!); sentinel edge 0 -> `b_out`
// b_ok: normal return `o.x`
// b_out <- b0, b1 (both `before_term_test`!): `Branch(TaggedEq(term_phi, Term), b_term, b_exc)`
// b_term: `ReturnSentinel` (`SentinelTerm`)
// b_exc: if `live_in_catch`, reads & returns `o.x`; else `ReturnSentinel` (`SentinelExc`, dead local `o`).
W3dBuildBeforeTermMerge(a: &Arena, live_in_catch: bool): layout.CompileError!helios_ir.Graph from a {
    rt_concat := LowRtIndex("StringConcat") else { fail layout.CompileError.Internal() }
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    b_ok := try g.AddBlock()
    b_out := try g.AddBlock()
    b_term := try g.AddBlock()
    b_exc := try g.AddBlock()

    p0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    p1 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    k42 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 42, helios_ir.NoInputs)
    w42 := try g.Add(b0, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [k42][..])
    k_sent := try g.AddImm(b0, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.Exc, helios_ir.NoInputs)
    k_term := try g.AddImm(b0, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.Term, helios_ir.NoInputs)
    s_idx := try g.Add(b0, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [p0][..])

    obj := try g.AddImm(b0, helios_ir.Op.AllocObject, helios_ir.Rep.Index32, 102, helios_ir.NoInputs)
    st := try g.AddImm(b0, helios_ir.Op.StoreField, helios_ir.Rep.None, 16, [obj, w42][..])
    try g.SetFlags(st, helios_ir.StoreInit)
    try g.SetLocs(st, PeaTField)
    obj_box := try g.AddImm(helios_ir.NoBlock, helios_ir.Op.BoxIndex, helios_ir.Rep.Tagged, u64(u8(helios_ir.TagKind.Object)), [obj][..])

    fs0 := try g.InternFrameState(0, 10, helios_ir.NoFrameState, helios_ir.NoReg, [p0, p0, p0, p0, p1][..])
    // Call 1: StringConcat (does NOT run JS and does NOT escape `obj`!).
    c1 := try g.AddImm(b0, helios_ir.Op.CallRuntime, helios_ir.Rep.Tagged, rt_concat, [s_idx, s_idx][..])
    try g.SetFlags(c1, helios_ir.CallMayCollect | helios_ir.CallMayThrow)
    try g.SetLocs(c1, helios_ir.LocSet.Empty())
    try g.SetFrameState(c1, fs0)
    eq1 := try g.Add(b0, helios_ir.Op.TaggedEq, helios_ir.Rep.Bit, [c1, k_sent][..])
    _ = try g.SetBranch(b0, eq1, b_out, b1)

    // Call 2 in b1: CallJs escaping `obj_box`!
    c2 := try g.Add(b1, helios_ir.Op.CallJs, helios_ir.Rep.Tagged, [p1, p0, obj_box][..])
    try g.SetFlags(c2, helios_ir.CallMayCollect | helios_ir.CallMayThrow | helios_ir.CallMayRunScript)
    try g.SetLocs(c2, helios_ir.LocSet.Unknown())
    try g.SetFrameState(c2, fs0)
    eq2 := try g.Add(b1, helios_ir.Op.TaggedEq, helios_ir.Rep.Bit, [c2, k_sent][..])
    _ = try g.SetBranch(b1, eq2, b_out, b_ok)

    // b_ok: normal return `obj.x`.
    ld_ok := try g.AddImm(b_ok, helios_ir.Op.LoadField, helios_ir.Rep.Tagged, 16, [obj][..])
    try g.SetLocs(ld_ok, PeaTField)
    _ = try g.SetReturn(b_ok, ld_ok)

    // b_out <- b0, b1 (preds already populated by SetBranch above): TERM test merge (`before_term_test` on BOTH preds!).
    ph_sent := try g.AddPhi(b_out, helios_ir.Rep.Tagged)
    try g.SetInput(ph_sent, 0, c1)
    try g.SetInput(ph_sent, 1, c2)
    is_term := try g.Add(b_out, helios_ir.Op.TaggedEq, helios_ir.Rep.Bit, [ph_sent, k_term][..])
    _ = try g.SetBranch(b_out, is_term, b_term, b_exc)

    _ = try g.SetReturnSentinel(b_term, helios_ir.SentinelTerm)
    if live_in_catch {
        ld_catch := try g.AddImm(b_exc, helios_ir.Op.LoadField, helios_ir.Rep.Tagged, 16, [obj][..])
        try g.SetLocs(ld_catch, PeaTField)
        _ = try g.SetReturn(b_exc, ld_catch)
    } else {
        _ = try g.SetReturnSentinel(b_exc, helios_ir.SentinelExc)
    }
    return g
}

test "W3D PEA: prop-get-mega before_term_test dead exc_block merge compiles without Unsupported" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    g1 := try W3dBuildBeforeTermMerge(a, false)
    var g2 := try W3dBuildBeforeTermMerge(a, false)
    fake := PeaTFake(unused: 0)
    // Previously failed with `CompileError.Unsupported` in `EffectAnchor` on `b0 -> b_out`!
    _ = try PeaRun(a, mut g2, &fake, 1000)
    Assert(try PeaTAgree(a, &g1, &g2))
}

test "W3D PEA: try/catch with live object in catch handler (multi-pred before_term_test merge) preserves exact fields" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    g1 := try W3dBuildBeforeTermMerge(a, true)
    var g2 := try W3dBuildBeforeTermMerge(a, true)
    fake := PeaTFake(unused: 0)
    // Multi-pred `before_term_test` merge reaches live `LoadField(obj)` in `b_exc` -> dropped cleanly in `FindAliases`!
    _ = try PeaRun(a, mut g2, &fake, 1000)
    Assert(PeaTCount(&g2, helios_ir.Op.AllocObject) == 1)
    Assert(try PeaTAgree(a, &g1, &g2))
}

W3dBuildUnpeeledTryCatch(a: &Arena): layout.CompileError!helios_ir.Graph from a {
    rt_concat := LowRtIndex("StringConcat") else { fail layout.CompileError.Internal() }
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    b_ok := try g.AddBlock()
    b_out := try g.AddBlock()
    b_term := try g.AddBlock()
    b_catch := try g.AddBlock()
    p0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    k42 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 42, helios_ir.NoInputs)
    w42 := try g.Add(b0, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [k42][..])
    k_sent := try g.AddImm(b0, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.Exc, helios_ir.NoInputs)
    k_term := try g.AddImm(b0, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.Term, helios_ir.NoInputs)
    s_idx := try g.Add(b0, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [p0][..])
    obj := try g.AddImm(b0, helios_ir.Op.AllocObject, helios_ir.Rep.Index32, 102, helios_ir.NoInputs)
    st := try g.AddImm(b0, helios_ir.Op.StoreField, helios_ir.Rep.None, 16, [obj, w42][..])
    try g.SetFlags(st, helios_ir.StoreInit)
    try g.SetLocs(st, PeaTField)
    fs0 := try g.InternFrameState(0, 10, helios_ir.NoFrameState, helios_ir.NoReg, [p0, p0, p0, p0][..])
    c1 := try g.AddImm(b0, helios_ir.Op.CallRuntime, helios_ir.Rep.Tagged, rt_concat, [s_idx, s_idx][..])
    try g.SetFlags(c1, helios_ir.CallMayCollect | helios_ir.CallMayThrow)
    try g.SetLocs(c1, helios_ir.LocSet.Empty())
    try g.SetFrameState(c1, fs0)
    eq1 := try g.Add(b0, helios_ir.Op.TaggedEq, helios_ir.Rep.Bit, [c1, k_sent][..])
    _ = try g.SetBranch(b0, eq1, b_out, b_ok)
    ld_ok := try g.AddImm(b_ok, helios_ir.Op.LoadField, helios_ir.Rep.Tagged, 16, [obj][..])
    try g.SetLocs(ld_ok, PeaTField)
    _ = try g.SetReturn(b_ok, ld_ok)
    is_term := try g.Add(b_out, helios_ir.Op.TaggedEq, helios_ir.Rep.Bit, [c1, k_term][..])
    _ = try g.SetBranch(b_out, is_term, b_term, b_catch)
    _ = try g.SetReturnSentinel(b_term, helios_ir.SentinelTerm)
    ld_c := try g.AddImm(b_catch, helios_ir.Op.LoadField, helios_ir.Rep.Tagged, 16, [obj][..])
    try g.SetLocs(ld_c, PeaTField)
    _ = try g.SetReturn(b_catch, ld_c)
    return g
}

test "W3D PEA: unpeeled try/catch with live object in catch handler keeps non-throwing path allocation-free" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    g1 := try W3dBuildUnpeeledTryCatch(a)
    var g2 := try W3dBuildUnpeeledTryCatch(a)
    fake := PeaTFake(unused: 0)
    _ = try PeaRun(a, mut g2, &fake, 1000)
    // Both normal and catch paths scalar-replace `obj.x` directly to `w42` -> 0 allocations!
    Assert(PeaTCount(&g2, helios_ir.Op.AllocObject) == 0)
    Assert(PeaTCount(&g2, helios_ir.Op.LoadField) == 0)
    Assert(try PeaTAgree(a, &g1, &g2))
}

// 6. : `LinConstFold` folds constant `Select` (ConstBit 0/1, BitNot(ConstBit), equal arms) and `UnboxIndex(BoxIndex)`.
const W3dConstSelectAndUnbox: str = """
    b0:
      v0 = Param:T #0x4
      v1 = Param:T #0x5
      v2 = ConstBit:B #0x1
      v3 = ConstBit:B #0x0
      v4 = BitNot:B v3
      v5 = TagTest:B v0 #0x0
      v6 = Select:T v2, v0, v1
      v7 = Select:T v3, v6, v1
      v8 = Select:T v4, v7, v0
      v9 = Select:T v5, v8, v8
      v10 = ConstIndex32:X #0x2a
      v11 = BoxIndex:T v10 #0x7
      v12 = UnboxIndex:X v11
      v13 = StringLength:I32 v12
      v14 = BoxInt32:T v13
      Return v9
    """

test "W3D LinConstFold: folds constant Select, BitNot Select, identical-arm Select, and UnboxIndex(BoxIndex)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    g := try LinTCheck(a, W3dConstSelectAndUnbox, [LinTPass.Fold][..], LinTNoCells)
    Assert(LinTCount(&g, helios_ir.Op.Select) == 0)
    Assert(LinTCount(&g, helios_ir.Op.UnboxIndex) == 0)
    // Verify `StringLength` now directly consumes `ConstIndex32` (v10).
    var saw_str_len := false
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if helios_ir.IsLiveNode(&g, n) && g.Op(n) == helios_ir.Op.StringLength {
            saw_str_len = true
            Assert(g.Op(g.Input(n, 0)) == helios_ir.Op.ConstIndex32)
        }
    }
    Assert(saw_str_len)
}

// 7a + 7b. `LinRedundancy`: `TagKind.String` propagation through loop-carried/nested `Phi`s +
// `StringLength(UnboxIndex(CallRuntime("StringConcat", a, b))) -> Int32Add(StringLength(a), StringLength(b))`.
test "W3D LinRedundancy: propagates TagKind.String through loop/nested Phis and folds StringLength(StringConcat)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    rt_concat := LowRtIndex("StringConcat") else { fail layout.CompileError.Internal() }

    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    b2 := try g.AddBlock()
    b3 := try g.AddBlock()
    b4 := try g.AddBlock()
    b_exit := try g.AddBlock()

    p0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    k_empty := try g.AddImm(b0, helios_ir.Op.ConstIndex32, helios_ir.Rep.Index32, 11, helios_ir.NoInputs)
    k_ab := try g.AddImm(b0, helios_ir.Op.ConstIndex32, helios_ir.Rep.Index32, 12, helios_ir.NoInputs)
    box_empty := try g.AddImm(b0, helios_ir.Op.BoxIndex, helios_ir.Rep.Tagged, u64(u8(helios_ir.TagKind.String)), [k_empty][..])
    k0 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    k1 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    k5 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 5, helios_ir.NoInputs)
    k1000 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1000, helios_ir.NoInputs)
    _ = try g.SetJump(b0, b1)

    // b1 header phis (pred 0 = b0; pred 1 = b4 added once b4 jumps back to b1).
    ph_i := try g.AddPhi(b1, helios_ir.Rep.Int32)
    ph_t := try g.AddPhi(b1, helios_ir.Rep.Tagged)
    ph_unproved := try g.AddPhi(b1, helios_ir.Rep.Tagged)
    try g.SetInput(ph_i, 0, k0)
    try g.SetInput(ph_t, 0, box_empty)
    try g.SetInput(ph_unproved, 0, box_empty)
    lt := try g.Add(b1, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [ph_i, k5][..])
    _ = try g.SetBranch(b1, lt, b2, b_exit)

    // b2 <- b1: CheckTag(ph_t, String) + Guard(TagTest(ph_t, String)) (BOTH must go!),
    // CheckTag(ph_unproved, String) (must STAY!), then CallRuntime("StringConcat", UnboxIndex(ph_t), k_ab),
    // then `StringLength(UnboxIndex(cat))` TWICE + self-concat `StringLength(UnboxIndex(CallRuntime("StringConcat", k_ab, k_ab)))`.
    fs0 := try g.InternFrameState(0, 20, helios_ir.NoFrameState, helios_ir.NoReg, [p0, p0, p0, p0, ph_t][..])
    chk_t := try g.AddImm(b2, helios_ir.Op.CheckTag, helios_ir.Rep.None, u64(u8(helios_ir.TagKind.String)), [ph_t][..])
    try g.SetCheckKind(chk_t, helios_ir.CheckKind.String)
    try g.SetFrameState(chk_t, fs0)
    tt_t := try g.AddImm(b2, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.String)), [ph_t][..])
    grd_t := try g.Add(b2, helios_ir.Op.Guard, helios_ir.Rep.None, [tt_t][..])
    try g.SetCheckKind(grd_t, helios_ir.CheckKind.String)
    try g.SetFrameState(grd_t, fs0)
    chk_u := try g.AddImm(b2, helios_ir.Op.CheckTag, helios_ir.Rep.None, u64(u8(helios_ir.TagKind.String)), [ph_unproved][..])
    try g.SetCheckKind(chk_u, helios_ir.CheckKind.String)
    try g.SetFrameState(chk_u, fs0)

    a_idx := try g.Add(b2, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [ph_t][..])
    cat := try g.AddImm(b2, helios_ir.Op.CallRuntime, helios_ir.Rep.Tagged, rt_concat, [a_idx, k_ab][..])
    try g.SetFlags(cat, helios_ir.CallMayCollect | helios_ir.CallMayThrow)
    try g.SetFrameState(cat, fs0)
    cat_idx1 := try g.Add(b2, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [cat][..])
    len1 := try g.Add(b2, helios_ir.Op.StringLength, helios_ir.Rep.Int32, [cat_idx1][..])
    try g.SetLocs(len1, helios_ir.LocSet.Empty())
    // Second StringLength on same `cat` (via a fresh UnboxIndex) must reuse folded `Int32Add`!
    cat_idx2 := try g.Add(b2, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [cat][..])
    len2 := try g.Add(b2, helios_ir.Op.StringLength, helios_ir.Rep.Int32, [cat_idx2][..])
    try g.SetLocs(len2, helios_ir.LocSet.Empty())
    // Self-concat `StringConcat(k_ab, k_ab)` reuses `StringLength(k_ab)` -> 0 extra StringLength loads!
    self_cat := try g.AddImm(b2, helios_ir.Op.CallRuntime, helios_ir.Rep.Tagged, rt_concat, [k_ab, k_ab][..])
    try g.SetFlags(self_cat, helios_ir.CallMayCollect | helios_ir.CallMayThrow)
    try g.SetFrameState(self_cat, fs0)
    self_idx := try g.Add(b2, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [self_cat][..])
    len3 := try g.Add(b2, helios_ir.Op.StringLength, helios_ir.Rep.Int32, [self_idx][..])
    try g.SetLocs(len3, helios_ir.LocSet.Empty())
    len_sum := try g.Add(b2, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [len2, len3][..])
    gt := try g.Add(b2, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [k1000, len1][..])
    _ = try g.SetBranch(b2, gt, b3, b4)

    // b3 <- b2: reset branch
    _ = try g.SetJump(b3, b4)

    // b4 <- b2, b3: nested string Phi `ph_next = Phi(cat, box_empty)`
    ph_next := try g.AddPhi(b4, helios_ir.Rep.Tagged)
    try g.SetInput(ph_next, 0, cat)
    try g.SetInput(ph_next, 1, box_empty)
    next_i := try g.Add(b4, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [ph_i, k1][..])
    _ = try g.SetJump(b4, b1)
    try g.SetInput(ph_i, 1, next_i)
    try g.SetInput(ph_t, 1, ph_next)
    try g.SetInput(ph_unproved, 1, p0)

    // b_exit <- b1
    box_sum := try g.Add(b_exit, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [ph_i][..])
    _ = try g.SetReturn(b_exit, box_sum)
    _ = len_sum

    var elim := try LinRedundancy.New(a, &g, LinScope.Extended)
    _ = try RunStepped(mut elim, mut g, DefaultStepBudget)

    // Only `chk_u` (on unproved `ph_unproved`) remains; both `chk_t` and `grd_t` were eliminated!
    Assert(LinTCount(&g, helios_ir.Op.CheckTag) == 1)
    Assert(LinTCount(&g, helios_ir.Op.Guard) == 0)
    // Only TWO `StringLength` loads remain (`a_idx` and `k_ab`), BOTH placed strictly BEFORE `cat`!
    Assert(LinTCount(&g, helios_ir.Op.StringLength) == 2)
    var saw_cat := false
    var sl_before_cat := 0
    var cur := g.BlockAt(b2).first
    for cur != helios_ir.NoNode {
        if cur == cat {
            saw_cat = true
        } else if g.Op(cur) == helios_ir.Op.StringLength {
            Assert(!saw_cat)
            sl_before_cat += 1
        }
        cur = g.NodeAt(cur).next
    }
    Assert(saw_cat && sl_before_cat == 2)
}

// 7c. `LowEmitCall`: `StringConcat` never returns `sem.FallbackWord`, so `LowEmitCall` skips the dead
// `LowFallbackWord` `TaggedEq` + `Branch` and emits 0 `CallGeneric` nodes when only `FbString` is profiled.
test "W3D LowEmitCall: StringConcat omits unreachable LowFallbackWord branch" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    var s := sem.Sem.New(a)
    s.Begin(Cast[int](ops.OpCode(ops.Op.Add)))
    y := s.Operand(2)
    x := s.Operand(1)
    _ = s.Slot(sem.SlotKind.Arith)
    cs := s.Case("string", sem.FbString)
    xs := s.GuardString(cs, x)
    ys := s.GuardString(cs, y)
    args := [xs, ys]
    s.Return(cs, s.CallRuntime(cs, "StringConcat", args[..]))
    s.Otherwise("GenericAdd")

    var g := helios_ir.Graph.New(a)
    try LowBuildAdd(a, &s, sem.FbString, 0, mut g, DefaultStepBudget)
    c := BldFirst(&g, helios_ir.Op.CallRuntime)
    Assert(c != helios_ir.NoNode)
    Assert(g.NodeAt(c).imm == (LowRtIndex("StringConcat") else { 0 }))
    // Straight-line after sentinel check: no `LowFallbackWord` test and no generic fallback call!
    Assert(!LowFallsToGeneric(&g, c))
    Assert(BldCount(&g, helios_ir.Op.CallGeneric) == 0)
    // Exception + Termination sentinel returns remain intact (`ReturnSentinel == 2`).
    Assert(BldCount(&g, helios_ir.Op.ReturnSentinel) == 2)
}

// B1 regression: `LoadField` of an array's `elements_off` transiently sets `self.alias[elems] = PeaElems` during
// Dry Round 0 and clears it at `Transfer(elems)` on the next round. `ReachableTracked` at header `b1` MUST still
// inspect `LoadField` operands so `arr` is not falsely marked `PeaAbsent` at `b1` (which caused `CompileError.Internal`
// in `Apply` -> `UseAll(elems)` -> `Rebuild(arr)` -> `Real(arr)`).
const W3dB1LoopElemsLoad: str = """
    b0:
      v0 = ConstInt32:I32 #0x0
      v1 = ConstInt32:I32 #0x2
      v2 = ConstInt32:I32 #0x1
      v3 = AllocArray:X v1
      Jump -> b1
    b1 <- b0, b2:
      v4 = Phi:I32 v0, v7
      v5 = Int32Lt:B v4, v1
      Branch v5 -> b2, b3
    b2 <- b1:
      v6 = LoadField:X v3 #0x28 {0x2}
      v7 = Int32Add:I32 v4, v2
      Jump -> b1
    b3 <- b1:
      Return v8
    floating:
      v8 = BoxInt32:T v0
    """

test "W3D B1 PEA: ReachableTracked inspects LoadField with ephemeral PeaElems alias across loop dry rounds" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    g1 := try PeaTParse(a, W3dB1LoopElemsLoad)
    var g2 := try PeaTParse(a, W3dB1LoopElemsLoad)
    fake := PeaTFake(unused: 0)
    _ = try PeaRun(a, mut g2, &fake, 1000)
    Assert(PeaTCount(&g2, helios_ir.Op.AllocArray) == 0)
    Assert(PeaTCount(&g2, helios_ir.Op.LoadField) == 0)
    Assert(try PeaTAgree(a, &g1, &g2))
}
