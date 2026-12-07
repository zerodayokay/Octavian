// Focused unit tests for Lane Helios O2 optimizations (Opts 1-4, 6-9):
// - Opt 1: `LoptLicm` + `IvIsInvariant` placed-constant & `TagTest` hoisting + atomic `Index32ToWord64` group hoist
// - Opt 2: `LinRedundancy` `LinMemSlots = 16`, scoped pure-op GVN (`StoreElement -> LoadElement`, `E8` float preserved,
// `Index32ToWord64` never GVNed), `CallRuntime("StringConcat")` String tag proof, and `StringLength` CSE
// - Opt 3: `LoptGlobalSink` linear jump-chain strip-mining (J25 block IDs intact) + PEA `RematObject` remap/rejection
// - Opt 4: Order-aware `LoptGlobalPromo` under `CheckSameRealm` ( preserved) + `RematObject` unboxing
// - Opt 6: Wrapping `Int32Add`/`Word64Add` reassociation (never checked/float), `TaggedEq` self/incompat folds,
// LICM invariant `Int32Add` reassociation, zero-cost cast exclusion in `LoptBodySize`
// - Opt 7: Dead branch diamond folding through trivial empty unpinned jump trampolines
// - Opt 8: `CaptureCellValue` scalar promotion & chunk-end sinking (J24 check-free guard + signed overflow exit)
// - Opt 9: Secondary basic-IV overflow proof via primary non-wrapping counted IV trip count

import helios_ir
import layout
import oct_heap.word
import oct_object.elements

W2aCountOpInBlock(g: &helios_ir.Graph, b: helios_ir.BlockId, op: helios_ir.Op): int {
    if int(b) >= g.BlockCount() || g.BlockAt(b).dead {
        return 0
    }
    var n := 0
    var cur := g.First(b)
    for cur != helios_ir.NoNode {
        if g.Op(cur) == op {
            n += 1
        }
        cur = g.Next(cur)
    }
    return n
}

test "W2A Opt 1: LoptLicm hoists placed constants, TagTest, and atomic B-9 Index32ToWord64 null-check group" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    // Positive: `elems` is outside loop; inside loop `c0 = ConstWord64(0)`, `elems_w = Index32ToWord64(elems)`,
    // `eq = Word64Eq(elems_w, c0)`, `nz = BitNot(eq)`, `Guard(nz)`, plus `TagTest(p0, Int32)` all hoist cleanly to b0.
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    b2 := try g.AddBlock()
    b3 := try g.AddBlock()
    p0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    elems := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Index32, helios_ir.ParamArg0, helios_ir.NoInputs)
    c0 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    cn := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 10, helios_ir.NoInputs)
    c1 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    _ = try g.SetJump(b0, b1)

    phi_i := try g.AddPhi(b1, helios_ir.Rep.Int32)
    cond := try g.Add(b1, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [phi_i, cn][..])
    _ = try g.SetBranch(b1, cond, b2, b3)

    fs0 := try g.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [p0, p0, p0, p0, phi_i][..])
    z64 := try g.AddImm(b2, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 0, helios_ir.NoInputs)
    ew := try g.Add(b2, helios_ir.Op.Index32ToWord64, helios_ir.Rep.Word64, [elems][..])
    eq := try g.Add(b2, helios_ir.Op.Word64Eq, helios_ir.Rep.Bit, [ew, z64][..])
    nz := try g.Add(b2, helios_ir.Op.BitNot, helios_ir.Rep.Bit, [eq][..])
    gd := try g.Add(b2, helios_ir.Op.Guard, helios_ir.Rep.None, [nz][..])
    try g.SetCheckKind(gd, helios_ir.CheckKind.Int32)
    try g.SetFrameState(gd, fs0)
    _ = try g.AddImm(b2, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Int32)), [p0][..])
    i_next := try g.Add(b2, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [phi_i, c1][..])
    fs1 := try g.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [p0, p0, p0, p0, phi_i][..])
    poll := try g.Add(b2, helios_ir.Op.Poll, helios_ir.Rep.None, helios_ir.NoInputs)
    try g.SetFrameState(poll, fs1)
    _ = try g.SetJump(b2, b1)
    try g.SetInput(phi_i, 0, c0)
    try g.SetInput(phi_i, 1, i_next)
    _ = try g.SetReturn(b3, p0)

    var p := try LoptLicm.New(a, &g)
    _ = try RunStepped(mut p, mut g, DefaultStepBudget)
    Assert(W2aCountOpInBlock(&g, 0, helios_ir.Op.Index32ToWord64) == 1)
    Assert(W2aCountOpInBlock(&g, 0, helios_ir.Op.Word64Eq) == 1)
    Assert(W2aCountOpInBlock(&g, 0, helios_ir.Op.BitNot) == 1)
    Assert(W2aCountOpInBlock(&g, 0, helios_ir.Op.Guard) == 1)
    Assert(W2aCountOpInBlock(&g, 0, helios_ir.Op.TagTest) == 1)
    Assert(W2aCountOpInBlock(&g, 2, helios_ir.Op.Index32ToWord64) == 0)
    Assert(W2aCountOpInBlock(&g, 2, helios_ir.Op.Guard) == 0)
    try VerifyIrBasic(a, &g)

    // Negative : `Index32ToWord64` has an unhoistable `Word64Add` user with loop-variant operand -> MUST NOT hoist!
    var g_bad := helios_ir.Graph.New(a)
    bb0 := try g_bad.AddBlock()
    bb1 := try g_bad.AddBlock()
    bb2 := try g_bad.AddBlock()
    bb3 := try g_bad.AddBlock()
    bp0 := try g_bad.AddImm(bb0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    belems := try g_bad.AddImm(bb0, helios_ir.Op.Param, helios_ir.Rep.Index32, helios_ir.ParamArg0, helios_ir.NoInputs)
    bc0 := try g_bad.AddImm(bb0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    bcn := try g_bad.AddImm(bb0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 10, helios_ir.NoInputs)
    bc1 := try g_bad.AddImm(bb0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    _ = try g_bad.SetJump(bb0, bb1)
    bphi := try g_bad.AddPhi(bb1, helios_ir.Rep.Int32)
    bcond := try g_bad.Add(bb1, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [bphi, bcn][..])
    _ = try g_bad.SetBranch(bb1, bcond, bb2, bb3)
    bew := try g_bad.Add(bb2, helios_ir.Op.Index32ToWord64, helios_ir.Rep.Word64, [belems][..])
    biw := try g_bad.Add(bb2, helios_ir.Op.Int32ToWord64, helios_ir.Rep.Word64, [bphi][..])
    _ = try g_bad.Add(bb2, helios_ir.Op.Word64Add, helios_ir.Rep.Word64, [bew, biw][..])
    bi_next := try g_bad.Add(bb2, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [bphi, bc1][..])
    bfs := try g_bad.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [bp0, bp0, bp0, bp0, bi_next][..])
    bpoll := try g_bad.Add(bb2, helios_ir.Op.Poll, helios_ir.Rep.None, helios_ir.NoInputs)
    try g_bad.SetFrameState(bpoll, bfs)
    _ = try g_bad.SetJump(bb2, bb1)
    try g_bad.SetInput(bphi, 0, bc0)
    try g_bad.SetInput(bphi, 1, bi_next)
    _ = try g_bad.SetReturn(bb3, bp0)

    var p_bad := try LoptLicm.New(a, &g_bad)
    _ = try RunStepped(mut p_bad, mut g_bad, DefaultStepBudget)
    Assert(W2aCountOpInBlock(&g_bad, 0, helios_ir.Op.Index32ToWord64) == 0)
    Assert(W2aCountOpInBlock(&g_bad, 2, helios_ir.Op.Index32ToWord64) == 1)
}

test "W2A Opt 2: LinRedundancy pure GVN forwards StoreElement->LoadElement, preserves E8/B-9, proves StringConcat & CSEs StringLength" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    // 1. Duplicate `Int32ToUint32 -> Uint32ToWord64 -> IndexClamp -> Word64ToInt32` GVNs cleanly so
    // `StoreElement(Int32) -> LoadElement(Int32)` forwards while keeping ONE dominating `IndexClamp`.
    // Also verify `E8` (Float64 `StoreElement` NEVER forwards) and (`Index32ToWord64` NEVER GVNs across blocks/safepoints).
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    s_i32 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Index32, helios_ir.ParamArg0, helios_ir.NoInputs)
    s_f64 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Index32, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    idx := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Int32, helios_ir.ParamArg0 + 2, helios_ir.NoInputs)
    len_w := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArg0 + 3, helios_ir.NoInputs)
    v_i32 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Int32, helios_ir.ParamArg0 + 4, helios_ir.NoInputs)
    v_f64 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Float64, helios_ir.ParamArg0 + 5, helios_ir.NoInputs)
    str_idx := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Index32, helios_ir.ParamArg0 + 6, helios_ir.NoInputs)

    u1 := try g.Add(b0, helios_ir.Op.Int32ToUint32, helios_ir.Rep.Uint32, [idx][..])
    w1 := try g.Add(b0, helios_ir.Op.Uint32ToWord64, helios_ir.Rep.Word64, [u1][..])
    cl1 := try g.Add(b0, helios_ir.Op.IndexClamp, helios_ir.Rep.Word64, [w1, len_w][..])
    ci1 := try g.Add(b0, helios_ir.Op.Word64ToInt32, helios_ir.Rep.Int32, [cl1][..])
    st_i := try g.AddImm(b0, helios_ir.Op.StoreElement, helios_ir.Rep.None, u64(elements.KindPackedInt32), [s_i32, ci1, v_i32][..])
    try g.SetLocs(st_i, helios_ir.LocSet.Elements(elements.KindPackedInt32))

    u2 := try g.Add(b0, helios_ir.Op.Int32ToUint32, helios_ir.Rep.Uint32, [idx][..])
    w2 := try g.Add(b0, helios_ir.Op.Uint32ToWord64, helios_ir.Rep.Word64, [u2][..])
    cl2 := try g.Add(b0, helios_ir.Op.IndexClamp, helios_ir.Rep.Word64, [w2, len_w][..])
    ci2 := try g.Add(b0, helios_ir.Op.Word64ToInt32, helios_ir.Rep.Int32, [cl2][..])
    ld_i := try g.AddImm(b0, helios_ir.Op.LoadElement, helios_ir.Rep.Int32, u64(elements.KindPackedInt32), [s_i32, ci2][..])
    try g.SetLocs(ld_i, helios_ir.LocSet.Elements(elements.KindPackedInt32))

    // E8: Float64 StoreElement -> LoadElement must NOT forward!
    st_f := try g.AddImm(b0, helios_ir.Op.StoreElement, helios_ir.Rep.None, u64(elements.KindPackedDouble), [s_f64, ci1, v_f64][..])
    try g.SetLocs(st_f, helios_ir.LocSet.Elements(elements.KindPackedDouble))
    ld_f := try g.AddImm(b0, helios_ir.Op.LoadElement, helios_ir.Rep.Float64, u64(elements.KindPackedDouble), [s_f64, ci1][..])
    try g.SetLocs(ld_f, helios_ir.LocSet.Elements(elements.KindPackedDouble))

    // Duplicate `StringLength` CSEs to one load.
    sl1 := try g.Add(b0, helios_ir.Op.StringLength, helios_ir.Rep.Uint32, [str_idx][..])
    sl2 := try g.Add(b0, helios_ir.Op.StringLength, helios_ir.Rep.Uint32, [str_idx][..])

    // : `Index32ToWord64` in b0 and b1 must NOT GVN across blocks!
    x0 := try g.Add(b0, helios_ir.Op.Index32ToWord64, helios_ir.Rep.Word64, [s_i32][..])
    _ = try g.SetJump(b0, b1)
    x1 := try g.Add(b1, helios_ir.Op.Index32ToWord64, helios_ir.Rep.Word64, [s_i32][..])
    // CallRuntime("StringConcat") proves TagKind.String!
    sc_idx := LowRtIndex("StringConcat") else { Panic("missing StringConcat rt index") }
    p_cls := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    fs0 := try g.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [p_cls, p_cls, p_cls, p_cls][..])
    sc_call := try g.AddImm(b1, helios_ir.Op.CallRuntime, helios_ir.Rep.Tagged, sc_idx, [str_idx, str_idx][..])
    try g.SetLocs(sc_call, helios_ir.LocSet.Empty())
    try g.SetFrameState(sc_call, fs0)
    sc_chk := try g.AddImm(b1, helios_ir.Op.CheckTag, helios_ir.Rep.None, u64(u8(helios_ir.TagKind.String)), [sc_call][..])
    try g.SetFrameState(sc_chk, fs0)

    sum1 := try g.Add(b1, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [ld_i, try g.Add(b1, helios_ir.Op.Uint32ToInt32, helios_ir.Rep.Int32, [sl1][..])][..])
    sum2 := try g.Add(b1, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [sum1, try g.Add(b1, helios_ir.Op.Uint32ToInt32, helios_ir.Rep.Int32, [sl2][..])][..])
    sum3 := try g.Add(b1, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [sum2, try g.Add(b1, helios_ir.Op.TruncateFloat64ToInt32, helios_ir.Rep.Int32, [ld_f][..])][..])
    sum4 := try g.Add(b1, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [sum3, try g.Add(b1, helios_ir.Op.Word64ToInt32, helios_ir.Rep.Int32, [try g.Add(b1, helios_ir.Op.Word64Add, helios_ir.Rep.Word64, [x0, x1][..])][..])][..])
    _ = try g.SetReturn(b1, try g.Add(b1, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [sum4][..]))

    var p := try LinRedundancy.New(a, &g, LinScope.Extended)
    _ = try RunStepped(mut p, mut g, DefaultStepBudget)
    // Int32 LoadElement forwarded, Float64 LoadElement KEPT (E8), only 1 IndexClamp, 1 StringLength, 0 CheckTag, 2 Index32ToWord64!
    Assert(P4CountOp(&g, helios_ir.Op.IndexClamp) == 1)
    Assert(P4CountOp(&g, helios_ir.Op.LoadElement) == 1)
    Assert(P4CountOp(&g, helios_ir.Op.StringLength) == 1)
    Assert(P4CountOp(&g, helios_ir.Op.CheckTag) == 0)
    Assert(P4CountOp(&g, helios_ir.Op.Index32ToWord64) == 2)
    try VerifyIrBasic(a, &g)
}

test "W2A Opt 3: LoptGlobalSink strip-mines linear jump chain (J25) and remaps PEA RematObject cleanly" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    // Straight-line jump chain `b1 (header) -> b2 -> b3 (latch) -> b1` with a check carrying a PEA `RematObject`
    // referencing outer header phi `v5` (and a pre-loop check sharing the same `RematObject`!).
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    b2 := try g.AddBlock()
    b3 := try g.AddBlock()
    b4 := try g.AddBlock()
    p0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    arg := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    c0 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    c1 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    cn := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 5000, helios_ir.NoInputs)
    _ = try g.SetJump(b0, b1)

    phi_i := try g.AddPhi(b1, helios_ir.Rep.Int32)
    cond := try g.Add(b1, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [phi_i, cn][..])
    _ = try g.SetBranch(b1, cond, b2, b4)

    // Floating PEA RematObject holding `phi_i` as field 0.
    remat := try g.AddImm(helios_ir.NoBlock, helios_ir.Op.RematObject, helios_ir.Rep.Tagged, 7, [phi_i][..])
    fs_chk := try g.InternFrameState(0, 4, helios_ir.NoFrameState, helios_ir.NoReg, [p0, p0, p0, p0, remat][..])
    chk := try g.AddImm(b2, helios_ir.Op.CheckTag, helios_ir.Rep.None, u64(u8(helios_ir.TagKind.Int32)), [arg][..])
    try g.SetFrameState(chk, fs_chk)
    _ = try g.SetJump(b2, b3)

    i_next := try g.Add(b3, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [phi_i, c1][..])
    fs_poll := try g.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [p0, p0, p0, p0, i_next][..])
    poll := try g.Add(b3, helios_ir.Op.Poll, helios_ir.Rep.None, helios_ir.NoInputs)
    try g.SetLocs(poll, helios_ir.LocSet.Empty())
    try g.SetFrameState(poll, fs_poll)
    _ = try g.SetJump(b3, b1)
    try g.SetInput(phi_i, 0, c0)
    try g.SetInput(phi_i, 1, i_next)

    _ = try g.SetReturn(b4, try g.Add(b4, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [phi_i][..]))

    var gs := try LoptGlobalSink.New(a, &g)
    _ = try RunStepped(mut gs, mut g, DefaultStepBudget)
    Assert(gs.Sunk() == 1)
    // J25: `b2` and `b3` keep their exact block IDs; `chk`'s frame state now references a cloned RematObject pointing to inner phi!
    Assert(!g.BlockAt(b2).dead && !g.BlockAt(b3).dead)
    new_fs := g.NodeAt(chk).frame_state
    new_remat := g.FrameStateValue(new_fs, 4)
    Assert(new_remat != remat && g.Op(new_remat) == helios_ir.Op.RematObject)
    Assert(g.Input(new_remat, 0) != phi_i && g.Op(g.Input(new_remat, 0)) == helios_ir.Op.Phi)
    // Original `remat` must remain untouched!
    Assert(g.Input(remat, 0) == phi_i)
    try VerifyIrBasic(a, &g)

    // Negative PEA: `RematObject` referencing a header-placed `BoxInt32(phi_i)` MUST refuse strip-mining!
    var g2 := helios_ir.Graph.New(a)
    nb0 := try g2.AddBlock()
    nb1 := try g2.AddBlock()
    nb2 := try g2.AddBlock()
    nb3 := try g2.AddBlock()
    np0 := try g2.AddImm(nb0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    narg := try g2.AddImm(nb0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    nc0 := try g2.AddImm(nb0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    nc1 := try g2.AddImm(nb0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    ncn := try g2.AddImm(nb0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 5000, helios_ir.NoInputs)
    _ = try g2.SetJump(nb0, nb1)
    nphi := try g2.AddPhi(nb1, helios_ir.Rep.Int32)
    hbox := try g2.Add(nb1, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [nphi][..])
    ncond := try g2.Add(nb1, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [nphi, ncn][..])
    _ = try g2.SetBranch(nb1, ncond, nb2, nb3)
    bad_rem := try g2.AddImm(helios_ir.NoBlock, helios_ir.Op.RematObject, helios_ir.Rep.Tagged, 9, [hbox][..])
    nfs_chk := try g2.InternFrameState(0, 4, helios_ir.NoFrameState, helios_ir.NoReg, [np0, np0, np0, np0, bad_rem][..])
    nchk := try g2.AddImm(nb2, helios_ir.Op.CheckTag, helios_ir.Rep.None, u64(u8(helios_ir.TagKind.Int32)), [narg][..])
    try g2.SetFrameState(nchk, nfs_chk)
    ni_next := try g2.Add(nb2, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [nphi, nc1][..])
    nfs_poll := try g2.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [np0, np0, np0, np0, ni_next][..])
    npoll := try g2.Add(nb2, helios_ir.Op.Poll, helios_ir.Rep.None, helios_ir.NoInputs)
    try g2.SetFrameState(npoll, nfs_poll)
    _ = try g2.SetJump(nb2, nb1)
    try g2.SetInput(nphi, 0, nc0)
    try g2.SetInput(nphi, 1, ni_next)
    _ = try g2.SetReturn(nb3, try g2.Add(nb3, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [nphi][..]))
    var gs2 := try LoptGlobalSink.New(a, &g2)
    _ = try RunStepped(mut gs2, mut g2, DefaultStepBudget)
    Assert(gs2.Sunk() == 0)
}

test "W2A Opt 4: Order-aware LoptGlobalPromo under CheckSameRealm and RematObject frame-state unboxing" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    // Slot #0 read BEFORE `CheckSameRealm` hoists to preheader; slot #1 read AFTER `CheckSameRealm` stays in body!
    src := """
        b0:
          v0 = Param:T #0x4
          v1 = ConstInt32:I32 #0x0
          v2 = ConstInt32:I32 #0x1
          v3 = ConstInt32:I32 #0xa
          Jump -> b1
        b1 <- b0, b2:
          v4 = Phi:I32 v1, v11
          v5 = Int32Lt:B v4, v3
          Branch v5 -> b2, b3
        b2 <- b1:
          v6 = LoadGlobal:T #0x0 {0x100000000000000}
          v7 = CheckSameRealm:- v6 !SameRealm @fs0
          v8 = LoadGlobal:T #0x1 {0x100000000000000}
          v9 = UnboxInt32:I32 v8
          v10 = Int32Add:I32 v4, v9
          v11 = Int32Add:I32 v10, v2
          v12 = Poll:- @fs1
          Jump -> b1
        b3 <- b1:
          v13 = BoxInt32:T v4
          Return v13
        fs0 = 0 0 - - [v0, v0, v0, v0, v4]
        fs1 = 0 0 - - [v0, v0, v0, v0, v11]
        """
    var g := RngParse(a, src)
    var gp := try LoptGlobalPromo.New(a, &g)
    _ = try RunStepped(mut gp, mut g, DefaultStepBudget)
    Assert(gp.Hoisted() == 1)
    Assert(W2aCountOpInBlock(&g, 0, helios_ir.Op.LoadGlobal) == 1)
    Assert(W2aCountOpInBlock(&g, 2, helios_ir.Op.LoadGlobal) == 1)
    try VerifyIrBasic(a, &g)

    // `O2UnboxFrameStates` unboxes `BoxInt32` and `BoxFloat64` inside floating `RematObject` while leaving `BoxBit` boxed.
    var g2 := helios_ir.Graph.New(a)
    rb0 := try g2.AddBlock()
    pi := try g2.AddImm(rb0, helios_ir.Op.Param, helios_ir.Rep.Int32, helios_ir.ParamArg0, helios_ir.NoInputs)
    pf := try g2.AddImm(rb0, helios_ir.Op.Param, helios_ir.Rep.Float64, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    pb := try g2.AddImm(rb0, helios_ir.Op.Param, helios_ir.Rep.Bit, helios_ir.ParamArg0 + 2, helios_ir.NoInputs)
    bi := try g2.Add(rb0, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [pi][..])
    bf := try g2.Add(rb0, helios_ir.Op.BoxFloat64, helios_ir.Rep.Tagged, [pf][..])
    bb := try g2.Add(rb0, helios_ir.Op.BoxBit, helios_ir.Rep.Tagged, [pb][..])
    rem := try g2.AddImm(helios_ir.NoBlock, helios_ir.Op.RematObject, helios_ir.Rep.Tagged, 3, [bi, bf, bb][..])
    _ = try g2.SetReturn(rb0, bi)
    n_unboxed := try O2UnboxFrameStates(mut g2)
    Assert(n_unboxed == 2)
    Assert(g2.Input(rem, 0) == pi && g2.Input(rem, 1) == pf && g2.Input(rem, 2) == bb)
}

test "W2A Opt 6: LinConstFold wrapping reassociation, TaggedEq folds, and LICM invariant Int32Add reassociation" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    // 1. Wrapping `((x + 1) + 1) + 1` -> `x + 3`, `Int32AddChecked` untouched, `TaggedEq(a, a) -> 1`,
    // `TaggedEq(BoxInt32(x), Null) -> 0`, `TaggedEq(BoxBit(b), True)` stays dynamic!
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    x := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Int32, helios_ir.ParamArg0, helios_ir.NoInputs)
    p := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    bt := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Bit, helios_ir.ParamArg0 + 2, helios_ir.NoInputs)
    k1a := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    k1b := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    k1c := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    a1 := try g.Add(b0, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [x, k1a][..])
    a2 := try g.Add(b0, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [a1, k1b][..])
    a3 := try g.Add(b0, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [a2, k1c][..])

    // Checked add must NEVER be reassociated!
    fs0 := try g.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [p, p, p, p][..])
    ca1 := try g.Add(b0, helios_ir.Op.Int32AddChecked, helios_ir.Rep.Int32, [x, k1a][..])
    try g.SetFrameState(ca1, fs0)
    ca2 := try g.Add(b0, helios_ir.Op.Int32AddChecked, helios_ir.Rep.Int32, [ca1, k1b][..])
    try g.SetFrameState(ca2, fs0)

    eq_self := try g.Add(b0, helios_ir.Op.TaggedEq, helios_ir.Rep.Bit, [p, p][..])
    bx := try g.Add(b0, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [a3][..])
    knull := try g.AddImm(b0, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.Null, helios_ir.NoInputs)
    eq_incompat := try g.Add(b0, helios_ir.Op.TaggedEq, helios_ir.Rep.Bit, [bx, knull][..])
    bb := try g.Add(b0, helios_ir.Op.BoxBit, helios_ir.Rep.Tagged, [bt][..])
    ktrue := try g.AddImm(b0, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.True, helios_ir.NoInputs)
    eq_bool := try g.Add(b0, helios_ir.Op.TaggedEq, helios_ir.Rep.Bit, [bb, ktrue][..])

    r1 := try g.Add(b0, helios_ir.Op.BitOr, helios_ir.Rep.Bit, [eq_incompat, eq_bool][..])
    r2 := try g.Add(b0, helios_ir.Op.BitAnd, helios_ir.Rep.Bit, [eq_self, r1][..])
    fin := try g.Add(b0, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [ca2, try g.Add(b0, helios_ir.Op.BitToInt32, helios_ir.Rep.Int32, [r2][..])][..])
    _ = try g.SetReturn(b0, try g.Add(b0, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [fin][..]))

    var cf := try LinConstFold.New(a, &g)
    _ = try RunStepped(mut cf, mut g, DefaultStepBudget)
    // `a3` now directly adds `x` and `ConstInt32(3)`!
    Assert(g.Input(a3, 0) == x && g.Op(g.Input(a3, 1)) == helios_ir.Op.ConstInt32 && g.NodeAt(g.Input(a3, 1)).imm == 3)
    // `ca2` still reads `ca1` (never reassociated).
    Assert(g.Input(ca2, 0) == ca1)
    // `eq_self` folded to ConstBit(1), `eq_incompat` folded to ConstBit(0), `eq_bool` stayed TaggedEq!
    Assert(g.Op(eq_self) == helios_ir.Op.ConstBit && g.NodeAt(eq_self).imm == 1)
    Assert(g.Op(eq_incompat) == helios_ir.Op.ConstBit && g.NodeAt(eq_incompat).imm == 0)
    Assert(g.Op(eq_bool) == helios_ir.Op.TaggedEq)
    try VerifyIrBasic(a, &g)

    // 2. LICM reassociates wrapping `Int32Add(Int32Add(v, inv1), inv2)` -> `Int32Add(v, inv_sum)` in preheader!
    src_re := """
        b0:
          v0 = Param:T #0x4
          v1 = Param:I32 #0x5
          v2 = Param:I32 #0x6
          v3 = ConstInt32:I32 #0x0
          v4 = ConstInt32:I32 #0xa
          v5 = ConstInt32:I32 #0x1
          Jump -> b1
        b1 <- b0, b2:
          v6 = Phi:I32 v3, v11
          v7 = Phi:I32 v3, v10
          v8 = Int32Lt:B v6, v4
          Branch v8 -> b2, b3
        b2 <- b1:
          v9 = Int32Add:I32 v7, v1
          v10 = Int32Add:I32 v9, v2
          v11 = Int32Add:I32 v6, v5
          Jump -> b1
        b3 <- b1:
          v12 = BoxInt32:T v7
          Return v12
        """
    var gre := RngParse(a, src_re)
    var licm := try LoptLicm.New(a, &gre)
    _ = try RunStepped(mut licm, mut gre, DefaultStepBudget)
    Assert(W2aCountOpInBlock(&gre, 0, helios_ir.Op.Int32Add) == 1)
    try VerifyIrBasic(a, &gre)
}

W2aBuildDiamond(a: &Arena): layout.CompileError!helios_ir.Graph from a {
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    b2 := try g.AddBlock()
    b3 := try g.AddBlock()
    cond := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Bit, helios_ir.ParamArg0, helios_ir.NoInputs)
    val := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    _ = try g.SetBranch(b0, cond, b1, b2)
    _ = try g.SetJump(b1, b3)
    _ = try g.SetJump(b2, b3)
    phi := try g.AddPhi(b3, helios_ir.Rep.Tagged)
    try g.SetInput(phi, 0, val)
    try g.SetInput(phi, 1, val)
    _ = try g.SetReturn(b3, phi)
    return g
}

test "W2A Opt 7: LinBranchFold collapses dead branch diamond through unpinned trampolines and respects pinned/distinct phis" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    // Diamond `b0 -> (b1 -> b3, b2 -> b3)` with identical phi inputs on both edges collapses to `b0 -> Jump b3`.
    var g := try W2aBuildDiamond(a)
    var g_pin := try W2aBuildDiamond(a)

    // With `b1` pinned, diamond MUST NOT collapse!
    pinned: [1]helios_ir.BlockId = [1]
    var bp := LinBranchFold.NewWithPinned(a, &g_pin, pinned[..])
    _ = try RunStepped(mut bp, mut g_pin, DefaultStepBudget)
    Assert(bp.changed == 0 && g_pin.Op(g_pin.Terminator(0)) == helios_ir.Op.Branch)

    // Unpinned: diamond collapses to `Jump -> b3` and prunes `b1`/`b2`!
    var bf := LinBranchFold.New(a, &g)
    _ = try RunStepped(mut bf, mut g, DefaultStepBudget)
    Assert(g.Op(g.Terminator(0)) == helios_ir.Op.Jump && g.Succs(0)[0] == 3)
    Assert(g.BlockAt(1).dead && g.BlockAt(2).dead)
    try VerifyIrBasic(a, &g)
}

W2aBuildCaptureCellLoop(a: &Arena, with_extra_chk: bool): layout.CompileError!helios_ir.Graph from a {
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    b2 := try g.AddBlock()
    b3 := try g.AddBlock()
    b4 := try g.AddBlock()
    p0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamClosure, helios_ir.NoInputs)
    cell_w := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    cell_idx := try g.Add(b0, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [cell_w][..])
    c0 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    c1 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    cn := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 3000, helios_ir.NoInputs)
    _ = try g.SetJump(b0, b1)

    phi_i := try g.AddPhi(b1, helios_ir.Rep.Int32)
    cond := try g.Add(b1, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [phi_i, cn][..])
    _ = try g.SetBranch(b1, cond, b2, b4)

    fs_body := try g.InternFrameState(0, 4, helios_ir.NoFrameState, helios_ir.NoReg, [p0, p0, p0, p0, phi_i][..])
    ld := try g.AddImm(b2, helios_ir.Op.LoadField, helios_ir.Rep.Tagged, u64(layout.CaptureCellValue), [cell_idx][..])
    try g.SetLocs(ld, helios_ir.LocSet.Field(0, Trunc[u32](layout.CaptureCellValue)))
    tt := try g.AddImm(b2, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Int32)), [ld][..])
    tg := try g.Add(b2, helios_ir.Op.Guard, helios_ir.Rep.None, [tt][..])
    try g.SetCheckKind(tg, helios_ir.CheckKind.Int32)
    try g.SetFrameState(tg, fs_body)
    unb := try g.Add(b2, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [ld][..])
    n_next := try g.Add(b2, helios_ir.Op.Int32AddChecked, helios_ir.Rep.Int32, [unb, c1][..])
    try g.SetCheckKind(n_next, helios_ir.CheckKind.NoOverflow)
    try g.SetFrameState(n_next, fs_body)
    boxed := try g.Add(b2, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [n_next][..])
    st := try g.AddImm(b2, helios_ir.Op.StoreField, helios_ir.Rep.None, u64(layout.CaptureCellValue), [cell_idx, boxed][..])
    try g.SetFlags(st, helios_ir.StoreBarrier)
    try g.SetLocs(st, helios_ir.LocSet.Field(0, Trunc[u32](layout.CaptureCellValue)))
    _ = try g.SetJump(b2, b3)

    stg := try g.AddImm(b3, helios_ir.Op.StoreGlobal, helios_ir.Rep.None, 0, [boxed][..])
    try g.SetLocs(stg, helios_ir.LocSet.Globals())
    if with_extra_chk {
        extra_chk := try g.AddImm(b3, helios_ir.Op.CheckTag, helios_ir.Rep.None, u64(u8(helios_ir.TagKind.Object)), [p0][..])
        try g.SetFrameState(extra_chk, fs_body)
    }
    i_next := try g.Add(b3, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [phi_i, c1][..])
    fs_poll := try g.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [p0, p0, p0, p0, i_next][..])
    poll := try g.Add(b3, helios_ir.Op.Poll, helios_ir.Rep.None, helios_ir.NoInputs)
    try g.SetLocs(poll, helios_ir.LocSet.Empty())
    try g.SetFrameState(poll, fs_poll)
    _ = try g.SetJump(b3, b1)
    try g.SetInput(phi_i, 0, c0)
    try g.SetInput(phi_i, 1, i_next)

    final_val := try g.AddImm(b4, helios_ir.Op.LoadField, helios_ir.Rep.Tagged, u64(layout.CaptureCellValue), [cell_idx][..])
    try g.SetLocs(final_val, helios_ir.LocSet.Field(0, Trunc[u32](layout.CaptureCellValue)))
    _ = try g.SetReturn(b4, final_val)
    return g
}

test "W2A Opt 8: LoptGlobalSink CaptureCell scalar promotion, chunk-end sinking, J24 check-free guard, and overflow exit" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    var g := try W2aBuildCaptureCellLoop(a, false)
    var orig := try W2aBuildCaptureCellLoop(a, false)
    var gs := try LoptGlobalSink.New(a, &g)
    _ = try RunStepped(mut gs, mut g, DefaultStepBudget)
    Assert(gs.Sunk() == 1)
    // Inner chunk blocks `b2`/`b3` have ZERO LoadField, ZERO StoreField, ZERO StoreGlobal, ZERO checks!
    Assert(W2aCountOpInBlock(&g, 2, helios_ir.Op.LoadField) == 0)
    Assert(W2aCountOpInBlock(&g, 2, helios_ir.Op.StoreField) == 0)
    Assert(W2aCountOpInBlock(&g, 2, helios_ir.Op.Int32AddChecked) == 0)
    Assert(W2aCountOpInBlock(&g, 3, helios_ir.Op.StoreGlobal) == 0)
    try VerifyIrBasic(a, &g)

    // Interpreter verification 1: normal completion (cell = 10 -> 3010, global #0 = 3010).
    inputs := HtInputs(HtObj(1), HtW(0))
    var m1 := try Model.New(a, 17, 200_000)
    var m2 := try Model.New(a, 17, 200_000)
    cell_locs := helios_ir.LocSet.Field(0, Trunc[u32](layout.CaptureCellValue))
    try m1.Write(ModelClass.Field, 1, u64(layout.CaptureCellValue), cell_locs, HtW(10))
    try m2.Write(ModelClass.Field, 1, u64(layout.CaptureCellValue), cell_locs, HtW(10))
    o1 := try Run(a, &orig, inputs[..], mut m1)
    o2 := try Run(a, &g, inputs[..], mut m2)
    Assert(o1.kind == OutcomeKind.Returned && o1.value == HtW(3010))
    Assert(o1.Same(&o2) && m1.SameState(&m2))

    // Interpreter verification 2: overflow near INT32_MAX triggers chunk_prep `Hoist` exit cleanly with untouched chunk!
    var mo1 := try Model.New(a, 17, 200_000)
    try mo1.Write(ModelClass.Field, 1, u64(layout.CaptureCellValue), cell_locs, HtW(2147483000))
    oo := try Run(a, &g, inputs[..], mut mo1)
    Assert(oo.kind == OutcomeKind.Exited && oo.check == helios_ir.CheckKind.Hoist)

    // Negative J24 test: adding an extra `Effect.Check` inside `b3` MUST prevent `CaptureCell` sinking!
    var gj := try W2aBuildCaptureCellLoop(a, true)
    var gsj := try LoptGlobalSink.New(a, &gj)
    _ = try RunStepped(mut gsj, mut gj, DefaultStepBudget)
    Assert(W2aCountOpInBlock(&gj, 2, helios_ir.Op.StoreField) == 1)
}

test "W2A Opt 9: LoptOverflow proves secondary basic IV via non-wrapping primary trip count and rejects wrapping/overflowing cases" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    // Positive: `i` counts `0..100000` step 1 (non-wrapping); secondary IV `n` starts at 0, steps by +1 checked -> proves!
    src_ok := """
        b0:
          v0 = Param:T #0x4
          v1 = ConstInt32:I32 #0x0
          v2 = ConstInt32:I32 #0x1
          v3 = ConstInt32:I32 #0x186a0
          Jump -> b1
        b1 <- b0, b2:
          v4 = Phi:I32 v1, v9
          v5 = Phi:I32 v1, v8
          v6 = Int32Lt:B v4, v3
          Branch v6 -> b2, b3
        b2 <- b1:
          v8 = Int32AddChecked:I32 v5, v2 !NoOverflow @fs0
          v9 = Int32Add:I32 v4, v2
          Jump -> b1
        b3 <- b1:
          v10 = BoxInt32:T v5
          Return v10
        fs0 = 0 0 - - [v0, v0, v0, v0, v4]
        """
    var g_ok := RngParse(a, src_ok)
    var ov_ok := try LoptOverflow.New(a, &g_ok)
    _ = try RunStepped(mut ov_ok, mut g_ok, DefaultStepBudget)
    Assert(ov_ok.Removed() == 1 && P4CountOp(&g_ok, helios_ir.Op.Int32AddChecked) == 0)

    // Negative 1: primary IV `i < 2147483647` with wrapping `step = 2` CAN wrap -> MUST NOT remove secondary IV check!
    src_wrap := """
        b0:
          v0 = Param:T #0x4
          v1 = ConstInt32:I32 #0x0
          v2 = ConstInt32:I32 #0x1
          v11 = ConstInt32:I32 #0x2
          v3 = ConstInt32:I32 #0x7fffffff
          Jump -> b1
        b1 <- b0, b2:
          v4 = Phi:I32 v1, v9
          v5 = Phi:I32 v1, v8
          v6 = Int32Lt:B v4, v3
          Branch v6 -> b2, b3
        b2 <- b1:
          v8 = Int32AddChecked:I32 v5, v2 !NoOverflow @fs0
          v9 = Int32Add:I32 v4, v11
          Jump -> b1
        b3 <- b1:
          v10 = BoxInt32:T v5
          Return v10
        fs0 = 0 0 - - [v0, v0, v0, v0, v4]
        """
    var g_wrap := RngParse(a, src_wrap)
    var ov_wrap := try LoptOverflow.New(a, &g_wrap)
    _ = try RunStepped(mut ov_wrap, mut g_wrap, DefaultStepBudget)
    Assert(ov_wrap.Removed() == 0 && P4CountOp(&g_wrap, helios_ir.Op.Int32AddChecked) == 1)

    // Negative 2: `n` starts near INT32_MAX (2147480000) -> `n + 100000` overflows -> MUST NOT remove!
    src_hi := """
        b0:
          v0 = Param:T #0x4
          v1 = ConstInt32:I32 #0x0
          v12 = ConstInt32:I32 #0x7ffff1b0
          v2 = ConstInt32:I32 #0x1
          v3 = ConstInt32:I32 #0x186a0
          Jump -> b1
        b1 <- b0, b2:
          v4 = Phi:I32 v1, v9
          v5 = Phi:I32 v12, v8
          v6 = Int32Lt:B v4, v3
          Branch v6 -> b2, b3
        b2 <- b1:
          v8 = Int32AddChecked:I32 v5, v2 !NoOverflow @fs0
          v9 = Int32Add:I32 v4, v2
          Jump -> b1
        b3 <- b1:
          v10 = BoxInt32:T v5
          Return v10
        fs0 = 0 0 - - [v0, v0, v0, v0, v4]
        """
    var g_hi := RngParse(a, src_hi)
    var ov_hi := try LoptOverflow.New(a, &g_hi)
    _ = try RunStepped(mut ov_hi, mut g_hi, DefaultStepBudget)
    Assert(ov_hi.Removed() == 0 && P4CountOp(&g_hi, helios_ir.Op.Int32AddChecked) == 1)
}

test "W2A review [B2]: LoptGlobalSink refuses Poll strip-mining when latch_vals are invariant or duplicated across header phis" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    // Case A: invariant `latch_val` (`h_x = Phi(c10, c20)` where `c20` is loop-invariant).
    var g_inv := helios_ir.Graph.New(a)
    ab0 := try g_inv.AddBlock()
    ab1 := try g_inv.AddBlock()
    ab2 := try g_inv.AddBlock()
    ab3 := try g_inv.AddBlock()
    ap0 := try g_inv.AddImm(ab0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    ac0 := try g_inv.AddImm(ab0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    ac1 := try g_inv.AddImm(ab0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    acn := try g_inv.AddImm(ab0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 10000, helios_ir.NoInputs)
    ac10 := try g_inv.AddImm(ab0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 10, helios_ir.NoInputs)
    ac20 := try g_inv.AddImm(ab0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 20, helios_ir.NoInputs)
    _ = try g_inv.SetJump(ab0, ab1)
    ah_i := try g_inv.AddPhi(ab1, helios_ir.Rep.Int32)
    ah_x := try g_inv.AddPhi(ab1, helios_ir.Rep.Int32)
    acond := try g_inv.Add(ab1, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [ah_i, acn][..])
    _ = try g_inv.SetBranch(ab1, acond, ab2, ab3)
    ai_next := try g_inv.Add(ab2, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [ah_i, ac1][..])
    abx := try g_inv.Add(ab2, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [ai_next][..])
    ast := try g_inv.AddImm(ab2, helios_ir.Op.StoreGlobal, helios_ir.Rep.None, 1, [abx][..])
    try g_inv.SetLocs(ast, helios_ir.LocSet.Globals())
    afs := try g_inv.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [ap0, ap0, ap0, ap0, ai_next, ac20][..])
    apoll := try g_inv.Add(ab2, helios_ir.Op.Poll, helios_ir.Rep.None, helios_ir.NoInputs)
    try g_inv.SetFrameState(apoll, afs)
    _ = try g_inv.SetJump(ab2, ab1)
    try g_inv.SetInputs(ah_i, [ac0, ai_next][..])
    try g_inv.SetInputs(ah_x, [ac10, ac20][..])
    _ = try g_inv.SetReturn(ab3, try g_inv.Add(ab3, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [ah_x][..]))
    var sink_inv := try LoptGlobalSink.New(a, &g_inv)
    _ = try RunStepped(mut sink_inv, mut g_inv, DefaultStepBudget)
    Assert(sink_inv.Sunk() == 0)

    // Case B: two distinct header phis share the same back-edge `latch_val` (`bh_a` and `bh_b` both take `bi_next`).
    var g_dup := helios_ir.Graph.New(a)
    bb0 := try g_dup.AddBlock()
    bb1 := try g_dup.AddBlock()
    bb2 := try g_dup.AddBlock()
    bb3 := try g_dup.AddBlock()
    bp0 := try g_dup.AddImm(bb0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    bc0 := try g_dup.AddImm(bb0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    bc1 := try g_dup.AddImm(bb0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    bcn := try g_dup.AddImm(bb0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 10000, helios_ir.NoInputs)
    bc10 := try g_dup.AddImm(bb0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 10, helios_ir.NoInputs)
    bc20 := try g_dup.AddImm(bb0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 20, helios_ir.NoInputs)
    _ = try g_dup.SetJump(bb0, bb1)
    bh_i := try g_dup.AddPhi(bb1, helios_ir.Rep.Int32)
    bh_a := try g_dup.AddPhi(bb1, helios_ir.Rep.Int32)
    bh_b := try g_dup.AddPhi(bb1, helios_ir.Rep.Int32)
    bcond := try g_dup.Add(bb1, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [bh_i, bcn][..])
    _ = try g_dup.SetBranch(bb1, bcond, bb2, bb3)
    bi_next := try g_dup.Add(bb2, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [bh_i, bc1][..])
    bbx := try g_dup.Add(bb2, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [bi_next][..])
    bst := try g_dup.AddImm(bb2, helios_ir.Op.StoreGlobal, helios_ir.Rep.None, 1, [bbx][..])
    try g_dup.SetLocs(bst, helios_ir.LocSet.Globals())
    bfs := try g_dup.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [bp0, bp0, bp0, bp0, bi_next][..])
    bpoll := try g_dup.Add(bb2, helios_ir.Op.Poll, helios_ir.Rep.None, helios_ir.NoInputs)
    try g_dup.SetFrameState(bpoll, bfs)
    _ = try g_dup.SetJump(bb2, bb1)
    try g_dup.SetInputs(bh_i, [bc0, bi_next][..])
    try g_dup.SetInputs(bh_a, [bc10, bi_next][..])
    try g_dup.SetInputs(bh_b, [bc20, bi_next][..])
    bsum := try g_dup.Add(bb3, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [bh_a, bh_b][..])
    _ = try g_dup.SetReturn(bb3, try g_dup.Add(bb3, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [bsum][..]))
    var sink_dup := try LoptGlobalSink.New(a, &g_dup)
    _ = try RunStepped(mut sink_dup, mut g_dup, DefaultStepBudget)
    Assert(sink_dup.Sunk() == 0)
}

test "W2A review [B3]: LoptGlobalSink refuses moving inlined-frame Poll outside its InlineFrame entry (J25)" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    // Case 0: `Poll` has `parent != NoFrameState` (`fs_in -> fs_out`).
    // Case 1: `Poll` has non-zero `code` (`code = 2`, `parent = NoFrameState`).
    for c in 0..2 {
        var g := helios_ir.Graph.New(a)
        b0 := try g.AddBlock()
        b1 := try g.AddBlock()
        b2 := try g.AddBlock()
        b3 := try g.AddBlock()
        p0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
        c0 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
        c1 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
        cn := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 10000, helios_ir.NoInputs)
        _ = try g.SetJump(b0, b1)
        h_i := try g.AddPhi(b1, helios_ir.Rep.Int32)
        cond := try g.Add(b1, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [h_i, cn][..])
        _ = try g.SetBranch(b1, cond, b2, b3)
        i_next := try g.Add(b2, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [h_i, c1][..])
        bx := try g.Add(b2, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [i_next][..])
        st := try g.AddImm(b2, helios_ir.Op.StoreGlobal, helios_ir.Rep.None, 1, [bx][..])
        try g.SetLocs(st, helios_ir.LocSet.Globals())
        fs_poll := if c == 0 {
            fs_out := try g.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [p0, p0, p0, p0, i_next][..])
            try g.InternFrameState(1, 4, fs_out, helios_ir.NoReg, [p0, p0, p0, p0, i_next][..])
        } else {
            try g.InternFrameState(2, 0, helios_ir.NoFrameState, helios_ir.NoReg, [p0, p0, p0, p0, i_next][..])
        }
        poll := try g.Add(b2, helios_ir.Op.Poll, helios_ir.Rep.None, helios_ir.NoInputs)
        try g.SetFrameState(poll, fs_poll)
        _ = try g.SetJump(b2, b1)
        try g.SetInputs(h_i, [c0, i_next][..])
        _ = try g.SetReturn(b3, try g.Add(b3, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [h_i][..]))
        var sink := try LoptGlobalSink.New(a, &g)
        _ = try RunStepped(mut sink, mut g, DefaultStepBudget)
        Assert(sink.Sunk() == 0)
    }
}

test "W2A review [B4]: SinkMatchCaptureCell rejects shared-mem flags, mismatched locs, and multi-use/unpaired TagTest" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    cell_off := u64(layout.CaptureCellValue)
    cell_locs := helios_ir.LocSet.Field(0, Trunc[u32](layout.CaptureCellValue))

    // Subcase 0: `LoadSharedMem` flag on load -> must NOT promote.
    // Subcase 1: `StoreSharedStruct` flag on store -> must NOT promote.
    // Subcase 2: mismatched `LocSet.Fields` on load -> must NOT promote.
    // Subcase 3: `TagTest` has extra live user (`BoxBit`) -> must NOT promote/delete `TagTest`.
    // Subcase 4: `TagTest` has NO matching `Guard` (`tag_check == NoNode`) -> must NOT promote/delete `TagTest`.
    for sub in 0..5 {
        var g := helios_ir.Graph.New(a)
        b0 := try g.AddBlock()
        b1 := try g.AddBlock()
        b2 := try g.AddBlock()
        b3 := try g.AddBlock()
        cell_t := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
        cell_idx := try g.Add(b0, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [cell_t][..])
        n_t := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
        n := try g.Add(b0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [n_t][..])
        c0 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
        c1 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
        _ = try g.SetJump(b0, b1)

        h_i := try g.AddPhi(b1, helios_ir.Rep.Int32)
        cond := try g.Add(b1, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [h_i, n][..])
        _ = try g.SetBranch(b1, cond, b2, b3)

        ld := try g.AddImm(b2, helios_ir.Op.LoadField, helios_ir.Rep.Tagged, cell_off, [cell_idx][..])
        try g.SetLocs(ld, if sub == 2 { helios_ir.LocSet.Unknown() } else { cell_locs })
        if sub == 0 {
            try g.SetFlags(ld, helios_ir.LoadSharedMem)
        }
        var tt := helios_ir.NoNode
        if sub == 3 || sub == 4 {
            tt = try g.AddImm(b2, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Int32)), [ld][..])
        }
        un := try g.Add(b2, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [ld][..])
        nxt := try g.Add(b2, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [un, c1][..])
        bx := try g.Add(b2, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [nxt][..])
        st := try g.AddImm(b2, helios_ir.Op.StoreField, helios_ir.Rep.None, cell_off, [cell_idx, bx][..])
        try g.SetLocs(st, cell_locs)
        try g.SetFlags(st, if sub == 1 { helios_ir.StoreBarrier | helios_ir.StoreSharedStruct } else { helios_ir.StoreBarrier })
        i_next := try g.Add(b2, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [h_i, c1][..])
        fs := try g.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [cell_t, cell_t, cell_t, cell_t, i_next][..])
        if sub == 3 {
            gd := try g.Add(b2, helios_ir.Op.Guard, helios_ir.Rep.None, [tt][..])
            try g.SetCheckKind(gd, helios_ir.CheckKind.Int32)
            try g.SetFrameState(gd, fs)
            // Extra live user of `tt`: `BoxBit(tt)` stored to global 2.
            bb := try g.Add(b2, helios_ir.Op.BoxBit, helios_ir.Rep.Tagged, [tt][..])
            sg := try g.AddImm(b2, helios_ir.Op.StoreGlobal, helios_ir.Rep.None, 2, [bb][..])
            try g.SetLocs(sg, helios_ir.LocSet.Globals())
        }
        poll := try g.Add(b2, helios_ir.Op.Poll, helios_ir.Rep.None, helios_ir.NoInputs)
        try g.SetFrameState(poll, fs)
        _ = try g.SetJump(b2, b1)
        try g.SetInputs(h_i, [c0, i_next][..])
        _ = try g.SetReturn(b3, cell_t)

        var sink := try LoptGlobalSink.New(a, &g)
        _ = try RunStepped(mut sink, mut g, DefaultStepBudget)
        // CaptureCell promotion MUST NOT fire: `LoadField` and `StoreField` stay in `b2` (never moved to `chunk_prep`/`outer_latch`).
        Assert(LoptBlockOf(&g, helios_ir.Op.LoadField) == b2)
        Assert(LoptBlockOf(&g, helios_ir.Op.StoreField) == b2)
        if sub == 3 || sub == 4 {
            Assert(P4CountOp(&g, helios_ir.Op.TagTest) == 1)
        }
    }
}

test "W2A review [B5]: TryHoistIndex32Group refuses hoisting unrelated Guard that only mentions eq/bn in its FrameState" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    // Both direct `Word64Eq` -> `Guard` and `Word64Eq` -> `BitNot` -> `Guard` paths: an unrelated `Guard` on a
    // loop-variant condition (`v6`) whose `FrameState` mentions `eq` (or `bn`) MUST NOT be hoisted to `preheader`.
    for with_not in [false, true] {
        var g := helios_ir.Graph.New(a)
        b0 := try g.AddBlock()
        b1 := try g.AddBlock()
        b2 := try g.AddBlock()
        b3 := try g.AddBlock()
        p0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
        elems := try g.Add(b0, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [p0][..])
        c0 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
        c1 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
        c5 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 5, helios_ir.NoInputs)
        c10 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 10, helios_ir.NoInputs)
        _ = try g.SetJump(b0, b1)

        h_i := try g.AddPhi(b1, helios_ir.Rep.Int32)
        fs_hdr := try g.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [p0, p0, p0, p0, h_i][..])
        poll_hdr := try g.Add(b1, helios_ir.Op.Poll, helios_ir.Rep.None, helios_ir.NoInputs)
        try g.SetFrameState(poll_hdr, fs_hdr)
        cond := try g.Add(b1, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [h_i, c10][..])
        _ = try g.SetBranch(b1, cond, b2, b3)

        zw := try g.AddImm(b2, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 0, helios_ir.NoInputs)
        ew := try g.Add(b2, helios_ir.Op.Index32ToWord64, helios_ir.Rep.Word64, [elems][..])
        eq := try g.Add(b2, helios_ir.Op.Word64Eq, helios_ir.Rep.Bit, [ew, zw][..])
        var gcond := eq
        if with_not {
            gcond = try g.Add(b2, helios_ir.Op.BitNot, helios_ir.Rep.Bit, [eq][..])
        }
        fs_ok := try g.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [p0, p0, p0, p0, h_i][..])
        gd_real := try g.Add(b2, helios_ir.Op.Guard, helios_ir.Rep.None, [gcond][..])
        try g.SetCheckKind(gd_real, helios_ir.CheckKind.ElementsKind)
        try g.SetFrameState(gd_real, fs_ok)

        // Unrelated loop-variant guard whose FrameState mentions `gcond` (making it appear in `uses.Users(gcond)`).
        var_cmp := try g.Add(b2, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [h_i, c5][..])
        fs_ref := try g.InternFrameState(0, 4, helios_ir.NoFrameState, helios_ir.NoReg, [p0, p0, p0, p0, gcond][..])
        gd_unrel := try g.Add(b2, helios_ir.Op.Guard, helios_ir.Rep.None, [var_cmp][..])
        try g.SetCheckKind(gd_unrel, helios_ir.CheckKind.Int32)
        try g.SetFrameState(gd_unrel, fs_ref)

        i_next := try g.Add(b2, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [h_i, c1][..])
        _ = try g.SetJump(b2, b1)
        try g.SetInputs(h_i, [c0, i_next][..])
        _ = try g.SetReturn(b3, p0)

        var licm := try LoptLicm.New(a, &g)
        _ = try RunStepped(mut licm, mut g, DefaultStepBudget)
        // Neither `Index32ToWord64` nor the unrelated loop-variant `gd_unrel` may move to `b0`!
        Assert(g.NodeAt(ew).block == b2)
        Assert(g.NodeAt(gd_unrel).block == b2)
    }
}
