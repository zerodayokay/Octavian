// Why: A13 and A36 verifier rows and O1/O2 pipelines must enforce SharedStruct primitive safety and load-once rules.
//
// What: 3 unit tests covering CheckSharedStructA13, CheckSharedLoadA36, and VerifySharedMemPostAlloc.
//
// How: checks dominating primitive CheckTag/Guard proofs pass A13 while unguarded/wrong-order/unsound guards
// fail, checks floating/Pure/unaliased shared loads fail A36, and verifies O1/O2 preserve loads across Atomics.

import helios
import helios_ir
import layout
import oct_heap.word

// Builds a minimal frame state at offset 0 for test guards.
ShMemFs(g: mut helios_ir.Graph, p0: helios_ir.NodeId): layout.CompileError!helios_ir.FrameStateId {
    return try g.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, [p0, p0, p0, p0][..])
}

ShMemCountOp(g: &helios_ir.Graph, op: helios_ir.Op): int {
    var k := 0
    for i in 0..g.NodeCount() {
        n := Trunc[u32](i)
        if helios_ir.IsLiveNode(g, n) && g.Op(n) == op {
            k += 1
        }
    }
    return k
}

ShMemMatches(found: ?SharedMemFinding, want: SharedMemRow, node: helios_ir.NodeId): bool {
    if f := found {
        return f.row == want && f.node == node
    }
    return false
}

test "O12A verify A13: accepts guarded and statically-primitive SharedStruct stores" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    // 1. Dominating `Guard(TagTest(Number) | TagTest(Boolean) | TagTest(Nullish))` before `StoreField(StoreSharedStruct)`.
    var g1 := helios_ir.Graph.New(a)
    b0 := try g1.AddBlock()
    p0 := try g1.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    p1 := try g1.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    fs := try ShMemFs(mut g1, p0)
    obj := try g1.Add(b0, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [p0][..])
    t_num := try g1.AddImm(b0, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Number)), [p1][..])
    t_bool := try g1.AddImm(b0, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Boolean)), [p1][..])
    t_null := try g1.AddImm(b0, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Nullish)), [p1][..])
    or1 := try g1.Add(b0, helios_ir.Op.BitOr, helios_ir.Rep.Bit, [t_num, t_bool][..])
    ok := try g1.Add(b0, helios_ir.Op.BitOr, helios_ir.Rep.Bit, [or1, t_null][..])
    gd := try g1.Add(b0, helios_ir.Op.Guard, helios_ir.Rep.None, [ok][..])
    try g1.SetFrameState(gd, fs)
    try g1.SetCheckKind(gd, helios_ir.CheckKind.CaseMiss)
    st := try g1.AddImm(b0, helios_ir.Op.StoreField, helios_ir.Rep.None, 32, [obj, p1][..])
    try g1.SetLocs(st, helios_ir.LocSet.Field(0, 32).Union(helios_ir.LocSet.TypedArrays()))
    try g1.SetFlags(st, helios_ir.StoreBarrier | helios_ir.StoreSharedStruct)
    _ = try g1.SetReturn(b0, p1)
    Assert((try CheckSharedStructA13(&g1, a)).IsNone())
    try VerifySharedMem(&g1, a)

    // 2. Statically primitive `BoxInt32` and `ConstTagged(word.True)` need no dynamic guard.
    var g2 := helios_ir.Graph.New(a)
    b2 := try g2.AddBlock()
    q0 := try g2.AddImm(b2, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    obj2 := try g2.Add(b2, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [q0][..])
    k42 := try g2.AddImm(b2, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 42, helios_ir.NoInputs)
    b42 := try g2.Add(b2, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [k42][..])
    st1 := try g2.AddImm(b2, helios_ir.Op.StoreField, helios_ir.Rep.None, 32, [obj2, b42][..])
    try g2.SetFlags(st1, helios_ir.StoreBarrier | helios_ir.StoreSharedStruct)
    bt := try g2.AddImm(b2, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.True, helios_ir.NoInputs)
    st2 := try g2.AddImm(b2, helios_ir.Op.StoreField, helios_ir.Rep.None, 40, [obj2, bt][..])
    try g2.SetFlags(st2, helios_ir.StoreBarrier | helios_ir.StoreSharedStruct)
    _ = try g2.SetReturn(b2, bt)
    Assert((try CheckSharedStructA13(&g2, a)).IsNone())
}

test "O12A verify A13: rejects unguarded, post-store, and unsound Object-or-Number SharedStruct stores" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    // 1. Unguarded Param stored into SharedStruct -> A13MissingGuard.
    var g1 := helios_ir.Graph.New(a)
    b1 := try g1.AddBlock()
    p10 := try g1.AddImm(b1, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    p11 := try g1.AddImm(b1, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    obj1 := try g1.Add(b1, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [p10][..])
    st1 := try g1.AddImm(b1, helios_ir.Op.StoreField, helios_ir.Rep.None, 32, [obj1, p11][..])
    try g1.SetFlags(st1, helios_ir.StoreBarrier | helios_ir.StoreSharedStruct)
    _ = try g1.SetReturn(b1, p11)
    Assert(ShMemMatches(try CheckSharedStructA13(&g1, a), SharedMemRow.A13MissingGuard, st1))

    // 2. Guard placed AFTER the store -> A13MissingGuard.
    var g2 := helios_ir.Graph.New(a)
    b2 := try g2.AddBlock()
    p20 := try g2.AddImm(b2, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    p21 := try g2.AddImm(b2, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    fs2 := try ShMemFs(mut g2, p20)
    obj2 := try g2.Add(b2, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [p20][..])
    st2 := try g2.AddImm(b2, helios_ir.Op.StoreField, helios_ir.Rep.None, 32, [obj2, p21][..])
    try g2.SetFlags(st2, helios_ir.StoreBarrier | helios_ir.StoreSharedStruct)
    ck2 := try g2.AddImm(b2, helios_ir.Op.CheckTag, helios_ir.Rep.None, u64(u8(helios_ir.TagKind.Int32)), [p21][..])
    try g2.SetFrameState(ck2, fs2)
    _ = try g2.SetReturn(b2, p21)
    Assert(ShMemMatches(try CheckSharedStructA13(&g2, a), SharedMemRow.A13MissingGuard, st2))

    // 3. Unsound disjunction `TagTest(Object) | TagTest(Number)` -> A13MissingGuard!
    var g3 := helios_ir.Graph.New(a)
    b3 := try g3.AddBlock()
    p30 := try g3.AddImm(b3, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    p31 := try g3.AddImm(b3, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    fs3 := try ShMemFs(mut g3, p30)
    obj3 := try g3.Add(b3, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [p30][..])
    t_obj := try g3.AddImm(b3, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Object)), [p31][..])
    t_num := try g3.AddImm(b3, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Number)), [p31][..])
    bad := try g3.Add(b3, helios_ir.Op.BitOr, helios_ir.Rep.Bit, [t_obj, t_num][..])
    gd3 := try g3.Add(b3, helios_ir.Op.Guard, helios_ir.Rep.None, [bad][..])
    try g3.SetFrameState(gd3, fs3)
    st3 := try g3.AddImm(b3, helios_ir.Op.StoreField, helios_ir.Rep.None, 32, [obj3, p31][..])
    try g3.SetFlags(st3, helios_ir.StoreBarrier | helios_ir.StoreSharedStruct)
    _ = try g3.SetReturn(b3, p31)
    Assert(ShMemMatches(try CheckSharedStructA13(&g3, a), SharedMemRow.A13MissingGuard, st3))
}

test "O12A verify A36: catches missing TypedArrays LocSet; O1 and O2 preserve shared loads across Atomic barrier" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    // 1. Missing TypedArrays LocSet on LoadSharedMem -> A36MissingTypedLocs.
    var g_bad := helios_ir.Graph.New(a)
    bb := try g_bad.AddBlock()
    bp0 := try g_bad.AddImm(bb, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    bobj := try g_bad.Add(bb, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [bp0][..])
    bld := try g_bad.AddImm(bb, helios_ir.Op.LoadField, helios_ir.Rep.Tagged, 32, [bobj][..])
    try g_bad.SetLocs(bld, helios_ir.LocSet.Field(0, 32))
    try g_bad.SetFlags(bld, helios_ir.LoadSharedMem)
    _ = try g_bad.SetReturn(bb, bld)
    Assert(ShMemMatches(try CheckSharedLoadA36(&g_bad, a), SharedMemRow.A36MissingTypedLocs, bld))

    // 2. End-to-end O1 and O2 pipeline check: two LoadSharedMem reads separated by Op.Atomic must BOTH survive
    //    (never CSE'd across the seq-cst barrier!) and pass VerifySharedMemPostAlloc.
    for is_o2 in [false, true] {
        var g := helios_ir.Graph.New(a)
        b0 := try g.AddBlock()
        p0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
        obj := try g.Add(b0, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [p0][..])
        base_w := try g.Add(b0, helios_ir.Op.Index32ToWord64, helios_ir.Rep.Word64, [obj][..])
        off_w := try g.AddImm(b0, helios_ir.Op.ConstWord64, helios_ir.Rep.Word64, 32, helios_ir.NoInputs)
        sh_locs := helios_ir.LocSet.Field(0, 32).Union(helios_ir.LocSet.TypedArrays())

        ld1 := try g.AddImm(b0, helios_ir.Op.LoadField, helios_ir.Rep.Tagged, 32, [obj][..])
        try g.SetLocs(ld1, sh_locs)
        try g.SetFlags(ld1, helios_ir.LoadSharedMem)
        u1 := try g.Add(b0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [ld1][..])

        at := try g.AddImm(b0, helios_ir.Op.Atomic, helios_ir.Rep.Tagged, 0x3000, [base_w, off_w][..])
        try g.SetLocs(at, sh_locs)
        try g.SetFlags(at, helios_ir.LoadSharedMem)

        ld2 := try g.AddImm(b0, helios_ir.Op.LoadField, helios_ir.Rep.Tagged, 32, [obj][..])
        try g.SetLocs(ld2, sh_locs)
        try g.SetFlags(ld2, helios_ir.LoadSharedMem)
        u2 := try g.Add(b0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, [ld2][..])

        sum := try g.Add(b0, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [u1, u2][..])
        res := try g.Add(b0, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [sum][..])
        _ = try g.SetReturn(b0, res)

        ledger := helios.ReprLedger.Empty()
        if !is_o2 {
            pipe := try helios.HeliosO1Run(a, mut g, helios_ir.Abi.Win64, helios.PipelineLimits.O1(), &ledger, helios.DefaultStepBudget)
            Assert(pipe.IsDone())
            Assert(ShMemCountOp(&g, helios_ir.Op.LoadField) == 2)
            try VerifySsa(&g, a)
            try VerifySharedMemPostAlloc(&g, try pipe.Func(), try pipe.Alloc(), a)
        } else {
            pipe := try helios.HeliosO2Run(a, mut g, helios_ir.Abi.Win64, helios.PipelineLimits.O2(), &ledger, helios.DefaultStepBudget)
            Assert(pipe.IsDone())
            Assert(ShMemCountOp(&g, helios_ir.Op.LoadField) == 2)
            try VerifySsa(&g, a)
            try VerifySharedMemPostAlloc(&g, try pipe.Func(), try pipe.Alloc(), a)
        }
    }
}
