// Lane x86-64 codegen tests (`engine/jit/helios_x64`):
// 1. `PipeEmitStringConcatFast`: zero RIP-relative constant-pool loads (`bytes.Len == code_len`) +
// inline 32B/40B `FormFlat` nursery bump (`cmova`, masked word shifts) and `FormRope` fast path
// 2. O2 PEA loop-carried virtual object phi WITH live `Poll` & `Guard` FrameStates compiles end-to-end
// with valid stack maps and exit descriptors
// 3. O2 `before_term_test` `exc_block` sentinel merge (`prop-get-mega` pattern) compiles cleanly

import helios
import helios_ir
import layout
import oct_front.spectrum.sem
import oct_heap.word
import oct_platform.cpu

W3dFindRtIndex(name: str): layout.CompileError!u64 {
    for i in 0..sem.RtEffects.Len() {
        if sem.RtEffects[i].name == name {
            return Trunc[u64](i)
        }
    }
    fail layout.CompileError.Internal()
}

test "W3D x64 StringConcat: zero constant-pool RIP loads plus inline 32B/40B FormFlat and FormRope fast paths" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    rt_concat := try W3dFindRtIndex("StringConcat")

    for mode in [helios.PipelineMode.O1, helios.PipelineMode.O2] {
        var g := helios_ir.Graph.New(a)
        b0 := try g.AddBlock()
        p_argc := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArgc, helios_ir.NoInputs)
        p0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
        p1 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
        s0 := try g.Add(b0, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [p0][..])
        s1 := try g.Add(b0, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [p1][..])
        fs0 := try g.InternFrameState(0, 4, helios_ir.NoFrameState, helios_ir.NoReg, [p0, p_argc, p0, p0, p1][..])
        cat := try g.AddImm(b0, helios_ir.Op.CallRuntime, helios_ir.Rep.Tagged, rt_concat, [s0, s1][..])
        try g.SetFlags(cat, helios_ir.CallMayCollect | helios_ir.CallMayThrow)
        try g.SetLocs(cat, helios_ir.LocSet.Empty())
        try g.SetFrameState(cat, fs0)
        _ = try g.SetReturn(b0, cat)

        empty := helios.ReprLedger.Empty()
        opts := O12bOpts(mode, cpu.FeatureSet.Baseline, 50, false).base
        art := try CompileGraphPipeline(a, mut g, &empty, opts)
        try PipeVerifyArtifact(sys, a, &art, false)
        // Zero `Const64` constant-pool entries: the trailing literal pool holds ONLY `Abs64` call-target relocations
        // (all 7 RIP-relative `Const64` loads were eliminated from `PipeEmitStringConcatFast`!).
        Assert(art.code_len > 0)
        pool_start := (art.code_len + 31) & ~31
        pool_bytes := if art.bytes.Len() > pool_start { art.bytes.Len() - pool_start } else { 0 }
        var pool_relocs := 0
        for r in art.relocs {
            if int(r.at) >= pool_start {
                pool_relocs += 1
            }
        }
        Assert(pool_bytes == pool_relocs * 8)
        // Immediate 64-bit word0/tag templates (`movabs`), branchless 32B/40B `cmova`, and masked word shifts present.
        Assert(O12bHasMnemonic(sys, art.Text(), "movabs"))
        Assert(O12bHasMnemonic(sys, art.Text(), "cmova"))
        Assert(O12bHasMnemonic(sys, art.Text(), "shl"))
        Assert(O12bHasMnemonic(sys, art.Text(), "shr"))
    }
}

test "W3D x64 O2 PEA: loop-carried virtual object phi with live Poll and Guard FrameStates compiles cleanly" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    b2 := try g.AddBlock()
    b3 := try g.AddBlock()

    p_argc := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArgc, helios_ir.NoInputs)
    p0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    k0 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 0, helios_ir.NoInputs)
    k1 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    k10 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 10, helios_ir.NoInputs)
    w0 := try g.Add(b0, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [k0][..])
    w_null := try g.AddImm(b0, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.Null, helios_ir.NoInputs)
    o0 := try g.AddImm(b0, helios_ir.Op.AllocObject, helios_ir.Rep.Index32, 0x64, helios_ir.NoInputs)
    st0x := try g.AddImm(b0, helios_ir.Op.StoreField, helios_ir.Rep.None, 16, [o0, w0][..])
    try g.SetFlags(st0x, helios_ir.StoreInit)
    try g.SetLocs(st0x, helios_ir.LocSet(bits: 1))
    st0y := try g.AddImm(b0, helios_ir.Op.StoreField, helios_ir.Rep.None, 24, [o0, w0][..])
    try g.SetFlags(st0y, helios_ir.StoreInit)
    try g.SetLocs(st0y, helios_ir.LocSet(bits: 1))
    box0 := try g.AddImm(helios_ir.NoBlock, helios_ir.Op.BoxIndex, helios_ir.Rep.Tagged, u64(u8(helios_ir.TagKind.Object)), [o0][..])
    _ = try g.SetJump(b0, b1)

    ph_i := try g.AddPhi(b1, helios_ir.Rep.Int32)
    ph_o := try g.AddPhi(b1, helios_ir.Rep.Tagged)
    try g.SetInput(ph_i, 0, k1)
    try g.SetInput(ph_o, 0, box0)
    lt := try g.Add(b1, helios_ir.Op.Int32Lt, helios_ir.Rep.Bit, [ph_i, k10][..])
    _ = try g.SetBranch(b1, lt, b2, b3)

    fs_hdr := try g.InternFrameState(0, 8, helios_ir.NoFrameState, helios_ir.NoReg, [p0, p_argc, p0, p0, ph_o][..])
    poll := try g.Add(b2, helios_ir.Op.Poll, helios_ir.Rep.None, helios_ir.NoInputs)
    try g.SetFlags(poll, helios_ir.CallMayCollect)
    try g.SetFrameState(poll, fs_hdr)
    is_null := try g.Add(b2, helios_ir.Op.TaggedEq, helios_ir.Rep.Bit, [ph_o, w_null][..])
    y_val := try g.Add(b2, helios_ir.Op.Select, helios_ir.Rep.Int32, [is_null, k0, k1][..])
    wi := try g.Add(b2, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [ph_i][..])
    wy := try g.Add(b2, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [y_val][..])
    o1 := try g.AddImm(b2, helios_ir.Op.AllocObject, helios_ir.Rep.Index32, 0x64, helios_ir.NoInputs)
    st1x := try g.AddImm(b2, helios_ir.Op.StoreField, helios_ir.Rep.None, 16, [o1, wi][..])
    try g.SetFlags(st1x, helios_ir.StoreInit)
    try g.SetLocs(st1x, helios_ir.LocSet(bits: 1))
    st1y := try g.AddImm(b2, helios_ir.Op.StoreField, helios_ir.Rep.None, 24, [o1, wy][..])
    try g.SetFlags(st1y, helios_ir.StoreInit)
    try g.SetLocs(st1y, helios_ir.LocSet(bits: 1))
    box1 := try g.AddImm(helios_ir.NoBlock, helios_ir.Op.BoxIndex, helios_ir.Rep.Tagged, u64(u8(helios_ir.TagKind.Object)), [o1][..])
    fs_body := try g.InternFrameState(0, 16, helios_ir.NoFrameState, helios_ir.NoReg, [p0, p_argc, p0, p0, box1][..])
    tt := try g.AddImm(b2, helios_ir.Op.TagTest, helios_ir.Rep.Bit, u64(u8(helios_ir.TagKind.Int32)), [p0][..])
    grd := try g.Add(b2, helios_ir.Op.Guard, helios_ir.Rep.None, [tt][..])
    try g.SetCheckKind(grd, helios_ir.CheckKind.Int32)
    try g.SetFrameState(grd, fs_body)
    nxt := try g.Add(b2, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, [ph_i, k1][..])
    _ = try g.SetJump(b2, b1)
    try g.SetInput(ph_i, 1, nxt)
    try g.SetInput(ph_o, 1, box1)

    u_o := try g.Add(b3, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [ph_o][..])
    ld := try g.AddImm(b3, helios_ir.Op.LoadField, helios_ir.Rep.Tagged, 16, [u_o][..])
    try g.SetLocs(ld, helios_ir.LocSet(bits: 1))
    _ = try g.SetReturn(b3, ld)

    empty := helios.ReprLedger.Empty()
    opts := O12bOpts(helios.PipelineMode.O2, cpu.FeatureSet.Baseline, 51, false).base
    art := try CompileGraphPipeline(a, mut g, &empty, opts)
    try PipeVerifyArtifact(sys, a, &art, false)
    Assert(art.code_len > 0 && art.exit_count >= 1)
}

test "W3D x64 O2 PEA: prop-get-mega before_term_test sentinel merge compiles cleanly" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    rt_concat := try W3dFindRtIndex("StringConcat")

    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    b1 := try g.AddBlock()
    b_ok := try g.AddBlock()
    b_out := try g.AddBlock()
    b_term := try g.AddBlock()
    b_exc := try g.AddBlock()

    p_argc := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArgc, helios_ir.NoInputs)
    p0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    p1 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    k42 := try g.AddImm(b0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 42, helios_ir.NoInputs)
    w42 := try g.Add(b0, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, [k42][..])
    k_sent := try g.AddImm(b0, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.Exc, helios_ir.NoInputs)
    k_term := try g.AddImm(b0, helios_ir.Op.ConstTagged, helios_ir.Rep.Tagged, word.Term, helios_ir.NoInputs)
    s0 := try g.Add(b0, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [p0][..])
    s1 := try g.Add(b0, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, [p1][..])

    obj := try g.AddImm(b0, helios_ir.Op.AllocObject, helios_ir.Rep.Index32, 0x64, helios_ir.NoInputs)
    st := try g.AddImm(b0, helios_ir.Op.StoreField, helios_ir.Rep.None, 16, [obj, w42][..])
    try g.SetFlags(st, helios_ir.StoreInit)
    try g.SetLocs(st, helios_ir.LocSet(bits: 1))
    obj_box := try g.AddImm(helios_ir.NoBlock, helios_ir.Op.BoxIndex, helios_ir.Rep.Tagged, u64(u8(helios_ir.TagKind.Object)), [obj][..])

    fs0 := try g.InternFrameState(0, 10, helios_ir.NoFrameState, helios_ir.NoReg, [p0, p_argc, p0, p0, p1][..])
    c1 := try g.AddImm(b0, helios_ir.Op.CallRuntime, helios_ir.Rep.Tagged, rt_concat, [s0, s1][..])
    try g.SetFlags(c1, helios_ir.CallMayCollect | helios_ir.CallMayThrow)
    try g.SetLocs(c1, helios_ir.LocSet.Empty())
    try g.SetFrameState(c1, fs0)
    eq1 := try g.Add(b0, helios_ir.Op.TaggedEq, helios_ir.Rep.Bit, [c1, k_sent][..])
    _ = try g.SetBranch(b0, eq1, b_out, b1)

    c2 := try g.Add(b1, helios_ir.Op.CallJs, helios_ir.Rep.Tagged, [p1, p0, obj_box][..])
    try g.SetFlags(c2, helios_ir.CallMayCollect | helios_ir.CallMayThrow | helios_ir.CallMayRunScript)
    try g.SetLocs(c2, helios_ir.LocSet.Unknown())
    try g.SetFrameState(c2, fs0)
    eq2 := try g.Add(b1, helios_ir.Op.TaggedEq, helios_ir.Rep.Bit, [c2, k_sent][..])
    _ = try g.SetBranch(b1, eq2, b_out, b_ok)

    ld_ok := try g.AddImm(b_ok, helios_ir.Op.LoadField, helios_ir.Rep.Tagged, 16, [obj][..])
    try g.SetLocs(ld_ok, helios_ir.LocSet(bits: 1))
    _ = try g.SetReturn(b_ok, ld_ok)

    ph_sent := try g.AddPhi(b_out, helios_ir.Rep.Tagged)
    try g.SetInput(ph_sent, 0, c1)
    try g.SetInput(ph_sent, 1, c2)
    is_term := try g.Add(b_out, helios_ir.Op.TaggedEq, helios_ir.Rep.Bit, [ph_sent, k_term][..])
    _ = try g.SetBranch(b_out, is_term, b_term, b_exc)
    _ = try g.SetReturnSentinel(b_term, helios_ir.SentinelTerm)
    _ = try g.SetReturnSentinel(b_exc, helios_ir.SentinelExc)

    empty := helios.ReprLedger.Empty()
    opts := O12bOpts(helios.PipelineMode.O2, cpu.FeatureSet.Baseline, 52, false).base
    art := try CompileGraphPipeline(a, mut g, &empty, opts)
    try PipeVerifyArtifact(sys, a, &art, false)
    Assert(art.code_len > 0)
}
