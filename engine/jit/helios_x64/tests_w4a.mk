// Lane Helios O2 final x86-64 codegen polish regression tests (`engine/jit/helios_x64`):
// 1. Target 1: Lazy exit rematerialization of FrameState-only `BoxIndex`/`BoxInt32` into cold trampolines,
// dead rematerialized `IselConst` elimination, `Word64ToInt32`/`UnboxInt32` self-mov elision, and
// in-place `IndexClamp` dead-GPR zero (`xor z32, z32; cmp; cmovae` with zero `[rip + 0]` loads)
// 2. Target 2: `LoadPropMega` compile-time `const_realm_id` imm32 + prologue cross-realm & `CxMegaPropTable`
// guard, `r_ent` dead-GPR `ElemBase` preservation across 4x unroll, Way 0 realm-mismatch -> Way 1 fallback,
// and defensive bounds checks (`byte_off <= 0x7FFF_FFFF`, `Const` receiver bounds)
// 3. Target 3: `CallRuntime("StringConcat")` out-of-line `general_path` + `slow_rt` (`HeliosClusterCallRuntime` +
// `SentinelTest` + `PostCallDepCheck` + `smap_sites`), single-branch `shl rax, 30` header check, zero-ext elision
// 4. Target 4: `PipeTryEmitCheckedInPlace` (`add/sub/neg d32, ...; jo fixup_stub` with exact cold inverse restore,
// zero `r11` clobber so `ElemBase` survives `Int32AddChecked` into `StoreElement` in `array-index`)

import helios
import helios_ir
import layout
import masm_x64
import oct_exec.ic
import oct_front.lumen
import oct_front.spectrum.ops
import oct_front.spectrum.sem
import oct_heap.cx
import oct_heap.trusted
import oct_object.cell
import oct_object.elements
import oct_object.shape
import oct_platform.cpu
import oct_platform.vm

W4aCountSubstr(lines: []str, sub: str): int {
    var c := 0
    for l in lines {
        if l.Has(sub) {
            c += 1
        }
    }
    return c
}

// Helper: emits the canonical `prop-get-poly` / `prop-get-mega` counted loop bytecode.
W4aEmitPropLoop(b: mut lumen.CodeBuilder, atom_x: u32, mask: i32): layout.CompileError!(idx_gk: u32, idx_gn: u32) {
    b.SetRegisters(6, 10)
    k_x := b.consts.AddAtom(atom_x, "x") else { fail layout.CompileError.Internal() }
    sl_lt := b.AllocSlot(sem.SlotKind.Compare) else { fail layout.CompileError.Internal() }
    sl_and := b.AllocSlot(sem.SlotKind.Arith) else { fail layout.CompileError.Internal() }
    sl_gk := b.AllocSlot(sem.SlotKind.KeyedProp) else { fail layout.CompileError.Internal() }
    sl_gn := b.AllocSlot(sem.SlotKind.Prop) else { fail layout.CompileError.Internal() }
    sl_add := b.AllocSlot(sem.SlotKind.Arith) else { fail layout.CompileError.Internal() }
    sl_or := b.AllocSlot(sem.SlotKind.Arith) else { fail layout.CompileError.Internal() }
    sl_inc := b.AllocSlot(sem.SlotKind.Arith) else { fail layout.CompileError.Internal() }
    sl_loop := b.AllocSlot(sem.SlotKind.Loop) else { fail layout.CompileError.Internal() }
    l_hdr := b.NewLabel() else { fail layout.CompileError.Internal() }
    l_exit := b.NewLabel() else { fail layout.CompileError.Internal() }
    _ = b.Emit(ops.Op.LdInt, &[lumen.OpReg(2), lumen.OpImm(0)]) else { fail layout.CompileError.Internal() }
    _ = b.Emit(ops.Op.LdInt, &[lumen.OpReg(3), lumen.OpImm(0)]) else { fail layout.CompileError.Internal() }
    b.BindLabel(l_hdr) else { fail layout.CompileError.Internal() }
    _ = b.Emit(ops.Op.LdInt, &[lumen.OpReg(4), lumen.OpImm(1000000)]) else { fail layout.CompileError.Internal() }
    _ = b.Emit(ops.Op.Lt, &[lumen.OpReg(4), lumen.OpReg(3), lumen.OpReg(4), lumen.OpSlot(sl_lt)]) else { fail layout.CompileError.Internal() }
    _ = b.EmitCondJump(ops.Op.JmpFalse, 4, l_exit) else { fail layout.CompileError.Internal() }
    _ = b.Emit(ops.Op.LdInt, &[lumen.OpReg(6), lumen.OpImm(mask)]) else { fail layout.CompileError.Internal() }
    _ = b.Emit(ops.Op.BitAnd, &[lumen.OpReg(6), lumen.OpReg(3), lumen.OpReg(6), lumen.OpSlot(sl_and)]) else { fail layout.CompileError.Internal() }
    idx_gk := b.Emit(ops.Op.GetKeyed, &[lumen.OpReg(5), lumen.OpReg(1), lumen.OpReg(6), lumen.OpSlot(sl_gk)]) else { fail layout.CompileError.Internal() }
    idx_gn := b.Emit(ops.Op.GetNamed, &[lumen.OpReg(5), lumen.OpReg(5), lumen.OpConst(k_x), lumen.OpSlot(sl_gn)]) else { fail layout.CompileError.Internal() }
    _ = b.Emit(ops.Op.Add, &[lumen.OpReg(4), lumen.OpReg(2), lumen.OpReg(5), lumen.OpSlot(sl_add)]) else { fail layout.CompileError.Internal() }
    _ = b.Emit(ops.Op.LdInt, &[lumen.OpReg(5), lumen.OpImm(0)]) else { fail layout.CompileError.Internal() }
    _ = b.Emit(ops.Op.BitOr, &[lumen.OpReg(2), lumen.OpReg(4), lumen.OpReg(5), lumen.OpSlot(sl_or)]) else { fail layout.CompileError.Internal() }
    _ = b.Emit(ops.Op.Inc, &[lumen.OpReg(3), lumen.OpReg(3), lumen.OpSlot(sl_inc)]) else { fail layout.CompileError.Internal() }
    _ = b.EmitLoop(l_hdr, sl_loop) else { fail layout.CompileError.Internal() }
    b.BindLabel(l_exit) else { fail layout.CompileError.Internal() }
    _ = b.Emit(ops.Op.Return, &[lumen.OpReg(2)]) else { fail layout.CompileError.Internal() }
    return (idx_gk: idx_gk, idx_gn: idx_gn)
}

test "W4A Target 1: lazy BoxIndex sinking, dead IselConst, UnboxInt32/Word64ToInt32 elision, and dead-GPR IndexClamp" (sys: &System) {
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

    var arr_key := O12bMakeRoot(cell.InstanceArray, 0)
    arr_key.internal_words = 1
    sh_arr := try ss.GetOrCreateRootShape(none, arr_key)
    sh0 := try ss.GetOrCreateRootShape(none, O12bMakeRoot(shape.InstanceOrdinary, 4))
    sh1 := try ss.AddDataProperty(sh0, 11, shape.AttrDefaultData)
    sh2 := try ss.AddDataProperty(sh1, 12, shape.AttrDefaultData)
    sh3 := try ss.AddDataProperty(sh2, 13, shape.AttrDefaultData)
    atom_x: u32 = 100
    sids: [4]u32 = [
        try ss.AddDataProperty(sh0, atom_x, shape.AttrDefaultData),
        try ss.AddDataProperty(sh1, atom_x, shape.AttrDefaultData),
        try ss.AddDataProperty(sh2, atom_x, shape.AttrDefaultData),
        try ss.AddDataProperty(sh3, atom_x, shape.AttrDefaultData),
    ]
    offs: [4]u32 = [16, 24, 32, 40]

    // Eight slots keep four distinct checks inside the unrolled
    // body. Four slots allow the reads to move to the preheader.
    for mask in [i32(7), i32(3)] {
        var b_p := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 1)
        (idx_gk: idx_gk, idx_gn: idx_gn) := try W4aEmitPropLoop(mut b_p, atom_x, mask)
        rec_p := try b_p.Build()
        pc_gk := try O12bInstrPc(&rec_p, idx_gk)
        pc_gn := try O12bInstrPc(&rec_p, idx_gn)
        var ric := ic.RayIcCache.New(a)
        k_slot := ric.KeyedSlot(0, pc_gk)
        var ke := ic.EmptyKeyedIcEntry
        ke.shape_id = sh_arr
        ke.elem_kind = elements.KindPackedRef32
        ke.is_array = true
        ke.writable = true
        ric.AttachKeyedEntry(k_slot, 0, pc_gk, ke)
        p_slot := ric.PropSlot(0, pc_gn)
        for si in 0..4 {
            var pe := ic.EmptyPropIcEntry
            pe.shape_id = sids[si]
            pe.kind = ic.PropKindOwnInline
            pe.byte_off = offs[si]
            pe.cell_size = 64
            pe.writable = true
            ric.AttachPropEntry(p_slot, 0, pc_gn, atom_x, 0, pe)
        }
        var profs: [8]helios.SiteProfile = [helios.BuildEmptyProfile(); 8]
        for pi in 0..7 {
            profs[pi].types = sem.FbInt32
        }
        profs[2].types = sem.FbAny
        profs[3].types = sem.FbAny
        in_p := helios.CompileInput(rec: &rec_p, profiles: &profs)
        cells := helios.LiveValidityCells(realm_cells: none, cluster_cells: none)
        callees := O12bCallees.Empty()
        pea := helios.ShapePeaLayout(shapes: &ss)
        var src_p := helios.LowClusterSource.Empty()
        src_p.shapes = some(&ss)
        src_p.ray_ic = some(&ric)
        art := try CompileInlineBytecodePipelineWithShapes(
            a, &in_p, helios.LowClusterLive.New(src_p), &callees, cells, pea, some(&ss),
            0, 0, O12bOpts(helios.PipelineMode.O2, cpu.FeatureSet.Baseline, 2, false), &NoBytecodeSites,
        )
        try PipeVerifyArtifact(sys, a, &art, false)
        // The mask of three is invariant in each lane of a four-way
        // unroll. The main loop must not dispatch every time around. Only
        // the remainder still reads a property on each iteration.
        if mask == 3 {
            var group := false
            var remainder := false
            for i in 0..art.func.BlockCount() {
                bi := Trunc[u32](i)
                block := art.func.BlockAt(bi)
                var loads := 0
                for j in 0..block.ninsts {
                    if art.func.InstAt(block.insts_at +% j).op == u16(MopX64.LoadPropPoly) { loads += 1 }
                }
                if loads == 0 { continue }
                var loop := false
                for j in 0..block.nsuccs {
                    dest := art.func.BlockAt(art.func.EdgeAt(block.succs_at +% j).to)
                    for k in 0..dest.nsuccs {
                        if art.func.EdgeAt(dest.succs_at +% k).to == bi { loop = true }
                    }
                }
                if loop {
                    Assert(loads == 1)
                    remainder = true
                } else if loads == 4 {
                    group = true
                }
            }
            Assert(group && remainder)
            continue
        }
        listing := IselTDisasm(sys, art.Text())
        if listing.found {
            lines := listing.lines.Items()
            // Zero RIP-relative `cmovae ..., qword ptr [rip + ...]` loads (uses 0-cycle `xor z32, z32; cmovae d, z`).
            var cmovae_rip := 0
            var cmovae_reg := 0
            var self_mov32 := 0
            var hot_rip_or := 0
            var cold_rip_or := 0
            var past_hot := false
            for l in lines {
                if l.Has("mov\tqword ptr [r15 + 0x30], rbp") {
                    past_hot = true
                }
                if l.Has("cmovae\t") {
                    if l.Has("[rip") {
                        cmovae_rip += 1
                    } else {
                        cmovae_reg += 1
                    }
                }
                if l == "mov\tr9d, r9d" || l == "mov\tedi, edi" {
                    self_mov32 += 1
                }
                if l.Has("or\t") && l.Has("qword ptr [rip +") {
                    if past_hot {
                        cold_rip_or += 1
                    } else {
                        hot_rip_or += 1
                    }
                }
            }
            Assert(cmovae_rip == 0 && cmovae_reg >= 4)
            Assert(self_mov32 == 0)
            // Hot loop + epilogue only has the single final `BoxInt32` return (`hot_rip_or == 1`); all 6
            // FrameState-only `BoxIndex` materializations live in cold remat trampolines past the hot region!
            Assert(hot_rip_or == 1 && cold_rip_or >= 6)
            // `LoadPropPoly` preserves `cmp/je` (only strip-mining preheader may emit at most 1 `cmove`).
            Assert(W4aCountSubstr(lines, "cmove\t") <= 1)
            Assert(W4aCountSubstr(lines, "je\t") >= 12)
        }
    }

    // Soundness check: FrameState-only `BoxIndex` across a safepoint (`Poll`) must NOT be sunk!
    var g_safe := helios_ir.Graph.New(a)
    sb0 := try g_safe.AddBlock()
    sp0 := try g_safe.AddImm(sb0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    sp_argc := try g_safe.AddImm(sb0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArgc, helios_ir.NoInputs)
    su := try g_safe.Add(sb0, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, &[sp0])
    sbox := try g_safe.AddImm(sb0, helios_ir.Op.BoxIndex, helios_ir.Rep.Tagged, u64(u8(helios_ir.TagKind.Object)), &[su])
    sfs := try g_safe.InternFrameState(0, 8, helios_ir.NoFrameState, helios_ir.NoReg, &[sp0, sp_argc, sp0, sp0, sbox])
    spoll := try g_safe.Add(sb0, helios_ir.Op.Poll, helios_ir.Rep.None, helios_ir.NoInputs)
    try g_safe.SetFrameState(spoll, sfs)
    s_ex := try g_safe.AddExtra(&[u32(101)])
    schk := try g_safe.AddImm(sb0, helios_ir.Op.CheckShape, helios_ir.Rep.None, s_ex, &[su])
    try g_safe.SetCheckKind(schk, helios_ir.CheckKind.Shape)
    try g_safe.SetFrameState(schk, sfs)
    _ = try g_safe.SetReturn(sb0, sp0)
    empty := helios.ReprLedger.Empty()
    art_safe := try CompileGraphPipeline(a, mut g_safe, &empty, O12bOpts(helios.PipelineMode.O2, cpu.FeatureSet.Baseline, 9, false).base)
    try PipeVerifyArtifact(sys, a, &art_safe, false)
    Assert(art_safe.code_len > 0 && art_safe.exit_count >= 1)
}

test "W4A Target 2: LoadPropMega const_realm_id prologue guard, ElemBase preservation, Way 1 realm fallback, and bounds checks" (sys: &System) {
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

    var arr_key := O12bMakeRoot(cell.InstanceArray, 0)
    arr_key.internal_words = 1
    sh_arr := try ss.GetOrCreateRootShape(none, arr_key)
    sh0 := try ss.GetOrCreateRootShape(none, O12bMakeRoot(shape.InstanceOrdinary, 6))
    sh1 := try ss.AddDataProperty(sh0, 11, shape.AttrDefaultData)
    sh2 := try ss.AddDataProperty(sh1, 12, shape.AttrDefaultData)
    sh3 := try ss.AddDataProperty(sh2, 13, shape.AttrDefaultData)
    sh4 := try ss.AddDataProperty(sh3, 14, shape.AttrDefaultData)
    atom_x: u32 = 100
    sids: [5]u32 = [
        try ss.AddDataProperty(sh0, atom_x, shape.AttrDefaultData),
        try ss.AddDataProperty(sh1, atom_x, shape.AttrDefaultData),
        try ss.AddDataProperty(sh2, atom_x, shape.AttrDefaultData),
        try ss.AddDataProperty(sh3, atom_x, shape.AttrDefaultData),
        try ss.AddDataProperty(sh4, atom_x, shape.AttrDefaultData),
    ]

    var b_m := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 1)
    (idx_gk: idx_gk, idx_gn: idx_gn) := try W4aEmitPropLoop(mut b_m, atom_x, 3)
    rec_m := try b_m.Build()
    pc_gk := try O12bInstrPc(&rec_m, idx_gk)
    pc_gn := try O12bInstrPc(&rec_m, idx_gn)
    var ric := ic.RayIcCache.New(a)
    k_slot := ric.KeyedSlot(0, pc_gk)
    var ke := ic.EmptyKeyedIcEntry
    ke.shape_id = sh_arr
    ke.elem_kind = elements.KindPackedRef32
    ke.is_array = true
    ke.writable = true
    ric.AttachKeyedEntry(k_slot, 0, pc_gk, ke)
    p_slot := ric.PropSlot(0, pc_gn)
    for si in 0..5 {
        var pe := ic.EmptyPropIcEntry
        pe.shape_id = sids[si]
        pe.kind = ic.PropKindOwnInline
        pe.byte_off = Trunc[u32](16 + si * 8)
        pe.cell_size = 64
        pe.writable = true
        ric.AttachPropEntry(p_slot, 0, pc_gn, atom_x, 0, pe)
    }
    var profs: [8]helios.SiteProfile = [helios.BuildEmptyProfile(); 8]
    for pi in 0..7 {
        profs[pi].types = sem.FbInt32
    }
    profs[2].types = sem.FbAny
    profs[3].types = sem.FbAny
    in_m := helios.CompileInput(rec: &rec_m, profiles: &profs)
    cells := helios.LiveValidityCells(realm_cells: none, cluster_cells: none)
    callees := O12bCallees.Empty()
    pea := helios.ShapePeaLayout(shapes: &ss)
    var src_m := helios.LowClusterSource.Empty()
    src_m.shapes = some(&ss)
    src_m.ray_ic = some(&ric)

    // 2a. Compile with `const_realm_id = 7` (`default_entry = true, dep_entry = true`):
    // Prologue guards `[[r15 + CxRealm] + RealmIndex] == 7` and `[r15 + CxMegaPropTable] != 0` ONCE;
    // hot 4x-unrolled `LoadPropMega` uses imm32 `0x7` compares AND preserves `r11` `ElemBase` across all 4 copies!
    art_const := try CompileInlineBytecodePipelineWithRealm(
        a, &in_m, helios.LowClusterLive.New(src_m), &callees, cells, pea, some(&ss),
        0, 0, O12bOpts(helios.PipelineMode.O2, cpu.FeatureSet.Baseline, 5, false), &NoBytecodeSites, 7,
    )
    try PipeVerifyArtifact(sys, a, &art_const, false)
    list_c := IselTDisasm(sys, art_const.Text())
    if list_c.found {
        lines := list_c.lines.Items()
        // Prologue checks `[rax + 0x8], 0x7` and `[r15 + 0xa8], 0x0` exactly once (not repeated per mega probe).
        Assert(W4aCountSubstr(lines, "cmp\tdword ptr [rax + 0x8], 0x7") == 1)
        Assert(W4aCountSubstr(lines, "cmp\tqword ptr [r15 + 0xa8], 0x0") == 1)
        // Hot mega probes + out-of-line Way 1 probes compare `MegaOffRealmId (+0x8)` against imm32 `0x7`.
        Assert(W4aCountSubstr(lines, "+ 0x8], 0x7") >= 9)
        // `ElemBase` (`r11`) is reused across all 4 unrolled `LoadPropMega` probes (`ElemsStart` loaded <= 3 times: peel + main + rem).
        Assert(W4aCountSubstr(lines, "[r11 + 4*") >= 5)
        var elem_start_loads := 0
        for l in lines {
            if l.Has("mov\tr11d, dword ptr [r14 + 8*") && l.Has("+ 0x10]") {
                elem_start_loads += 1
            }
        }
        Assert(elem_start_loads <= 3)
    }

    // 2b. Compile with `const_realm_id = 0` (generic multi-realm): Way 0 realm mismatch reloads `shape_id` and probes Way 1!
    art_gen := try CompileInlineBytecodePipelineWithRealm(
        a, &in_m, helios.LowClusterLive.New(src_m), &callees, cells, pea, some(&ss),
        0, 0, O12bOpts(helios.PipelineMode.O2, cpu.FeatureSet.Baseline, 6, false), &NoBytecodeSites, 0,
    )
    try PipeVerifyArtifact(sys, a, &art_gen, false)
    list_g := IselTDisasm(sys, art_gen.Text())
    if list_g.found {
        lines := list_g.lines.Items()
        // Both Way 0 and Way 1 check `MegaOffRealmId (+0x8)` via dynamic `[r15 + 0x8]` load (at least 2x per mega site).
        Assert(W4aCountSubstr(lines, "qword ptr [r15 + 0x8]") >= 10)
        // Out-of-line Way 1 advance (`add r*, 0x20`) exists for every mega site.
        Assert(W4aCountSubstr(lines, ", 0x20") >= 5)
    }

    // 2c. Defensive bounds check: `LoadPropPoly` rejects `byte_off > 0x7FFF_FFFF` cleanly with `CompileError.Verify` (G1).
    var g_bad := helios_ir.Graph.New(a)
    bb0 := try g_bad.AddBlock()
    bp0 := try g_bad.AddImm(bb0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    bp_argc := try g_bad.AddImm(bb0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArgc, helios_ir.NoInputs)
    bfs := try g_bad.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, &[bp0, bp_argc, bp0, bp0])
    bobj := try g_bad.Add(bb0, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, &[bp0])
    bad_ex := try g_bad.AddExtra(&[u32(101), u32(0x8000_0000), u32(102), u32(24)])
    bld := try g_bad.AddImm(bb0, helios_ir.Op.LoadPropPoly, helios_ir.Rep.Tagged, bad_ex, &[bobj])
    try g_bad.SetCheckKind(bld, helios_ir.CheckKind.Shape)
    try g_bad.SetFrameState(bld, bfs)
    try g_bad.SetLocs(bld, helios_ir.LocSet.Unknown().WithoutGlobals())
    _ = try g_bad.SetReturn(bb0, bld)
    empty := helios.ReprLedger.Empty()
    var bad_failed := false
    _ = CompileGraphPipeline(a, mut g_bad, &empty, O12bOpts(helios.PipelineMode.O2, cpu.FeatureSet.Baseline, 7, false).base) else err {
        bad_failed = err.kind == layout.CompileErrorKind.Verify
    }
    Assert(bad_failed)

    // 2d. `LoadPropMega` with constant-0 receiver compiles cleanly (jumps straight to exit, zero crash).
    var g_c0 := helios_ir.Graph.New(a)
    cb0 := try g_c0.AddBlock()
    cp0 := try g_c0.AddImm(cb0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    cp_argc := try g_c0.AddImm(cb0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArgc, helios_ir.NoInputs)
    cfs := try g_c0.InternFrameState(0, 0, helios_ir.NoFrameState, helios_ir.NoReg, &[cp0, cp_argc, cp0, cp0])
    c_zero := try g_c0.AddImm(cb0, helios_ir.Op.ConstIndex32, helios_ir.Rep.Index32, 0, helios_ir.NoInputs)
    cld := try g_c0.AddImm(cb0, helios_ir.Op.LoadPropMega, helios_ir.Rep.Tagged, 0x1234, &[c_zero])
    try g_c0.SetCheckKind(cld, helios_ir.CheckKind.IcMiss)
    try g_c0.SetFrameState(cld, cfs)
    try g_c0.SetLocs(cld, helios_ir.LocSet.Unknown().WithoutGlobals())
    _ = try g_c0.SetReturn(cb0, cld)
    art_c0 := try CompileGraphPipelineWithRealm(a, mut g_c0, &empty, O12bOpts(helios.PipelineMode.O2, cpu.FeatureSet.Baseline, 8, false), 1)
    try PipeVerifyArtifact(sys, a, &art_c0, false)
    Assert(art_c0.code_len > 0 && art_c0.exit_count >= 1)
}

test "W4A Target 3: StringConcat out-of-line slow paths, single-branch header check, zero-ext elision, and W3D pool invariant" (sys: &System) {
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
        s0 := try g.Add(b0, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, &[p0])
        s1 := try g.Add(b0, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, &[p1])
        fs0 := try g.InternFrameState(0, 4, helios_ir.NoFrameState, helios_ir.NoReg, &[p0, p_argc, p0, p0, p1])
        cat := try g.AddImm(b0, helios_ir.Op.CallRuntime, helios_ir.Rep.Tagged, rt_concat, &[s0, s1])
        try g.SetFlags(cat, helios_ir.CallMayCollect | helios_ir.CallMayThrow)
        try g.SetLocs(cat, helios_ir.LocSet.Empty())
        try g.SetFrameState(cat, fs0)
        _ = try g.SetReturn(b0, cat)

        empty := helios.ReprLedger.Empty()
        opts := O12bOpts(mode, cpu.FeatureSet.Baseline, 52, false).base
        art := try CompileGraphPipeline(a, mut g, &empty, opts)
        try PipeVerifyArtifact(sys, a, &art, false)

        // Preserve zero-`Const64` constant-pool invariant.
        pool_start := (art.code_len + 31) & ~31
        pool_bytes := if art.bytes.Len() > pool_start { art.bytes.Len() - pool_start } else { 0 }
        var pool_relocs := 0
        for r in art.relocs {
            if int(r.at) >= pool_start {
                pool_relocs += 1
            }
        }
        Assert(pool_bytes == pool_relocs * 8)

        listing := IselTDisasm(sys, art.Text())
        if listing.found {
            lines := listing.lines.Items()
            // Single-branch combined form+flags check (`lea rcx, [rax - 0x1]` + `shl rax, 0x1e`).
            Assert(W4aCountSubstr(lines, "lea\trcx, [rax - 0x1]") == 1)
            Assert(W4aCountSubstr(lines, "shl\trax, 0x1e") == 1)
            // Zero redundant `mov edx, edx` / `mov r8d, r8d` on `UnboxIndex` inputs.
            Assert(W4aCountSubstr(lines, "mov\tedx, edx") == 0)
            Assert(W4aCountSubstr(lines, "mov\tr8d, r8d") == 0)
            // Out-of-line `slow_rt` preserves `HeliosClusterCallRuntime` (`call qword ptr [rip + ...]`), `SentinelTest`, and `PostCallDepCheck`.
            Assert(W4aCountSubstr(lines, "call\tqword ptr [rip +") >= 1)
            // Straight-line fallthrough: right after `or rax, r9` on the hot rope fast path, control jumps straight to
            // epilogue (Return) with NO intermediate `general_path` (`cmp r10d, 0x87`) before the epilogue jump!
            var hot_or_idx := -1
            var gen_thin_idx := -1
            for idx, l in lines {
                if hot_or_idx < 0 && l == "or\trax, r9" {
                    hot_or_idx = idx
                }
                if gen_thin_idx < 0 && l == "cmp\tr10d, 0x87" {
                    gen_thin_idx = idx
                }
            }
            Assert(hot_or_idx > 0 && gen_thin_idx > hot_or_idx + 1)
        }
    }

    // B1 cage-safety regression: `LoadField(Rep.Tagged)` loads a full 64-bit word with non-zero upper 32 bits,
    // so `PipeIdxAlreadyZeroExt` MUST NOT elide `mov edx, edx` on it, while still eliding `mov r8d, r8d` on
    // `UnboxIndex(Rep.Index32)`.
    var g_b1 := helios_ir.Graph.New(a)
    bb0 := try g_b1.AddBlock()
    bp_argc := try g_b1.AddImm(bb0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArgc, helios_ir.NoInputs)
    bp0 := try g_b1.AddImm(bb0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    bp1 := try g_b1.AddImm(bb0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    b_obj := try g_b1.Add(bb0, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, &[bp0])
    b_lf := try g_b1.AddImm(bb0, helios_ir.Op.LoadField, helios_ir.Rep.Tagged, 16, &[b_obj])
    try g_b1.SetLocs(b_lf, helios_ir.LocSet(bits: 1))
    b_s1 := try g_b1.Add(bb0, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, &[bp1])
    b_fs := try g_b1.InternFrameState(0, 4, helios_ir.NoFrameState, helios_ir.NoReg, &[bp0, bp_argc, bp0, bp0, bp1])
    b_cat := try g_b1.AddImm(bb0, helios_ir.Op.CallRuntime, helios_ir.Rep.Tagged, rt_concat, &[b_lf, b_s1])
    try g_b1.SetFlags(b_cat, helios_ir.CallMayCollect | helios_ir.CallMayThrow)
    try g_b1.SetLocs(b_cat, helios_ir.LocSet.Empty())
    try g_b1.SetFrameState(b_cat, b_fs)
    _ = try g_b1.SetReturn(bb0, b_cat)

    empty_b1 := helios.ReprLedger.Empty()
    art_b1 := try CompileGraphPipeline(a, mut g_b1, &empty_b1, O12bOpts(helios.PipelineMode.O2, cpu.FeatureSet.Baseline, 56, false).base)
    try PipeVerifyArtifact(sys, a, &art_b1, false)
    list_b1 := IselTDisasm(sys, art_b1.Text())
    if list_b1.found {
        lines := list_b1.lines.Items()
        Assert(W4aCountSubstr(lines, "mov\tedx, edx") == 1)
        Assert(W4aCountSubstr(lines, "mov\tr8d, r8d") == 0)
    }
}

test "W4A Target 4: CheckedTarget in-place peephole with cold inverse fixup and array-index ElemBase preservation" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena

    // 4a. Chained `Int32AddChecked` (imm) / `Int32SubChecked` (reg) / `Int32NegChecked` where `d == a` is live in FrameState:
    // emits in-place `add/sub/neg d32, ...; jo fixup` and cold inverse restore (`sub`/`add`/`neg`) with ZERO `r11` scratch copy.
    var g_chk := helios_ir.Graph.New(a)
    cb0 := try g_chk.AddBlock()
    cp_argc := try g_chk.AddImm(cb0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArgc, helios_ir.NoInputs)
    cp0 := try g_chk.AddImm(cb0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    cp1 := try g_chk.AddImm(cb0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    cu0 := try g_chk.Add(cb0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, &[cp0])
    cu1 := try g_chk.Add(cb0, helios_ir.Op.UnboxInt32, helios_ir.Rep.Int32, &[cp1])
    ck1 := try g_chk.AddImm(cb0, helios_ir.Op.ConstInt32, helios_ir.Rep.Int32, 1, helios_ir.NoInputs)
    cfs1 := try g_chk.InternFrameState(0, 6, helios_ir.NoFrameState, helios_ir.NoReg, &[cp0, cp_argc, cp0, cp0, cu0, cu1])
    cadd := try g_chk.Add(cb0, helios_ir.Op.Int32AddChecked, helios_ir.Rep.Int32, &[cu0, ck1])
    try g_chk.SetCheckKind(cadd, helios_ir.CheckKind.NoOverflow)
    try g_chk.SetFrameState(cadd, cfs1)
    cfs2 := try g_chk.InternFrameState(0, 8, helios_ir.NoFrameState, helios_ir.NoReg, &[cp0, cp_argc, cp0, cp0, cadd, cu1])
    csub := try g_chk.Add(cb0, helios_ir.Op.Int32SubChecked, helios_ir.Rep.Int32, &[cadd, cu1])
    try g_chk.SetCheckKind(csub, helios_ir.CheckKind.NoOverflow)
    try g_chk.SetFrameState(csub, cfs2)
    cfs3 := try g_chk.InternFrameState(0, 10, helios_ir.NoFrameState, helios_ir.NoReg, &[cp0, cp_argc, cp0, cp0, csub, cu1])
    cneg := try g_chk.Add(cb0, helios_ir.Op.Int32NegChecked, helios_ir.Rep.Int32, &[csub])
    try g_chk.SetCheckKind(cneg, helios_ir.CheckKind.NoOverflow)
    try g_chk.SetFrameState(cneg, cfs3)
    cfinal := try g_chk.Add(cb0, helios_ir.Op.Int32Add, helios_ir.Rep.Int32, &[cneg, cu1])
    cbox := try g_chk.Add(cb0, helios_ir.Op.BoxInt32, helios_ir.Rep.Tagged, &[cfinal])
    _ = try g_chk.SetReturn(cb0, cbox)
    empty := helios.ReprLedger.Empty()
    art_chk := try CompileGraphPipeline(a, mut g_chk, &empty, O12bOpts(helios.PipelineMode.O1, cpu.FeatureSet.Baseline, 53, false).base)
    try PipeVerifyArtifact(sys, a, &art_chk, false)
    list_chk := IselTDisasm(sys, art_chk.Text())
    if list_chk.found {
        lines := list_chk.lines.Items()
        Assert(W4aCountSubstr(lines, "add\tr11d, 0x1") == 0)
        Assert(W4aCountSubstr(lines, "sub\tr11d,") == 0)
        Assert(W4aCountSubstr(lines, "neg\tr11d") == 0)
        Assert(W4aCountSubstr(lines, "jo\t") == 3)
        // Cold fixup stubs restore `d` via exact inverses for `Add32I` (`sub`) and `Sub32` (`add`), while
        // `Neg32` overflows only on `INT32_MIN` (`-INT32_MIN == INT32_MIN`) and jumps directly to exit.
        Assert(W4aCountSubstr(lines, "neg\t") == 1)
    }

    // 4b. Full 4x-unrolled `array-index` O2 loop (`a[j] = a[j] + 1; s = (s + a[j]) | 0`):
    // `PipeTryEmitCheckedInPlace` eliminates `r11` clobber on Iter 3 AND remainder, so `ElemBase` (`+ 0x10]`)
    // is computed ONCE per loop body (3 total: peel + main + remainder, never recomputed before StoreElement!).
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
    var arr_key := O12bMakeRoot(cell.InstanceArray, 0)
    arr_key.internal_words = 1
    sh_arr := try ss.GetOrCreateRootShape(none, arr_key)

    var b_ai := lumen.CodeBuilder.New(a, lumen.FunctionKind.Normal, 1)
    b_ai.SetRegisters(6, 10)
    ai_lt := try b_ai.AllocSlot(sem.SlotKind.Compare)
    ai_gk1 := try b_ai.AllocSlot(sem.SlotKind.KeyedProp)
    ai_add1 := try b_ai.AllocSlot(sem.SlotKind.Arith)
    ai_sk := try b_ai.AllocSlot(sem.SlotKind.KeyedProp)
    ai_gk2 := try b_ai.AllocSlot(sem.SlotKind.KeyedProp)
    ai_add2 := try b_ai.AllocSlot(sem.SlotKind.Arith)
    ai_or := try b_ai.AllocSlot(sem.SlotKind.Arith)
    ai_inc := try b_ai.AllocSlot(sem.SlotKind.Arith)
    ai_loop := try b_ai.AllocSlot(sem.SlotKind.Loop)
    ai_hdr := try b_ai.NewLabel()
    ai_exit := try b_ai.NewLabel()
    _ = try b_ai.Emit(ops.Op.LdInt, &[lumen.OpReg(2), lumen.OpImm(0)])
    _ = try b_ai.Emit(ops.Op.LdInt, &[lumen.OpReg(3), lumen.OpImm(0)])
    try b_ai.BindLabel(ai_hdr)
    _ = try b_ai.Emit(ops.Op.LdInt, &[lumen.OpReg(4), lumen.OpImm(1000)])
    _ = try b_ai.Emit(ops.Op.Lt, &[lumen.OpReg(4), lumen.OpReg(3), lumen.OpReg(4), lumen.OpSlot(ai_lt)])
    _ = try b_ai.EmitCondJump(ops.Op.JmpFalse, 4, ai_exit)
    i_gk1 := try b_ai.Emit(ops.Op.GetKeyed, &[lumen.OpReg(5), lumen.OpReg(1), lumen.OpReg(3), lumen.OpSlot(ai_gk1)])
    _ = try b_ai.Emit(ops.Op.LdInt, &[lumen.OpReg(6), lumen.OpImm(1)])
    _ = try b_ai.Emit(ops.Op.Add, &[lumen.OpReg(5), lumen.OpReg(5), lumen.OpReg(6), lumen.OpSlot(ai_add1)])
    i_sk := try b_ai.Emit(ops.Op.SetKeyed, &[lumen.OpReg(1), lumen.OpReg(3), lumen.OpReg(5), lumen.OpSlot(ai_sk)])
    i_gk2 := try b_ai.Emit(ops.Op.GetKeyed, &[lumen.OpReg(5), lumen.OpReg(1), lumen.OpReg(3), lumen.OpSlot(ai_gk2)])
    _ = try b_ai.Emit(ops.Op.Add, &[lumen.OpReg(4), lumen.OpReg(2), lumen.OpReg(5), lumen.OpSlot(ai_add2)])
    _ = try b_ai.Emit(ops.Op.LdInt, &[lumen.OpReg(5), lumen.OpImm(0)])
    _ = try b_ai.Emit(ops.Op.BitOr, &[lumen.OpReg(2), lumen.OpReg(4), lumen.OpReg(5), lumen.OpSlot(ai_or)])
    _ = try b_ai.Emit(ops.Op.Inc, &[lumen.OpReg(3), lumen.OpReg(3), lumen.OpSlot(ai_inc)])
    _ = try b_ai.EmitLoop(ai_hdr, ai_loop)
    try b_ai.BindLabel(ai_exit)
    _ = try b_ai.Emit(ops.Op.Return, &[lumen.OpReg(2)])
    rec_ai := try b_ai.Build()

    var ric_ai := ic.RayIcCache.New(a)
    var ke_i := ic.EmptyKeyedIcEntry
    ke_i.shape_id = sh_arr
    ke_i.elem_kind = elements.KindPackedInt32
    ke_i.is_array = true
    ke_i.writable = true
    for idx_i in [i_gk1, i_sk, i_gk2] {
        pc_i := try O12bInstrPc(&rec_ai, idx_i)
        ks_i := ric_ai.KeyedSlot(0, pc_i)
        ric_ai.AttachKeyedEntry(ks_i, 0, pc_i, ke_i)
    }
    var profs_ai: [9]helios.SiteProfile = [helios.BuildEmptyProfile(); 9]
    for pi in 0..8 {
        profs_ai[pi].types = sem.FbInt32
    }
    profs_ai[1].types = sem.FbAny
    profs_ai[3].types = sem.FbAny
    profs_ai[4].types = sem.FbAny
    in_ai := helios.CompileInput(rec: &rec_ai, profiles: &profs_ai)
    cells := helios.LiveValidityCells(realm_cells: none, cluster_cells: none)
    callees := O12bCallees.Empty()
    pea := helios.ShapePeaLayout(shapes: &ss)
    var src_ai := helios.LowClusterSource.Empty()
    src_ai.shapes = some(&ss)
    src_ai.ray_ic = some(&ric_ai)
    art_ai := try CompileInlineBytecodePipelineWithShapes(
        a, &in_ai, helios.LowClusterLive.New(src_ai), &callees, cells, pea, some(&ss),
        0, 0, O12bOpts(helios.PipelineMode.O2, cpu.FeatureSet.Baseline, 54, false), &NoBytecodeSites,
    )
    try PipeVerifyArtifact(sys, a, &art_ai, false)
    list_ai := IselTDisasm(sys, art_ai.Text())
    if list_ai.found {
        lines := list_ai.lines.Items()
        // Zero `r11` `CheckedTarget` clobbers in `array-index`!
        Assert(W4aCountSubstr(lines, "add\tr11d, 0x1") == 0)
        // `ElemBase` (`+ 0x10]`) computed at most 3 times total (peel + 4x main + remainder; previously 5!).
        Assert(W4aCountSubstr(lines, "+ 0x10]") <= 3)
        // Zero `[rip + ...]` loads on `cmovae`.
        var ai_cmovae_rip := 0
        for l in lines {
            if l.Has("cmovae\t") && l.Has("[rip") {
                ai_cmovae_rip += 1
            }
        }
        Assert(ai_cmovae_rip == 0)
        // Cold fixup stub emits exact inverse `sub ebx, 0x1` for overflow recovery.
        Assert(W4aCountSubstr(lines, "sub\tebx, 0x1") >= 1)
    }
}

// under SysV the inline ASCII rope fast path takes its operand indexes from the runtime call's arguments
// 1 and 2 (`rsi`, `rdx`), never from Win64's `rdx`/`r8`, and keeps the single-branch header check, the zero-ext
// elision on `UnboxIndex` inputs and the straight-line hit path.
test "W4A Target 3 SysV: the StringConcat rope fast path indexes its operands by rsi and rdx" (sys: &System) {
    var arena := try Arena.New(sys.heap)
    defer arena.Free()
    a := &arena
    rt_concat := try W3dFindRtIndex("StringConcat")
    var g := helios_ir.Graph.New(a)
    b0 := try g.AddBlock()
    p_argc := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Word64, helios_ir.ParamArgc, helios_ir.NoInputs)
    p0 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0, helios_ir.NoInputs)
    p1 := try g.AddImm(b0, helios_ir.Op.Param, helios_ir.Rep.Tagged, helios_ir.ParamArg0 + 1, helios_ir.NoInputs)
    s0 := try g.Add(b0, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, &[p0])
    s1 := try g.Add(b0, helios_ir.Op.UnboxIndex, helios_ir.Rep.Index32, &[p1])
    fs0 := try g.InternFrameState(0, 4, helios_ir.NoFrameState, helios_ir.NoReg, &[p0, p_argc, p0, p0, p1])
    cat := try g.AddImm(b0, helios_ir.Op.CallRuntime, helios_ir.Rep.Tagged, rt_concat, &[s0, s1])
    try g.SetFlags(cat, helios_ir.CallMayCollect | helios_ir.CallMayThrow)
    try g.SetLocs(cat, helios_ir.LocSet.Empty())
    try g.SetFrameState(cat, fs0)
    _ = try g.SetReturn(b0, cat)

    empty := helios.ReprLedger.Empty()
    var opts := O12bOpts(helios.PipelineMode.O2, cpu.FeatureSet.Baseline, 52, false).base
    opts.abi = helios_ir.Abi.SysV
    art := try CompileGraphPipeline(a, mut g, &empty, opts)
    try PipeVerifyArtifact(sys, a, &art, false)

    listing := IselTDisasm(sys, art.Text())
    if !listing.found {
        Assert(!masm_x64.ObjdumpRequired(sys))
        return
    }
    lines := listing.lines.Items()
    Assert(W4aCountSubstr(lines, "lea\trcx, [rax - 0x1]") == 1)
    Assert(W4aCountSubstr(lines, "shl\trax, 0x1e") == 1)
    Assert(W4aCountSubstr(lines, "[r14 + 8*rsi + ") >= 2 && W4aCountSubstr(lines, "[r14 + 8*rdx + ") >= 2)
    Assert(W4aCountSubstr(lines, "[r14 + 8*r8 + ") == 0)
    Assert(W4aCountSubstr(lines, "mov\tesi, esi") == 0 && W4aCountSubstr(lines, "mov\tedx, edx") == 0)
    Assert(W4aCountSubstr(lines, "call\tqword ptr [rip +") >= 1)
    var hot_or_idx := -1
    var gen_thin_idx := -1
    for idx, l in lines {
        if hot_or_idx < 0 && l == "or\trax, r9" {
            hot_or_idx = idx
        }
        if gen_thin_idx < 0 && l == "cmp\tr10d, 0x87" {
            gen_thin_idx = idx
        }
    }
    Assert(hot_or_idx > 0 && gen_thin_idx > hot_or_idx + 1)
}
