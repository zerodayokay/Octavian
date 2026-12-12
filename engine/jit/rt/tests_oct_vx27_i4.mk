// I4: the `String(int32)` leaf's wiring below the lowering. A 3-input `CallFast` on `LowHostInt32String`
// lifts as a shim call (`InstCallShim | InstSafepoint`, shim clobbers, the inputs in the shim argument registers after
// `cx`), compiles to one cluster relocation on `HeliosClusterInt32String` for both ABIs, and that relocation resolves
// to its own leaf, distinct from the direct builtin leaf. With another input count the backend fails closed.

import helios
import helios_ir
import helios_x64
import layout

// Builds `CallFast(LowHostEntryBit | LowHostInt32String)` on the first `ninputs` of three parameters, returned.
I4BuildCall(g: mut helios_ir.Graph, ninputs: int): layout.CompileError!helios_ir.NodeId {
    blk := try g.AddBlock()
    p0 := try g.AddImm(blk, helios_ir.Op.Param, helios_ir.Rep.Tagged, 0, helios_ir.NoInputs)
    p1 := try g.AddImm(blk, helios_ir.Op.Param, helios_ir.Rep.Tagged, 1, helios_ir.NoInputs)
    p2 := try g.AddImm(blk, helios_ir.Op.Param, helios_ir.Rep.Tagged, 2, helios_ir.NoInputs)
    imm := helios.LowHostEntryBit | u64(helios.LowHostInt32String)
    c := if ninputs == 3 {
        try g.AddImm(blk, helios_ir.Op.CallFast, helios_ir.Rep.Tagged, imm, &[p0, p1, p2])
    } else {
        try g.AddImm(blk, helios_ir.Op.CallFast, helios_ir.Rep.Tagged, imm, &[p0, p1])
    }
    try g.SetFlags(c, helios_ir.CallMayCollect | helios_ir.CallMayThrow)
    no_blocks: [0]helios_ir.BlockId = []
    _ = try g.SetTerminator(blk, helios_ir.Op.Return, &[c], &no_blocks)
    return c
}

test "I4 String(int32) leaf: shim-call lift, one HeliosClusterInt32String relocation and its own helper" (sys: &System) {
    a := sys.arena
    leaf := HeliosClusterHelperAddr(helios_x64.HeliosClusterInt32String)
    Assert(leaf != 0)
    Assert(leaf != HeliosClusterHelperAddr(helios_x64.HeliosClusterBuiltinDirect))
    Assert(helios_x64.PipeDirectLeafId(helios.LowHostInt32String) == helios_x64.HeliosClusterInt32String)
    Assert(helios_x64.PipeIsBuiltinLeaf(helios.LowHostInt32String))

    abis: [2]helios_ir.Abi = [helios_ir.Abi.Win64, helios_ir.Abi.SysV]
    for abi in abis {
        var g := helios_ir.Graph.New(a)
        c := try I4BuildCall(mut g, 3)
        order: [1]u32 = [0]
        mf := try helios_ir.MachLift(&g, &order, abi, a)
        var found := 0
        for ii in 0..mf.InstCount() {
            idx := Trunc[u32](ii)
            ins := mf.InstAt(idx)
            if ins.node == c {
                found += 1
                Assert((ins.flags & helios_ir.InstCallShim) != 0)
                Assert((ins.flags & helios_ir.InstSafepoint) != 0)
                want_clobbers := helios_ir.ShimCallClobbers(abi).Minus(helios_ir.RegSet.OfGpr(helios_ir.Gpr.Rax))
                Assert(ins.clobbers.bits == want_clobbers.bits)
                ops_s := mf.Operands(idx)
                Assert(ops_s.Len() >= 3)
                for k in 0..3 {
                    want_r := helios_ir.ShimArgGpr(abi, k + 1).Must()
                    Assert(ops_s[k].loc.Same(helios_ir.Location.InGpr(want_r)))
                }
            }
        }
        Assert(found == 1)

        empty_ledger := helios.ReprLedger.Empty()
        opts := helios_x64.CompilePipelineOptions.Default(helios.PipelineMode.O2, abi, 11)
        code := try helios_x64.CompileGraphPipeline(a, mut g, &empty_ledger, opts)
        Assert(code.code_len > 0)
        var leaf_relocs := 0
        var builtin_relocs := 0
        for r in code.relocs {
            if r.arg == helios_x64.HeliosClusterInt32String {
                leaf_relocs += 1
            }
            if r.arg == helios_x64.HeliosClusterBuiltinDirect {
                builtin_relocs += 1
            }
        }
        Assert(leaf_relocs == 1)
        Assert(builtin_relocs == 0)

        // Two inputs: no host-table entry backs the id, so the backend refuses the graph.
        var g2 := helios_ir.Graph.New(a)
        _ = try I4BuildCall(mut g2, 2)
        var refused := false
        _ = helios_x64.CompileGraphPipeline(a, mut g2, &empty_ledger, opts) else err {
            _ = err
            refused = true
        }
        Assert(refused)
    }
}
