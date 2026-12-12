// Why: The same argument may feed both the key and value of Map.set.
// What: Compile a four-word staging call fed by a single shared argument.
// How: Check flexible input locations, the GC map and both target ABIs.

import helios
import helios_ir
import helios_x64

test "collection calls stage a repeated key and value on Win64 and SysV" (sys: &System) {
    no_blocks: [0]helios_ir.BlockId = []
    abis := [helios_ir.Abi.Win64, helios_ir.Abi.SysV]
    for abi in abis {
        var g := helios_ir.Graph.New(sys.arena)
        blk := try g.AddBlock()
        callee := try g.AddImm(blk, helios_ir.Op.Param, helios_ir.Rep.Tagged, 0, helios_ir.NoInputs)
        receiver := try g.AddImm(blk, helios_ir.Op.Param, helios_ir.Rep.Tagged, 1, helios_ir.NoInputs)
        arg := try g.AddImm(blk, helios_ir.Op.Param, helios_ir.Rep.Tagged, 2, helios_ir.NoInputs)
        imm := helios.LowHostEntryBit | u64(helios.LowHostStagedSet)
        call := try g.AddImm(blk, helios_ir.Op.CallFast, helios_ir.Rep.Tagged, imm, &[callee, receiver, arg, arg])
        try g.SetFlags(call, helios_ir.CallMayCollect | helios_ir.CallMayThrow | helios_ir.CallMayRunScript)
        _ = try g.SetTerminator(blk, helios_ir.Op.Return, &[call], &no_blocks)
        mf := try helios_ir.MachLift(&g, &[blk], abi, sys.arena)
        var found := false
        for i in 0..mf.InstCount() {
            idx := Trunc[u32](i)
            ins := mf.InstAt(idx)
            if ins.node != call { continue }
            found = true
            Assert((ins.flags & helios_ir.InstCallShim) != 0)
            Assert((ins.flags & helios_ir.InstSafepoint) != 0)
            uses := mf.Operands(idx)
            for k in 0..4 { Assert(uses[k].constraint == helios_ir.Constraint.Any) }
        }
        Assert(found)
        ledger := helios.ReprLedger.Empty()
        opts := helios_x64.CompilePipelineOptions.Default(helios.PipelineMode.O2, abi, 1)
        code := try helios_x64.CompileGraphPipeline(sys.arena, mut g, &ledger, opts)
        Assert(code.code_len > 0)
    }
}
