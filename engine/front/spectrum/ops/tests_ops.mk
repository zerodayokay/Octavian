// Why: verify opcode table completeness, group counts, opcode bijection, frame-cell flags, and base
// opcode capacity.
//
// What: unit test validating all 169 Op variants and OpSpecs rows.
//
// How: checks OpCount <= 192, dense round-trip via OpCode/OpFromCode, group totals, operand metadata,
// and terminator/fallthrough invariants.

import spectrum.sem

test "spectrum/ops has 169 base ops (<= 192), exact L-229/L-286/L-287/O05A groups, metadata, and bijective opcodes" {
    Assert(Layer() == 2)
    Assert(OpCount == 169)
    Assert(OpCount <= 192)
    Assert(AllOps.Len() == OpCount)
    Assert(GroupCount(GroupArith) == 25)
    Assert(GroupCount(GroupCompare) == 10)
    Assert(GroupCount(GroupProperty) == 40)
    Assert(GroupCount(GroupControl) == 29)
    Assert(GroupCount(GroupCall) == 30)
    Assert(GroupCount(GroupObject) == 15)
    Assert(GroupCount(GroupIteration) == 8)
    Assert(GroupCount(GroupGenerator) == 7)
    Assert(GroupCount(GroupModule) == 5)
    Assert(GroupCount(GroupArith) + GroupCount(GroupCompare) + GroupCount(GroupProperty) + GroupCount(GroupControl) + GroupCount(GroupCall) + GroupCount(GroupObject) + GroupCount(GroupIteration) + GroupCount(GroupGenerator) + GroupCount(GroupModule) == OpCount)

    var i: int = 0
    for i < OpCount {
        op := AllOps[i]
        code := OpCode(op)
        Assert(Cast[int](code) == i)
        Assert(OpFromCode(code).Must() == op)
        Assert(OpName(op).Len() > 0)
        meta := OpMetaOf(op)
        Assert(meta.opcode == code)
        Assert(meta.name == OpName(op))
        Assert(meta.group == OpGroup(op))
        Assert(meta.operand_count <= 5)
        var has_slot: bool = false
        var j: int = 0
        for j < 5 {
            if j < Cast[int](meta.operand_count) {
                Assert(meta.operands[j] != sem.OperandKind.None)
                if meta.operands[j] == sem.OperandKind.Const {
                    Assert(meta.const_kinds[j] != sem.ConstKind.None)
                } else {
                    Assert(meta.const_kinds[j] == sem.ConstKind.None)
                }
                if meta.operands[j] == sem.OperandKind.Slot {
                    has_slot = true
                }
            } else {
                Assert(meta.operands[j] == sem.OperandKind.None)
                Assert(meta.const_kinds[j] == sem.ConstKind.None)
            }
            if (meta.write_mask & (1 << Cast[u8](j))) != 0 {
                Assert(j < Cast[int](meta.operand_count))
                Assert(meta.operands[j] == sem.OperandKind.Reg)
            }
            j = j + 1
        }
        if has_slot {
            Assert(meta.slot_kind != sem.SlotKind.None)
        } else {
            Assert(meta.slot_kind == sem.SlotKind.None)
        }
        if meta.is_backward_jump {
            Assert(op == Op.Loop)
        }
        want_term := match op {
            Op.Return { true }
            Op.Throw { true }
            Op.ReThrow { true }
            Op.Jmp { true }
            Op.Loop { true }
            Op.AsyncReturn { true }
            Op.AsyncThrow { true }
            _ { false }
        }
        Assert(meta.is_terminator == want_term)
        i = i + 1
    }
    Assert(OpFromCode(Cast[u8](OpCount)).IsNone())
    Assert(OpFromCode(0xFF).IsNone())

    // Spot-check key metadata invariants (LV2, LV8, LV13, Alloc slots, CreateClass 2 Consts)
    Assert(OpMetaOf(Op.Loop).is_backward_jump)
    Assert(OpMetaOf(Op.Loop).is_terminator)
    Assert(OpMetaOf(Op.Loop).slot_kind == sem.SlotKind.Loop)
    Assert(OpMetaOf(Op.NewObject).slot_kind == sem.SlotKind.Alloc)
    Assert(OpMetaOf(Op.CreateClass).const_kinds[1] == sem.ConstKind.Function)
    Assert(OpMetaOf(Op.CreateClass).const_kinds[3] == sem.ConstKind.Class)
    Assert(OpMetaOf(Op.CreateSharedStruct).const_kinds[1] == sem.ConstKind.Struct)
    Assert(OpMetaOf(Op.CreateSharedStruct).can_throw)
    Assert(OpMetaOf(Op.NewSharedStruct).slot_kind == sem.SlotKind.Alloc)
    Assert(OpMetaOf(Op.NewSharedStruct).can_throw)
    Assert(OpMetaOf(Op.Yield).fn_mask == sem.FnMaskGenerator)
    Assert(OpMetaOf(Op.YieldResult).fn_mask == sem.FnGenerator)
    Assert(OpMetaOf(Op.CheckIterResult).write_mask == 0)
    Assert(OpMetaOf(Op.Await).fn_mask == sem.FnMaskAsync)
    Assert(OpMetaOf(Op.LdSuperBase).fn_mask == sem.FnMaskHomeObject)
    Assert(OpMetaOf(Op.LdSuperConstructor).fn_mask == sem.FnMaskDerivedCtor)
    Assert(OpMetaOf(Op.SuperCall).fn_mask == sem.FnMaskDerivedCtor)
    Assert(OpMetaOf(Op.LdModuleVar).fn_mask == sem.FnMaskModule)
    Assert(OpMetaOf(Op.GetPending).write_mask == 3)
    // Ops that read or write the running frame's own cells set `frame_cells` in their Row; value-only ops do not.
    // CreateClosure and CreateClass copy captures from the running closure (cell 5); CallSpread and NewSpread push a
    // callee frame.
    for op in [Op.CoerceThis, Op.CreateArgs, Op.CreateRest, Op.BindThis, Op.GetSuperKeyed, Op.SetSuperKeyed, Op.SuperCallSpread, Op.GenStart, Op.AsyncReturn, Op.AsyncThrow, Op.ImportMeta, Op.Debugger, Op.CreateClosure, Op.CreateClass, Op.CallSpread, Op.NewSpread, Op.LdNewTarget, Op.CallEval, Op.CallEvalSpread] {
        Assert(OpMetaOf(op).frame_cells)
    }
    Assert(OpMetaOf(Op.WithBaseObject).write_mask == 3)
    Assert(OpMetaOf(Op.ResolveName).write_mask == 1)
    Assert(OpMetaOf(Op.LdResolvedName).write_mask == 1)
    Assert(OpMetaOf(Op.StResolvedName).write_mask == 0)
    Assert(OpMetaOf(Op.InitEvalFunction).write_mask == 0)
    for op in [Op.Add, Op.Mov, Op.GetNamed, Op.Jmp, Op.Call, Op.Return] {
        Assert(!OpMetaOf(op).frame_cells)
    }

    // Single-source OpSpecs derived properties (`has_dest`, `is_switch`, `has_jump`, `ends_block`, `falls_through`).
    Assert(OpSpecs.Len() == OpCount)
    for k in 0..OpCount {
        sp := OpSpecs[k]
        Assert(sp.op == AllOps[k])
        Assert(OpSpecOf(sp.op).meta.opcode == Cast[u8](k))
        Assert(OpHasDest(sp.op) == ((sp.meta.write_mask & 1) != 0))
        Assert(OpFallsThrough(sp.op) == !sp.meta.is_terminator)
        Assert(OpEndsBlock(sp.op) == (sp.meta.is_terminator || sp.is_switch || sp.has_jump))
    }
    // SwitchCompletion and other switch ops are all derived from ConstKind.SwitchTable.
    for op in [Op.SwitchInt, Op.SwitchStr, Op.SwitchCompletion] {
        Assert(OpIsSwitch(op) && OpEndsBlock(op) && OpFallsThrough(op) && !OpHasDest(op))
    }
    Assert(!OpIsSwitch(Op.Jmp) && OpHasJump(Op.Jmp) && OpEndsBlock(Op.Jmp) && !OpFallsThrough(Op.Jmp))
    Assert(!OpIsSwitch(Op.ForInNext) && OpHasJump(Op.ForInNext) && OpEndsBlock(Op.ForInNext) && OpFallsThrough(Op.ForInNext) && OpHasDest(Op.ForInNext))
    // Previously omitted write_mask == 0 ops report OpHasDest == false.
    for op in [Op.SetPrivate, Op.DefinePrivate, Op.SetSuper, Op.SetSuperKeyed, Op.StName, Op.AddDisposable, Op.DisposeResources, Op.ThrowConstAssign, Op.ThrowTypeError, Op.ThrowReferenceError, Op.Debugger, Op.Break, Op.Nop, Op.IterClose, Op.IterCloseQuiet, Op.AsyncReturn, Op.AsyncThrow, Op.StModuleVar, Op.ModuleBody] {
        Assert(!OpHasDest(op))
    }
}
