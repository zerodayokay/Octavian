// Why: verify all Sem builder validation rules: step termination, operand/arity/type checks, guard
// ordering, GC-safe ref lifetimes, and IC param restrictions.
//
// What: unit tests exercising valid Sem recording, step-termination, arity/type checks, guard
// ordering, GC-safe reference lifetimes, IC param restrictions, and RtEffects lookups.
//
// How: constructs valid and deliberately invalid Sem step sequences and asserts exact failure and
// error-message behavior.

test "Sem records cases, enforces X1, X2, X8, X12, X14, operand types, and looks up RtEffects" (sys: &System) {
    Assert(Layer() == 1)
    Assert(RtEffects.Len() == 184)
    Assert(LookupRtEffects("GenericAdd").IsSome())
    Assert(LookupRtEffects("GenericTypeOf").IsSome())
    Assert(LookupRtEffects("GenericNot").IsSome())
    Assert(LookupRtEffects("DebugBreak").IsSome())
    Assert(LookupRtEffects("GenericCall").IsSome())
    Assert(LookupRtEffects("GenericDynamicImport").IsSome())
    Assert(LookupRtEffects("NoSuchHelper").IsNone())

    // Valid recording with metadata and SlotKind.Alloc
    var s := Sem.New(sys.arena)
    s.Begin(1)
    a := s.Operand(0)
    b := s.Operand(1)
    c := s.Case("int32", FbInt32)
    x := s.GuardInt32(c, a)
    y := s.GuardInt32(c, b)
    sum := s.BinInt32(c, StepOp.AddOverflow, x, y)
    s.Return(c, s.BoxInt32(c, sum))
    s.Otherwise("GenericAdd")
    Assert(!s.Failed())
    Assert(s.CaseCount() == 1)
    Assert(s.StepCount() == 5)
    Assert(s.Cases()[0].terminated)

    // SlotKind.Alloc and OperandRow metadata
    s.Begin(10)
    meta := OperandRow(
        opcode: 10,
        name: "NewArray",
        group: 6,
        operand_count: 3,
        operands: [OperandKind.Reg, OperandKind.Const, OperandKind.Slot, OperandKind.None, OperandKind.None],
        const_kinds: [ConstKind.None, ConstKind.Boilerplate, ConstKind.None, ConstKind.None, ConstKind.None],
        slot_kind: SlotKind.Alloc,
        fn_mask: FnMaskAll,
        write_mask: 1,
        is_terminator: false,
        is_backward_jump: false,
        can_throw: true,
        frame_cells: false,
        disasm_fmt: "d, k, f",
    )
    s.SetMeta(meta)
    _ = s.Slot(SlotKind.Alloc)
    Assert(!s.Failed())
    Assert(s.SlotKindVal() == SlotKind.Alloc)
    Assert(s.HasMeta())
    Assert(s.Meta().slot_kind == SlotKind.Alloc)

    // Guard after EffWrites (StoreSlot) fails at record time
    s.Begin(2)
    o := s.Operand(0)
    v := s.Operand(1)
    c2 := s.Case("bad-x8-writes", FbNone)
    obj := s.GuardObject(c2, o)
    off := s.Slot(SlotKind.Prop)
    _ = s.StoreSlot(c2, obj, off, v)
    _ = s.GuardInt32(c2, v)
    Assert(s.Failed())

    // Guard after EffAlloc (AllocCell) fails at record time
    s.Begin(20)
    v20 := s.Operand(0)
    c20 := s.Case("bad-x8-alloc", FbNone)
    _ = s.AllocCell(c20, v20)
    _ = s.GuardInt32(c20, v20)
    Assert(s.Failed())

    // Guard after EffMayThrow / EffMayRunScript (CallRuntime) fails at record time
    s.Begin(21)
    v21 := s.Operand(0)
    c21 := s.Case("bad-x8-throw", FbNone)
    args21 := [v21]
    _ = s.CallRuntime(c21, "GenericAdd", args21[..])
    _ = s.GuardInt32(c21, v21)
    Assert(s.Failed())

    // Reference-typed Val (Str) used after EffMayCollect fails at record time
    s.Begin(3)
    s0 := s.Operand(0)
    s1 := s.Operand(1)
    c3 := s.Case("bad-x12-str", FbString)
    l := s.GuardString(c3, s0)
    r := s.GuardString(c3, s1)
    args3 := [l, r]
    _ = s.CallRuntime(c3, "StringConcat", args3[..])
    args3b := [l, r]
    _ = s.CallRuntime(c3, "StringConcat", args3b[..])
    Assert(s.Failed())

    // Reference-typed Val (Obj) used after AllocCell fails at record time
    s.Begin(31)
    o31 := s.Operand(0)
    v31 := s.Operand(1)
    c31 := s.Case("bad-x12-obj", FbNone)
    obj31 := s.GuardObject(c31, o31)
    _ = s.AllocCell(c31, v31)
    _ = s.LoadShape(c31, obj31)
    Assert(s.Failed())

    // Operand register (Value, is_operand == true) remains usable after MayCollect
    s.Begin(32)
    o32 := s.Operand(0)
    v32 := s.Operand(1)
    c32 := s.Case("ok-x12-reload", FbNone)
    _ = s.AllocCell(c32, v32)
    args32 := [o32, v32]
    res32 := s.CallRuntime(c32, "GenericAdd", args32[..])
    s.Return(c32, res32)
    Assert(!s.Failed())

    // Param rejects reference-typed Val (Obj, Str, Sym, Big, Elems)
    s.Begin(4)
    o4 := s.Operand(0)
    c4 := s.IcCase("bad-x14-obj", FbMono)
    obj4 := s.GuardObject(c4, o4)
    _ = s.Param(c4, obj4)
    Assert(s.Failed())

    s.Begin(41)
    o41 := s.Operand(0)
    c41 := s.IcCase("bad-x14-elems", FbMono)
    obj41 := s.GuardObject(c41, o41)
    elems41 := s.LoadElems(c41, obj41)
    _ = s.Param(c41, elems41)
    Assert(s.Failed())

    // Operand SemType mismatch fails at record time
    s.Begin(5)
    v5 := s.Operand(0)
    c5 := s.Case("bad-x2-type", FbNone)
    d5 := s.GuardDouble(c5, v5)
    _ = s.BoxInt32(c5, d5)
    Assert(s.Failed())

    // Wrong StepOp family in BinInt32 fails at record time
    s.Begin(51)
    v51 := s.Operand(0)
    c51 := s.Case("bad-x2-stepop", FbNone)
    i51 := s.GuardInt32(c51, v51)
    _ = s.BinInt32(c51, StepOp.AddF, i51, i51)
    Assert(s.Failed())

    // Wrong arg count via Sem.Step fails at record time
    s.Begin(52)
    v52 := s.Operand(0)
    c52 := s.Case("bad-x2-arity", FbNone)
    i52 := s.GuardInt32(c52, v52)
    bad_args := [i52]
    _ = s.Step(c52, StepOp.AddOverflow, bad_args[..])
    Assert(s.Failed())

    // SlotKind mismatch against attached metadata fails at record time
    s.Begin(53)
    s.SetMeta(meta)
    _ = s.Slot(SlotKind.Prop)
    Assert(s.Failed())

    // Recording a step after Return fails at record time
    s.Begin(6)
    v6 := s.Operand(0)
    c6 := s.Case("bad-x1-after-ret", FbNone)
    s.Return(c6, v6)
    _ = s.GuardInt32(c6, v6)
    Assert(s.Failed())

    // Fused-guard overflow arithmetic before AllocCell is allowed, after AllocCell fails at record time
    s.Begin(7)
    v7a := s.Operand(0)
    v7b := s.Operand(1)
    c7_ok := s.Case("ok-x8-ov-before-eff", FbNone)
    i7a := s.GuardInt32(c7_ok, v7a)
    i7b := s.GuardInt32(c7_ok, v7b)
    sum7 := s.BinInt32(c7_ok, StepOp.AddOverflow, i7a, i7b)
    _ = s.AllocCell(c7_ok, v7a)
    s.Return(c7_ok, s.BoxInt32(c7_ok, sum7))
    Assert(!s.Failed())

    s.Begin(71)
    v71 := s.Operand(0)
    c71 := s.Case("bad-x8-ov-after-eff", FbNone)
    i71 := s.GuardInt32(c71, v71)
    _ = s.AllocCell(c71, v71)
    _ = s.BinInt32(c71, StepOp.AddOverflow, i71, i71)
    Assert(s.Failed())

    // Reference produced by AllocObject itself is usable before any subsequent MayCollect,
    // and rejected if used across a second MayCollect
    s.Begin(8)
    v8 := s.Operand(0)
    c8_ok := s.Case("ok-x12-new-alloc-use", FbNone)
    sh8 := s.LoadShape(c8_ok, s.GuardObject(c8_ok, v8))
    new_obj8 := s.AllocObject(c8_ok, sh8, s.Slot(SlotKind.Alloc))
    s.Return(c8_ok, s.BoxObj(c8_ok, new_obj8))
    Assert(!s.Failed())

    s.Begin(81)
    v81 := s.Operand(0)
    c81_bad := s.Case("bad-x12-alloc-across-2nd-collect", FbNone)
    sh81 := s.LoadShape(c81_bad, s.GuardObject(c81_bad, v81))
    new_obj81 := s.AllocObject(c81_bad, sh81, s.Slot(SlotKind.Alloc))
    _ = s.AllocCell(c81_bad, v81)
    _ = s.BoxObj(c81_bad, new_obj81)
    Assert(s.Failed())

    // Param rejects all reference types (Str, Sym, Big) in addition to Obj/Elems
    s.Begin(9)
    v9 := s.Operand(0)
    c9s := s.IcCase("bad-x14-str", FbMono)
    _ = s.Param(c9s, s.GuardString(c9s, v9))
    Assert(s.Failed())

    s.Begin(91)
    v91 := s.Operand(0)
    c91 := s.IcCase("bad-x14-sym", FbMono)
    _ = s.Param(c91, s.GuardSymbol(c91, v91))
    Assert(s.Failed())

    s.Begin(92)
    v92 := s.Operand(0)
    c92 := s.IcCase("bad-x14-big", FbMono)
    _ = s.Param(c92, s.GuardBigInt(c92, v92))
    Assert(s.Failed())

    // BoxSym, BoxBig, Jump target validation, CallRuntime unknown helper, CallJs arg limit
    s.Begin(100)
    v100 := s.Operand(0)
    c100 := s.Case("ok-box-sym-big", FbNone)
    sym100 := s.GuardSymbol(c100, v100)
    s.Return(c100, s.BoxSym(c100, sym100))
    Assert(!s.Failed())

    s.Begin(101)
    v101 := s.Operand(0)
    c101 := s.Case("bad-box-big-type", FbNone)
    _ = s.BoxBig(c101, s.GuardSymbol(c101, v101))
    Assert(s.Failed())

    s.Begin(102)
    s.SetMeta(meta)
    c102 := s.Case("bad-jump-operand", FbNone)
    s.Jump(c102, 0)
    Assert(s.Failed())

    s.Begin(103)
    v103 := s.Operand(0)
    c103 := s.Case("bad-call-rt", FbNone)
    args103 := [v103]
    _ = s.CallRuntime(c103, "NoSuchHelper", args103[..])
    Assert(s.Failed())

    s.Begin(104)
    v104 := s.Operand(0)
    c104 := s.Case("bad-calljs-arity", FbNone)
    extra104 := [v104, v104, v104]
    _ = s.CallJs(c104, v104, v104, extra104[..])
    Assert(s.Failed())

    // RtEffects has no duplicate method names
    for i in 0..RtEffects.Len() {
        var j: int = i + 1
        for j < RtEffects.Len() {
            Assert(RtEffects[i].name != RtEffects[j].name)
            j = j + 1
        }
    }
}

test "Sem.Operand carries the Row operand index it names, whatever order it is declared in (vm-core Q9)" (sys: &System) {
    var s := Sem.New(sys.arena)
    s.Begin(1)
    b := s.Operand(2)
    a := s.Operand(1)
    f := s.Slot(SlotKind.Arith)
    Assert(a.operand == 1)
    Assert(b.operand == 2)
    // Declaration order no longer decides: `b` was declared first.
    Assert(b.id < a.id)
    Assert(s.DeclaredOperands() == 0b110)
    // The feedback slot and a step's result name no Row operand.
    Assert(f.operand == NoOperand)
    c := s.Case("int32", FbInt32)
    x := s.GuardInt32(c, a)
    Assert(x.operand == NoOperand)
    s.Begin(2)
    Assert(s.DeclaredOperands() == 0)
    // The operand index fills Val's pad byte: a step's five Vals stay compact.
    Assert(SizeOf[Val]() == 8)
}

test "Sem.Operand rejects an index its attached Row does not have at record time" (sys: &System) {
    row := OperandRow(
        opcode: 10,
        name: "Mov",
        group: 3,
        operand_count: 2,
        operands: [OperandKind.Reg, OperandKind.Reg, OperandKind.None, OperandKind.None, OperandKind.None],
        const_kinds: [ConstKind.None, ConstKind.None, ConstKind.None, ConstKind.None, ConstKind.None],
        slot_kind: SlotKind.None,
        fn_mask: FnMaskAll,
        write_mask: 1,
        is_terminator: false,
        is_backward_jump: false,
        can_throw: false,
        frame_cells: false,
        disasm_fmt: "d, s",
    )
    var s := Sem.New(sys.arena)
    s.Begin(10)
    s.SetMeta(row)
    _ = s.Operand(1)
    Assert(!s.Failed())
    _ = s.Operand(2)
    Assert(s.Failed())
}
