// Why: verify Spectrum generator validation rules, operand-index binding, fallback form derivation,
// and Rt signature checking.
//
// What: unit tests for stage fuel constants, operand-index vs declaration-order binding, bad
// operand/jump validation, FormOf rules, and SigError diagnostics.
//
// How: constructs valid and deliberately invalid Sem definitions and Rows to verify compile-time
// checker invariants.

import spectrum.ops
import spectrum.sem

test "spectrum/gens exposes stage fuel constants and layer witness" {
    Assert(Layer() >= 1)
    Assert(RayFuel == 40_000_000)
    Assert(RayDispatchFuel == 40_000_000)
    Assert(RowsFuel == 40_000_000)
}

test "Ray binds a Sem operand to the Row input its index names, not to its declaration order (vm-core Q9)" (sys: &System) {
    // Sub's Row is `d, a, b, f`: inputs 1 and 2 are Row operands 1 and 2. The definition declares `b` before `a`, so
    // binding by declaration order (the old rule) would read `a` from input 2 and `b` from input 1.
    row := ops.OpMetaOf(ops.Op.Sub)
    var s := sem.Sem.New(sys.arena)
    s.Begin(Cast[int](ops.OpCode(ops.Op.Sub)))
    b := s.Operand(2)
    a := s.Operand(1)
    d := s.Operand(0)
    f := s.Slot(sem.SlotKind.Arith)
    c := s.Case("int32", sem.FbInt32)
    x := s.GuardInt32(c, a)
    y := s.GuardInt32(c, b)
    s.Return(c, s.BoxInt32(c, s.BinInt32(c, sem.StepOp.SubOverflow, x, y)))
    s.Otherwise("GenericSub")
    Assert(!s.Failed())
    Assert(BoundInput(&row, a) == 1)
    Assert(BoundInput(&row, b) == 2)
    // The destination, the feedback slot and a step's result bind to no input.
    Assert(BoundInput(&row, d) == -1)
    Assert(BoundInput(&row, f) == -1)
    Assert(BoundInput(&row, x) == -1)
    Assert(InputsRead(&s, &row) == 2)
    Assert(NamesOnlyRowOperands(&s, &row))

    // A case that reads the destination reads no input: the Ray gen line fails on it.
    s.Begin(Cast[int](ops.OpCode(ops.Op.Sub)))
    d2 := s.Operand(0)
    _ = s.Slot(sem.SlotKind.Arith)
    c2 := s.Case("reads-d", sem.FbInt32)
    s.Return(c2, d2)
    s.Otherwise("GenericSub")
    Assert(!s.Failed())
    Assert(InputsRead(&s, &row) == -1)

    // A jump row (`s, o`): the condition is input 1, the jump offset is no input.
    jrow := ops.OpMetaOf(ops.Op.JmpTrue)
    s.Begin(Cast[int](ops.OpCode(ops.Op.JmpTrue)))
    o := s.Operand(1)
    cond := s.Operand(0)
    Assert(BoundInput(&jrow, cond) == 1)
    Assert(BoundInput(&jrow, o) == -1)
}

test "X2 rejects a definition naming an operand index its Row does not have" (sys: &System) {
    // Return's Row is `s`, one operand.
    row := ops.OpMetaOf(ops.Op.Return)
    var s := sem.Sem.New(sys.arena)
    s.Begin(Cast[int](ops.OpCode(ops.Op.Return)))
    _ = s.Operand(0)
    Assert(NamesOnlyRowOperands(&s, &row))
    _ = s.Operand(1)
    Assert(!s.Failed())
    Assert(!NamesOnlyRowOperands(&s, &row))
}

test "X2 rejects a Jump step that does not target its Row's Jump operand" (sys: &System) {
    // JmpTrue's Row is `s, o`: Jump operand 1. No Row is attached, as in a hand-written definition, so only the gen
    // line's check sees a wrong target.
    row := ops.OpMetaOf(ops.Op.JmpTrue)
    var s := sem.Sem.New(sys.arena)
    s.Begin(Cast[int](ops.OpCode(ops.Op.JmpTrue)))
    s.Jump(s.Case("taken", sem.FbNone), 1)
    Assert(JumpsNameRowJump(&s, &row))
    s.Jump(s.Case("names-the-condition", sem.FbNone), 0)
    Assert(!s.Failed())
    Assert(!JumpsNameRowJump(&s, &row))

    // A Row with no Jump operand (Return's `s`) takes no jump, whatever the target.
    ret := ops.OpMetaOf(ops.Op.Return)
    s.Begin(Cast[int](ops.OpCode(ops.Op.Return)))
    s.Jump(s.Case("jump", sem.FbNone), 0)
    Assert(!s.Failed())
    Assert(!JumpsNameRowJump(&s, &ret))
}

// The value form's inputs of `f`, as forms.mk's type texts.
FormTexts(f: &Form): [3]str {
    w := WantOfForm(f)
    return [w.types[0], w.types[1], w.types[2]]
}

test "FormOf derives each op's fallback form from its Row alone (03 3.1; vm-core Q2, Q3, Q8)" {
    // The value form: one type per input, in order; a register is a value word, an Imm an i32, an atom its id.
    // StrictEq's fallback runs no script (RtEffects), so its Row `d, a, b, f` gives two value words.
    seq := FormOf(&ops.OpMetaOf(ops.Op.StrictEq)).Must()
    Assert(!seq.frame && seq.count == 2 && seq.inputs[0] == InputForm.Value && seq.inputs[1] == InputForm.Value)
    ldi := FormOf(&ops.OpMetaOf(ops.Op.LdInt)).Must()
    Assert(!ldi.frame && ldi.count == 1 && ldi.inputs[0] == InputForm.Imm)
    tog := FormOf(&ops.OpMetaOf(ops.Op.TypeOfGlobal)).Must()
    Assert(!tog.frame && tog.count == 1 && tog.inputs[0] == InputForm.Atom && FormTexts(&tog)[0] == "u32")
    // A fallback that may run script takes the frame form even when its Row's inputs alone give the value form:
    // e.g., Add, GetNamed, SetNamed. The same Rows under a name with no
    // RtEffects row give the value form back, so the effect decides: `d, o, k` with an atom, and `o, k, v`, no
    // destination, the atom in the middle.
    for op in [ops.Op.Add, ops.Op.GetNamed, ops.Op.SetNamed, ops.Op.GetGlobal, ops.Op.Eq, ops.Op.IterNext] {
        Assert(FormOf(&ops.OpMetaOf(op)).Must().frame)
    }
    var getn_row := ops.OpMetaOf(ops.Op.GetNamed)
    getn_row.name = "NoSuchOp"
    getn := FormOf(&getn_row).Must()
    Assert(!getn.frame && getn.count == 2 && getn.inputs[1] == InputForm.Atom)
    Assert(FormTexts(&getn)[0] == "u64" && FormTexts(&getn)[1] == "u32")
    var setn_row := ops.OpMetaOf(ops.Op.SetNamed)
    setn_row.name = "NoSuchOp"
    setn := FormOf(&setn_row).Must()
    Assert(!setn.frame && setn.count == 3 && setn.inputs[0] == InputForm.Value && setn.inputs[1] == InputForm.Atom && setn.inputs[2] == InputForm.Value)
    // LdConst's constant of any kind is the word Ray made from it; LdUndef takes h alone.
    ldc := FormOf(&ops.OpMetaOf(ops.Op.LdConst)).Must()
    Assert(!ldc.frame && ldc.count == 1 && ldc.inputs[0] == InputForm.Value)
    Assert(FormOf(&ops.OpMetaOf(ops.Op.LdUndef)).Must().count == 0)
    // The frame form: jumps, switches, Loop, RegRun ops, multi-destination ops, and the Rows the value form cannot
    // type (a capture, a fourth input).
    for op in [ops.Op.Jmp, ops.Op.JmpTrue, ops.Op.Loop, ops.Op.SwitchInt, ops.Op.SwitchCompletion, ops.Op.GetPending, ops.Op.ForInNext, ops.Op.Call, ops.Op.LdCapture, ops.Op.DefineMethod] {
        Assert(FormOf(&ops.OpMetaOf(op)).Must().frame)
    }
    // An op whose Row sets `frame_cells` takes the frame form even when its inputs alone would give the value form:
    // CoerceThis has none, BindThis one register, DynamicImport two registers and an Imm, CallSpread and
    // NewSpread three registers. Clearing the flag gives the value form back, so the flag decides.
    for op in [ops.Op.CoerceThis, ops.Op.BindThis, ops.Op.GetSuper, ops.Op.GenStart, ops.Op.ImportMeta, ops.Op.Debugger, ops.Op.DynamicImport, ops.Op.CallSpread, ops.Op.NewSpread] {
        Assert(ops.OpMetaOf(op).frame_cells && FormOf(&ops.OpMetaOf(op)).Must().frame)
    }
    var unflagged := ops.OpMetaOf(ops.Op.BindThis)
    unflagged.frame_cells = false
    Assert(!FormOf(&unflagged).Must().frame)
    var spread := ops.OpMetaOf(ops.Op.CallSpread)
    spread.frame_cells = false
    spread.name = "NoSuchOp"
    unflagged_spread := FormOf(&spread).Must()
    Assert(!unflagged_spread.frame && unflagged_spread.count == 3)
    // The frame form's parameters after `h`: the VM stack, fp, pc and the frame's verified code slice.
    frame_want := WantOfForm(&FormOf(&ops.OpMetaOf(ops.Op.Loop)).Must())
    Assert(frame_want.count == 4 && frame_want.types[0] == "mut VmStack" && frame_want.types[1] == "u64" && frame_want.types[2] == "u32" && frame_want.types[3] == "[]u8")
    // A Row with an operand of no kind inside its count fits neither form: the gen line refuses it.
    var bad := ops.OpMetaOf(ops.Op.Add)
    bad.operands[2] = sem.OperandKind.None
    Assert(FormOf(&bad).IsNone())
}

test "The gen check fails a definition whose fallback has the wrong parameter or result type, naming op and parameter" (sys: &System) {
    // StrictEq's definition names GenericStrictEq; its Row `d, a, b, f` gives the value form (h, u64, u64): u64.
    var s := sem.Sem.New(sys.arena)
    s.Begin(Cast[int](ops.OpCode(ops.Op.StrictEq)))
    a := s.Operand(1)
    b := s.Operand(2)
    _ = s.Slot(sem.SlotKind.Compare)
    c := s.Case("int32", sem.FbInt32)
    s.Return(c, s.BoxBool(c, s.CmpInt32(c, sem.StepOp.CmpEqI, s.GuardInt32(c, a), s.GuardInt32(c, b))))
    s.Otherwise("GenericStrictEq")
    Assert(!s.Failed())
    want := WantOfForm(&FormOf(&ops.OpMetaOf(ops.Op.StrictEq)).Must())
    what := "StrictEq's Otherwise"
    right := RtSig(count: 3, names: ["h", "a", "b", "", ""], types: ["mut Heap", "u64", "u64", "", ""], result: "u64")
    Assert(SigError(sys.arena, what, s.Fallback(), &want, &right).Len() == 0)
    // The second input typed as an i32 (the old Imm boxing's mistake in reverse): the error names op and parameter.
    wrong := RtSig(count: 3, names: ["h", "a", "b", "", ""], types: ["mut Heap", "u64", "i32", "", ""], result: "u64")
    e1 := SigError(sys.arena, what, s.Fallback(), &want, &wrong)
    Assert(e1.Has("StrictEq's Otherwise") && e1.Has("Rt.GenericStrictEq") && e1.Has("parameter 3 `b` is `i32`") && e1.Has("wants `u64`"))
    // A missing parameter, a Heap taken by `&`, and a u8 result fail too.
    short := RtSig(count: 2, names: ["h", "a", "", "", ""], types: ["mut Heap", "u64", "", "", ""], result: "u64")
    Assert(SigError(sys.arena, what, s.Fallback(), &want, &short).Has("takes 2 parameters"))
    by_ref := RtSig(count: 3, names: ["h", "a", "b", "", ""], types: ["&Heap", "u64", "u64", "", ""], result: "u64")
    Assert(SigError(sys.arena, what, s.Fallback(), &want, &by_ref).Has("parameter 1 `h`"))
    small := RtSig(count: 3, names: ["h", "a", "b", "", ""], types: ["mut Heap", "u64", "u64", "", ""], result: "u8")
    Assert(SigError(sys.arena, what, s.Fallback(), &want, &small).Has("returns `u8`"))
    // The old uniform shape (h, a, b) is wrong for a frame-form op such as Loop.
    loop_want := WantOfForm(&FormOf(&ops.OpMetaOf(ops.Op.Loop)).Must())
    Assert(SigError(sys.arena, "Loop's Otherwise", "GenericLoop", &loop_want, &right).Has("takes 3 parameters, its form wants 5"))
    // And BindThis's value-form signature is rejected once its Row marks `frame_cells`.
    bind_want := WantOfForm(&FormOf(&ops.OpMetaOf(ops.Op.BindThis)).Must())
    old_bind := RtSig(count: 2, names: ["h", "s", "", "", ""], types: ["mut Heap", "u64", "", "", ""], result: "u64")
    Assert(SigError(sys.arena, "BindThis's Otherwise", "GenericBindThis", &bind_want, &old_bind).Has("takes 2 parameters, its form wants 5"))
    // A four-parameter frame form without a code slice is refused: the fifth parameter is the slice, a value
    // safe code cannot forge.
    four := RtSig(count: 4, names: ["h", "vs", "fp", "pc", ""], types: ["mut Heap", "mut VmStack", "u64", "u32", ""], result: "u64")
    Assert(SigError(sys.arena, "Loop's Otherwise", "GenericLoop", &loop_want, &four).Has("takes 4 parameters, its form wants 5"))
    five := RtSig(count: 5, names: ["h", "vs", "fp", "pc", "code"], types: ["mut Heap", "mut VmStack", "u64", "u32", "[]u8"], result: "u64")
    Assert(SigError(sys.arena, "Loop's Otherwise", "GenericLoop", &loop_want, &five).Len() == 0)
    var not_slice := five
    not_slice.types[4] = "u64"
    Assert(SigError(sys.arena, "Loop's Otherwise", "GenericLoop", &loop_want, &not_slice).Has("parameter 5 `code`"))
}

test "CallRuntime's function takes its arguments' Ray forms, at most three" (sys: &System) {
    var s := sem.Sem.New(sys.arena)
    s.Begin(Cast[int](ops.OpCode(ops.Op.Add)))
    a := s.Operand(1)
    c := s.Case("call", sem.FbNone)
    x := s.GuardInt32(c, a)
    one := [a, x]
    _ = s.CallRuntime(c, "StringConcat", one[..])
    four := [a, a, a, a]
    _ = s.CallRuntime(c, "StringConcat", four[..])
    // A guarded reference is passed as its cage index in Ray's lowered form.
    c_ref := s.Case("refs", sem.FbNone)
    gs := s.GuardString(c_ref, a)
    gb := s.GuardString(c_ref, s.Operand(2))
    refs := [gs, gb]
    _ = s.CallRuntime(c_ref, "StringConcat", refs[..])
    Assert(!s.Failed())
    var calls: int = 0
    for st in s.Steps() {
        if st.op != sem.StepOp.CallRuntime {
            continue
        }
        calls += 1
        if st.arg_count == 2 {
            w := WantOfCall(&st).Must()
            if st.args[0].ty == sem.SemType.Str {
                Assert(w.count == 2 && w.types[0] == "u32" && w.types[1] == "u32")
            } else {
                Assert(w.count == 2 && w.types[0] == "u64" && w.types[1] == "i32")
            }
        } else {
            Assert(WantOfCall(&st).IsNone())
        }
    }
    Assert(calls == 3)
}
