// Why: compile-time generators for Ray, checking tools, and Lumen opcode rows must validate every
// Spectrum definition against Rt and OperandRow contracts.
//
// What: Layer, RayFuel, RayDispatchFuel, RowsFuel, and Rows.
//
// How: verifies Rt method parity, fallback/CallRuntime signatures, operand indices, jump targets,
// determinism, and emits OpRows into oct_front.lumen/rows.

import oct_heap.word
import spectrum.build
import spectrum.ops
import spectrum.sem
import tuning

/// Layer witness for workspace dependency checks.
export Layer(): int {
    return 1 + build.Layer() + ops.Layer() + sem.Layer() + tuning.Layer() + word.Layer()
}

/// Fuel budget for per-group Ray slow-path gen lines.
export const RayFuel: int = 40_000_000

/// Fuel budget for RayDispatch gen lines.
export const RayDispatchFuel: int = 40_000_000

/// Fuel budget for Lumen Rows gen line.
export const RowsFuel: int = 40_000_000

// The static method of `rt` named `name`, from `methods` (rt.Methods(), read once per gen line).
FindRtMethod(methods: []Method, name: str): ?Method {
    for m in methods {
        if m.Name() == name && m.Receiver() == Receiver.Static {
            return some(m)
        }
    }
    return none
}

// Verifies the 1-to-1 correspondence between rt's static methods and sem.RtEffects, that each is non-generic and
// returns a non-void scalar, and the signatures of the two functions no Row form covers. The fallbacks' and
// runtime calls' parameter types are checked per use, against their form (CheckDef).
CheckRtSurface(g: mut Gen, methods: []Method): bool {
    for i in 0..sem.RtEffects.Len() {
        row := sem.RtEffects[i]
        if FindRtMethod(methods, row.name).IsNone() {
            g.Fail("RtEffects row names missing Rt static method")
            return false
        }
        var j: int = i + 1
        for j < sem.RtEffects.Len() {
            if sem.RtEffects[j].name == row.name {
                g.Fail("RtEffects contains duplicate method name")
                return false
            }
            j = j + 1
        }
    }
    for m in methods {
        if m.Receiver() == Receiver.Static {
            if sem.LookupRtEffects(m.Name()).IsNone() {
                g.Fail("Rt static method missing from sem.RtEffects")
                return false
            }
            if m.Generic() {
                g.Fail("Rt static method must be non-generic (03-execution.md section 3.1)")
                return false
            }
            res_t := m.Result()
            if res_t.Kind() != TypeKind.Scalar || res_t.Text() == "void" {
                g.Fail("Rt static method must return a non-void scalar value")
                return false
            }
            if m.Name() == "ReadCodeByte" || m.Name() == "DebugBreak" {
                // Two parameters and a u8: the slow-path code byte reader (code, pc) and Break's fallback (cx, pc).
                if m.Params().Len() != 2 || res_t.Text() != "u8" {
                    g.Fail("Rt.ReadCodeByte and Rt.DebugBreak take two parameters and return u8")
                    return false
                }
            }
        }
    }
    return true
}

// True iff every operand index `s` declared names an operand of `row` (Sem.Operand names a Row operand by its
// Lumen index), matching Sem.Operand's record-time check against an attached Row.
NamesOnlyRowOperands(s: &sem.Sem, row: &sem.OperandRow): bool {
    return (s.DeclaredOperands() >> u16(row.operand_count)) == 0
}

// True iff every Jump step of `s` targets the Jump operand of `row` (Sem.Jump's target is the operand index of
// the Jump). A Row has at most one Jump operand (decoded by JumpOperand), so a target
// naming any other operand would jump by an offset the definition did not name. The gen line's form of Sem.Jump's
// record-time check.
JumpsNameRowJump(s: &sem.Sem, row: &sem.OperandRow): bool {
    jump := Cast[i64](JumpOperand(row))
    for st in s.Steps() {
        if st.op == sem.StepOp.JumpRel && (jump < 0 || st.imm != jump) {
            return false
        }
    }
    return true
}

// Verifies terminated cases, Otherwise, OpId, Row checks (operand indices, Jump targets, slot kind), determinism,
// (record-twice determinism) and the IC stub limit.
CheckDefCore(g: mut Gen, op: ops.Op, s: mut sem.Sem, s2: mut sem.Sem): bool {
    build.Build(s, op)
    if s.Failed() {
        g.Fail(s.Error())
        return false
    }
    if s.OpId() != Cast[int](ops.OpCode(op)) {
        g.Fail("X1 violation: Spectrum definition OpId disagrees with OpCode(op)")
        return false
    }
    row := ops.OpMetaOf(op)
    if !NamesOnlyRowOperands(&*s, &row) {
        g.Fail("X2 violation: Spectrum definition names an operand index its Row does not have")
        return false
    }
    if !JumpsNameRowJump(&*s, &row) {
        g.Fail("X2 violation: Spectrum Jump step does not target its Row's Jump operand")
        return false
    }
    build.Build(s2, op)
    if s2.Failed() || s.OpId() != s2.OpId() || s.SlotKindVal() != s2.SlotKindVal() || s.DeclaredOperands() != s2.DeclaredOperands() || s.CaseCount() != s2.CaseCount() || s.StepCount() != s2.StepCount() || s.Fallback() != s2.Fallback() {
        g.Fail("X13 violation: Spectrum definition is non-deterministic")
        return false
    }
    cs1 := s.Cases()
    cs2 := s2.Cases()
    for ci in 0..cs1.Len() {
        if !cs1[ci].terminated {
            g.Fail("X1 violation: Spectrum case does not terminate with Return, Jump, or Throw")
            return false
        }
        if cs1[ci].name != cs2[ci].name || cs1[ci].is_ic != cs2[ci].is_ic || cs1[ci].feedback != cs2[ci].feedback || cs1[ci].effects != cs2[ci].effects {
            g.Fail("X13 violation: Spectrum case metadata differs across runs")
            return false
        }
    }
    st1 := s.Steps()
    st2 := s2.Steps()
    for si in 0..st1.Len() {
        if st1[si].case_id != st2[si].case_id || st1[si].op != st2[si].op || st1[si].result.id != st2[si].result.id || st1[si].result.ty != st2[si].result.ty || st1[si].arg_count != st2[si].arg_count || st1[si].name != st2[si].name || st1[si].imm != st2[si].imm || st1[si].effects != st2[si].effects {
            g.Fail("X13 violation: Spectrum steps differ across runs")
            return false
        }
        var ai: int = 0
        ac := Cast[int](st1[si].arg_count)
        for ai < ac {
            if st1[si].args[ai].id != st2[si].args[ai].id || st1[si].args[ai].ty != st2[si].args[ai].ty || st1[si].args[ai].operand != st2[si].args[ai].operand {
                g.Fail("X13 violation: Spectrum step operands differ across runs")
                return false
            }
            ai = ai + 1
        }
    }
    fb := s.Fallback()
    if fb.Len() == 0 {
        g.Fail("X1 violation: Spectrum definition missing Otherwise fallback")
        return false
    }
    if sem.LookupRtEffects(fb).IsNone() {
        g.Fail("Spectrum Otherwise names function missing from sem.RtEffects")
        return false
    }
    if s.SlotKindVal() != row.slot_kind {
        g.Fail("Spectrum SlotKind disagrees with OpMetaOf")
        return false
    }
    for ci in 0..cs1.Len() {
        if cs1[ci].is_ic {
            var run_ops: int = 0
            cid_u16 := Trunc[u16](ci)
            for st in st1 {
                if st.case_id == cid_u16 && st.op != sem.StepOp.AttachStep && st.op != sem.StepOp.ParamStep {
                    run_ops = run_ops + 1
                }
            }
            if run_ops > sem.MaxIcStubOps {
                g.Fail("IC case exceeds 32-op stub limit (03-execution.md section 3.7)")
                return false
            }
        }
    }
    return true
}

// `m`'s signature as RtSig: its parameters' names and type texts (the first MaxRtParams) and its result's text.
SigOf(m: &Method): RtSig {
    params := m.Params()
    var sig := RtSig(count: params.Len(), names: [""; MaxRtParams], types: [""; MaxRtParams], result: m.Result().Text())
    for i in 0..params.Len() {
        if i == MaxRtParams {
            break
        }
        sig.names[i] = params[i].Name()
        sig.types[i] = params[i].Type().Text()
    }
    return sig
}

// Checks `Rt.<name>`, which `what` names (the op and whose function it is), against `want`: it exists and its
// parameter and result types match the derived fallback form.
CheckRtCall(g: mut Gen, ar: &Arena, methods: []Method, what: str, name: str, want: &Want): bool {
    m := FindRtMethod(methods, name) else {
        g.Fail(Join2(ar, what, ": names a function Rt does not have"))
        return false
    }
    err := SigError(ar, what, name, want, &SigOf(&m))
    if err.Len() != 0 {
        g.Fail(err)
        return false
    }
    return true
}

// Verifies structural invariants, determinism, and the IC stub limit (CheckDefCore), then each Otherwise and CallRuntime against `Rt`, and
// returns the form of op's fallback, none once the gen line failed. The Otherwise has the form op's Row gives (FormOf;
// a Row that fits neither is refused), each CallRuntime the value form of its arguments: one pass over the
// definition's steps, with `methods` read once per gen line.
CheckDef(g: mut Gen, ar: &Arena, methods: []Method, op: ops.Op, s: mut sem.Sem, s2: mut sem.Sem): ?Form {
    if !CheckDefCore(g, op, s, s2) {
        return none
    }
    name := ops.OpName(op)
    row := ops.OpMetaOf(op)
    form := FormOf(&row) else {
        g.Fail(Join2(ar, "Spectrum op's Row fits neither Rt fallback form (03 3.1): ", name))
        return none
    }
    if op == ops.Op.Break {
        // Ray's Break arm calls DebugBreak by name; CheckRtSurface checks its (cx, pc): u8 signature.
        if s.Fallback() != "DebugBreak" {
            g.Fail("Break's Otherwise must be Rt.DebugBreak (L-241)")
            return none
        }
    } else if !CheckRtCall(g, ar, methods, Join2(ar, name, "'s Otherwise"), s.Fallback(), &WantOfForm(&form)) {
        return none
    }
    for st in s.Steps() {
        if st.op == sem.StepOp.CallRuntime {
            what := Join2(ar, name, "'s CallRuntime")
            want := WantOfCall(&st) else {
                g.Fail(Join2(ar, what, ": more than 3 arguments (the value form's limit)"))
                return none
            }
            if !CheckRtCall(g, ar, methods, what, st.name, &want) {
                return none
            }
        }
    }
    return some(form)
}

EmitOperandKind(k: sem.OperandKind): Code {
    return match k {
        sem.OperandKind.None { quote { sem.OperandKind.None } }
        sem.OperandKind.Reg { quote { sem.OperandKind.Reg } }
        sem.OperandKind.RegRun { quote { sem.OperandKind.RegRun } }
        sem.OperandKind.Imm { quote { sem.OperandKind.Imm } }
        sem.OperandKind.Const { quote { sem.OperandKind.Const } }
        sem.OperandKind.Slot { quote { sem.OperandKind.Slot } }
        sem.OperandKind.Jump { quote { sem.OperandKind.Jump } }
        sem.OperandKind.Intrinsic { quote { sem.OperandKind.Intrinsic } }
        sem.OperandKind.Capture { quote { sem.OperandKind.Capture } }
        sem.OperandKind.Index { quote { sem.OperandKind.Index } }
    }
}

EmitConstKind(k: sem.ConstKind): Code {
    return match k {
        sem.ConstKind.None { quote { sem.ConstKind.None } }
        sem.ConstKind.Any { quote { sem.ConstKind.Any } }
        sem.ConstKind.Double { quote { sem.ConstKind.Double } }
        sem.ConstKind.Int32 { quote { sem.ConstKind.Int32 } }
        sem.ConstKind.Atom { quote { sem.ConstKind.Atom } }
        sem.ConstKind.BigInt { quote { sem.ConstKind.BigInt } }
        sem.ConstKind.Template { quote { sem.ConstKind.Template } }
        sem.ConstKind.RegExp { quote { sem.ConstKind.RegExp } }
        sem.ConstKind.Function { quote { sem.ConstKind.Function } }
        sem.ConstKind.Boilerplate { quote { sem.ConstKind.Boilerplate } }
        sem.ConstKind.Class { quote { sem.ConstKind.Class } }
        sem.ConstKind.Struct { quote { sem.ConstKind.Struct } }
        sem.ConstKind.ScopeDesc { quote { sem.ConstKind.ScopeDesc } }
        sem.ConstKind.SwitchTable { quote { sem.ConstKind.SwitchTable } }
        sem.ConstKind.GlobalDecls { quote { sem.ConstKind.GlobalDecls } }
    }
}

EmitSlotKind(k: sem.SlotKind): Code {
    return match k {
        sem.SlotKind.None { quote { sem.SlotKind.None } }
        sem.SlotKind.Arith { quote { sem.SlotKind.Arith } }
        sem.SlotKind.Compare { quote { sem.SlotKind.Compare } }
        sem.SlotKind.Prop { quote { sem.SlotKind.Prop } }
        sem.SlotKind.KeyedProp { quote { sem.SlotKind.KeyedProp } }
        sem.SlotKind.Call { quote { sem.SlotKind.Call } }
        sem.SlotKind.Alloc { quote { sem.SlotKind.Alloc } }
        sem.SlotKind.Iter { quote { sem.SlotKind.Iter } }
        sem.SlotKind.Loop { quote { sem.SlotKind.Loop } }
    }
}

EmitRow(g: &Gen, r: &sem.OperandRow): Code {
    op_s := g.Str(r.name)
    fmt_s := g.Str(r.disasm_fmt)
    o0 := EmitOperandKind(r.operands[0])
    o1 := EmitOperandKind(r.operands[1])
    o2 := EmitOperandKind(r.operands[2])
    o3 := EmitOperandKind(r.operands[3])
    o4 := EmitOperandKind(r.operands[4])
    c0 := EmitConstKind(r.const_kinds[0])
    c1 := EmitConstKind(r.const_kinds[1])
    c2 := EmitConstKind(r.const_kinds[2])
    c3 := EmitConstKind(r.const_kinds[3])
    c4 := EmitConstKind(r.const_kinds[4])
    sk := EmitSlotKind(r.slot_kind)
    return quote {
        sem.OperandRow(
            opcode: $(r.opcode),
            name: $op_s,
            group: $(r.group),
            operand_count: $(r.operand_count),
            operands: [$o0, $o1, $o2, $o3, $o4],
            const_kinds: [$c0, $c1, $c2, $c3, $c4],
            slot_kind: $sk,
            fn_mask: $(r.fn_mask),
            write_mask: $(r.write_mask),
            is_terminator: $(r.is_terminator),
            is_backward_jump: $(r.is_backward_jump),
            can_throw: $(r.can_throw),
            frame_cells: $(r.frame_cells),
            disasm_fmt: $fmt_s,
        )
    }
}

/// Emits Lumen verifier and disassembler opcode rows into `oct_front.lumen/rows`.
/// Enforces compile-time 1:1 parity between `ops.Op` enum variants and the typed-const `specs` table (`ops.OpSpecs`),
/// plus terminated cases, Otherwise fallbacks, and record-twice determinism across all operations.
export Rows(g: mut Gen, op_ty: Type, specs: [ops.OpCount]ops.OpSpec) {
    // INVARIANT EVAL-ARENA: EvalArena runs only inside compile-time generators (E0705 forbids native calls).
    ar := EvalArena()
    variants := op_ty.Variants()
    if variants.Len() != ops.OpCount || specs.Len() != ops.OpCount {
        g.FailOn(op_ty, "Op enum variant count disagrees with ops.OpSpecs length")
        return
    }
    var s := sem.Sem.New(ar)
    var s2 := sem.Sem.New(ar)
    var entries := quote {}
    var first := true
    for i in 0..ops.OpCount {
        spec := &specs[i]
        v := variants[i]
        discr := v.Discr() else {
            g.FailOn(op_ty, "Op enum variant missing discriminant")
            return
        }
        if discr != i64(i) || Cast[int](ops.OpCode(spec.op)) != i || Cast[int](spec.meta.opcode) != i {
            g.FailOn(op_ty, "OpSpecs entry opcode/discriminant disagrees with Op enum order")
            return
        }
        if v.Name() != spec.meta.name {
            g.FailOn(op_ty, "OpSpecs entry name disagrees with Op enum variant name")
            return
        }
        if spec.has_dest != ((spec.meta.write_mask & 1) != 0) {
            g.FailOn(op_ty, "OpSpecs entry has_dest disagrees with write_mask")
            return
        }
        if !CheckDefCore(g, spec.op, mut s, mut s2) {
            return
        }
        row_code := EmitRow(&*g, &spec.meta)
        if first {
            entries = row_code
            first = false
        } else {
            entries = entries.Then(quote { , $row_code })
        }
    }
    row_count := g.Ident("RowCount")
    op_rows := g.Ident("OpRows")
    g.Emit(quote {
        /// Layer witness emitted into the generated leaf module.
        export Layer(): int {
            return 1
        }

        /// Number of base opcodes in OpRows.
        export const $row_count: int = $(ops.OpCount)

        /// Generated Lumen opcode metadata table derived from Spectrum.
        export const $op_rows: [$(ops.OpCount)]sem.OperandRow = [$entries]

        /// Looks up the OperandRow for a base opcode byte, or none if out of range.
        export RowOf(opcode: u8): ?sem.OperandRow {
            idx := Cast[int](opcode)
            if idx < 0 || idx >= $row_count {
                return none
            }
            return some($op_rows[idx])
        }
    })
}
