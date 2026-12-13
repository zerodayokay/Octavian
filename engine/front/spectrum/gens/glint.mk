// Why: the Glint baseline JIT needs generated x86-64 emitters for non-driver Spectrum opcodes without
// hand-maintaining per-opcode boilerplate.
//
// What: GlintFuel and GlintControl.
//
// How: inspects each opcode's Sem fast cases to emit inline x86-64
// integer/double/comparison/constant/move/branch paths with deferred slow-path calls, lowering
// remaining ops directly to CallGeneric.

import oct_heap.word
import spectrum.ops
import spectrum.sem

/// Fuel for the Glint emitter generator (covers all Spectrum opcodes).
export const GlintFuel: int = 80_000_000

GlintIsDriverOp(op: ops.Op): bool {
    return match op {
        .Jmp | .Return | .Call | .CallUndefThis | .CallSpread | .New | .NewSpread | .SuperCall | .SuperCallSpread { true }
        _ { false }
    }
}

GleSingleton(g: mut Gen, a: &Arena, op: ops.Op, s: &sem.Sem): ?Code {
    name := ops.OpName(op)
    row := ops.OpMetaOf(op)
    if row.operand_count != 1 || row.write_mask != 1 || row.operands[0] != sem.OperandKind.Reg || row.slot_kind != sem.SlotKind.None {
        g.Fail(Join2(a, name, ": Glint singleton requires one destination register and no feedback slot"))
        return none
    }
    cases := s.Cases()
    steps := s.Steps()
    if op == ops.Op.LdHole {
        if cases.Len() == 0 && steps.Len() == 0 && s.Fallback() == "GenericLdHole" &&
            (sem.LookupRtEffects(s.Fallback()) else { sem.EffMayThrow }) == sem.EffPure {
            return some(quote { word.Hole })
        }
        g.Fail("LdHole: Glint requires Otherwise(GenericLdHole) with no cases or steps and a pure fallback")
        return none
    }
    if cases.Len() != 1 || cases[0].is_ic || cases[0].feedback != sem.FbNone || steps.Len() != 2 ||
        steps[0].arg_count != 0 || steps[1].op != sem.StepOp.ReturnVal || steps[1].arg_count != 1 ||
        steps[1].args[0].id != steps[0].result.id {
        g.Fail(Join2(a, name, ": Glint singleton requires one unconditional fixed-word return without feedback"))
        return none
    }
    return match steps[0].op {
        sem.StepOp.Undefined { some(quote { word.Undefined }) }
        sem.StepOp.Null { some(quote { word.Null }) }
        sem.StepOp.FalseVal { some(quote { word.False }) }
        sem.StepOp.TrueVal { some(quote { word.True }) }
        _ {
            g.Fail(Join2(a, name, ": unrecognized Glint singleton step"))
            none
        }
    }
}

GlintEmitterBody(op: ops.Op, code_u16: int, gpr_ty: Code, cond_ty: Code): Code {
    return match op {
        .Nop { quote {} }
        .Mov {
            quote { g.MovCell(ops.cell[0], ops.cell[1]) }
        }
        .LdInt {
            quote { g.StoreInt32ImmCell(ops.cell[0], Trunc[i32](ops.imm[1])) }
        }
        .Add {
            quote {
                d := g.Defer($(code_u16), &ops)
                g.TestCellHigh(ops.cell[1], word.HiInt32, d.entry)
                g.TestCellHigh(ops.cell[2], word.HiInt32, d.entry)
                g.LoadCellU32($gpr_ty.Rax, ops.cell[1])
                g.LoadCellU32($gpr_ty.Rcx, ops.cell[2])
                g.AddInt32($gpr_ty.Rax, $gpr_ty.Rcx, d.entry)
                g.StoreInt32Cell(ops.cell[0], $gpr_ty.Rax)
                g.Bind(d.resume)
            }
        }
        .Sub {
            quote {
                d := g.Defer($(code_u16), &ops)
                g.TestCellHigh(ops.cell[1], word.HiInt32, d.entry)
                g.TestCellHigh(ops.cell[2], word.HiInt32, d.entry)
                g.LoadCellU32($gpr_ty.Rax, ops.cell[1])
                g.LoadCellU32($gpr_ty.Rcx, ops.cell[2])
                g.SubInt32($gpr_ty.Rax, $gpr_ty.Rcx, d.entry)
                g.StoreInt32Cell(ops.cell[0], $gpr_ty.Rax)
                g.Bind(d.resume)
            }
        }
        .Mul {
            quote {
                d := g.Defer($(code_u16), &ops)
                g.TestCellHigh(ops.cell[1], word.HiInt32, d.entry)
                g.TestCellHigh(ops.cell[2], word.HiInt32, d.entry)
                g.LoadCellU32($gpr_ty.Rax, ops.cell[1])
                g.LoadCellU32($gpr_ty.Rcx, ops.cell[2])
                g.MulInt32($gpr_ty.Rax, $gpr_ty.Rcx, $gpr_ty.Rdx, d.entry)
                g.StoreInt32Cell(ops.cell[0], $gpr_ty.Rax)
                g.Bind(d.resume)
            }
        }
        .AddImm {
            quote {
                d := g.Defer($(code_u16), &ops)
                g.TestCellHigh(ops.cell[1], word.HiInt32, d.entry)
                g.LoadCellU32($gpr_ty.Rax, ops.cell[1])
                g.AddInt32Imm($gpr_ty.Rax, Trunc[i32](ops.imm[2]), d.entry)
                g.StoreInt32Cell(ops.cell[0], $gpr_ty.Rax)
                g.Bind(d.resume)
            }
        }
        .SubImm {
            quote {
                d := g.Defer($(code_u16), &ops)
                g.TestCellHigh(ops.cell[1], word.HiInt32, d.entry)
                g.LoadCellU32($gpr_ty.Rax, ops.cell[1])
                g.SubInt32Imm($gpr_ty.Rax, Trunc[i32](ops.imm[2]), d.entry)
                g.StoreInt32Cell(ops.cell[0], $gpr_ty.Rax)
                g.Bind(d.resume)
            }
        }
        .Inc {
            quote {
                d := g.Defer($(code_u16), &ops)
                g.TestCellHigh(ops.cell[1], word.HiInt32, d.entry)
                g.LoadCellU32($gpr_ty.Rax, ops.cell[1])
                g.IncInt32($gpr_ty.Rax, d.entry)
                g.StoreInt32Cell(ops.cell[0], $gpr_ty.Rax)
                g.Bind(d.resume)
            }
        }
        .Dec {
            quote {
                d := g.Defer($(code_u16), &ops)
                g.TestCellHigh(ops.cell[1], word.HiInt32, d.entry)
                g.LoadCellU32($gpr_ty.Rax, ops.cell[1])
                g.DecInt32($gpr_ty.Rax, d.entry)
                g.StoreInt32Cell(ops.cell[0], $gpr_ty.Rax)
                g.Bind(d.resume)
            }
        }
        .Neg {
            quote {
                d := g.Defer($(code_u16), &ops)
                g.TestCellHigh(ops.cell[1], word.HiInt32, d.entry)
                g.LoadCellU32($gpr_ty.Rax, ops.cell[1])
                g.NegInt32($gpr_ty.Rax, d.entry)
                g.StoreInt32Cell(ops.cell[0], $gpr_ty.Rax)
                g.Bind(d.resume)
            }
        }
        .BitAnd {
            quote {
                d := g.Defer($(code_u16), &ops)
                g.TestCellHigh(ops.cell[1], word.HiInt32, d.entry)
                g.TestCellHigh(ops.cell[2], word.HiInt32, d.entry)
                g.LoadCellU32($gpr_ty.Rax, ops.cell[1])
                g.LoadCellU32($gpr_ty.Rcx, ops.cell[2])
                g.BitAndInt32($gpr_ty.Rax, $gpr_ty.Rcx)
                g.StoreInt32Cell(ops.cell[0], $gpr_ty.Rax)
                g.Bind(d.resume)
            }
        }
        .BitOr {
            quote {
                d := g.Defer($(code_u16), &ops)
                g.TestCellHigh(ops.cell[1], word.HiInt32, d.entry)
                g.TestCellHigh(ops.cell[2], word.HiInt32, d.entry)
                g.LoadCellU32($gpr_ty.Rax, ops.cell[1])
                g.LoadCellU32($gpr_ty.Rcx, ops.cell[2])
                g.BitOrInt32($gpr_ty.Rax, $gpr_ty.Rcx)
                g.StoreInt32Cell(ops.cell[0], $gpr_ty.Rax)
                g.Bind(d.resume)
            }
        }
        .BitXor {
            quote {
                d := g.Defer($(code_u16), &ops)
                g.TestCellHigh(ops.cell[1], word.HiInt32, d.entry)
                g.TestCellHigh(ops.cell[2], word.HiInt32, d.entry)
                g.LoadCellU32($gpr_ty.Rax, ops.cell[1])
                g.LoadCellU32($gpr_ty.Rcx, ops.cell[2])
                g.BitXorInt32($gpr_ty.Rax, $gpr_ty.Rcx)
                g.StoreInt32Cell(ops.cell[0], $gpr_ty.Rax)
                g.Bind(d.resume)
            }
        }
        .BitNot {
            quote {
                d := g.Defer($(code_u16), &ops)
                g.TestCellHigh(ops.cell[1], word.HiInt32, d.entry)
                g.LoadCellU32($gpr_ty.Rax, ops.cell[1])
                g.BitNotInt32($gpr_ty.Rax)
                g.StoreInt32Cell(ops.cell[0], $gpr_ty.Rax)
                g.Bind(d.resume)
            }
        }
        .Shl {
            quote {
                d := g.Defer($(code_u16), &ops)
                g.TestCellHigh(ops.cell[1], word.HiInt32, d.entry)
                g.TestCellHigh(ops.cell[2], word.HiInt32, d.entry)
                g.LoadCellU32($gpr_ty.Rax, ops.cell[1])
                g.LoadCellU32($gpr_ty.Rcx, ops.cell[2])
                g.ShlInt32Cl($gpr_ty.Rax)
                g.StoreInt32Cell(ops.cell[0], $gpr_ty.Rax)
                g.Bind(d.resume)
            }
        }
        .Sar {
            quote {
                d := g.Defer($(code_u16), &ops)
                g.TestCellHigh(ops.cell[1], word.HiInt32, d.entry)
                g.TestCellHigh(ops.cell[2], word.HiInt32, d.entry)
                g.LoadCellU32($gpr_ty.Rax, ops.cell[1])
                g.LoadCellU32($gpr_ty.Rcx, ops.cell[2])
                g.SarInt32Cl($gpr_ty.Rax)
                g.StoreInt32Cell(ops.cell[0], $gpr_ty.Rax)
                g.Bind(d.resume)
            }
        }
        .Shr {
            quote {
                d := g.Defer($(code_u16), &ops)
                g.TestCellHigh(ops.cell[1], word.HiInt32, d.entry)
                g.TestCellHigh(ops.cell[2], word.HiInt32, d.entry)
                g.LoadCellU32($gpr_ty.Rax, ops.cell[1])
                g.LoadCellU32($gpr_ty.Rcx, ops.cell[2])
                g.ShrInt32Cl($gpr_ty.Rax, d.entry)
                g.StoreInt32Cell(ops.cell[0], $gpr_ty.Rax)
                g.Bind(d.resume)
            }
        }
        .ToNumber | .ToNumeric {
            quote {
                d := g.Defer($(code_u16), &ops)
                g.TestCellHigh(ops.cell[1], word.HiInt32, d.entry)
                g.MovCell(ops.cell[0], ops.cell[1])
                g.Bind(d.resume)
            }
        }
        .Not {
            quote { g.NotCellFast($(code_u16), &ops) }
        }
        .Lt {
            quote {
                d := g.Defer($(code_u16), &ops)
                g.TestCellHigh(ops.cell[1], word.HiInt32, d.entry)
                g.TestCellHigh(ops.cell[2], word.HiInt32, d.entry)
                g.LoadCellU32($gpr_ty.Rax, ops.cell[1])
                g.LoadCellU32($gpr_ty.Rcx, ops.cell[2])
                g.CmpInt32ToBoolCell(ops.cell[0], $gpr_ty.Rax, $gpr_ty.Rcx, $cond_ty.L)
                g.Bind(d.resume)
            }
        }
        .Le {
            quote {
                d := g.Defer($(code_u16), &ops)
                g.TestCellHigh(ops.cell[1], word.HiInt32, d.entry)
                g.TestCellHigh(ops.cell[2], word.HiInt32, d.entry)
                g.LoadCellU32($gpr_ty.Rax, ops.cell[1])
                g.LoadCellU32($gpr_ty.Rcx, ops.cell[2])
                g.CmpInt32ToBoolCell(ops.cell[0], $gpr_ty.Rax, $gpr_ty.Rcx, $cond_ty.Le)
                g.Bind(d.resume)
            }
        }
        .Gt {
            quote {
                d := g.Defer($(code_u16), &ops)
                g.TestCellHigh(ops.cell[1], word.HiInt32, d.entry)
                g.TestCellHigh(ops.cell[2], word.HiInt32, d.entry)
                g.LoadCellU32($gpr_ty.Rax, ops.cell[1])
                g.LoadCellU32($gpr_ty.Rcx, ops.cell[2])
                g.CmpInt32ToBoolCell(ops.cell[0], $gpr_ty.Rax, $gpr_ty.Rcx, $cond_ty.G)
                g.Bind(d.resume)
            }
        }
        .Ge {
            quote {
                d := g.Defer($(code_u16), &ops)
                g.TestCellHigh(ops.cell[1], word.HiInt32, d.entry)
                g.TestCellHigh(ops.cell[2], word.HiInt32, d.entry)
                g.LoadCellU32($gpr_ty.Rax, ops.cell[1])
                g.LoadCellU32($gpr_ty.Rcx, ops.cell[2])
                g.CmpInt32ToBoolCell(ops.cell[0], $gpr_ty.Rax, $gpr_ty.Rcx, $cond_ty.Ge)
                g.Bind(d.resume)
            }
        }
        .StrictEq {
            quote { g.StrictEquality($(code_u16), &ops, true) }
        }
        .StrictNe {
            quote { g.StrictEquality($(code_u16), &ops, false) }
        }
        .Eq {
            quote {
                d := g.Defer($(code_u16), &ops)
                g.TestCellHigh(ops.cell[1], word.HiInt32, d.entry)
                g.TestCellHigh(ops.cell[2], word.HiInt32, d.entry)
                g.LoadCellU32($gpr_ty.Rax, ops.cell[1])
                g.LoadCellU32($gpr_ty.Rcx, ops.cell[2])
                g.CmpInt32ToBoolCell(ops.cell[0], $gpr_ty.Rax, $gpr_ty.Rcx, $cond_ty.E)
                g.Bind(d.resume)
            }
        }
        .Ne {
            quote {
                d := g.Defer($(code_u16), &ops)
                g.TestCellHigh(ops.cell[1], word.HiInt32, d.entry)
                g.TestCellHigh(ops.cell[2], word.HiInt32, d.entry)
                g.LoadCellU32($gpr_ty.Rax, ops.cell[1])
                g.LoadCellU32($gpr_ty.Rcx, ops.cell[2])
                g.CmpInt32ToBoolCell(ops.cell[0], $gpr_ty.Rax, $gpr_ty.Rcx, $cond_ty.Ne)
                g.Bind(d.resume)
            }
        }
        .IsUndef {
            quote { g.IsUndefCell(ops.cell[0], ops.cell[1]) }
        }
        .JmpTrue {
            quote { g.JmpTruthinessCell($(code_u16), &ops, true) }
        }
        .JmpFalse {
            quote { g.JmpTruthinessCell($(code_u16), &ops, false) }
        }
        .ForInNext {
            quote { g.ForInNext($(code_u16), &ops) }
        }
        .JmpNullish {
            quote { g.JmpIfNullishCell(ops.cell[0], ops.target[1]) }
        }
        .JmpUndef {
            quote { g.JmpIfUndefCell(ops.cell[0], ops.target[1]) }
        }
        .LdCapture {
            quote { g.LoadCapture($(code_u16), &ops, ops.capture_count, false) }
        }
        .LdCell {
            quote { g.LoadCapture($(code_u16), &ops, ops.capture_count, true) }
        }
        .GetNamed | .GetNamedOpt {
            quote { g.GetNamed(ops.fn_index, $(code_u16), &ops) }
        }
        .SetNamed {
            quote { g.SetNamed(ops.fn_index, $(code_u16), &ops) }
        }
        .GetKeyed {
            quote { g.ComputedProperty($(code_u16), &ops, false) }
        }
        .SetKeyed {
            quote { g.ComputedProperty($(code_u16), &ops, true) }
        }
        .GetGlobal {
            quote {
                if site := ops.ic_site {
                    g.EmitGlintGetGlobalFast($(code_u16), &ops, site)
                } else {
                    _ = g.CallGeneric($(code_u16), &ops)
                }
            }
        }
        .SetGlobal {
            quote {
                if site := ops.ic_site {
                    g.EmitGlintSetGlobalFast($(code_u16), &ops, site)
                } else {
                    _ = g.CallGeneric($(code_u16), &ops)
                }
            }
        }
        _ {
            quote { _ = g.CallGeneric($(code_u16), &ops) }
        }
    }
}

/// Generates baseline Glint emitters for all non-driver Spectrum operations and their lookup table.
export GlintControl(g: mut Gen, glint: Type, operands: Type, gpr: Type, cond: Type) {
    // INVARIANT X4: EvalArena runs only inside compile-time generators.
    a := EvalArena()
    var s := sem.Sem.New(a)
    var s2 := sem.Sem.New(a)
    glint_ty := glint.Name()
    operands_ty := operands.Name()
    gpr_ty := gpr.Name()
    cond_ty := cond.Name()
    var emitters := g.Block()
    var arms := g.Block()
    for op in ops.AllOps {
        if GlintIsDriverOp(op) {
            continue
        }
        emit := g.Ident(Join2(a, "Emit", ops.OpName(op)))
        code := int(ops.OpCode(op))
        is_singleton := match op {
            ops.Op.LdUndef | ops.Op.LdNull | ops.Op.LdFalse | ops.Op.LdTrue | ops.Op.LdHole { true }
            _ { false }
        }
        if is_singleton {
            if !CheckDefCore(g, op, mut s, mut s2) {
                return
            }
            value := GleSingleton(g, a, op, &s) else { return }
            emitters.Add(quote {
                export $emit(g: mut $glint_ty, ops: $operands_ty) {
                    g.LoadGlintSingleton($gpr_ty.Rax, $value)
                    g.StoreCell(ops.cell[0], $gpr_ty.Rax)
                }
            })
        } else {
            body := GlintEmitterBody(op, code, gpr_ty, cond_ty)
            emitters.Add(quote {
                export $emit(g: mut $glint_ty, ops: $operands_ty) {
                    $body
                }
            })
        }
        arms.Add(quote { $(code) { some($emit) } })
    }
    // Generated leaf module must contain only generated declarations.
    g.Emit(quote {
        /// Layer witness for workspace dependency checks.
        export Layer(): int { return 1 }

        $emitters
        /// Supplies the Spectrum-generated emitter for every non-driver opcode.
        export LookupGlintEmitter(op: ops.Op): ?fn(mut $glint_ty, $operands_ty) {
            return match ops.OpCode(op) {
                $arms
                _ { none }
            }
        }
    })
}
