// Why: Spectrum Sem steps must lower into type-safe Mk AST fragments for Ray handlers while preserving
// exact `lumen_pc` tracking and unlikely branch hints.
//
// What: LowerCase, StoresPc, EmitStorePc, and step/guard/runtime-call quote builders.
//
// How: translates Sem Val SSA values to typed `x<n>`/`v<id>` Mk locals, emits `cx.lumen_pc = pc`
// before any step that may throw or run script, and marks guard-miss branches Cold/unlikely.

import oct_heap.roots
import oct_heap.stack
import oct_heap.word
import spectrum.sem
import std.math
import std.runtime

// Joins two short strings into EvalArena() without borrowing Gen.
Join2(a: &Arena, p: str, q: str): str from a {
    return a.Fmt("{p}{q}", (p: p, q: q)) else { "" }
}

// Formats prefix + integer into EvalArena() without borrowing Gen.
JoinInt(a: &Arena, p: str, n: int): str from a {
    return a.Fmt("{p}{n}", (p: p, n: n)) else { "" }
}

// The Mk local of a Sem Val in a Ray arm: an operand value is `x<n>`, input n of `row` (the Row operand it names,
// ray.mk's BoundInput, checked by InputsRead before lowering), which the arm loads before its cases; a step's result
// is `v<id>`.
ValIdent(g: &Gen, ar: &Arena, row: &sem.OperandRow, v: sem.Val): Code {
    if v.is_operand {
        return g.Ident(JoinInt(ar, "x", BoundInput(row, v)))
    }
    return g.Ident(JoinInt(ar, "v", Cast[int](v.id)))
}

// Returns true iff value id vid is consumed by any step in case cid.
IsValUsedInCase(steps: []sem.Step, cid: u16, vid: u16): bool {
    for st in steps {
        if st.case_id != cid {
            continue
        }
        for k in 0..Cast[int](st.arg_count) {
            if st.args[k].id == vid {
                return true
            }
        }
    }
    return false
}

// PC-store rule: a step, fallback, or runtime call whose declared effects include MayThrow or
// MayRunScript is one a stack walk can observe (a throw's Error, a getter, a debugger pause), so the arm stores its
// pc in `cx.lumen_pc` first. Pure and reading steps store nothing.
StoresPc(effects: u32): bool {
    return (effects & (sem.EffMayThrow | sem.EffMayRunScript)) != 0
}

// The statement that stores the running instruction's offset in `cx.lumen_pc` before a call of `effects` (StoresPc),
// or nothing. Uses `sh.store_pc` so both match-loop shapes (`h.CxMut().lumen_pc = pc`) and reg-window `$pnone` shapes
// (`fr.h.CxMut().lumen_pc = Trunc[u32](ip)`) lower cleanly.
PcStore(sh: &Shape, effects: u32): Code {
    if StoresPc(effects) {
        return sh.store_pc
    }
    return quote {}
}

// A guard: the case ends, and the next one runs, when `fails` holds. A value's choice between two cases (a jump's
// taken and not-taken, GuardTrue, GuardSame, GuardUndefined) carries no hint: either side may be the common one.
Check(fails: Code): Code {
    return quote {
        if $fails {
            break
        }
    }
}

// A guard whose failure is rare (type or overflow check), hinted unlikely so the fast path is laid
// out straight and its failure out of line.
RareCheck(fails: Code): Code {
    return quote {
        if runtime.Unlikely($fails) {
            break
        }
    }
}

// A guard that, when the step's value is used, binds `out` to `val` once it passed.
Guard(fails: Code, out: Code, val: Code, used: bool): Code {
    check := RareCheck(fails)
    if !used {
        return check
    }
    return quote {
        $check
        $out := $val
    }
}

// An overflow-checked step: the case ends on overflow and, when the value is used, `out` is the result (`ov` holds
// the checked pair).
Overflow(ov: Code, call: Code, out: Code, used: bool): Code {
    if !used {
        return RareCheck(quote { $call.overflow })
    }
    check := RareCheck(quote { $ov.overflow })
    return quote {
        $ov := $call
        $check
        $out := $ov.value
    }
}

// A pure step: `out` is `val` when the value is used, and nothing is emitted otherwise.
Bind(out: Code, val: Code, used: bool): Code {
    if used {
        return quote { $out := $val }
    }
    return quote {}
}

// Inline bit-level ToBoolean matching `oct_object.value.ToBoolean` (ECMA-262 7.1.2) without cross-module calls
// under `--lto=off`: returns 0 (False), 1 (True), or 2 (ReadCell for String/BigInt/Object).
// Uses IEEE-754 bit checks for +0/-0/NaN so it makes ZERO calls to `f64.FromBits` (stays 100% leaf `$pnone`).
InlineToBoolCode(tb: Code, w: Code): Code {
    return quote {
        var $tb: u8 = 0
        if ($w | 1) == word.True {
            $tb = if ($w & 1) != 0 { 1 } else { 0 }
        } else if ($w | 1) == word.Null {
            $tb = 0
        } else if Trunc[u32]($w >> 32) == word.HiInt32 {
            $tb = if Trunc[u32]($w) == 0 { 0 } else { 1 }
        } else if $w < word.DoubleLimit {
            mag := $w & 0x7FFF_FFFF_FFFF_FFFF
            $tb = if mag == 0 || mag > 0x7FF0_0000_0000_0000 { 0 } else { 1 }
        } else if Trunc[u32]($w >> 32) == word.HiSymbol {
            $tb = 1
        } else if ($w -% word.RefBase) < word.RefSpan {
            $tb = 2
        }
    }
}

// Lowers one Sem step into Mk statements inside a Ray arm's case loop (ray.mk's LowerCases). A failed guard, or an
// `Rt` call answering Fallback, is `break`: the case loop ends and the next case runs. The terminators end the arm
// (`end`, ray.mk's ArmEnd): Return with the op's result, or in a jump arm the fall-through; Jump takes the jump;
// Throw sets `cx.pending` and leaves the loop with EXC, as an `Rt` call's sentinel does; both write the frame loop's
// `thrown` and `cx.lumen_pc` first (ray.mk's file comment). A runtime call that may throw or run script stores the pc
// before it (StoresPc).
LowerStep(
    g: &Gen,
    ar: &Arena,
    rt_name: Code,
    row: &sem.OperandRow,
    st: &sem.Step,
    used: bool,
    end: &ArmEnd,
): Code {
    vid := Cast[int](st.result.id)
    out := g.Ident(JoinInt(ar, "v", vid))
    a0 := ValIdent(g, ar, row, st.args[0])
    a1 := ValIdent(g, ar, row, st.args[1])
    set_thrown := end.shape.set_thrown
    h_arg := end.shape.h_arg
    vs_expr := end.shape.vs_expr
    fp_expr := end.shape.fp_expr
    cx_mut := end.shape.cx_mut

    return match st.op {
        sem.StepOp.GuardInt32 {
            Guard(quote { Trunc[u32]($a0 >> 32) != word.HiInt32 }, out, quote { Trunc[i32](Trunc[u32]($a0)) }, used)
        }
        sem.StepOp.GuardDouble {
            Guard(quote { $a0 >= word.DoubleLimit }, out, quote { f64.FromBits($a0) }, used)
        }
        sem.StepOp.GuardNumber {
            Guard(quote { $a0 >= word.NumberLimit }, out, quote { if Trunc[u32]($a0 >> 32) == word.HiInt32 { f64(Trunc[i32](Trunc[u32]($a0))) } else { f64.FromBits($a0) } }, used)
        }
        // A guarded reference binds as its cage index in Ray's lowered form.
        sem.StepOp.GuardString {
            Guard(quote { Trunc[u32]($a0 >> 32) != word.HiString }, out, quote { Trunc[u32]($a0) }, used)
        }
        sem.StepOp.GuardObject {
            Guard(quote { Trunc[u32]($a0 >> 32) != word.HiObject }, out, quote { Trunc[u32]($a0) }, used)
        }
        sem.StepOp.GuardSymbol {
            Guard(quote { Trunc[u32]($a0 >> 32) != word.HiSymbol }, out, quote { Trunc[u32]($a0) }, used)
        }
        sem.StepOp.GuardBigInt {
            Guard(quote { Trunc[u32]($a0 >> 32) != word.HiBigInt }, out, quote { Trunc[u32]($a0) }, used)
        }
        sem.StepOp.GuardBool {
            Guard(quote { ($a0 | 1) != word.True }, out, quote { $a0 == word.True }, used)
        }
        sem.StepOp.GuardUndefined {
            Check(quote { $a0 != word.Undefined })
        }
        sem.StepOp.GuardNull {
            Check(quote { $a0 != word.Null })
        }
        sem.StepOp.GuardNullish {
            Check(quote { ($a0 | 1) != word.Null })
        }
        sem.StepOp.GuardTrue {
            Check(quote { !$a0 })
        }
        sem.StepOp.GuardFalse {
            Check(quote { $a0 })
        }
        sem.StepOp.GuardSame {
            Check(quote { $a0 != $a1 })
        }
        sem.StepOp.AddOverflow {
            Overflow(g.Ident(JoinInt(ar, "ov", vid)), quote { math.AddOverflow[i32]($a0, $a1) }, out, used)
        }
        sem.StepOp.SubOverflow {
            Overflow(g.Ident(JoinInt(ar, "ov", vid)), quote { math.SubOverflow[i32]($a0, $a1) }, out, used)
        }
        sem.StepOp.MulOverflow {
            ov := g.Ident(JoinInt(ar, "ov", vid))
            // A zero product with a negative factor is -0, which no int32 holds.
            guard := Guard(quote { $ov.overflow || ($ov.value == 0 && ($a0 < 0 || $a1 < 0)) }, out, quote { $ov.value }, used)
            quote {
                $ov := math.MulOverflow[i32]($a0, $a1)
                $guard
            }
        }
        sem.StepOp.DivExact {
            if used {
                quote {
                    if $a1 == 0 || ($a0 == -2147483648 && $a1 == -1) || ($a0 == 0 && $a1 < 0) {
                        break
                    }
                    if ($a0 % $a1) != 0 {
                        break
                    }
                    $out := $a0 / $a1
                }
            } else {
                quote {
                    if $a1 == 0 || ($a0 == -2147483648 && $a1 == -1) || ($a0 == 0 && $a1 < 0) || ($a0 % $a1) != 0 {
                        break
                    }
                }
            }
        }
        sem.StepOp.ModInt {
            tmp := g.Ident(JoinInt(ar, "rem", vid))
            if used {
                quote {
                    if $a1 == 0 || ($a0 == -2147483648 && $a1 == -1) {
                        break
                    }
                    $tmp := $a0 % $a1
                    if $tmp == 0 && $a0 < 0 {
                        break
                    }
                    $out := $tmp
                }
            } else {
                quote {
                    if $a1 == 0 || ($a0 == -2147483648 && $a1 == -1) {
                        break
                    }
                    if ($a0 % $a1) == 0 && $a0 < 0 {
                        break
                    }
                }
            }
        }
        sem.StepOp.NegOverflow {
            Guard(quote { $a0 == 0 || $a0 == -2147483648 }, out, quote { 0 -% $a0 }, used)
        }
        sem.StepOp.BitAnd {
            Bind(out, quote { $a0 & $a1 }, used)
        }
        sem.StepOp.BitOr {
            Bind(out, quote { $a0 | $a1 }, used)
        }
        sem.StepOp.BitXor {
            Bind(out, quote { $a0 ^ $a1 }, used)
        }
        sem.StepOp.Shl {
            sh := g.Ident(JoinInt(ar, "sh", vid))
            if used {
                quote {
                    $sh := Trunc[u32]($a1) & 31
                    $out := Trunc[i32](Trunc[u32]($a0) << $sh)
                }
            } else {
                quote {}
            }
        }
        sem.StepOp.Sar {
            sh := g.Ident(JoinInt(ar, "sh", vid))
            if used {
                quote {
                    $sh := $a1 & 31
                    $out := $a0 >> $sh
                }
            } else {
                quote {}
            }
        }
        sem.StepOp.Shr {
            sh := g.Ident(JoinInt(ar, "sh", vid))
            u := g.Ident(JoinInt(ar, "u", vid))
            if used {
                quote {
                    $sh := Trunc[u32]($a1) & 31
                    $u := Trunc[u32]($a0) >> $sh
                    if $u > 0x7FFF_FFFF {
                        break
                    }
                    $out := Trunc[i32]($u)
                }
            } else {
                quote {
                    $sh := Trunc[u32]($a1) & 31
                    if (Trunc[u32]($a0) >> $sh) > 0x7FFF_FFFF {
                        break
                    }
                }
            }
        }
        sem.StepOp.BitNot {
            Bind(out, quote { $a0 ^ -1 }, used)
        }
        sem.StepOp.IncOverflow {
            Overflow(g.Ident(JoinInt(ar, "ov", vid)), quote { math.AddOverflow[i32]($a0, 1) }, out, used)
        }
        sem.StepOp.DecOverflow {
            Overflow(g.Ident(JoinInt(ar, "ov", vid)), quote { math.SubOverflow[i32]($a0, 1) }, out, used)
        }
        sem.StepOp.CmpEqI {
            Bind(out, quote { $a0 == $a1 }, used)
        }
        sem.StepOp.CmpNeI {
            Bind(out, quote { $a0 != $a1 }, used)
        }
        sem.StepOp.CmpLtI {
            Bind(out, quote { $a0 < $a1 }, used)
        }
        sem.StepOp.CmpLeI {
            Bind(out, quote { $a0 <= $a1 }, used)
        }
        sem.StepOp.CmpGtI {
            Bind(out, quote { $a0 > $a1 }, used)
        }
        sem.StepOp.CmpGeI {
            Bind(out, quote { $a0 >= $a1 }, used)
        }
        sem.StepOp.AddF {
            Bind(out, quote { $a0 + $a1 }, used)
        }
        sem.StepOp.SubF {
            Bind(out, quote { $a0 - $a1 }, used)
        }
        sem.StepOp.MulF {
            Bind(out, quote { $a0 * $a1 }, used)
        }
        sem.StepOp.DivF {
            Bind(out, quote { $a0 / $a1 }, used)
        }
        sem.StepOp.ModF {
            Bind(out, quote { math.Mod($a0, $a1) }, used)
        }
        sem.StepOp.ExpF {
            if used {
                quote {
                    $out := if $a1 != $a1 {
                        0.0 / 0.0
                    } else if $a1 == 0.0 {
                        1.0
                    } else if ($a0 == 1.0 || $a0 == -1.0) && ($a1 - $a1 != 0.0) {
                        0.0 / 0.0
                    } else {
                        math.Pow($a0, $a1)
                    }
                }
            } else {
                quote {}
            }
        }
        sem.StepOp.NegF {
            Bind(out, quote { -$a0 }, used)
        }
        sem.StepOp.IncF {
            Bind(out, quote { $a0 + 1.0 }, used)
        }
        sem.StepOp.DecF {
            Bind(out, quote { $a0 - 1.0 }, used)
        }
        sem.StepOp.CmpEqF {
            Bind(out, quote { $a0 == $a1 }, used)
        }
        sem.StepOp.CmpNeF {
            Bind(out, quote { $a0 != $a1 }, used)
        }
        sem.StepOp.CmpLtF {
            Bind(out, quote { $a0 < $a1 }, used)
        }
        sem.StepOp.CmpLeF {
            Bind(out, quote { $a0 <= $a1 }, used)
        }
        sem.StepOp.CmpGtF {
            Bind(out, quote { $a0 > $a1 }, used)
        }
        sem.StepOp.CmpGeF {
            Bind(out, quote { $a0 >= $a1 }, used)
        }
        sem.StepOp.CmpEqB {
            Bind(out, quote { $a0 == $a1 }, used)
        }
        sem.StepOp.CmpNeB {
            Bind(out, quote { $a0 != $a1 }, used)
        }
        sem.StepOp.NotBool {
            Bind(out, quote { !$a0 }, used)
        }
        sem.StepOp.ToInt32F {
            Bind(out, quote { math.WrapI32($a0) }, used)
        }
        sem.StepOp.Int32ToF {
            Bind(out, quote { f64($a0) }, used)
        }
        sem.StepOp.BoxInt32 {
            Bind(out, quote { word.DoubleLimit | u64(Trunc[u32]($a0)) }, used)
        }
        sem.StepOp.BoxDouble {
            Bind(out, quote { if $a0 != $a0 { word.CanonicalNaN } else { $a0.Bits() } }, used)
        }
        sem.StepOp.BoxBool {
            Bind(out, quote { if $a0 { word.True } else { word.False } }, used)
        }
        sem.StepOp.Undefined {
            Bind(out, quote { word.Undefined }, used)
        }
        sem.StepOp.Null {
            Bind(out, quote { word.Null }, used)
        }
        sem.StepOp.TrueVal {
            Bind(out, quote { word.True }, used)
        }
        sem.StepOp.FalseVal {
            Bind(out, quote { word.False }, used)
        }
        sem.StepOp.ConstVal {
            // A constant Ray cannot make yet never reaches a case (ray.mk's ArmBody sends it to the fallback).
            Bind(out, quote { $a0 }, used)
        }
        sem.StepOp.MovVal {
            Bind(out, quote { $a0 }, used)
        }
        sem.StepOp.LoadCallee {
            // Every frame loop holds the running frame as `vs` and `fp` (ray.mk's file comment).
            Bind(out, quote { $vs_expr.ReadFrameCell($fp_expr, $(stack.CellCallee)) }, used)
        }
        sem.StepOp.ToBoolVal {
            tb := g.Ident(JoinInt(ar, "tb", vid))
            tb_code := InlineToBoolCode(tb, a0)
            if used {
                quote {
                    $tb_code
                    if $tb == 2 {
                        break
                    }
                    $out := $tb == 1
                }
            } else {
                quote {
                    $tb_code
                    if $tb == 2 {
                        break
                    }
                }
            }
        }
        sem.StepOp.TypeOfVal {
            // Fall through to Otherwise (GenericTypeOf) when realm string atoms are not inlined.
            if used {
                quote {
                    $out := sem.FallbackWord
                    if $out == sem.FallbackWord {
                        break
                    }
                }
            } else {
                quote {
                    break
                }
            }
        }
        sem.StepOp.CallRuntime {
            helper := g.Ident(st.name)
            // The value form: one argument per Sem value, in its Ray form (gens.mk's CheckDef checks the types).
            var call_args := h_arg
            for k in 0..Cast[int](st.arg_count) {
                ak := ValIdent(g, ar, row, st.args[k])
                call_args = call_args.Then(quote { , $ak })
            }
            rt_tmp := g.Ident(JoinInt(ar, "rt", vid))
            store := PcStore(&end.shape, st.effects)
            var mk_h := quote {}
            if end.has_env {
                h_run := g.Ident("h_run")
                mk_h = quote {
                    var $h_run := roots.Heap.NewRunning(mut *fr.env.s.agent_cx, fr.env.pk, &*fr.env.code) else {
                        $set_thrown
                        return sem.FallbackWord
                    }
                }
            }
            // Fallback fails the case; EXC or TERM leaves the loop with that sentinel.
            check := quote {
                $store
                $mk_h
                $rt_tmp := $rt_name.$helper($call_args)
                if $rt_tmp == sem.FallbackWord {
                    break
                }
                if $rt_tmp > sem.FallbackWord {
                    $set_thrown
                    return $rt_tmp
                }
            }
            if used {
                quote {
                    $check
                    $out := $rt_tmp
                }
            } else {
                check
            }
        }
        sem.StepOp.ReturnVal {
            if end.has_jump { JumpEnd(g, ar, end, false) } else { ValueEnd(g, ar, end, a0) }
        }
        sem.StepOp.JumpRel {
            JumpEnd(g, ar, end, true)
        }
        sem.StepOp.ThrowVal {
            quote {
                $cx_mut.pending = $a0
                $set_thrown
                return word.Exc
            }
        }
        _ {
            // IC-only or unlowered step: fall through to Otherwise fallback. When CallJs is lowered it stores the pc
            // in every case, and an inline Alloc's slow branch stores it too while its fast path does not.
            quote {
                break
            }
        }
    }
}
