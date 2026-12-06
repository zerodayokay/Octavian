// Why: the Ray interpreter needs generated per-opcode slow-path handlers, dispatch loops, and
// fallback-only checking loops from one Spectrum specification.
//
// What: Ray, RayDispatchDefault, RayDispatchShape, RayShapeLoops, and RayFallbackOnly.
//
// How: decodes narrow/wide/extra-wide operands, binds inputs by Row operand index, lowers non-IC cases
// with fused binary Int32/ToBoolean optimizations, and emits either `become` or `match` dispatch
// loops.

import oct_heap.roots
import oct_heap.stack
import oct_heap.word
import spectrum.ops
import spectrum.sem
import std.runtime
import tuning

// Lumen instruction width prefixes.
const WideCode: u8 = 0xFE
const ExtraWideCode: u8 = 0xFF

// The operand units before operand `i` of `row`: one per operand, two for a RegRun (start and count).
UnitOffset(row: &sem.OperandRow, i: int): int {
    var units: int = 0
    for k in 0..i {
        units += if row.operands[k] == sem.OperandKind.RegRun { 2 } else { 1 }
    }
    return units
}

// True iff operand `i` of `row` is an input: read, not written, and neither a feedback slot nor a jump offset.
IsInput(row: &sem.OperandRow, i: int): bool {
    k := row.operands[i]
    return !Written(row, i) && k != sem.OperandKind.Slot && k != sem.OperandKind.Jump
}

// The operand index of input `n` (1-based) of `row`, or -1.
InputOperand(row: &sem.OperandRow, n: int): int {
    var seen: int = 0
    for i in 0..Cast[int](row.operand_count) {
        if IsInput(row, i) {
            seen += 1
            if seen == n {
                return i
            }
        }
    }
    return -1
}

// The first operand of `row` that is written (the arm's destination register), or -1.
DestOperand(row: &sem.OperandRow): int {
    for i in 0..Cast[int](row.operand_count) {
        if Written(row, i) {
            return i
        }
    }
    return -1
}

// The first Jump operand of `row`, or -1.
JumpOperand(row: &sem.OperandRow): int {
    for i in 0..Cast[int](row.operand_count) {
        if row.operands[i] == sem.OperandKind.Jump {
            return i
        }
    }
    return -1
}

// The input of `row` (1-based) that operand value `v` binds to: the Row operand `v.operand` names (Sem.Operand's
// Lumen operand index), never its declaration order. -1 when `v` names no Row operand or is not an input.
BoundInput(row: &sem.OperandRow, v: sem.Val): int {
    if !v.is_operand || v.operand >= row.operand_count {
        return -1
    }
    i := Cast[int](v.operand)
    if !IsInput(row, i) {
        return -1
    }
    var n: int = 1
    for k in 0..i {
        if IsInput(row, k) {
            n += 1
        }
    }
    return n
}

// The highest input of `row` a non-IC case of `s` reads (0 if none), or -1 when invalid.
InputsRead(s: &sem.Sem, row: &sem.OperandRow): int {
    return InputsReadRange(s, row, 0, s.CaseCount())
}

// Highest input of `row` read by non-IC cases in `[lo, hi)`.
InputsReadRange(s: &sem.Sem, row: &sem.OperandRow, lo: int, hi: int): int {
    var top: int = 0
    cases := s.Cases()
    for st in s.Steps() {
        ci := Cast[int](st.case_id)
        if ci < lo || ci >= hi || IsIcStubCase(&cases[ci]) {
            continue
        }
        for k in 0..Cast[int](st.arg_count) {
            v := st.args[k]
            if !v.is_operand {
                continue
            }
            n := BoundInput(row, v)
            if n < 0 {
                return -1
            }
            if n > top {
                top = n
            }
        }
    }
    return top
}

// True iff step `st` lowers to pure inline machine instructions (zero non-tail function calls under `--lto=off`).
// Excludes `GuardDouble`/`GuardNumber`/`BoxDouble` because `f64.FromBits`/`f64.Bits` are cross-module calls under
// `--lto=off`; those cases still run in the sibling `$pnone` `T4Slow<Op>` handler, keeping the hot Int32/Bool/Mov/Loop
// handlers 100% leaf (zero stack frame, zero spills).
IsPureLeafStep(st: &sem.Step): bool {
    return match st.op {
        sem.StepOp.GuardInt32 |
            sem.StepOp.GuardString | sem.StepOp.GuardObject | sem.StepOp.GuardSymbol |
            sem.StepOp.GuardBigInt | sem.StepOp.GuardBool | sem.StepOp.GuardUndefined |
            sem.StepOp.GuardNull | sem.StepOp.GuardNullish | sem.StepOp.GuardTrue |
            sem.StepOp.GuardFalse | sem.StepOp.GuardSame |
            sem.StepOp.AddOverflow | sem.StepOp.SubOverflow | sem.StepOp.MulOverflow |
            sem.StepOp.DivExact | sem.StepOp.ModInt | sem.StepOp.NegOverflow |
            sem.StepOp.BitAnd | sem.StepOp.BitOr | sem.StepOp.BitXor |
            sem.StepOp.Shl | sem.StepOp.Sar | sem.StepOp.Shr | sem.StepOp.BitNot |
            sem.StepOp.IncOverflow | sem.StepOp.DecOverflow |
            sem.StepOp.CmpEqI | sem.StepOp.CmpNeI | sem.StepOp.CmpLtI | sem.StepOp.CmpLeI |
            sem.StepOp.CmpGtI | sem.StepOp.CmpGeI |
            sem.StepOp.CmpEqB | sem.StepOp.CmpNeB | sem.StepOp.NotBool |
            sem.StepOp.BoxInt32 | sem.StepOp.BoxBool |
            sem.StepOp.Undefined | sem.StepOp.Null | sem.StepOp.TrueVal | sem.StepOp.FalseVal |
            sem.StepOp.ConstVal | sem.StepOp.MovVal | sem.StepOp.ToBoolVal |
            sem.StepOp.ReturnVal | sem.StepOp.JumpRel {
            true
        }
        _ {
            false
        }
    }
}

// Number of leading non-IC cases of `s` that are 100% pure-leaf (zero non-tail calls, no Const inputs).
LeadLeafCount(s: &sem.Sem, row: &sem.OperandRow): int {
    cases := s.Cases()
    steps := s.Steps()
    var n: int = 0
    for ci in 0..cases.Len() {
        if IsIcStubCase(&cases[ci]) {
            break
        }
        cid := Trunc[u16](ci)
        var pure := true
        var step_count: int = 0
        for st in steps {
            if st.case_id == cid {
                step_count += 1
                if !IsPureLeafStep(&st) {
                    pure = false
                    break
                }
            }
        }
        if !pure || step_count == 0 {
            break
        }
        n += 1
    }
    if n == 0 {
        return 0
    }
    reads := InputsReadRange(s, row, 0, n)
    if reads < 0 {
        return 0
    }
    for k in 1..reads + 1 {
        i := InputOperand(row, k)
        if row.operands[i] == sem.OperandKind.Const {
            return 0
        }
    }
    return n
}

// Detects the 2-case `ToBoolVal` conditional jump pattern (`JmpTrue` / `JmpFalse`) so `ToBoolean` is
// evaluated strictly ONCE instead of twice. Returns `some(true)` when case 0 jumps on true (`JmpTrue`),
// `some(false)` when case 0 jumps on false (`JmpFalse`), or `none`.
DetectBoolJumpPair(s: &sem.Sem, lo: int, hi: int): ?bool {
    cases := s.Cases()
    if hi - lo != 2 || cases[lo].is_ic || cases[lo + 1].is_ic {
        return none
    }
    steps := s.Steps()
    c0 := Trunc[u16](lo)
    c1 := Trunc[u16](lo + 1)
    var s0: [4]sem.StepOp = [sem.StepOp.Undefined; 4]
    var s1: [4]sem.StepOp = [sem.StepOp.Undefined; 4]
    var n0: int = 0
    var n1: int = 0
    var op0: u8 = 255
    var op1: u8 = 255
    for st in steps {
        if st.case_id == c0 {
            if n0 < 4 {
                s0[n0] = st.op
                if n0 == 0 && st.arg_count > 0 && st.args[0].is_operand {
                    op0 = st.args[0].operand
                }
            }
            n0 += 1
        } else if st.case_id == c1 {
            if n1 < 4 {
                s1[n1] = st.op
                if n1 == 0 && st.arg_count > 0 && st.args[0].is_operand {
                    op1 = st.args[0].operand
                }
            }
            n1 += 1
        }
    }
    if n0 != 3 || n1 != 3 || op0 != op1 || op0 == 255 {
        return none
    }
    if s0[0] != sem.StepOp.ToBoolVal || s1[0] != sem.StepOp.ToBoolVal {
        return none
    }
    if s0[2] != sem.StepOp.JumpRel || s1[2] != sem.StepOp.ReturnVal {
        return none
    }
    if s0[1] == sem.StepOp.GuardTrue && s1[1] == sem.StepOp.GuardFalse {
        return some(true)
    }
    if s0[1] == sem.StepOp.GuardFalse && s1[1] == sem.StepOp.GuardTrue {
        return some(false)
    }
    return none
}

// Lowers `JmpTrue` / `JmpFalse` with a single ToBoolean evaluation and fast-path Boolean checks.
LowerBoolJumpPair(g: &Gen, ar: &Arena, lg: &LoopGen, end: &ArmEnd, case_base: int, jump_on_true: bool): Code {
    x1 := g.Ident("x1")
    tb := g.Ident("tb_jmp")
    tb_code := InlineToBoolCode(tb, x1)
    taken_end := JumpEnd(g, ar, end, true)
    fall_end := JumpEnd(g, ar, end, false)
    var mark_taken := quote {}
    var mark_fall := quote {}
    if lg.has_cov {
        mark_taken = CovMark(lg.cov, case_base)
        mark_fall = CovMark(lg.cov, case_base + 1)
    }
    taken := quote {
        $mark_taken
        $taken_end
    }
    fall := quote {
        $mark_fall
        $fall_end
    }
    if jump_on_true {
        return quote {
            if $x1 == word.True {
                $taken
            }
            if $x1 == word.False {
                $fall
            }
            $tb_code
            if $tb == 1 {
                $taken
            }
            if $tb == 0 {
                $fall
            }
        }
    }
    return quote {
        if $x1 == word.False {
            $taken
        }
        if $x1 == word.True {
            $fall
        }
        $tb_code
        if $tb == 0 {
            $taken
        }
        if $tb == 1 {
            $fall
        }
    }
}

// Decodes operand `i` of `row` into `o<i>`.
DecodeOperand(g: &Gen, ar: &Arena, ray: Code, row: &sem.OperandRow, i: int, wide: bool, use_ip: bool): Code {
    o := g.Ident(JoinInt(ar, "o", i))
    k := row.operands[i]
    signed := k == sem.OperandKind.Imm || k == sem.OperandKind.Jump
    units := UnitOffset(row, i)
    if wide {
        if signed {
            return quote { $o := $ray.SignedOperand(code, pc +% 2 +% $(units) *% unit, unit) }
        }
        return quote { $o := $ray.Operand(code, pc +% 2 +% $(units) *% unit, unit) }
    }
    at := 1 + units
    if use_ip {
        if signed {
            return quote { $o := i32(Trunc[i8](code[Cast[int](u64(ip) +% $(at))])) }
        }
        return quote { $o := u32(code[Cast[int](u64(ip) +% $(at))]) }
    }
    if signed {
        return quote { $o := i32(Trunc[i8](code[pc +% $(at)])) }
    }
    return quote { $o := u32(code[pc +% $(at)]) }
}

// Loads input `n` (operand `i`) into `x<n>`. When `from_regs` is true, reads `regs[Cast[int](o<i>)]` with zero bounds check.
LoadInput(g: &Gen, ar: &Arena, lg: &LoopGen, row: &sem.OperandRow, n: int, i: int, from_regs: bool): Code {
    x := g.Ident(JoinInt(ar, "x", n))
    o := g.Ident(JoinInt(ar, "o", i))
    ray := lg.ray
    cs := lg.shape.consts
    vs_expr := lg.shape.vs_expr
    fp_expr := lg.shape.fp_expr
    return match row.operands[i] {
        sem.OperandKind.Reg {
            if from_regs {
                quote { $x := regs[Cast[int]($o)] }
            } else {
                quote { $x := $vs_expr.ReadReg($fp_expr, $o) }
            }
        }
        sem.OperandKind.Const { quote { $x := $ray.Const($cs, $o) } }
        sem.OperandKind.Imm { quote { $x := word.DoubleLimit | u64(Trunc[u32]($o)) } }
        _ { quote { $x := word.DoubleLimit | u64($o) } }
    }
}

// Lowers non-IC cases in `[lo, hi)` of `s`, using single-ToBoolean lowering for JmpTrue/JmpFalse.
LowerCasesRange(g: &Gen, ar: &Arena, lg: &LoopGen, s: &sem.Sem, row: &sem.OperandRow, end: &ArmEnd, case_base: int, lo: int, hi: int): Code {
    if jump_on_true := DetectBoolJumpPair(s, lo, hi) {
        return LowerBoolJumpPair(g, ar, lg, end, case_base + lo, jump_on_true)
    }
    var out := g.Block()
    cases := s.Cases()
    steps := s.Steps()
    for ci in lo..hi {
        if IsIcStubCase(&cases[ci]) {
            continue
        }
        cid := Trunc[u16](ci)
        var body := g.Block()
        // Collect steps for this case so consecutive binary `GuardInt32` pairs fuse into one branch.
        var idx_buf: [64]int = [0; 64]
        var sc: int = 0
        for si in 0..steps.Len() {
            if steps[si].case_id == cid {
                if sc < 64 {
                    idx_buf[sc] = si
                }
                sc += 1
            }
        }
        var j: int = 0
        for j < sc {
            if sc <= 64 && j + 1 < sc {
                st0 := steps[idx_buf[j]]
                st1 := steps[idx_buf[j + 1]]
                if st0.op == sem.StepOp.GuardInt32 && st1.op == sem.StepOp.GuardInt32 {
                    a0 := ValIdent(g, ar, row, st0.args[0])
                    a1 := ValIdent(g, ar, row, st1.args[0])
                    out0 := g.Ident(JoinInt(ar, "v", Cast[int](st0.result.id)))
                    out1 := g.Ident(JoinInt(ar, "v", Cast[int](st1.result.id)))
                    u0 := IsValUsedInCase(steps, cid, st0.result.id)
                    u1 := IsValUsedInCase(steps, cid, st1.result.id)
                    body.Add(quote {
                        if runtime.Unlikely((((($a0 ^ word.DoubleLimit) | ($a1 ^ word.DoubleLimit)) >> 32)) != 0) {
                            break
                        }
                    })
                    if u0 {
                        body.Add(quote { $out0 := Trunc[i32](Trunc[u32]($a0)) })
                    }
                    if u1 {
                        body.Add(quote { $out1 := Trunc[i32](Trunc[u32]($a1)) })
                    }
                    j += 2
                    continue
                }
            }
            st := if sc <= 64 { steps[idx_buf[j]] } else { steps[0] }
            if sc <= 64 {
                if lg.has_cov && IsCaseEnd(st.op) {
                    body.Add(CovMark(lg.cov, case_base + ci))
                }
                used := IsValUsedInCase(steps, cid, st.result.id)
                body.Add(LowerStep(g, ar, lg.rt_name, row, &st, used, end))
            }
            j += 1
        }
        if sc > 64 {
            for st in steps {
                if st.case_id == cid {
                    if lg.has_cov && IsCaseEnd(st.op) {
                        body.Add(CovMark(lg.cov, case_base + ci))
                    }
                    used := IsValUsedInCase(steps, cid, st.result.id)
                    body.Add(LowerStep(g, ar, lg.rt_name, row, &st, used, end))
                }
            }
        }
        out.Add(quote {
            for {
                $body
            }
        })
    }
    return quote { $out }
}

// What the arms of one emitted loop share.
struct LoopGen {
    rt_name: Code
    ray: Code
    fallback_only: bool
    direct_rt: bool
    shape: Shape
    has_cov: bool
    cov: Code
    has_env: bool
    env_ops: Code
}

// How an arm ends.
struct ArmEnd {
    shape: Shape
    is_return: bool
    has_jump: bool
    jump: Code
    has_dest: bool
    dest: Code
    len: Code
    leaf_regs: bool
    reload_regs: bool
    has_env: bool
}

// Statements that end a non-jump arm with value `v`.
ValueEnd(g: &Gen, ar: &Arena, e: &ArmEnd, v: Code): Code {
    if e.is_return {
        if e.has_env {
            slow_ret := g.Ident("E4SlowReturn")
            return quote {
                val_ret := $v
                if runtime.Unlikely(fr.self_depth != 0) {
                    fr.ret_val = val_ret
                    become $slow_ret(ip, code, regs, fr)
                }
                return val_ret
            }
        }
        return quote { return $v }
    }
    len := e.len
    if e.leaf_regs {
        // Sequential leaf narrow handler already verified `next_u64 := u64(ip) +% len < Cast[u64](code.Len())`.
        next := GotoAt(&e.shape, quote { Trunc[u32](next_u64) }, quote { next_u64 })
        if e.has_dest {
            d := e.dest
            return quote {
                regs[Cast[int]($d)] = $v
                $next
            }
        }
        return next
    }
    if e.reload_regs {
        reload := g.Ident(Join2(ar, e.shape.name, "ReloadRegs"))
        next := GotoChecked(g, ar, &e.shape, quote { ip +% $len })
        vs_expr := e.shape.vs_expr
        fp_expr := e.shape.fp_expr
        if e.has_dest {
            d := e.dest
            return quote {
                $vs_expr.WriteReg($fp_expr, $d, $v)
                $reload(regs, fr)
                $next
            }
        }
        return quote {
            $reload(regs, fr)
            $next
        }
    }
    if e.has_dest {
        d := e.dest
        next := Goto(&e.shape, quote { pc +% $len })
        return quote {
            vs.WriteReg(fp, $d, $v)
            $next
        }
    }
    return Goto(&e.shape, quote { pc +% $len })
}

// Statements that end a jump arm's case, taken or not.
JumpEnd(g: &Gen, ar: &Arena, e: &ArmEnd, taken: bool): Code {
    if e.leaf_regs {
        if taken {
            j := e.jump
            return GotoChecked(g, ar, &e.shape, quote { ip +% Trunc[u32]($j) })
        }
        len := e.len
        return GotoChecked(g, ar, &e.shape, quote { ip +% $len })
    }
    if e.reload_regs {
        reload := g.Ident(Join2(ar, e.shape.name, "ReloadRegs"))
        target := if taken {
            j := e.jump
            quote { ip +% Trunc[u32]($j) }
        } else {
            len := e.len
            quote { ip +% $len }
        }
        next := GotoChecked(g, ar, &e.shape, target)
        return quote {
            $reload(regs, fr)
            $next
        }
    }
    if taken {
        j := e.jump
        return Goto(&e.shape, quote { pc +% Trunc[u32]($j) })
    }
    len := e.len
    return Goto(&e.shape, quote { pc +% $len })
}

// End of an arm whose cases failed, running `fb`.
FallbackEnd(g: &Gen, ar: &Arena, e: &ArmEnd, frame: bool, store: Code, fb: Code): Code {
    set_thrown := e.shape.set_thrown
    var mk_h := quote {}
    var mark_env_exit := quote {}
    if e.has_env {
        h_run := g.Ident("h_run")
        act_env := g.Ident("E4ActionEnvExit")
        mk_h = quote {
            var $h_run := roots.Heap.NewRunning(mut *fr.env.s.agent_cx, fr.env.pk, &*fr.env.code) else {
                $set_thrown
                return sem.FallbackWord
            }
        }
        mark_env_exit = quote {
            if res == sem.FallbackWord {
                fr.call_action = $act_env
            }
        }
    }
    if e.is_return {
        var ret_ok := quote { return res }
        if e.has_env {
            slow_ret := g.Ident("E4SlowReturn")
            ret_ok = quote {
                if runtime.Unlikely(fr.self_depth != 0) {
                    fr.ret_val = res
                    become $slow_ret(ip, code, regs, fr)
                }
                return res
            }
        }
        return quote {
            $store
            $mk_h
            res := $fb
            if runtime.Unlikely(res >= sem.FallbackWord) {
                $set_thrown
                $mark_env_exit
                return res
            }
            $ret_ok
        }
    }
    var tail := ValueEnd(g, ar, e, quote { res })
    if frame {
        if e.reload_regs {
            reload := g.Ident(Join2(ar, e.shape.name, "ReloadRegs"))
            next := GotoChecked(g, ar, &e.shape, quote { Trunc[u32](res) })
            tail = quote {
                $reload(regs, fr)
                $next
            }
        } else {
            tail = Goto(&e.shape, quote { Trunc[u32](res) })
        }
    }
    return quote {
        $store
        $mk_h
        res := $fb
        if runtime.Unlikely(res >= sem.FallbackWord) {
            $set_thrown
            $mark_env_exit
            return res
        }
        $tail
    }
}

// Declared effects of a definition's fallback.
FallbackEffects(s: &sem.Sem): u32 {
    return sem.LookupRtEffects(s.Fallback()) else { sem.EffMayThrow }
}

// True iff a non-IC case of `s` in `[lo, hi)` records step `op`.
CaseHasRange(s: &sem.Sem, op: sem.StepOp, lo: int, hi: int): bool {
    cases := s.Cases()
    for st in s.Steps() {
        ci := Cast[int](st.case_id)
        if ci >= lo && ci < hi && st.op == op && !cases[ci].is_ic {
            return true
        }
    }
    return false
}

// Argument for a value-form fallback input `n` (operand `i`, form `f`).
FallbackArg(g: &Gen, ar: &Arena, lg: &LoopGen, row: &sem.OperandRow, f: InputForm, n: int, i: int, loaded: bool): Code {
    o := g.Ident(JoinInt(ar, "o", i))
    ray := lg.ray
    cs := lg.shape.consts
    vs_expr := lg.shape.vs_expr
    fp_expr := lg.shape.fp_expr
    return match f {
        InputForm.Imm { o }
        InputForm.Atom { quote { $ray.ConstAtom($cs, $o) } }
        InputForm.Value {
            if loaded {
                g.Ident(JoinInt(ar, "x", n))
            } else if row.operands[i] == sem.OperandKind.Const {
                quote { $ray.Const($cs, $o) }
            } else {
                quote { $vs_expr.ReadReg($fp_expr, $o) }
            }
        }
    }
}

// Decoding and loading of inputs 1 to `reads`.
CaseInputs(
    g: &Gen,
    ar: &Arena,
    lg: &LoopGen,
    row: &sem.OperandRow,
    reads: int,
    wide: bool,
    use_ip: bool,
    from_regs: bool,
): (decode: Code, loads: Code, made: Code, has_const: bool) {
    var decode := g.Block()
    var loads := g.Block()
    var made := quote {}
    var has_const := false
    for n in 1..reads + 1 {
        i := InputOperand(row, n)
        decode.Add(DecodeOperand(g, ar, lg.ray, row, i, wide, use_ip))
        loads.Add(LoadInput(g, ar, lg, row, n, i, from_regs))
        if row.operands[i] == sem.OperandKind.Const {
            x := g.Ident(JoinInt(ar, "x", n))
            made = if has_const { quote { $made && $x != sem.FallbackWord } } else { quote { $x != sem.FallbackWord } }
            has_const = true
        }
    }
    return (decode: quote { $decode }, loads: quote { $loads }, made: made, has_const: has_const)
}

// Value-form fallback arguments and decoding for inputs past `reads`.
ValueFallbackArgs(
    g: &Gen,
    ar: &Arena,
    lg: &LoopGen,
    row: &sem.OperandRow,
    form: &Form,
    reads: int,
    wide: bool,
    use_ip: bool,
): (decode: Code, args: Code) {
    var decode := g.Block()
    var args := lg.shape.h_arg
    for n in 1..form.count + 1 {
        i := InputOperand(row, n)
        if n > reads {
            decode.Add(DecodeOperand(g, ar, lg.ray, row, i, wide, use_ip))
        }
        arg := FallbackArg(g, ar, lg, row, form.inputs[n - 1], n, i, n <= reads)
        args = args.Then(quote { , $arg })
    }
    return (decode: quote { $decode }, args: args)
}

// Leaf narrow `$pnone` handler body for `op` (`reg_win` shape only; ZERO non-tail calls).
LeafNarrowBody(
    g: &Gen,
    ar: &Arena,
    lg: &LoopGen,
    op: ops.Op,
    s: &sem.Sem,
    row: &sem.OperandRow,
    leaf_cases: int,
    case_base: int,
): Code {
    bad := g.Ident(Join2(ar, lg.shape.name, "Bad"))
    slow_fn := g.Ident(ar.Fmt("{s}Slow{o}", (s: lg.shape.name, o: ops.OpName(op))) else { "" })
    if op == ops.Op.Return {
        return quote {
            if runtime.Unlikely(u64(ip) +% 1 >= Cast[u64](code.Len())) {
                become $bad(ip, code, regs, fr)
            }
            return regs[Cast[int](code[Cast[int](u64(ip) +% 1)])]
        }
    }
    if op == ops.Op.Loop {
        ntbl := lg.shape.narrow
        return quote {
            if runtime.Unlikely(u64(ip) +% 1 >= Cast[u64](code.Len())) {
                become $bad(ip, code, regs, fr)
            }
            off := i32(Trunc[i8](code[Cast[int](u64(ip) +% 1)]))
            rem := fr.loop_limit -% (1 +% Trunc[i32]((u32(0) -% Trunc[u32](off)) >> 4))
            fr.loop_limit = rem
            if runtime.Unlikely(rem < 0) {
                become $slow_fn(ip, code, regs, fr)
            }
            next_ip := ip +% Trunc[u32](off)
            if runtime.Unlikely(u64(next_ip) >= Cast[u64](code.Len())) {
                become $slow_fn(ip, code, regs, fr)
            }
            become $ntbl[Cast[int](code[Cast[int](next_ip)])](next_ip, code, regs, fr)
        }
    }
    jump := JumpOperand(row)
    dest := DestOperand(row)
    units := UnitOffset(row, Cast[int](row.operand_count))
    len := 1 + units
    reads := InputsReadRange(s, row, 0, leaf_cases)
    uses_jump := jump >= 0 && CaseHasRange(s, sem.StepOp.JumpRel, 0, leaf_cases)
    has_dest := jump < 0 && dest >= 0
    uses_dest := has_dest && CaseHasRange(s, sem.StepOp.ReturnVal, 0, leaf_cases)
    // Sequential ops need `code[ip + len]` (next opcode) in bounds; jump ops only need operands `code[ip + len - 1]`.
    bound := if jump >= 0 { len - 1 } else { len }
    ci := CaseInputs(g, ar, lg, row, reads, false, true, true)
    var decode := g.Block()
    decode.Add(ci.decode)
    if uses_jump {
        decode.Add(DecodeOperand(g, ar, lg.ray, row, jump, false, true))
    }
    if uses_dest {
        decode.Add(DecodeOperand(g, ar, lg.ray, row, dest, false, true))
    }
    loads := ci.loads
    end := ArmEnd(
        shape: lg.shape,
        is_return: false,
        has_jump: jump >= 0,
        jump: if uses_jump { g.Ident(JoinInt(ar, "o", jump)) } else { quote {} },
        has_dest: uses_dest,
        dest: if uses_dest { g.Ident(JoinInt(ar, "o", dest)) } else { quote {} },
        len: quote { $(len) },
        leaf_regs: true,
        reload_regs: false,
        has_env: lg.has_env,
    )
    cases_code := LowerCasesRange(g, ar, lg, s, row, &end, case_base, 0, leaf_cases)
    if jump >= 0 {
        return quote {
            if runtime.Unlikely(u64(ip) +% $(bound) >= Cast[u64](code.Len())) {
                become $bad(ip, code, regs, fr)
            }
            $decode
            $loads
            $cases_code
            become $slow_fn(ip, code, regs, fr)
        }
    }
    return quote {
        next_u64 := u64(ip) +% $(bound)
        if runtime.Unlikely(next_u64 >= Cast[u64](code.Len())) {
            become $bad(ip, code, regs, fr)
        }
        $decode
        $loads
        $cases_code
        become $slow_fn(ip, code, regs, fr)
    }
}

// Cold sibling slow handler body for a leaf op (`T4Slow<Op>`), handling remaining non-leaf cases, Loop poll/refill, or fallback.
LeafSlowBody(
    g: &Gen,
    ar: &Arena,
    lg: &LoopGen,
    op: ops.Op,
    s: &sem.Sem,
    row: &sem.OperandRow,
    form: &Form,
    leaf_cases: int,
    case_base: int,
): Code {
    if op == ops.Op.Loop {
        flush_bud := g.Ident(Join2(ar, lg.shape.name, "FlushBudget"))
        init_lim := g.Ident(Join2(ar, lg.shape.name, "InitLoopLimit"))
        set_thrown := lg.shape.set_thrown
        next := GotoChecked(g, ar, &lg.shape, quote { ip +% Trunc[u32](off) })
        return quote {
            $flush_bud(fr)
            if runtime.Unlikely(fr.h.Cx().collect_due != 0 || fr.h.AgentPoke().Pending()) {
                $set_thrown
                return sem.FallbackWord
            }
            $init_lim(fr)
            off := i32(Trunc[i8](code[Cast[int](u64(ip) +% 1)]))
            $next
        }
    }
    return VsArmBody(g, ar, lg, op, s, row, form, false, case_base, leaf_cases, true)
}

// General `VmStack`-backed arm body (used by S match loop, non-leaf T4 narrow handlers, T4Slow<Op>, and T4Wide<Op>).
VsArmBody(
    g: &Gen,
    ar: &Arena,
    lg: &LoopGen,
    op: ops.Op,
    s: &sem.Sem,
    row: &sem.OperandRow,
    form: &Form,
    wide: bool,
    case_base: int,
    case_lo: int,
    need_flush: bool,
): Code {
    jump := JumpOperand(row)
    dest := DestOperand(row)
    is_return := op == ops.Op.Return
    is_reg_win := lg.shape.reg_win
    hi := s.CaseCount()
    has_cases := !lg.fallback_only && case_lo < hi
    reads := if has_cases { InputsReadRange(s, row, case_lo, hi) } else { 0 }

    var pre_code := quote {}
    if is_reg_win {
        flush_regs := g.Ident(Join2(ar, lg.shape.name, "FlushRegs"))
        if need_flush {
            pre_code = quote {
                $flush_regs(&*regs, fr)
                pc := ip
                _ = pc
            }
        } else {
            pre_code = quote {
                pc := ip
                _ = pc
            }
        }
        if wide {
            pre_code = quote {
                $pre_code
                unit: u32 = if code[Cast[int](ip)] == $(WideCode) { 2 } else { 4 }
                _ = unit
            }
        }
    }

    ci := CaseInputs(g, ar, lg, row, reads, wide, false, false)
    var decode := g.Block()
    decode.Add(ci.decode)
    loads := ci.loads

    h_arg := lg.shape.h_arg
    vs_expr := lg.shape.vs_expr
    fp_expr := lg.shape.fp_expr
    var args := quote { $h_arg, mut *$vs_expr, $fp_expr, pc, code }
    if !is_reg_win {
        args = quote { h, vs, fp, pc, code }
    }
    var slow_decode := quote {}
    if !form.frame {
        va := ValueFallbackArgs(g, ar, lg, row, form, reads, wide, false)
        args = va.args
        slow_decode = va.decode
    }
    uses_jump := has_cases && jump >= 0 && CaseHasRange(s, sem.StepOp.JumpRel, case_lo, hi)
    has_dest := jump < 0 && dest >= 0 && !is_return
    uses_dest := has_dest && (!form.frame || (has_cases && CaseHasRange(s, sem.StepOp.ReturnVal, case_lo, hi)))
    is_loop := op == ops.Op.Loop && jump >= 0
    if uses_jump || is_loop {
        decode.Add(DecodeOperand(g, ar, lg.ray, row, jump, wide, false))
    }
    poll := if is_loop { LoopPoll(g, ar, lg, g.Ident(JoinInt(ar, "o", jump))) } else { quote {} }
    if uses_dest {
        decode.Add(DecodeOperand(g, ar, lg.ray, row, dest, wide, false))
    }
    units := UnitOffset(row, Cast[int](row.operand_count))
    end := ArmEnd(
        shape: lg.shape,
        is_return: is_return,
        has_jump: jump >= 0,
        jump: if uses_jump { g.Ident(JoinInt(ar, "o", jump)) } else { quote {} },
        has_dest: uses_dest,
        dest: if uses_dest { g.Ident(JoinInt(ar, "o", dest)) } else { quote {} },
        len: if wide { quote { 2 +% $(units) *% unit } } else { quote { $(1 + units) } },
        leaf_regs: false,
        reload_regs: is_reg_win,
        has_env: lg.has_env,
    )
    fb_call := FallbackEnd(g, ar, &end, form.frame, PcStore(&lg.shape, FallbackEffects(s)), FallbackCall(g, ar, lg, op, s, args))
    fb_end := quote {
        $slow_decode
        $fb_call
    }
    if !has_cases {
        return quote {
            $pre_code
            $decode
            $poll
            $loads
            $fb_end
        }
    }
    var cases := LowerCasesRange(g, ar, lg, s, row, &end, case_base, case_lo, hi)
    if ci.has_const {
        made := ci.made
        cases = quote {
            if $made {
                $cases
            }
        }
    }
    return quote {
        $pre_code
        $decode
        $poll
        $loads
        $cases
        $fb_end
    }
}

// Loop back-edge budget and interrupt poll for S match loop and wide T4 Loop.
LoopPoll(g: &Gen, ar: &Arena, lg: &LoopGen, o: Code): Code {
    bud := lg.shape.budget
    ray := lg.ray
    set_thrown := lg.shape.set_thrown
    if lg.shape.reg_win {
        flush_bud := g.Ident(Join2(ar, lg.shape.name, "FlushBudget"))
        init_lim := g.Ident(Join2(ar, lg.shape.name, "InitLoopLimit"))
        if lg.has_env {
            act_env := g.Ident("E4ActionEnvExit")
            return quote {
                $flush_bud(fr)
                if runtime.Unlikely($bud.Spend(1 +% Trunc[i32]((u32(0) -% Trunc[u32]($o)) >> 4))) {
                    $ray.BudgetOut($bud)
                }
                if runtime.Unlikely(fr.env.s.agent_cx.collect_due != 0 || fr.env.pk.Pending()) {
                    $set_thrown
                    fr.call_action = $act_env
                    return sem.FallbackWord
                }
                $init_lim(fr)
            }
        }
        return quote {
            $flush_bud(fr)
            if runtime.Unlikely($bud.Spend(1 +% Trunc[i32]((u32(0) -% Trunc[u32]($o)) >> 4))) {
                $ray.BudgetOut($bud)
            }
            if runtime.Unlikely(fr.h.Cx().collect_due != 0 || fr.h.AgentPoke().Pending()) {
                $set_thrown
                return sem.FallbackWord
            }
            $init_lim(fr)
        }
    }
    return quote {
        if runtime.Unlikely($bud.Spend(1 +% Trunc[i32]((u32(0) -% Trunc[u32]($o)) >> 4))) {
            $ray.BudgetOut($bud)
        }
        if runtime.Unlikely(h.Cx().collect_due != 0 || h.AgentPoke().Pending()) {
            $set_thrown
            return sem.FallbackWord
        }
    }
}

// Function entry budget spend for S match loop.
EntrySpend(lg: &LoopGen): Code {
    bud := lg.shape.budget
    ray := lg.ray
    return quote {
        if pc0 == 0 && runtime.Unlikely($bud.Spend(1)) {
            $ray.BudgetOut($bud)
        }
    }
}

// Calls `op`'s fallback (`Slow<Op>` or `Rt.<fb>`).
FallbackCall(g: &Gen, ar: &Arena, lg: &LoopGen, op: ops.Op, s: &sem.Sem, args: Code): Code {
    if lg.direct_rt {
        fb_name := g.Ident(s.Fallback())
        rt_name := lg.rt_name
        return quote { $rt_name.$fb_name($args) }
    }
    slow := g.Ident(Join2(ar, "Slow", ops.OpName(op)))
    return quote { $slow($args) }
}

// `Break` dispatch arm.
BreakArm(g: &Gen, ar: &Arena, lg: &LoopGen, wide: bool): Code {
    rt_name := lg.rt_name
    brk := ops.OpCode(ops.Op.Break)
    set_thrown := lg.shape.set_thrown
    store := PcStore(&lg.shape, sem.LookupRtEffects("DebugBreak") else { sem.EffMayThrow })
    cx_mut := lg.shape.cx_mut
    if lg.shape.reg_win {
        flush_regs := g.Ident(Join2(ar, lg.shape.name, "FlushRegs"))
        reload_regs := g.Ident(Join2(ar, lg.shape.name, "ReloadRegs"))
        redispatch := Redispatch(&lg.shape, wide, quote { nb })
        brk_cx := if lg.has_env { quote { mut *$cx_mut } } else { cx_mut }
        if wide {
            return quote {
                $store
                nb := $rt_name.DebugBreak($brk_cx, ip)
                if Cast[int](nb) >= ops.OpCount || nb == $(brk) {
                    $set_thrown
                    return sem.FallbackWord
                }
                $redispatch
            }
        }
        return quote {
            $flush_regs(&*regs, fr)
            $store
            nb := $rt_name.DebugBreak($brk_cx, ip)
            if Cast[int](nb) >= ops.OpCount || nb == $(brk) {
                $set_thrown
                return sem.FallbackWord
            }
            $reload_regs(regs, fr)
            $redispatch
        }
    }
    check := quote {
        $store
        nb := $rt_name.DebugBreak(h.CxMut(), pc)
        if Cast[int](nb) >= ops.OpCount || nb == $(brk) {
            $set_thrown
            return sem.FallbackWord
        }
    }
    if wide {
        return quote {
            $(brk) {
                $check
                wop = nb
                continue wredo
            }
        }
    }
    return quote {
        $(brk) {
            $check
            op = nb
            continue redo
        }
    }
}

// Arms of one emitted loop, per op in AllOps order.
struct Arms {
    codes: [ops.OpCount]u8
    names: [ops.OpCount]str
    has_leaf: [ops.OpCount]bool
    narrow: [ops.OpCount]Code
    slow: [ops.OpCount]Code
    wide: [ops.OpCount]Code
    has_wide_slow: [ops.OpCount]bool
    wide_slow: [ops.OpCount]Code
    bases: Code
    cases: int
}

// Builds every op's narrow, optional slow sibling, and wide arm in `lg`'s shape.
BuildArms(g: mut Gen, ar: &Arena, methods: []Method, lg: &LoopGen): ?Arms from ar, lg {
    var s := sem.Sem.New(ar)
    var s2 := sem.Sem.New(ar)
    var arms := Arms(
        codes: [0; ops.OpCount],
        names: [""; ops.OpCount],
        has_leaf: [false; ops.OpCount],
        narrow: [quote {}; ops.OpCount],
        slow: [quote {}; ops.OpCount],
        wide: [quote {}; ops.OpCount],
        has_wide_slow: [false; ops.OpCount],
        wide_slow: [quote {}; ops.OpCount],
        bases: quote {},
        cases: 0,
    )
    for k in 0..ops.OpCount {
        op := ops.AllOps[k]
        form := CheckDef(g, ar, methods, op, mut s, mut s2) else {
            return none
        }
        arms.codes[k] = ops.OpCode(op)
        arms.names[k] = ops.OpName(op)
        base := arms.cases
        arms.bases = if k == 0 { quote { $(base) } } else { arms.bases.Then(quote { , $(base) }) }
        arms.cases += s.CaseCount()
        if op == ops.Op.Break {
            arms.narrow[k] = BreakArm(&*g, ar, lg, false)
            arms.wide[k] = BreakArm(&*g, ar, lg, true)
            continue
        }
        row := ops.OpMetaOf(op)
        reads := if lg.fallback_only { 0 } else { InputsRead(&s, &row) }
        if reads < 0 {
            g.Fail(Join2(ar, "Spectrum case reads an operand that is not an input of its Row (Sem.Operand names a Row operand by its Lumen index): ", ops.OpName(op)))
            return none
        }
        if lg.shape.reg_win {
            if lg.has_env {
                if env_arm := TryLowerEnvOp(&*g, ar, lg, op) {
                    arms.has_leaf[k] = env_arm.has_leaf
                    arms.narrow[k] = env_arm.narrow
                    arms.slow[k] = env_arm.slow
                    if w_arm := TryLowerEnvWideOp(&*g, ar, lg, op) {
                        arms.wide[k] = w_arm.narrow
                        arms.has_wide_slow[k] = w_arm.has_leaf
                        arms.wide_slow[k] = w_arm.slow
                    } else {
                        arms.wide[k] = VsArmBody(&*g, ar, lg, op, &s, &row, &form, true, base, 0, false)
                    }
                    continue
                }
            }
            leaf_cases := if lg.fallback_only { 0 } else { LeadLeafCount(&s, &row) }
            if op == ops.Op.Return || op == ops.Op.Loop || leaf_cases > 0 {
                arms.has_leaf[k] = true
                arms.narrow[k] = LeafNarrowBody(&*g, ar, lg, op, &s, &row, leaf_cases, base)
                arms.slow[k] = LeafSlowBody(&*g, ar, lg, op, &s, &row, &form, leaf_cases, base)
            } else {
                arms.narrow[k] = VsArmBody(&*g, ar, lg, op, &s, &row, &form, false, base, 0, true)
            }
            arms.wide[k] = VsArmBody(&*g, ar, lg, op, &s, &row, &form, true, base, 0, false)
        } else {
            arms.narrow[k] = VsArmBody(&*g, ar, lg, op, &s, &row, &form, false, base, 0, false)
            arms.wide[k] = VsArmBody(&*g, ar, lg, op, &s, &row, &form, true, base, 0, false)
        }
    }
    return some(arms)
}

// Emits the frame loop `name` in `lg`'s shape.
EmitRunFrame(g: mut Gen, rt: Type, lg: &LoopGen, name: str) {
    methods := rt.Methods()
    if !CheckRtSurface(g, methods) {
        return
    }
    // INVARIANT EVAL-ARENA: EvalArena runs only inside compile-time generators (E0705 forbids native calls).
    ar := EvalArena()
    arms := BuildArms(g, ar, methods, lg) else {
        return
    }
    if lg.has_cov && !EmitCovTable(g, arms.bases, arms.cases) {
        return
    }
    if lg.shape.reg_win {
        EmitBecome(g, ar, lg, &lg.shape, &arms, name)
        return
    }
    brk := ops.OpCode(ops.Op.Break)
    var narrow := g.Block()
    var wide := g.Block()
    for k in 0..ops.OpCount {
        code_u8 := arms.codes[k]
        nb := arms.narrow[k]
        wb := arms.wide[k]
        if code_u8 == brk {
            narrow.Add(nb)
            wide.Add(wb)
            continue
        }
        narrow.Add(quote { $(code_u8) { $nb } })
        wide.Add(quote { $(code_u8) { $wb } })
    }
    fn_name := g.Ident(name)
    set_thrown := lg.shape.set_thrown
    spend := EntrySpend(lg)
    g.Emit(quote {
        /// Runs the Lumen frame at `fp` from `pc` until it returns or ends abruptly (generated by oct_front.spectrum/gens).
        export $fn_name(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, consts: []u8, code: []u8, pc0: u32, thrown: mut u32): word.Value {
            var pc: u32 = pc0
            fnx := stack.DecodeFrameFnIndex(vs.ReadFrameCell(fp, stack.CellCodeRecord))
            bud := h.BudgetSlot(fnx)
            $spend
            outer: for {
                var op: u8 = code[pc]
                redo: for {
                    match op {
                        $narrow
                        $(WideCode) | $(ExtraWideCode) {
                            unit: u32 = if op == $(WideCode) { 2 } else { 4 }
                            var wop: u8 = code[pc +% 1]
                            wredo: for {
                                match wop {
                                    $wide
                                    _ {
                                        $set_thrown
                                        return sem.FallbackWord
                                    }
                                }
                            }
                        }
                        _ {
                            $set_thrown
                            return sem.FallbackWord
                        }
                    }
                }
            }
        }
    })
}

// A loop's LoopGen without coverage marks.
NewLoopGen(rt: Type, ray_rt: Type, shape: Shape, fallback_only: bool, direct_rt: bool): LoopGen {
    return LoopGen(
        rt_name: rt.Name(),
        ray: ray_rt.Name(),
        fallback_only: fallback_only,
        direct_rt: direct_rt,
        shape: shape,
        has_cov: false,
        cov: quote {},
        has_env: false,
        env_ops: quote {},
    )
}

// Emits the generated leaf module's layer witness.
EmitLayer(g: mut Gen) {
    g.Emit(quote {
        /// Layer witness emitted into the generated leaf module.
        export Layer(): int {
            return 1
        }
    })
}

// Mk type of a value-form input.
InputType(f: InputForm): Code {
    return match f {
        InputForm.Value { quote { word.Value } }
        InputForm.Imm { quote { i32 } }
        InputForm.Atom { quote { u32 } }
    }
}

// `op`'s slow path `fn_name`.
SlowPath(g: &Gen, ar: &Arena, rt_name: Code, fn_name: Code, fb_name: Code, form: &Form): Code {
    if form.frame {
        return quote {
            /// Generated slow path of a Spectrum op: frame-form fallback.
            export $fn_name(h: mut roots.Heap, vs: mut stack.VmStack, fp: u64, pc: u32, code: []u8): u64 {
                return $rt_name.$fb_name(h, vs, fp, pc, code)
            }
        }
    }
    var params := quote { h: mut roots.Heap }
    var args := quote { h }
    for n in 1..form.count + 1 {
        x := g.Ident(JoinInt(ar, "x", n))
        ty := InputType(form.inputs[n - 1])
        params = params.Then(quote { , $x: $ty })
        args = args.Then(quote { , $x })
    }
    return quote {
        /// Generated slow path of a Spectrum op: value-form fallback.
        export $fn_name($params): word.Value {
            return $rt_name.$fb_name($args)
        }
    }
}

/// Emits each op of `group`'s slow path, `Slow<Op>`.
export Ray(g: mut Gen, rt: Type, group: int) {
    methods := rt.Methods()
    if !CheckRtSurface(g, methods) {
        return
    }
    // INVARIANT EVAL-ARENA: EvalArena runs only inside compile-time generators (E0705 forbids native calls).
    ar := EvalArena()
    var s := sem.Sem.New(ar)
    var s2 := sem.Sem.New(ar)
    rt_name := rt.Name()
    var fns := g.Block()
    for op in ops.AllOps {
        if ops.OpGroup(op) != group || op == ops.Op.Break {
            continue
        }
        form := CheckDef(g, ar, methods, op, mut s, mut s2) else {
            return
        }
        fn_name := g.Ident(Join2(ar, "Slow", ops.OpName(op)))
        fns.Add(SlowPath(&*g, ar, rt_name, fn_name, g.Ident(s.Fallback()), &form))
    }
    g.Emit(quote { $fns })
}

/// Emits Ray's shipping frame loop, `RunFrame`, in `tuning.DefaultDispatchId` (`DispatchT4`, Mk 0.9 `$pnone` `become`).
export RayDispatchDefault(g: mut Gen, rt: Type, ray_rt: Type) {
    shape := ShapeOf(&*g, tuning.DefaultDispatchId) else {
        g.Fail("oct_front.tuning's DefaultDispatchId names no dispatch shape")
        return
    }
    EmitLayer(g)
    lg := NewLoopGen(rt, ray_rt, shape, false, false)
    EmitRunFrame(g, rt, &lg, "RunFrame")
}

/// Emits `RunFrame<shape>` for dispatch shape `id` when `id != tuning.DefaultDispatchId`.
export RayDispatchShape(g: mut Gen, rt: Type, ray_rt: Type, id: int) {
    shape := ShapeOf(&*g, id) else {
        g.Fail("RayDispatchShape: the id names no dispatch shape of oct_front.tuning")
        return
    }
    if id == tuning.DefaultDispatchId {
        return
    }
    // INVARIANT EVAL-ARENA: EvalArena runs only inside compile-time generators (E0705 forbids native calls).
    ar := EvalArena()
    lg := NewLoopGen(rt, ray_rt, shape, false, true)
    EmitRunFrame(g, rt, &lg, Join2(ar, "RunFrame", shape.name))
}

/// Emits `OtherShapeLoop(id): ?loop` for every dispatch shape other than the default.
export RayShapeLoops(g: mut Gen, loop: Type) {
    // INVARIANT EVAL-ARENA: EvalArena runs only inside compile-time generators (E0705 forbids native calls).
    ar := EvalArena()
    var arms := g.Block()
    for id in 0..ShapeCount {
        shape := ShapeOf(&*g, id) else {
            return
        }
        if id != tuning.DefaultDispatchId {
            f := g.Ident(Join2(ar, "RunFrame", shape.name))
            arms.Add(quote { $(id) { some($f) } })
        }
    }
    g.Emit(quote {
        /// The frame loop of dispatch shape `id` other than the default, none for the default and any other id.
        OtherShapeLoop(id: int): ?$loop {
            return match id {
                $arms
                _ { none }
            }
        }
    })
}

/// Emits `RunFrameFallbackOnly`, the frame loop whose every arm is its op's fallback alone.
export RayFallbackOnly(g: mut Gen, rt: Type, ray_rt: Type) {
    shape := ShapeOf(&*g, tuning.DispatchS) else {
        return
    }
    EmitLayer(g)
    lg := NewLoopGen(rt, ray_rt, shape, true, true)
    EmitRunFrame(g, rt, &lg, "RunFrameFallbackOnly")
}
