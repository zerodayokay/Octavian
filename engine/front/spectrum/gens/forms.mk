// Why: Spectrum generators and verifiers must agree on whether each runtime fallback uses the compact
// scalar value-form signature or the full frame-form signature.
//
// What: InputForm, FallbackForm, FormOf, and WantOfForm helpers.
//
// How: derives the fallback form solely from an op's OperandRow and RtEffects flags: any op with
// frame_cells, MayRunScript, jumps, RegRuns, >3 inputs, or non-value inputs takes the frame form.

import spectrum.sem

// The most inputs a value-form fallback takes.
const MaxValueInputs: int = 3

// The most parameters a checked `Rt` signature holds: `h` and three inputs, or the frame form's five.
const MaxRtParams: int = 5

// Parameter and result types as Type.Text() spells them: an alias reads as its underlying target (word.Value is u64) and a
// reference keeps its `mut` modifier (named items preserve their name, aliases resolve to their target,
// and slices spell as `[]u8`).
const TextHeap: str = "mut Heap"
const TextVmStack: str = "mut VmStack"
const TextWord: str = "u64"
const TextI32: str = "i32"
const TextU32: str = "u32"
const TextCode: str = "[]u8"
const TextF64: str = "f64"
const TextBool: str = "bool"

// What a value-form fallback receives for one input (its Ray form).
enum InputForm {
    // A value word: a register's, or the word Ray made from a constant (u64).
    Value
    // An Imm operand, decoded (i32).
    Imm
    // An atom constant's atom id (u32).
    Atom
}

// The form of an op's fallback, read from its Row: the frame form, or the value form with its inputs' Ray forms.
struct Form {
    frame: bool
    count: int
    inputs: [MaxValueInputs]InputForm
}

// The parameter types an `Rt` function must have, after `h`, and its result: what the gen line checks it against.
struct Want {
    count: int
    types: [MaxRtParams]str
}

// An `Rt` function's signature as the generator reads it (Method.Params, Param.Type().Text(), Method.Result).
struct RtSig {
    count: int
    names: [MaxRtParams]str
    types: [MaxRtParams]str
    result: str
}

// True iff operand `i` of `row` is written.
Written(row: &sem.OperandRow, i: int): bool {
    return (row.write_mask & (u8(1) << Trunc[u8](i))) != 0
}

// The value-form Ray form of an input of kind `k` (constant kind `ck`), or none when it has none.
InputFormOf(k: sem.OperandKind, ck: sem.ConstKind): ?InputForm {
    return match k {
        sem.OperandKind.Reg { some(InputForm.Value) }
        sem.OperandKind.Imm { some(InputForm.Imm) }
        sem.OperandKind.Const {
            match ck {
                sem.ConstKind.Atom { some(InputForm.Atom) }
                sem.ConstKind.Any { some(InputForm.Value) }
                _ { none }
            }
        }
        _ { none }
    }
}

// True iff `name` is `Generic` followed by `op`, an op's name: the fallback every definition but Break's names
// (tests_forms.mk checks that over every op), compared in place so the gen line allocates nothing.
IsGenericOf(name: str, op: str): bool {
    p := "Generic".AsBytes()
    n := name.AsBytes()
    o := op.AsBytes()
    if n.Len() != p.Len() + o.Len() {
        return false
    }
    for i in 0..p.Len() {
        if n[i] != p[i] {
            return false
        }
    }
    for i in 0..o.Len() {
        if n[p.Len() + i] != o[i] {
            return false
        }
    }
    return true
}

// True iff the fallback of the op named `op`, `Generic<op>`, may run script by its RtEffects row (EffMayRunScript).
// Break's DebugBreak has a form of its own (gens.mk's CheckRtSurface), so it never matches here.
FallbackRunsScript(op: str): bool {
    for r in sem.RtEffects {
        if IsGenericOf(r.name, op) {
            return (r.effects & sem.EffMayRunScript) != 0
        }
    }
    return false
}

// The form of the fallback of an op with Row `row` (see the file comment); none for a Row that fits neither, which
// has an input of no kind (`None` inside its operand count), and which the gen line refuses. A back-edge needs no
// test of its own: `Loop`, the one Row marked `is_backward_jump`, has a Jump operand.
FormOf(row: &sem.OperandRow): ?Form {
    var f := Form(frame: row.frame_cells || FallbackRunsScript(row.name), count: 0, inputs: [InputForm.Value; MaxValueInputs])
    var dests: int = 0
    for i in 0..Cast[int](row.operand_count) {
        k := row.operands[i]
        if k == sem.OperandKind.None {
            return none
        }
        if Written(row, i) {
            dests += 1
            continue
        }
        if k == sem.OperandKind.Slot {
            continue
        }
        if k == sem.OperandKind.Jump || k == sem.OperandKind.RegRun || row.const_kinds[i] == sem.ConstKind.SwitchTable {
            f.frame = true
            continue
        }
        // OCT: an input with no value-form type, or a fourth input, takes the frame form.
        input := InputFormOf(k, row.const_kinds[i]) else {
            f.frame = true
            continue
        }
        if f.count == MaxValueInputs {
            f.frame = true
            continue
        }
        f.inputs[f.count] = input
        f.count += 1
    }
    if dests > 1 {
        f.frame = true
    }
    return some(f)
}

// The type text of a value-form input.
InputText(f: InputForm): str {
    return match f {
        InputForm.Value { TextWord }
        InputForm.Imm { TextI32 }
        InputForm.Atom { TextU32 }
    }
}

// The parameters (after `h`) a fallback of form `f` takes.
WantOfForm(f: &Form): Want {
    var w := Want(count: 0, types: [""; MaxRtParams])
    if f.frame {
        w.types[0] = TextVmStack
        w.types[1] = TextWord
        w.types[2] = TextU32
        w.types[3] = TextCode
        w.count = 4
        return w
    }
    for i in 0..f.count {
        w.types[i] = InputText(f.inputs[i])
    }
    w.count = f.count
    return w
}

// The Ray form of a Sem value of type `ty` as Ray's lowering binds it: a guarded
// object, string, symbol or BigInt is its cage index (u32), as Glint and Helios hold it, so one `Rt` signature
// serves every tier.
SemText(ty: sem.SemType): str {
    return match ty {
        sem.SemType.Int32 { TextI32 }
        sem.SemType.Double { TextF64 }
        sem.SemType.Bool { TextBool }
        sem.SemType.Obj { TextU32 }
        sem.SemType.Str { TextU32 }
        sem.SemType.Sym { TextU32 }
        sem.SemType.Big { TextU32 }
        sem.SemType.Shape { TextU32 }
        sem.SemType.Elems { TextU32 }
        sem.SemType.IcParam { TextU32 }
        _ { TextWord }
    }
}

// The parameters (after `h`) the `Rt` function of CallRuntime step `st` takes: its arguments' Ray forms, at most
// MaxValueInputs (the value form; more is refused).
WantOfCall(st: &sem.Step): ?Want {
    n := Cast[int](st.arg_count)
    if n > MaxValueInputs {
        return none
    }
    var w := Want(count: n, types: [""; MaxRtParams])
    for i in 0..n {
        w.types[i] = SemText(st.args[i].ty)
    }
    return some(w)
}

// The mismatch between `got`, `Rt.<name>`'s signature, and `want`, as the gen line's error naming `what` (the op
// and whose function it is) and the first parameter that differs; empty when they match. Every checked function
// takes `h: mut Heap` first and returns a u64 (a value word, a next pc, or a sentinel). A message that cannot be
// formatted is still a mismatch, never the empty answer.
SigError(ar: &Arena, what: str, name: str, want: &Want, got: &RtSig): str from ar {
    if got.count != want.count + 1 {
        return ar.Fmt("{w}: Rt.{n} takes {g} parameters, its form wants {e} (h and {c})", (w: what, n: name, g: got.count, e: want.count + 1, c: want.count)) else { "Rt function's parameter count differs from its form" }
    }
    for i in 0..got.count {
        expect := if i == 0 { TextHeap } else { want.types[i - 1] }
        if got.types[i] != expect {
            return ar.Fmt("{w}: Rt.{n}'s parameter {i} `{p}` is `{g}`, its form wants `{e}`", (w: what, n: name, i: i + 1, p: got.names[i], g: got.types[i], e: expect)) else { "Rt function's parameter type differs from its form" }
        }
    }
    if got.result != TextWord {
        return ar.Fmt("{w}: Rt.{n} returns `{g}`, its form wants `u64`", (w: what, n: name, g: got.result)) else { "Rt function's result type differs from its form" }
    }
    return ""
}
