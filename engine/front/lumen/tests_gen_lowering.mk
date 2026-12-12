// Why: verify instruction-level lowering details for finally completions, TDZ bits, arguments/with
// resolution, completion values, and destructuring order.
//
// What: ScriptOf helper and targeted instruction-sequence tests for generator lowerings.
//
// How: compiles focused JS snippets with Compile/RecordOf from tests_gen.mk and asserts exact opcode
// sequences and flags.

import prism
import spectrum.ops

// The script record of `src` (the last one compiled).
ScriptOf(a: &Arena, src: str): GenError!CodeRecord from a {
    sink := try Compile(a, src)
    return try RecordOf(a, &sink, Trunc[u32](sink.recs.Len()))
}

// The index of the first `op` at or after `from` whose first operand is register `r`, or -1.
WriterAt(ins: []DecodedInstr, op: ops.Op, r: i64, from: int): int {
    if from < 0 {
        return -1
    }
    for i in from..ins.Len() {
        if ins[i].op == op && ins[i].operands[0].val == r {
            return i
        }
    }
    return -1
}

// The index in `ins` of the first `op`, or -1.
IndexOf(ins: []DecodedInstr, op: ops.Op): int {
    for i in 0..ins.Len() {
        if ins[i].op == op {
            return i
        }
    }
    return -1
}

// The refusal compiling `src` fails with, if any.
RefusalOf(a: &Arena, src: str): ?Refusal {
    var sink := KeepSink(a: a, recs: List[List[u8]].New(a))
    return match GenSource(a, src, mut sink) {
        ok(_) { none }
        err(Unsupported(what: w, pos: _)) { some(w) }
        err(_) { none }
    }
}

test "a finally ends in SwitchCompletion, which falls through on a normal completion and jumps straight to each exit (03 2.5)" (sys: &System) {
    a := sys.arena
    srcs := [
        "function f(xs) { for (const x of xs) { try { if (x) break; return x } finally { g() } } }",
        "function f() { a: for (;;) { try { continue a } finally { g() } } }",
        "function f() { try { g() } finally { h() } }",
    ]
    for src in srcs {
        rec := try FirstFn(a, src)
        ins := try Instrs(a, &rec)
        i := IndexOf(ins, ops.Op.SwitchCompletion)
        Assert(i >= 0 && i + 1 < ins.Len())
        sc := ins[i]
        table := rec.consts.DecodeSwitchTable(a, Trunc[u32](sc.operands[2].val)).Must()
        // The default is the fall-through; no jump follows to skip continuations.
        Assert(table.default_pc == sc.pc + sc.len && ins[i + 1].op != ops.Op.Jmp)
        // Each case goes forward, straight to its exit (here an IterClose stub, a Loop or the
        // return), never to a trampoline Jmp.
        for c in table.cases.Items() {
            t := IndexAt(ins, c.target_pc)
            Assert(c.target_pc > sc.pc && t >= 0 && ins[t].op != ops.Op.Jmp)
        }
    }
}

// The index of the instruction at `pc`, or -1.
IndexAt(ins: []DecodedInstr, pc: u32): int {
    for i in 0..ins.Len() {
        if ins[i].pc == pc {
            return i
        }
    }
    return -1
}

test "every child function is named by exactly one CreateClosure site of its parent (LV5)" (sys: &System) {
    a := sys.arena
    for src in UnitSources {
        sink := try Compile(a, src)
        n := sink.recs.Len()
        var sites := List[int].New(a)
        for _ in 0..n + 1 {
            sites.Push(0).Must()
        }
        for i in 0..n {
            rec := try RecordOf(a, &sink, Trunc[u32](i + 1))
            for ins in try Instrs(a, &rec) {
                if ins.op == ops.Op.CreateClosure {
                    e := rec.consts.Get(Trunc[u32](ins.operands[1].val)).Must()
                    Assert(e.tag == ConstTag.Function && int(e.u32_a) >= 1 && int(e.u32_a) <= n)
                    sites.ItemsMut()[int(e.u32_a)] += 1
                }
            }
        }
        // Every function but the script (the last record) is created exactly once.
        for f in 1..n {
            Assert(sites.Items()[f] == 1)
        }
        Assert(sites.Items()[n] == 0)
    }
}

test "CodeBuilder never records a source position at code_len (LV15)" (sys: &System) {
    var cb := CodeBuilder.New(sys.arena, FunctionKind.Normal, 0)
    cb.SetRegisters(0, 1)
    _ = cb.Emit(ops.Op.LdUndef, &[OpReg(1)]).Must()
    _ = cb.Emit(ops.Op.Return, &[OpReg(1)]).Must()
    cb.MarkSource(7, true).Must()
    var rejected := false
    match cb.Build() {
        ok(_) {}
        err(BadSourceMap) {
            rejected = true
        }
        err(_) {}
    }
    Assert(rejected)
}

test "names and capture descriptors carry the TDZ-capable bit, through the encoding and the image (L-339)" (sys: &System) {
    a := sys.arena
    src := "function f() { let x = 1; var y = 2; const z = 3; g = () => x + y + z; x = 2; y = 3 }"
    unit := prism.ParseScript(a, "t.js", src, prism.ParseOptions.Default()).Must()
    var sink := KeepSink(a: a, recs: List[List[u8]].New(a))
    _ = GenerateScript(a, &unit, mut sink).Must()
    arrow := try RecordOf(a, &sink, 1)
    f := try RecordOf(a, &sink, 2)
    f_img := ReadImage(a, WriteImage(a, &f).Must()).Must()
    arrow_img := ReadImage(a, WriteImage(a, &arrow).Must()).Must()
    for rec in [&f, &f_img, &arrow, &arrow_img] {
        x := NameIndex(rec, &unit.atoms, "x")
        y := NameIndex(rec, &unit.atoms, "y")
        z := NameIndex(rec, &unit.atoms, "z")
        Assert(x >= 0 && y >= 0 && z >= 0)
        Assert(rec.IsTdzName(x) && !rec.IsTdzName(y) && rec.IsTdzName(z))
        for i in 0..rec.names.Len() {
            nm := rec.names.Items()[i]
            if nm.place == NamePlace.Capture {
                Assert(rec.IsTdzCapture(int(nm.index)) == rec.IsTdzName(i))
            }
        }
    }
    // The captured let cell is read checked; the var cell unchecked.
    Assert((try HasOp(&arrow, ops.Op.LdCellChecked)) && (try HasOp(&arrow, ops.Op.LdCell)))
}

test "names carry the immutable-binding bit for const and its captures, through the encoding and the image (OCT-VX-11 D3)" (sys: &System) {
    a := sys.arena
    src := "function f() { let x = 1; var y = 2; const z = 3; g = () => x + y + z; x = 2; y = 3; return z }"
    unit := prism.ParseScript(a, "t.js", src, prism.ParseOptions.Default()).Must()
    var sink := KeepSink(a: a, recs: List[List[u8]].New(a))
    _ = GenerateScript(a, &unit, mut sink).Must()
    arrow := try RecordOf(a, &sink, 1)
    f := try RecordOf(a, &sink, 2)
    f_bytes := WriteImage(a, &f).Must()
    arrow_bytes := WriteImage(a, &arrow).Must()
    f_img := ReadImage(a, f_bytes).Must()
    arrow_img := ReadImage(a, arrow_bytes).Must()
    for rec in [&f, &f_img, &arrow, &arrow_img] {
        x := NameIndex(rec, &unit.atoms, "x")
        y := NameIndex(rec, &unit.atoms, "y")
        z := NameIndex(rec, &unit.atoms, "z")
        Assert(x >= 0 && y >= 0 && z >= 0)
        Assert(!rec.IsConstName(x) && !rec.IsConstName(y) && rec.IsConstName(z))
    }
    // The in-place image reader agrees on every name's immutable bit and refuses out-of-range indexes.
    for i in 0..f.names.Len() {
        Assert(ImageNameIsConst(f_bytes, i) == f.IsConstName(i))
    }
    for i in 0..arrow.names.Len() {
        Assert(ImageNameIsConst(arrow_bytes, i) == arrow.IsConstName(i))
    }
    Assert(!ImageNameIsConst(f_bytes, f.names.Len()) && !ImageNameIsConst(f_bytes, -1))
    Assert(!ImageNameIsConst(arrow_bytes, arrow.names.Len()) && !ImageNameIsConst(arrow_bytes, -1))
}

// The index of the `names` entry of `name` in `rec`, or -1.
NameIndex(rec: &CodeRecord, atoms: &prism.AtomTable, name: str): int {
    atom := atoms.Lookup(name)
    for i in 0..rec.names.Len() {
        if rec.names.Items()[i].atom == atom {
            return i
        }
    }
    return -1
}

test "`arguments` inside `with` resolves through the object first; outside it, the chain's cell (9.1.1.2.1, 10.2.11)" (sys: &System) {
    a := sys.arena
    inside := try FirstFn(a, "function f(o) { with (o) { return arguments } }")
    ins := try Instrs(a, &inside)
    // Its own static entry, pushed before the `with` entry, holds the object's cell.
    Assert(IndexOf(ins, ops.Op.CreateArgs) >= 0 && IndexOf(ins, ops.Op.PushStaticScope) < IndexOf(ins, ops.Op.PushWith))
    Assert(try HasOp(&inside, ops.Op.LdName))
    outside := try FirstFn(a, "function f(o) { with (o) {} return arguments }")
    Assert((try HasOp(&outside, ops.Op.LdLocalCell)) && !(try HasOp(&outside, ops.Op.LdName)))
    // An arrow in a `with` looks it up through the chain its function made.
    arrow := try FirstFn(a, "function f(o) { with (o) { return () => arguments } }")
    Assert(try HasOp(&arrow, ops.Op.LdName))
    // The arrow extends its parent's chain. A second arguments cell in
    // the arrow would lose assignments performed after the arrow escapes.
    nested := try Compile(a, "function f() { return (o) => { with (o) { return arguments } } }")
    own := try RecordOf(a, &nested, 1)
    parent := try RecordOf(a, &nested, 2)
    pi := try Instrs(a, &parent)
    args := IndexOf(pi, ops.Op.CreateArgs)
    push := IndexOf(pi, ops.Op.PushStaticScope)
    Assert(args >= 0 && push > args && push < IndexOf(pi, ops.Op.CreateClosure))
    cell := WriterAt(pi, ops.Op.NewCell, pi[push].operands[1].val, 0)
    Assert(cell > args && pi[cell].operands[1].val == pi[args].operands[0].val)
    oi := try Instrs(a, &own)
    cap := IndexOf(oi, ops.Op.LdCapture)
    local := IndexOf(oi, ops.Op.PushStaticScope)
    Assert(cap >= 0 && local > cap && oi[local].operands[2].val == oi[cap].operands[0].val)
    Assert(!(try HasOp(&own, ops.Op.CreateArgs)))
    Assert(IndexOf(oi, ops.Op.PushStaticScope) < IndexOf(oi, ops.Op.PushWith) && (try HasOp(&own, ops.Op.LdName)))
    // The chain's cell is named (a cell register marked in `names`).
    var cell_named := false
    for nm in inside.names.Items() {
        cell_named = cell_named || nm.place == NamePlace.Cell
    }
    Assert(cell_named)
    // Without a `with`, `arguments` stays a register.
    plain := try FirstFn(a, "function f() { return arguments }")
    Assert(!(try HasOp(&plain, ops.Op.PushStaticScope)) && !(try HasOp(&plain, ops.Op.NewCell)))
}

test "an arrow assigning its function's arguments uses a shared cell (O05A)" (sys: &System) {
    a := sys.arena
    sink := try Compile(a, "function f() { return () => { arguments = 1 } }")
    arrow := try RecordOf(a, &sink, 1)
    outer := try RecordOf(a, &sink, 2)
    Assert(try HasOp(&outer, ops.Op.NewCell))
    Assert(try HasOp(&arrow, ops.Op.StCell))
}

test "a script returns its completion value: the last value statement's, reset by UpdateEmpty statements (16.1.6)" (sys: &System) {
    a := sys.arena
    // `1;` writes the returned register; `if` then resets it to undefined (UpdateEmpty).
    reset := try ScriptOf(a, "1; if (x) {}")
    ri := try Instrs(a, &reset)
    r := ri[ri.Len() - 1].operands[0].val
    one := WriterAt(ri, ops.Op.LdInt, r, 0)
    Assert(one >= 0 && WriterAt(ri, ops.Op.LdUndef, r, one + 1) > one)
    // A finally's own value does not replace the try's: it is restored before SwitchCompletion.
    fin := try ScriptOf(a, "1; try { 2 } finally { 3 }")
    fi := try Instrs(a, &fin)
    fr := fi[fi.Len() - 1].operands[0].val
    // The writes of `1`, `2` and `3`, in order.
    two := WriterAt(fi, ops.Op.LdInt, fr, WriterAt(fi, ops.Op.LdInt, fr, 0) + 1)
    three := WriterAt(fi, ops.Op.LdInt, fr, two + 1)
    restore := WriterAt(fi, ops.Op.Mov, fr, three + 1)
    Assert(three >= 0 && restore > three && restore < IndexOf(fi, ops.Op.SwitchCompletion))
    // A declaration leaves the value as it was: the epilogue returns the register `1` wrote.
    decl := try ScriptOf(a, "1; var x = 2;")
    di := try Instrs(a, &decl)
    Assert(WriterAt(di, ops.Op.LdInt, di[di.Len() - 1].operands[0].val, 0) >= 0)
    // A function still returns undefined when it falls off its end.
    f := try FirstFn(a, "function f() { 1 }")
    body := try Instrs(a, &f)
    Assert(body[body.Len() - 2].op == ops.Op.LdUndef && body[body.Len() - 1].op == ops.Op.Return)
}

test "an object pattern with only a rest element still requires an object (8.6.2 step 1, 13.15.5.2 step 1)" (sys: &System) {
    a := sys.arena
    for src in ["function f(o) { let {...r} = o; return r }", "function f(o) { var r; ({...r} = o); return r }"] {
        rec := try FirstFn(a, src)
        ins := try Instrs(a, &rec)
        to := IndexOf(ins, ops.Op.ToObject)
        Assert(to >= 0 && to < IndexOf(ins, ops.Op.CopyDataProps))
    }
}

test "a destructuring assignment evaluates a member target before it reads the value (13.15.5.5, 13.15.5.6)" (sys: &System) {
    a := sys.arena
    arr := try FirstFn(a, "function g(v) { [f().p] = v }")
    ai := try Instrs(a, &arr)
    call := IndexOf(ai, ops.Op.CallUndefThis)
    Assert(IndexOf(ai, ops.Op.GetIterator) < call && call < IndexOf(ai, ops.Op.IterNext))
    obj := try FirstFn(a, "function g(v) { ({a: f().p} = v) }")
    oi := try Instrs(a, &obj)
    Assert(IndexOf(oi, ops.Op.CallUndefThis) < IndexOf(oi, ops.Op.GetNamed))
}

test "NamedEvaluation names logical assignments, string keys and numeric-keyed methods (13.15.2, 13.2.5.4)" (sys: &System) {
    a := sys.arena
    src := "var p; p ||= function () {}; var o = {\"s\": function () {}}"
    unit := prism.ParseScript(a, "t.js", src, prism.ParseOptions.Default()).Must()
    var sink := KeepSink(a: a, recs: List[List[u8]].New(a))
    _ = GenerateScript(a, &unit, mut sink).Must()
    p := try RecordOf(a, &sink, 1)
    s := try RecordOf(a, &sink, 2)
    Assert(unit.atoms.Name(p.name_atom) == "p" && unit.atoms.Name(s.name_atom) == "s")
    // A numeric key's canonical name is made at run time.
    m := try Compile(a, "var o = {0x10() {}}")
    script := try RecordOf(a, &m, 2)
    Assert(try HasOp(&script, ops.Op.SetFunctionName))
}

test "conditions branch without making a value, and a discarded update is one Inc (03 2.4)" (sys: &System) {
    a := sys.arena
    cond := try FirstFn(a, "function f(a, b) { if (a && !b || (b)) g() }")
    Assert(!(try HasOp(&cond, ops.Op.Not)) && !(try HasOp(&cond, ops.Op.Mov)))
    loop := try FirstFn(a, "function f(n) { for (let i = 0; i < n; i++) g(i) }")
    Assert(!(try HasOp(&loop, ops.Op.ToNumeric)) && (try HasOp(&loop, ops.Op.Inc)))
    // A postfix update whose value is used keeps ToNumeric of the old value.
    used := try FirstFn(a, "function f(i) { return i++ }")
    Assert(try HasOp(&used, ops.Op.ToNumeric))
    // `let x;` initializes the register itself.
    decl := try FirstFn(a, "function f() { let x; return x }")
    Assert(!(try HasOp(&decl, ops.Op.Mov)))
}

test "a `var arguments` cell starts holding the arguments object (10.2.11 step 28.f.i.4)" (sys: &System) {
    a := sys.arena
    // Children first: the arrow is record 1, `f` record 2.
    sink := try Compile(a, "function f() { var arguments; g = () => arguments; arguments = 1 }")
    rec := try RecordOf(a, &sink, 2)
    ins := try Instrs(a, &rec)
    ca := IndexOf(ins, ops.Op.CreateArgs)
    Assert(ca >= 0)
    var held := false
    for i in ca..ins.Len() {
        if ins[i].op == ops.Op.NewCell && ins[i].operands[1].val == ins[ca].operands[0].val {
            held = true
        }
    }
    Assert(held)
}
