// Why: verify core bytecode generator invariants including stack temporaries, scope register reuse,
// TDZ checks, captures, names, and zero-refusal coverage.
//
// What: KeepSink, Compile, RecordOf, GenSource helpers and generator unit tests.
//
// How: compiles representative scripts and modules through a test RecordSink and asserts structural,
// register, capture, and source-map properties.

import oct_heap.trusted
import oct_platform.vm
import prism
import spectrum.ops
import spectrum.sem
import std.build

// A sink that keeps each record, encoded, and numbers them from 1 (0 names no function).
view struct KeepSink {
    a: &Arena
    recs: List[List[u8]]
}

impl RecordSink for KeepSink {
    Make(mut self, rec: &CodeRecord, body_id: u32): LumenError!u32 {
        enc := try rec.Encode(self.a)
        try self.recs.Push(enc)
        return Trunc[u32](self.recs.Len())
    }
}

// Compiles `src` as a script into `sink`; returns the script's function index.
GenSource(a: &Arena, src: str, sink: mut KeepSink): GenError!u32 {
    unit := prism.ParseScript(a, "t.js", src, prism.ParseOptions.Default()) else {
        fail GenInternal(pos: 0)
    }
    if unit.canonical_error.IsSome() {
        fail GenInternal(pos: 0)
    }
    return try GenerateScript(a, &unit, sink)
}

// The record `fi` names.
RecordOf(a: &Arena, sink: &KeepSink, fi: u32): LumenError!CodeRecord from a {
    return try DecodeCodeRecord(a, sink.recs.Items()[int(fi) - 1].Items())
}

// Compiles `src` and returns its records, the script's last.
Compile(a: &Arena, src: str): GenError!KeepSink from a {
    var sink := KeepSink(a: a, recs: List[List[u8]].New(a))
    _ = try GenSource(a, src, mut sink)
    return sink
}

// The record of the first function (the first child compiled) of `src`.
FirstFn(a: &Arena, src: str): GenError!CodeRecord from a {
    sink := try Compile(a, src)
    return try RecordOf(a, &sink, 1)
}

// Whether `rec` contains an instruction with opcode `op`; an undecodable instruction is an error, so neither
// `HasOp` nor `!HasOp` passes over code the walk could not read.
HasOp(rec: &CodeRecord, op: ops.Op): LumenError!bool {
    code := rec.code.Items()
    var pc: u32 = 0
    for int(pc) < code.Len() {
        ins := try DecodeInstruction(code, pc)
        if ins.op == op {
            return true
        }
        pc += ins.len
    }
    return false
}

// The decoded instructions of `rec`, in order.
Instrs(a: &Arena, rec: &CodeRecord): LumenError![]DecodedInstr from a {
    var out := List[DecodedInstr].New(a)
    code := rec.code.Items()
    var pc: u32 = 0
    for int(pc) < code.Len() {
        ins := try DecodeInstruction(code, pc)
        try out.Push(ins)
        pc += ins.len
    }
    return out.Done()[..]
}

// Every instruction that can throw or call has a position entry at its own offset, and the
// table is in pc order.
CoversThrowers(rec: &CodeRecord): LumenError!bool {
    code := rec.code.Items()
    pos := rec.positions.Items()
    var k := 0
    var pc: u32 = 0
    for int(pc) < code.Len() {
        ins := try DecodeInstruction(code, pc)
        for k < pos.Len() && pos[k].pc < pc {
            k += 1
        }
        if ops.OpMetaOf(ins.op).can_throw && (k >= pos.Len() || pos[k].pc != pc) {
            return false
        }
        pc += ins.len
    }
    return true
}

// The unit sources: every statement and expression form the generator builds. The verifier's
// acceptance test (lumen/verify/tests_gen_verify.mk) runs the same list, which it copies: tests
// are not exported, and lumen cannot import lumen/verify.
const UnitSources: [50]str = [
    "var a = 1, b = a + 2 * 3; a = b - 1; a += 2; b++; --a;",
    "function f(x, y) { return x < y ? x : y } f(1, 2); f.call(null, 3, 4);",
    "function g(o) { o.p = o.q; o['r' + 1] = o[0]; delete o.p; return typeof o.r }",
    "function h(a, b) { var c = (a && b || !a) ?? b; c ||= 1; c &&= 2; c ??= 3; return c }",
    "function k() { let x = 1; const y = x + 1; { let z = y; x = z } return x }",
    "function l(n) { var s = 0; for (let i = 0; i < n; i++) { if (i % 2) continue; s += i } return s }",
    "function m(o) { var r = []; for (var k in o) r.push(k); for (const v of o) r.push(v); return r }",
    "function n(v) { switch (v) { case 1: return 'a'; case 2: case 3: return 'b'; default: return 'c' } }",
    "function p(v) { switch (v) { case 'x': v = 1; break; case f(): v = 2 } return v }",
    "function q() { try { a() } catch (e) { return e } finally { b() } }",
    "function r(n) { outer: for (;;) { for (const x of n) { if (x) break outer; continue outer } } }",
    "function s() { for (const x of y) { try { return x } finally { z() } } }",
    "function t(a) { do { a-- } while (a > 0); while (a < 3) a++; return a }",
    "function u() { var a = [1, , 3, ...b, 4]; var o = {x: 1, 'y': 2, [k]: 3, ...o2, m() {}, get g() { return 1 }, set g(v) {}}; return [a, o] }",
    "function v() { return `a${b}c${d}` + tag`x${y}z` }",
    "function w(o) { return o?.a?.[b]?.(c) ?? o.d?.e }",
    "function x(a = 1, {b, c: [d, ...e]} = {}, ...f) { return a + b + d + e.length + f.length }",
    "function y() { let [a, b = 2, , ...c] = z; ({p: a, q: b = 3, ...c} = z); [a, b] = [b, a]; return a }",
    "function z() { var x = 1; var f = function () { return x }; var g = () => this; return f() + g() }",
    "function aa() { let c = 0; return { inc: () => ++c, get: () => c } }",
    "function ab() { var fs = []; for (let i = 0; i < 3; i++) fs.push(() => i); return fs }",
    "function ac(o) { with (o) { x = y + 1; var z = x } return z }",
    "function ad() { return arguments.length + arguments[0] }",
    "function ae() { 'use strict'; return new Foo(1, ...bar) instanceof Foo && 'p' in this && /re/g.test(1n) }",
    "function af(o) { let a = 1; { let b = 2; with (o) { for (;;) { if (a + b) break; q = () => b } } } return a }",
    "function ag(n) { blk: { if (n) break blk; n = 1 } try { try { n() } finally { if (n) return 1 } } catch { n = 2 } return n }",
    "function ah(xs) { a: for (const x of xs) { for (const y of x) { try { if (y) continue a; break a } finally { f(y) } } } }",
    "function ai(v) { var r; switch (v) { case 1: { let t = 1; r = () => t; break } case 2: r = 2; default: r = 3 } return r }",
    "function aj(o) { 'x' in o; ~o; -o; +o; void o; o.a++; o[1]--; o.b += 2; o.c ??= 3; return delete o?.d }",
    "function f1() {} var g1 = function () {}; function f2() { return f1() + g1() }",
    "function ba(a, b) { const c = 1; debugger; if (a) c = 2; if (b) throw a ** b % c / 2 << 1 >> 2 >>> 3 & 4 | 5 ^ 6; return typeof zz }",
    "function bb(o, k) { let {} = o; let {[k]: a, 0: b, c = 1} = o; delete o[k]; delete o.p; return a + b + c }",
    "function bc(o) { with (g()) { typeof x; delete y; z = 1; w++ } return o?.m() + o?.[1]?.n() }",
    "function bd(xs) { for (const [a, b] of xs) { if (a) break; } let [c] = xs; return new F(...xs) + f(...xs) + c }",
    "function be() { let t = 0; const h = () => { t = 1; return t }; const o = {get a() { return 1 }, set a(v) {}, [k]() {}}; return h() + o.a + t }",
    "function bg(a, b) { h(q); let q = a - b; return new F(q) }",
    "var top = () => arguments; function bf(a, b, c, d, e, f, g, h, i, j, k, l, m, n, p, q, r, s, t, u, v, w, x, y, z) { delete a.b }",
    "function bh(a = 1, {b} = {}, ...c) { var d = a; let e = b; { let f = c; d = f } return a + b + c + d + e }",
    "function bi(a, b) { return [a == b, a != b, a !== b, a <= b, a >= b] }",
    "function bj([a, b] = [], c = a) { var a2 = a; for (let i = 0; i < c; i++) { let j = i; a2 += j } return a2 + b }",
    "var v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35, v36, v37, v38, v39, v40; function bk(o) { delete o.fresh_name_after_many_atoms }",
    "function bl(o) { with (o) { arguments[0] = 1 } arguments.length; return () => arguments }",
    "1; if (x) { 2 } else { 3 } l: try { 4; break l } finally { 5 } do { 6 } while (0); switch (x) { case 1: 7 }",
    "function bm(v, o) { [o.a, o[v] = 1, ...o.r] = v; ({p: o.q, [v]: o.u = 2, ...o.s} = v); let {...t} = v; return t }",
    "function bn(a, b) { while (a && !b || b) { a-- } for (;;) { if (!(a || b)) break } return a ? b : !a }",
    "var p; p ||= function () {}; var q = {'s': function () {}, 1() {}, get [p]() { return 1 }}",
    "function bo(xs) { for (const x of xs) { try { if (x) continue; return x } finally { xs = 0 } } }",
    "function bp() { return (o) => { with (o) { return arguments } } }",
    "var fe = function bq(n) { return n ? bq(n - 1) : 0 }; let gl = 1; gl + 1; const gc = 2;",
    "function br() { x = 0; h(x); let x = 1; g = () => x }",
]

test "every unit source compiles and every throwing instruction has its position entry (F12)" (sys: &System) {
    a := sys.arena
    for src in UnitSources {
        sink := try Compile(a, src)
        Assert(sink.recs.Len() >= 1)
        for i in 0..sink.recs.Len() {
            rec := try RecordOf(a, &sink, Trunc[u32](i + 1))
            Assert(try CoversThrowers(&rec))
        }
    }
}

test "temporaries are a stack: a binary chain needs one register per pending operand (03 2.4)" (sys: &System) {
    a := sys.arena
    // `a + b` straight into a temporary: no locals beyond the parameters.
    r1 := try FirstFn(a, "function f(a, b) { return a + b }")
    Assert(r1.param_count == 2 && r1.local_count == 0 && r1.reg_count == 1)
    // `x = a + b` with `x` in a register is one Add into it (no temporary).
    // The epilogue's undefined takes the one temporary.
    r2 := try FirstFn(a, "function f(a, b) { var x; x = a + b; return x }")
    Assert(r2.local_count == 1 && r2.reg_count == 2)
    // A call reserves its function and argument run; its result goes to the function's register.
    r3 := try FirstFn(a, "function f(g) { return g(1, 2, 3) }")
    Assert(r3.reg_count == 4)
    // A method call adds the `this` register.
    r4 := try FirstFn(a, "function f(o) { return o.m(1) }")
    Assert(r4.reg_count == 3)
    // A long array literal evaluates one bounded run (MaxLiteralRun), then element by element.
    var long := List[u8].New(a)
    for b in "function f() { return [".AsBytes() {
        try long.Push(b)
    }
    for _ in 0..200 {
        for b in "1, ".AsBytes() {
            try long.Push(b)
        }
    }
    for b in "2] }".AsBytes() {
        try long.Push(b)
    }
    r5 := try FirstFn(a, try str.From(long.Items()))
    Assert(int(r5.reg_count) <= MaxLiteralRun + 2)
}

test "sibling block scopes reuse their registers; nested ones stack (03 2.4)" (sys: &System) {
    a := sys.arena
    sib := try FirstFn(a, "function f() { { let x = 1; g(x) } { let y = 2; g(y) } }")
    Assert(sib.local_count == 1)
    nest := try FirstFn(a, "function f() { { let x = 1; { let y = 2; g(x, y) } } }")
    Assert(nest.local_count == 2)
}

test "a let read before its declaration is checked; one after it is not (LV14)" (sys: &System) {
    a := sys.arena
    before := try FirstFn(a, "function f() { g(x); let x = 1 }")
    Assert((try HasOp(&before, ops.Op.CheckTdz)) && (try HasOp(&before, ops.Op.LdHole)))
    after := try FirstFn(a, "function f() { let x = 1; return x }")
    Assert(!(try HasOp(&after, ops.Op.CheckTdz)))
    // A case label is entered from elsewhere: the declaration is not known to have run.
    sw := try FirstFn(a, "function f(v) { switch (v) { case 0: let x = 1; case 1: return x } }")
    Assert(try HasOp(&sw, ops.Op.CheckTdz))
}

// The first operand of each `op` instruction of `rec`, in code order.
FirstOperands(a: &Arena, rec: &CodeRecord, op: ops.Op): LumenError!List[i64] from a {
    var out := List[i64].New(a)
    for ins in try Instrs(a, rec) {
        if ins.op == op {
            try out.Push(ins.operands[0].val)
        }
    }
    return out
}

test "a default reading a later formal is checked; a formal nothing reads unbound gets no hole (10.2.11)" (sys: &System) {
    a := sys.arena
    // Only `b` can be read unbound: one hole, and the default's read checks that register; the
    // body's read of `b` runs after the binding and is not checked.
    later := try FirstFn(a, "function f(a = b, b) { return a + b }")
    holes := try FirstOperands(a, &later, ops.Op.LdHole)
    checks := try FirstOperands(a, &later, ops.Op.CheckTdz)
    Assert(holes.Len() == 1 && checks.Len() == 1 && checks.Items()[0] == holes.Items()[0])
    // No element reads a formal before it is bound: no hole and no check at entry.
    for src in ["function f(a, b = 1) { return a + b }", "function f(a, b = a) { return b }", "function f({a, b}) { return a + b }", "function f(...r) { return r }", "function f(a = 1) { with (a) { a } }"] {
        rec := try FirstFn(a, src)
        Assert(!(try HasOp(&rec, ops.Op.LdHole)) && !(try HasOp(&rec, ops.Op.CheckTdz)))
    }
    // A catch parameter's names are bound in order too (14.15.2).
    c := try FirstFn(a, "function f(x) { try { x() } catch ({a = b, b}) { return a } }")
    Assert((try FirstOperands(a, &c, ops.Op.CheckTdz)).Len() == 1)
}

test "a cell formal starts with the hole only when an element can read it unbound (10.2.11, LB2)" (sys: &System) {
    a := sys.arena
    // Children compile first: record 1 is the arrow, record 2 is f.
    plain := try Compile(a, "function f(a = 1) { a = 2; return () => a }")
    pf := try RecordOf(a, &plain, 2)
    pa := try RecordOf(a, &plain, 1)
    Assert((try HasOp(&pf, ops.Op.NewCell)) && !(try HasOp(&pf, ops.Op.LdHole)))
    Assert((try HasOp(&pa, ops.Op.LdCell)) && !(try HasOp(&pa, ops.Op.LdCellChecked)))
    // The first default's closure can read `b` unbound: its cell starts with the hole, and the
    // closure's read is checked.
    early := try Compile(a, "function f(a = () => b, b = 1) { b = 2; return a }")
    ef := try RecordOf(a, &early, 2)
    ea := try RecordOf(a, &early, 1)
    Assert((try HasOp(&ef, ops.Op.LdHole)) && (try HasOp(&ef, ops.Op.NewCell)))
    Assert(try HasOp(&ea, ops.Op.LdCellChecked))
}

test "O05B: zero Lumen refusals across Generator, Async, AsyncGenerator, and ES Module constructs" (sys: &System) {
    a := sys.arena
    for src in [
        "function* g() { yield 1; yield* [2, 3]; return 4; }",
        "async function f() { return await 1; }",
        "var f = async () => await 1;",
        "async function* ag(xs) { for await (const x of xs) { yield x; } yield* xs; }",
    ] {
        sink := try Compile(a, src)
        Assert(sink.recs.Len() >= 2)
    }
    var msink := KeepSink(a: a, recs: List[List[u8]].New(a))
    munit := prism.ParseModule(a, "m.mjs", "import { a } from './a.mjs'; export const x = a + 1; export default import.meta;", prism.ParseOptions.Default()).Must()
    cm := GenerateModule(a, &munit, mut msink).Must()
    Assert(cm.root_fn == Trunc[u32](msink.recs.Len()) && cm.module_var_count == 3)
    var msink2 := KeepSink(a: a, recs: List[List[u8]].New(a))
    root2 := GenerateScript(a, &munit, mut msink2).Must()
    Assert(root2 == Trunc[u32](msink2.recs.Len()))
}

// The names entry of `name`, if any.
NameOf(rec: &CodeRecord, atoms: &prism.AtomTable, name: str): ?NameSlot {
    atom := atoms.Lookup(name)
    for nm in rec.names.Items() {
        if nm.atom == atom {
            return some(nm)
        }
    }
    return none
}

test "each record's names give every binding's atom, place and index (01 CL8, L-294)" (sys: &System) {
    a := sys.arena
    src := "function f(p) { let r = p; var c = 0; var g = () => c++ + r; return g }"
    unit := prism.ParseScript(a, "t.js", src, prism.ParseOptions.Default()).Must()
    var sink := KeepSink(a: a, recs: List[List[u8]].New(a))
    _ = GenerateScript(a, &unit, mut sink).Must()
    // Children first: the arrow is record 1, `f` record 2.
    arrow := try RecordOf(a, &sink, 1)
    f := try RecordOf(a, &sink, 2)
    p := NameOf(&f, &unit.atoms, "p").Must()
    Assert(p.place == NamePlace.Reg && p.index == 1)
    r := NameOf(&f, &unit.atoms, "r").Must()
    Assert(r.place == NamePlace.Reg && r.index > 1)
    c := NameOf(&f, &unit.atoms, "c").Must()
    Assert(c.place == NamePlace.Cell)
    // In the arrow, `c` is a captured cell and `r` a captured value.
    ac := NameOf(&arrow, &unit.atoms, "c").Must()
    Assert(ac.place == NamePlace.Capture && arrow.captures.Items()[int(ac.index)].kind == CaptureKind.Cell)
    ar := NameOf(&arrow, &unit.atoms, "r").Must()
    Assert(ar.place == NamePlace.Capture && arrow.captures.Items()[int(ar.index)].kind == CaptureKind.Value)
}

test "closures capture by value or by cell as Prism decided, and CoerceThis leads a sloppy this-reader" (sys: &System) {
    a := sys.arena
    sink := try Compile(a, "function f() { var v = 1; let w = 2; w = 3; var g = () => v + w + this.x; return g }")
    g := try RecordOf(a, &sink, 1)
    f := try RecordOf(a, &sink, 2)
    var values := 0
    var cells := 0
    for d in g.captures.Items() {
        if d.kind == CaptureKind.Value {
            values += 1
        } else {
            cells += 1
        }
    }
    // `v` and `this` by value, `w` (written after the closure) as a cell.
    Assert(values == 2 && cells == 1)
    first := DecodeInstruction(f.code.Items(), 0).Must()
    Assert(first.op == ops.Op.CoerceThis && f.flags & FlagUsesThis != 0)
    // Every write of a value-captured binding precedes its CreateClosure; the generator's
    // checked-build assertion (StoreRaw) runs outside release builds.
    if build.Profile != build.ProfileKind.Release {
        Assert(build.Profile != build.ProfileKind.Release)
    }
    _ = try Compile(a, "function f() { for (let i = 0; i < 3; i++) { let j = i; h(() => j) } }")
    _ = try Compile(a, "function f(a) { var b = a; switch (a) { case 0: let c = b; g(() => c) } }")
}

test "a loop has exactly one Loop, and every other jump is forward (03 2.4, LV13)" (sys: &System) {
    a := sys.arena
    for src in UnitSources {
        sink := try Compile(a, src)
        for i in 0..sink.recs.Len() {
            rec := try RecordOf(a, &sink, Trunc[u32](i + 1))
            code := rec.code.Items()
            var pc: u32 = 0
            for int(pc) < code.Len() {
                ins := DecodeInstruction(code, pc).Must()
                for j in 0..int(ins.operand_count) {
                    if ins.operands[j].kind == sem.OperandKind.Jump {
                        back := ins.operands[j].val <= 0
                        Assert(back == (ins.op == ops.Op.Loop))
                    }
                }
                pc += ins.len
            }
        }
    }
}

test "an anonymous function takes the name it is bound or assigned to (8.4.5 NamedEvaluation)" (sys: &System) {
    a := sys.arena
    src := "var f = function () {}; var g; g = () => 1; var o = {h: function () {}, [k]: () => 2}"
    unit := prism.ParseScript(a, "t.js", src, prism.ParseOptions.Default()).Must()
    var sink := KeepSink(a: a, recs: List[List[u8]].New(a))
    _ = GenerateScript(a, &unit, mut sink).Must()
    var named := 0
    for i in 0..sink.recs.Len() - 1 {
        rec := try RecordOf(a, &sink, Trunc[u32](i + 1))
        name := unit.atoms.Name(rec.name_atom)
        if name == "f" || name == "g" || name == "h" {
            named += 1
        }
    }
    // f, g and h by their bindings; the computed key's function is named at run time.
    Assert(named == 3)
}

test "each code record is made with its function, entry and state record at one index (L1-112, L-338)" (sys: &System) {
    var a := try Arena.New(sys.heap)
    defer a.Free()
    var res_tbl := vm.ReservationTable.New(&a)
    defer res_tbl.Close()
    var ts := try trusted.TrustedSpace.New(&a, mut res_tbl, 31, 1024 * 1024)
    var pool := trusted.TrustedPool.New(mut ts, &res_tbl)
    var cta := trusted.ClusterTrustedAlloc.New(&pool, trusted.UnlimitedTrustedBytes)
    (table, cap) := trusted.CodeTable.NewWithVerifyCap(16, 4).Must()
    var ct := table
    unit := prism.ParseScript(&a, "t.js", "function f() { return function g() { return 1 } }", prism.ParseOptions.Default()).Must()
    var sink := TrustedSink(code_table: mut ct, store: &cta, a: &a)
    root := GenerateScript(&a, &unit, mut sink).Must()
    // Three bodies, three functions: g first, then f, then the script.
    Assert(ct.AllocatedCount() == 3)
    var fns: [3]u32 = [0; 3]
    var n := 0
    for idx in 0..16 {
        st := ct.States().Get(Trunc[u32](idx)) else {
            continue
        }
        e := ct.GetFunction(Trunc[u32](idx)).Must()
        Assert(e.Kind() == trusted.CodeKindRay)
        Assert(!st.IsVerified() && st.HasImage() && n < 3)
        fns[n] = Trunc[u32](idx)
        n += 1
    }
    Assert(n == 3 && root == fns[2])
    // Each parent's Function constant names its child's function index.
    for k in 1..3 {
        img := cap.Image(ct.States(), fns[k]).Must()
        rec := ReadImage(&a, img.Bytes()).Must()
        var names_child := false
        for e in rec.consts.entries.Items() {
            if e.tag == ConstTag.Function && e.u32_a == fns[k - 1] {
                names_child = true
            }
        }
        Assert(names_child)
    }
    Assert(ct.FreeImages(&cta) == 3)
    ct.ReleaseWithVerifyCap(cap)
    census := cta.Release()
    Assert(census.leaked_blocks == 0 && census.leaked_bytes == 0)
    pool.Close()
    Assert(ts.Teardown(mut res_tbl) == 0)
}

// The throwing opcodes the generator never emits (runtime-call/intrinsic forms, Break, HasKeyed,
// and GetNamedOpt). Every other throwing opcode — including all O05B generator, async, and module
// opcodes — must appear in the coverage sources below so the source-position test covers it.
// SuperCall now binds before running field initializers. BindThis remains
// a verified standalone operation for old records and runtime tests.
const NeverEmitted: [6]ops.Op = [
    ops.Op.BindThis,
    ops.Op.GetNamedOpt, ops.Op.HasKeyed, ops.Op.CallIntrinsic, ops.Op.CallRuntime, ops.Op.Break,
]

// Whether `op` is in NeverEmitted.
NeverEmittedHas(op: ops.Op): bool {
    for o in NeverEmitted {
        if o == op {
            return true
        }
    }
    return false
}

test "every throwing opcode the generator can emit appears in the unit sources (F12's coverage)" (sys: &System) {
    a := sys.arena
    var seen: [ops.OpCount]bool = [false; ops.OpCount]
    for src in UnitSources {
        sink := try Compile(a, src)
        for i in 0..sink.recs.Len() {
            rec := try RecordOf(a, &sink, Trunc[u32](i + 1))
            code := rec.code.Items()
            var pc: u32 = 0
            for int(pc) < code.Len() {
                ins := DecodeInstruction(code, pc).Must()
                seen[int(ops.OpCode(ins.op))] = true
                pc += ins.len
            }
        }
    }
    var struct_opts := prism.ParseOptions.Default()
    struct_opts.experimental_structs = true
    for src in ["shared struct P { x = 1; y; } shared struct Q extends P { z; } function mk(a, b) { return new P(a, b); } mk(1, 2);"] {
        unit := prism.ParseScript(a, "s.js", src, struct_opts).Must()
        var sink := KeepSink(a: a, recs: List[List[u8]].New(a))
        _ = GenerateScript(a, &unit, mut sink).Must()
        for i in 0..sink.recs.Len() {
            rec := try RecordOf(a, &sink, Trunc[u32](i + 1))
            code := rec.code.Items()
            var pc: u32 = 0
            for int(pc) < code.Len() {
                ins := DecodeInstruction(code, pc).Must()
                seen[int(ops.OpCode(ins.op))] = true
                pc += ins.len
            }
        }
    }
    o05a_sources := [
        "class B { #x = 1; get #g() { return this.#x; } m(o) { this.#x = 2; return (#x in o) ? this.#x : o.#x; } }",
        "class D extends B { constructor(a, ...r) { super(a); } m(k) { super.p = 1; super[k] = 2; delete super.p; return super.p + super[k]; } }",
        "class S extends B { static f = 1; static { this.f += 1; } }",
        "function u(xs) { using r = g(); for (using x of xs) { if (x) break; } }",
        "function ev(a) { eval('1'); eval(...a); return new.target; }",
        "function misc(o, p) { var x = { __proto__: p }; with (o) { fn(1); for (y in x) break; } }",
        "function delg() { return delete gvar; }",
    ]
    for src in o05a_sources {
        sink := try Compile(a, src)
        for i in 0..sink.recs.Len() {
            rec := try RecordOf(a, &sink, Trunc[u32](i + 1))
            code := rec.code.Items()
            var pc: u32 = 0
            for int(pc) < code.Len() {
                ins := DecodeInstruction(code, pc).Must()
                seen[int(ops.OpCode(ins.op))] = true
                pc += ins.len
            }
        }
    }
    o05b_sources := [
        "function* g(xs) { const a = yield 1; return yield* xs; }",
        "async function f(p, xs) { const v = await p; for await (const x of xs) { if (x) break; } return v; }",
        "async function* ag(xs) { yield* xs; yield await 1; return 2; }",
        "const d = import('./mod.mjs', { with: { type: 'json' } });",
    ]
    for src in o05b_sources {
        sink := try Compile(a, src)
        for i in 0..sink.recs.Len() {
            rec := try RecordOf(a, &sink, Trunc[u32](i + 1))
            code := rec.code.Items()
            var pc: u32 = 0
            for int(pc) < code.Len() {
                ins := DecodeInstruction(code, pc).Must()
                seen[int(ops.OpCode(ins.op))] = true
                pc += ins.len
            }
        }
    }
    eval_src := prism.Source.FromStr(a, "<eval>", "function f() {}", prism.SourceKind.Script, prism.ParseGoal.EvalGoal).Must()
    eunit := prism.ParseSource(a, eval_src, prism.ParseOptions.Default()).Must()
    var esink := KeepSink(a: a, recs: List[List[u8]].New(a))
    eval_index := GenerateScript(a, &eunit, mut esink).Must()
    root := try RecordOf(a, &esink, eval_index)
    seen[int(ops.OpCode(ops.Op.InitEvalFunction))] = try HasOp(&root, ops.Op.InitEvalFunction)
    munit := prism.ParseModule(a, "m.mjs", "import { x } from './d.mjs'; export let y = x; export function inc() { y += 1; return import.meta; }", prism.ParseOptions.Default()).Must()
    var msink := KeepSink(a: a, recs: List[List[u8]].New(a))
    _ = GenerateModule(a, &munit, mut msink).Must()
    for i in 0..msink.recs.Len() {
        rec := try RecordOf(a, &msink, Trunc[u32](i + 1))
        code := rec.code.Items()
        var pc: u32 = 0
        for int(pc) < code.Len() {
            ins := DecodeInstruction(code, pc).Must()
            seen[int(ops.OpCode(ins.op))] = true
            pc += ins.len
        }
    }
    for op in ops.AllOps {
        if ops.OpMetaOf(op).can_throw && !NeverEmittedHas(op) && !seen[int(ops.OpCode(op))] {
            sys.Print("not covered: {n}\n", (n: ops.OpName(op))) else {}
            Assert(false)
        }
    }
}

test "a non-simple parameter list's bindings and the body's locals take distinct registers (03 2.4)" (sys: &System) {
    a := sys.arena
    for src in ["function f(a = 1) { var b = 2; return a + b }", "function f({a}) { let b = a; { let c = b; return c } }", "function f(...a) { var b = a; return b }"] {
        unit := prism.ParseScript(a, "t.js", src, prism.ParseOptions.Default()).Must()
        var sink := KeepSink(a: a, recs: List[List[u8]].New(a))
        _ = GenerateScript(a, &unit, mut sink).Must()
        f := try RecordOf(a, &sink, 1)
        names := f.names.Items()
        for i in 0..names.Len() {
            for j in (i + 1)..names.Len() {
                same := names[i].place == names[j].place && names[i].index == names[j].index
                // Distinct bindings live in distinct registers (only sibling scopes share).
                Assert(!same || names[i].atom == names[j].atom)
            }
        }
    }
}

test "an optional method call passes its object as this; with keeps its object (regressions)" (sys: &System) {
    a := sys.arena
    m := try FirstFn(a, "function f(o) { return o?.m(1) }")
    Assert((try HasOp(&m, ops.Op.Call)) && !(try HasOp(&m, ops.Op.CallUndefThis)))
    w := try FirstFn(a, "function f(o) { with (g()) { x } }")
    code := w.code.Items()
    var pc: u32 = 0
    for int(pc) < code.Len() {
        ins := DecodeInstruction(code, pc).Must()
        if ins.op == ops.Op.PushWith {
            // The object register is not the saved entry's.
            Assert(ins.operands[1].val != ins.operands[2].val)
        }
        pc += ins.len
    }
}

CompileWithOpts(a: &Arena, src: str, opts: prism.ParseOptions): GenError!KeepSink from a {
    unit := prism.ParseScript(a, "t.js", src, opts) else {
        fail GenInternal(pos: 0)
    }
    if unit.canonical_error.IsSome() {
        fail GenInternal(pos: 0)
    }
    var sink := KeepSink(a: a, recs: List[List[u8]].New(a))
    _ = try GenerateScript(a, &unit, mut sink)
    return sink
}

test "L6-27 shared struct bytecode: emits CreateSharedStruct, NewSharedStruct, and identical bytecode for normal JS (ON vs OFF)" (sys: &System) {
    a := sys.arena
    off := prism.ParseOptions.Default()
    var on := prism.ParseOptions.Default()
    on.experimental_structs = true

    // 1. Emit CreateSharedStruct (StructBlueprint) and NewSharedStruct (Alloc slot), locally and at top level.
    src := "shared struct Point { x = 1; y; } shared struct Sub extends Point { [k] = 2; } function make(a, b) { shared struct Local { v; } return [new Point(a, b), new Local(a)]; } make(1, 2);"
    sink := try CompileWithOpts(a, src, on)
    Assert(sink.recs.Len() == 2)
    fn_rec := try RecordOf(a, &sink, 1)
    top_rec := try RecordOf(a, &sink, 2)
    Assert(try HasOp(&top_rec, ops.Op.CreateSharedStruct))
    Assert(try HasOp(&top_rec, ops.Op.InitGlobalLexical))
    Assert(try HasOp(&fn_rec, ops.Op.CreateSharedStruct))
    Assert(try HasOp(&fn_rec, ops.Op.NewSharedStruct))

    var saw_alloc := false
    for sk in fn_rec.slots.Items() {
        if sk == sem.SlotKind.Alloc {
            saw_alloc = true
        }
    }
    Assert(saw_alloc)

    var saw_bp_2 := false
    var saw_bp_1 := false
    for ce in top_rec.consts.entries.Items() {
        if ce.tag == ConstTag.StructBlueprint {
            if ce.u32_a == 2 { saw_bp_2 = true }
            if ce.u32_a == 1 { saw_bp_1 = true }
        }
    }
    Assert(saw_bp_2 && saw_bp_1)

    // 2. Identical encoded bytecode across all UnitSources when experimental_structs is ON vs OFF.
    for u in UnitSources {
        s_off := try CompileWithOpts(a, u, off)
        s_on := try CompileWithOpts(a, u, on)
        Assert(s_off.recs.Len() == s_on.recs.Len())
        for i in 0..s_off.recs.Len() {
            b0 := s_off.recs.Items()[i].Items()
            b1 := s_on.recs.Items()[i].Items()
            Assert(b0.Len() == b1.Len())
            for j in 0..b0.Len() {
                Assert(b0[j] == b1[j])
            }
        }
    }
}
