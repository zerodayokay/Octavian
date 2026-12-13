// Why: verify bytecode emission for classes, super, private members, using, new.target, direct eval,
// global delete, and shared structs.
//
// What: CountOp helper and unit tests for __proto__ literals, compound keyed evaluation order,
// WithBaseObject, SharedStructDecl trailers, and class/using/eval opcodes.
//
// How: compiles targeted JS snippets and asserts emitted opcode sequences, constant-pool blueprints,
// and structural invariants.

import prism
import spectrum.ops

CountOp(rec: &CodeRecord, op: ops.Op): LumenError!int {
    code := rec.code.Items()
    var n := 0
    var pc: u32 = 0
    for int(pc) < code.Len() {
        ins := try DecodeInstruction(code, pc)
        if ins.op == op {
            n += 1
        }
        pc += ins.len
    }
    return n
}

HasOpAny(a: &Arena, sink: &KeepSink, op: ops.Op): LumenError!bool {
    for i in 1..sink.recs.Len() + 1 {
        rec := try RecordOf(a, sink, Trunc[u32](i))
        if try HasOp(&rec, op) {
            return true
        }
    }
    return false
}

test "O05A `{ __proto__: v }` emits SetProtoLiteral; computed and shorthand do not (13.2.5.5)" (sys: &System) {
    a := sys.arena
    // Uncomputed identifier `__proto__: p` and string `"__proto__": p` emit SetProtoLiteral.
    r1 := FirstFn(a, "function f(p) { return { __proto__: p, a: 1 }; }").Must()
    Assert(HasOp(&r1, ops.Op.SetProtoLiteral).Must())
    Assert(CountOp(&r1, ops.Op.DefineNamed).Must() == 1)

    r2 := FirstFn(a, "function f(p) { return { '__proto__': p }; }").Must()
    Assert(HasOp(&r2, ops.Op.SetProtoLiteral).Must())
    Assert(!HasOp(&r2, ops.Op.DefineNamed).Must())

    // Computed `["__proto__"]: p` defines an own property via DefineKeyed (NO SetProtoLiteral).
    r3 := FirstFn(a, "function f(p) { return { ['__proto__']: p }; }").Must()
    Assert(!HasOp(&r3, ops.Op.SetProtoLiteral).Must())
    Assert(HasOp(&r3, ops.Op.DefineKeyed).Must())

    // Shorthand `{ __proto__ }` defines an own property via DefineNamed (NO SetProtoLiteral).
    r4 := FirstFn(a, "function f(__proto__) { return { __proto__ }; }").Must()
    Assert(!HasOp(&r4, ops.Op.SetProtoLiteral).Must())
    Assert(HasOp(&r4, ops.Op.DefineNamed).Must())
}

test "O05A compound keyed assignment and updates evaluate ToPropertyKey exactly once" (sys: &System) {
    a := sys.arena
    cases := [
        "function f(o, k) { return o[k] += 1; }",
        "function f(o, k) { return o[k]++; }",
        "function f(o, k) { return ++o[k]; }",
        "function f(o, k) { return o[k] &&= 2; }",
        "function f(o, k) { return o[k] ||= 3; }",
        "function f(o, k) { return o[k] ??= 4; }",
    ]
    for src in cases {
        rec := FirstFn(a, src).Must()
        Assert(CountOp(&rec, ops.Op.ToPropertyKey).Must() == 1)
        Assert(CountOp(&rec, ops.Op.GetKeyed).Must() == 1)
        Assert(CountOp(&rec, ops.Op.SetKeyed).Must() == 1)
    }
}

test "O05A `with` call receiver emits WithBaseObject to preserve WithBaseObject `this`" (sys: &System) {
    a := sys.arena
    rec := FirstFn(a, "function f(o) { with (o) { return g(1, 2); } }").Must()
    Assert(HasOp(&rec, ops.Op.PushWith).Must())
    Assert(HasOp(&rec, ops.Op.WithBaseObject).Must())
    Assert(HasOp(&rec, ops.Op.Call).Must())
}

test "dynamic assignment opens one environment reference before the RHS" (sys: &System) {
    a := sys.arena
    for src in [
        "function f(o) { with (o) { x *= 2; } }",
        "function f(o) { with (o) { x &&= 2; } }",
        "function f(o) { with (o) { x++; } }",
    ] {
        rec := FirstFn(a, src).Must()
        Assert(CountOp(&rec, ops.Op.ResolveName).Must() == 1)
        Assert(CountOp(&rec, ops.Op.LdResolvedName).Must() == 1)
        Assert(CountOp(&rec, ops.Op.StResolvedName).Must() == 1)
        Assert(!HasOp(&rec, ops.Op.StName).Must())
    }
    plain := FirstFn(a, "function f(o) { with (o) { x = 2; } }").Must()
    Assert(HasOp(&plain, ops.Op.ResolveName).Must())
    Assert(!HasOp(&plain, ops.Op.LdResolvedName).Must())
    Assert(HasOp(&plain, ops.Op.StResolvedName).Must())
    local := FirstFn(a, "function f(x) { x += 2; return x; }").Must()
    Assert(!HasOp(&local, ops.Op.ResolveName).Must())
}

test "O05A SharedStructDecl preserves compact v1 blob and emits v2 register trailer for extends/computed/init" (sys: &System) {
    a := sys.arena
    var opts := prism.ParseOptions.Default()
    opts.experimental_structs = true

    // Plain static struct stays compact 5 + 5*N bytes (flags == 0).
    u1 := prism.ParseScript(a, "s1.js", "shared struct Plain { x; y; }", opts).Must()
    var sink1 := KeepSink(a: a, recs: List[List[u8]].New(a))
    fi1 := GenerateScript(a, &u1, mut sink1).Must()
    r1 := RecordOf(a, &sink1, fi1).Must()
    Assert(HasOp(&r1, ops.Op.CreateSharedStruct).Must())
    var saw_plain := false
    for c in r1.consts.entries.Items() {
        if c.tag == ConstTag.StructBlueprint {
            blob := r1.consts.blob.Items()[int(c.blob_off)..int(c.blob_off + c.blob_len)]
            Assert(blob.Len() == 5 + 5 * 2)
            Assert(blob[4] == 0)
            Assert(c.u32_a == 2)
            saw_plain = true
        }
    }
    Assert(saw_plain)

    // Extended + computed key + field initializers emits v2 trailer (flags bit 1 set at byte 4).
    u2 := prism.ParseScript(a, "s2.js", "shared struct Base { a = 1; }\nlet k = 'dyn';\nshared struct Sub extends Base { [k] = 2; c; }", opts).Must()
    var sink2 := KeepSink(a: a, recs: List[List[u8]].New(a))
    fi2 := GenerateScript(a, &u2, mut sink2).Must()
    r2 := RecordOf(a, &sink2, fi2).Must()
    var v2_count := 0
    for c in r2.consts.entries.Items() {
        if c.tag == ConstTag.StructBlueprint {
            blob := r2.consts.blob.Items()[int(c.blob_off)..int(c.blob_off + c.blob_len)]
            Assert((blob[4] & 2) != 0)
            nfields := int(c.u32_a)
            // Header (5) + N*(flags+atom = 5) + sup_reg (2) + N*(key_reg+init_reg = 4)
            Assert(blob.Len() == 5 + 5 * nfields + 2 + 4 * nfields)
            v2_count += 1
        }
    }
    Assert(v2_count == 2)
}

test "O05A class, extends, super, #private, static block, and fields emit complete verified bytecode" (sys: &System) {
    a := sys.arena
    src := "class Base { #x = 1; static #s = 2; static { Base.#s += 1; } #m() { return this.#x; } get p() { return this.#m(); } set p(v) { this.#x = v; } has(o) { return #x in o; } }\nclass Sub extends Base { constructor(a) { super(a); } r() { return super.p + super['p']; } w(v) { super.p = v; super['p'] = v; } }\nclass DefaultBase {}\nclass DefaultSub extends DefaultBase {}"
    sink := Compile(a, src).Must()
    Assert(HasOpAny(a, &sink, ops.Op.CreateClass).Must())
    Assert(HasOpAny(a, &sink, ops.Op.LdSuperBase).Must())
    Assert(HasOpAny(a, &sink, ops.Op.LdSuperConstructor).Must())
    Assert(HasOpAny(a, &sink, ops.Op.SuperCall).Must())
    // Rebinding after SuperCall would run fields before this becomes visible.
    Assert(!HasOpAny(a, &sink, ops.Op.BindThis).Must())
    Assert(HasOpAny(a, &sink, ops.Op.GetSuper).Must())
    Assert(HasOpAny(a, &sink, ops.Op.SetSuper).Must())
    Assert(HasOpAny(a, &sink, ops.Op.GetSuperKeyed).Must())
    Assert(HasOpAny(a, &sink, ops.Op.SetSuperKeyed).Must())
    Assert(HasOpAny(a, &sink, ops.Op.DefinePrivate).Must())
    Assert(HasOpAny(a, &sink, ops.Op.NewPrivateName).Must())
    Assert(HasOpAny(a, &sink, ops.Op.GetPrivate).Must())
    Assert(HasOpAny(a, &sink, ops.Op.SetPrivate).Must())
    Assert(HasOpAny(a, &sink, ops.Op.HasPrivate).Must())
    Assert(HasOpAny(a, &sink, ops.Op.DefineGetter).Must())
    Assert(HasOpAny(a, &sink, ops.Op.DefineSetter).Must())
    Assert(HasOpAny(a, &sink, ops.Op.DefineMethod).Must())
    Assert(HasOpAny(a, &sink, ops.Op.SetFunctionName).Must())
    // DefaultSub's synthesized derived constructor uses SuperCallSpread.
    Assert(HasOpAny(a, &sink, ops.Op.SuperCallSpread).Must())
}

test "O05A using, new.target, direct eval, delete global, and lexical arguments write emit exact opcodes" (sys: &System) {
    a := sys.arena
    // `using` emits AddDisposable + DisposeResources + Finally handler + SwitchCompletion.
    ru := FirstFn(a, "function f(r) { using x = r; return x; }").Must()
    Assert(HasOp(&ru, ops.Op.AddDisposable).Must())
    Assert(HasOp(&ru, ops.Op.DisposeResources).Must())
    Assert(HasOp(&ru, ops.Op.SwitchCompletion).Must())
    Assert(ru.handlers.Len() >= 1)

    // `new.target` emits LdNewTarget directly and captures into arrow functions.
    nt_sink := Compile(a, "function F() { const g = () => new.target; return [new.target, g()]; }").Must()
    Assert(HasOpAny(a, &nt_sink, ops.Op.LdNewTarget).Must())

    // Direct eval emits CallEval / CallEvalSpread, and PushEvalScope only in sloppy mode.
    re_sloppy := FirstFn(a, "function f(s, a) { eval(s); eval(...a); }").Must()
    Assert(HasOp(&re_sloppy, ops.Op.CallEval).Must())
    Assert(HasOp(&re_sloppy, ops.Op.CallEvalSpread).Must())
    Assert(HasOp(&re_sloppy, ops.Op.PushEvalScope).Must())

    re_strict := FirstFn(a, "function f(s) { 'use strict'; return eval(s); }").Must()
    Assert(HasOp(&re_strict, ops.Op.CallEval).Must())
    Assert(!HasOp(&re_strict, ops.Op.PushEvalScope).Must())

    // `delete globalVar` emits DeleteGlobal.
    rd := FirstFn(a, "function f() { return delete globalVar; }").Must()
    Assert(HasOp(&rd, ops.Op.DeleteGlobal).Must())

    // Sloppy arrow assigning outer `arguments` uses cell-backed arguments.
    ra_sink := Compile(a, "function f() { const w = (v) => { arguments = v; return arguments; }; return w(1); }").Must()
    Assert(HasOpAny(a, &ra_sink, ops.Op.NewCell).Must())
    Assert(HasOpAny(a, &ra_sink, ops.Op.StCell).Must())
    Assert(HasOpAny(a, &ra_sink, ops.Op.LdCell).Must())
}
